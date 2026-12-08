module

public import NegSSSP.Dijkstra.GrowAbstract
public import NegSSSP.Dijkstra.Query

/-!
# One growing step and `O(1)` shell-stopping check (`GrowStep.lean`)

This file implements the single-side building blocks for Section 4.2 ball growing:

* `growShellDone (hszP, mkP) (st, n, rad)`: `O(1)` check whether the heap has no unsettled key
  `≤ rad` (`core.shellDone rad`).
* `growAdvanceShell (sdP) (st, md, n, d, idx, curDeg)`: `O(1)` helper that advances `idx` to
  `idx + 1`, records `prevDeg := curDeg`, and marks `done := 1` if shell `idx + 1` is already
  complete (an empty shell).
* `growCheckShell (scanP, accP, sdP, advP) (st, md, n, d, a, b)`: `O(1)` update of the 3-word
  side metadata `[idx, prevDeg, done]` after a `dijStep`, advancing `idx` by at most `1` and
  setting `done := 1` iff `stopOut G A u d a b` has been completed.
* `growOneStep (stepP, checkP) (off1, tgt1, wt1, off2, mark, st, md, n, d, a, b)`: runs one
  `dijStep` followed by `growCheckShell` in `O(log₂ n + 1)` time.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace NegSSSP.Dijkstra

open NegSSSP NegSSSP.PathCover

/-! ### 3-word metadata layout for a growing side -/

/-- The 3-word metadata list `[idx, prevDeg, done]` stored for one growing side. -/
def growMeta (gs : GrowSide) : List ℕ :=
  [gs.idx, gs.prevDeg, if gs.done then 1 else 0]

@[simp, sep_len]
theorem length_growMeta (gs : GrowSide) : (growMeta gs).length = 3 := rfl

/-! ### `growShellDone`: `O(1)` check for `core.shellDone rad` -/

/-- Return `1` if the heap is empty or its minimum key strictly exceeds `rad`, else `0`. -/
wram_def growShellDone (hszP mkP : ℕ) (st, n, rad) {
  sz := hszP(st, n)
  if sz == 0 {
    return 1
  } else {
    mk := mkP(st, n)
    if rad < mk {
      return 1
    } else {
      return 0
    }
  }
}

/-- Specification of `growShellDone`. -/
def growShellDoneSpec (w : ℕ) : Spec (ℕ × (ℕ → List (ℕ × ℕ)) × DijCore × ℕ) where
  pre := fun (n, W, core, rad) args =>
    ⨆ (st : ℕ),
      ⌜args = [st, n, rad] ∧ st + dijStateSize n < 2 ^ w ∧
        ∀ v d, core.tent v = some d → v < n⌝ *
      dijState st n W core
  post := fun (n, W, core, rad) args ret =>
    ⨆ (st : ℕ),
      ⌜args = [st, n, rad] ∧ (ret = 0 ∨ ret = 1) ∧
        (ret = 1 → core.shellDone rad) ∧
        (ret = 0 → ∃ v dv, v ∉ core.sett ∧ core.tent v = some dv ∧ dv ≤ rad)⌝ *
      dijState st n W core

def growShellDoneCost : ℕ := 2 * dijQueryCost + 30

theorem growShellDone_meets {w : ℕ} {p : Program} {f hszP mkP : ℕ}
    (hp : p.procs[f]? = some (growShellDone hszP mkP))
    (hhsz : Meets w p hszP ((dijHeapSizeSpec w).withCost fun _ _ => dijQueryCost))
    (hmk : Meets w p mkP ((dijMinKeySpec w).withCost fun _ _ => dijQueryCost)) :
    Meets w p f ((growShellDoneSpec w).withCost fun _ _ => growShellDoneCost) := by
  sep_enter ⟨n, W, core, rad⟩ with hfit hseen
  have h1w : 1 < 2 ^ w := by unfold dijStateSize at hfit; wr_omega
  sep_step from (n, W, core)
  sep_step
  · sep_run
    · simp only [growShellDoneCost, dijQueryCost]; wr_omega
    · intro _; exact Or.inl (h.mp (by wr_omega))
  · have hne : ¬ core.heapEmpty := fun hemp => hcond (h.mpr hemp)
    sep_step from (n, W, core)
    sep_step
    · sep_run
      · simp only [growShellDoneCost, dijQueryCost]; wr_omega
      · intro _
        obtain ⟨v, hmin⟩ := h_1
        exact Or.inr fun w dw hnw htw => lt_of_lt_of_le hcond_1 (hmin.2.2 w dw hnw htw)
    · sep_run
      · simp only [growShellDoneCost, dijQueryCost]; wr_omega
      · intro _
        obtain ⟨v, hmin⟩ := h_1
        exact ⟨v, mk, hmin.1, hmin.2.1, by wr_omega⟩

theorem growShellDone_meetsO {w : ℕ} {p : Program} {f hszP mkP : ℕ}
    (hp : p.procs[f]? = some (growShellDone hszP mkP))
    (hhsz : Meets w p hszP ((dijHeapSizeSpec w).withCost fun _ _ => dijQueryCost))
    (hmk : Meets w p mkP ((dijMinKeySpec w).withCost fun _ _ => dijQueryCost)) :
    MeetsO w p f (growShellDoneSpec w) fun _ _ => 1 :=
  MeetsO.of_meets (growShellDone_meets hp hhsz hmk)
    ⟨growShellDoneCost, fun _ => by dsimp only; wr_omega⟩

/-! ### `growAdvanceShell`: advance `idx → idx + 1` and check empty next shell -/

/-- Advance metadata to `(idx + 1, curDeg, done')`, setting `done' = 1` iff shell `idx + 1` is
already complete. -/
wram_def growAdvanceShell (sdP : ℕ) (st, md, n, d, idx, curDeg) {
  idx1 := idx + 1
  mem[md + 0] := idx1
  mem[md + 1] := curDeg
  rad1 := idx1 * d
  sd1 := sdP(st, n, rad1)
  if sd1 == 0 {
    return 0
  } else {
    mem[md + 2] := 1
    return 1
  }
}

/-- Specification of `growAdvanceShell`. -/
def growAdvanceShellSpec (w : ℕ) :
    Spec (ℕ × (ℕ → List (ℕ × ℕ)) × DijCore × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (n, W, core, d, idx, curDeg, prevDeg) args =>
    ⨆ (st : ℕ) (md : ℕ),
      ⌜args = [st, md, n, d, idx, curDeg] ∧
        st + dijStateSize n < 2 ^ w ∧
        md + 3 < 2 ^ w ∧
        idx + 1 < 2 ^ w ∧
        (idx + 1) * d < 2 ^ w ∧
        ∀ v dv, core.tent v = some dv → v < n⌝ *
      dijState st n W core *
      Assn.list md [idx, prevDeg, 0]
  post := fun (n, W, core, d, idx, curDeg, _prevDeg) args ret =>
    ⨆ (st : ℕ) (md : ℕ),
      ⌜args = [st, md, n, d, idx, curDeg] ∧ (ret = 0 ∨ ret = 1) ∧
        (ret = 1 → core.shellDone ((idx + 1) * d)) ∧
        (ret = 0 → ∃ v dv, v ∉ core.sett ∧ core.tent v = some dv ∧ dv ≤ (idx + 1) * d)⌝ *
      dijState st n W core *
      Assn.list md [idx + 1, curDeg, ret]

def growAdvanceShellCost : ℕ := growShellDoneCost + 40

theorem growAdvanceShell_meets {w : ℕ} {p : Program} {f sdP : ℕ}
    (hp : p.procs[f]? = some (growAdvanceShell sdP))
    (hsd : Meets w p sdP ((growShellDoneSpec w).withCost fun _ _ => growShellDoneCost)) :
    Meets w p f ((growAdvanceShellSpec w).withCost fun _ _ => growAdvanceShellCost) := by
  sep_enter ⟨n, W, core, d, idx, curDeg, prevDeg⟩ with hfit hmd hidx1 hrad1 hseen
  have h1w : 1 < 2 ^ w := by unfold dijStateSize at hfit; wr_omega
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step from (n, W, core, (idx + 1) * d) with _ hsd_or hsd_yes hsd_no
  sep_step
  · sep_run
    · simp only [growAdvanceShellCost, growShellDoneCost]; wr_omega
    · intro _; exact hsd_no hcond
  · have hsd1 : sd1 = 1 := by rcases hsd_or with h0 | h1 <;> [exact absurd h0 hcond; exact h1]
    have hdone := hsd_yes hsd1
    sep_run
    simp only [growAdvanceShellCost, growShellDoneCost]; wr_omega

/-! ### `growCheckShell`: `O(1)` shell-advance and stopping check -/

/-- Check if the current shell (and at most one empty next shell) is complete and update
`md = [idx, prevDeg, done]`. Returns `1` iff the side reached `stopOut`. -/
wram_def growCheckShell (scanP accP sdP advP : ℕ) (st, md, n, d, a, b) {
  sc := scanP(st, n)
  if sc == 0 {
    idx := mem[md + 0]
    rad := idx * d
    sd := sdP(st, n, rad)
    if sd == 0 {
      return 0
    } else {
      curDeg := accP(st, n)
      prevDeg := mem[md + 1]
      if idx == 0 {
        r := advP(st, md, n, d, idx, curDeg)
        return r
      } else {
        lhs := a * curDeg
        rhs := b * prevDeg
        if rhs < lhs {
          r := advP(st, md, n, d, idx, curDeg)
          return r
        } else {
          mem[md + 2] := 1
          return 1
        }
      }
    }
  } else {
    return 0
  }
}

/-- Precondition facts for `growCheckShell` immediately after `dijStep`. -/
def GrowCheckPre (w : ℕ) (G : Graph) (W : ℕ → List (ℕ × ℕ)) (A : Finset ℕ)
    (u d a b idx prevDeg : ℕ) (core : DijCore) (st md : ℕ) : Prop :=
  st + dijStateSize G.n < 2 ^ w ∧
  md + 3 < 2 ^ w ∧
  G.n * G.maxWeight + 2 * d + 2 < 2 ^ w ∧
  b * (2 * G.m) + 1 < 2 ^ w ∧
  DijInv G W G.inDeg A u core ∧
  (core.scanning = true → core.hasWork W) ∧
  1 ≤ a ∧ a ≤ b ∧
  idx ≤ stopOut G A u d a b ∧
  core.sett.toFinset ⊆ outBall G A u (d : ℝ) idx ∧
  (1 ≤ idx → prevDeg = G.degSum (outBall G A u (d : ℝ) (idx - 1))) ∧
  (1 ≤ idx → outBall G A u (d : ℝ) (idx - 1) ⊆ core.sett.toFinset)

/-- Specification of `growCheckShell`. -/
def growCheckShellSpec (w : ℕ) :
    Spec (Graph × (ℕ → List (ℕ × ℕ)) × Finset ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × DijCore) where
  pre := fun (G, W, A, u, d, a, b, idx, prevDeg, core) args =>
    ⨆ (st : ℕ) (md : ℕ),
      ⌜args = [st, md, G.n, d, a, b] ∧
        GrowCheckPre w G W A u d a b idx prevDeg core st md⌝ *
      dijState st G.n W core *
      Assn.list md [idx, prevDeg, 0]
  post := fun (G, W, A, u, d, a, b, _idx, _prevDeg, core) args ret =>
    ⨆ (st : ℕ) (md : ℕ) (gs' : GrowSide),
      ⌜args = [st, md, G.n, d, a, b] ∧
        gs'.core = core ∧
        GrowSideInv G W A u d a b gs' ∧
        ret = (if gs'.done then 1 else 0) ∧
        (core.scanning = false → core.heapEmpty → gs'.done = true)⌝ *
      dijState st G.n W core *
      Assn.list md (growMeta gs')

def growCheckShellCost : ℕ :=
  2 * dijQueryCost + growShellDoneCost + growAdvanceShellCost + 100

private theorem outBall_degSum_le_two_m {G : Graph} (hv : G.IsValid) (A : Finset ℕ)
    (u d i : ℕ) : G.degSum (outBall G A u (d : ℝ) i) ≤ 2 * G.m := by
  have hsub : outBall G A u (d : ℝ) i ⊆ Finset.range G.n := by
    intro v hv'
    rw [outBall, Graph.mem_ballOut_iff] at hv'
    exact Finset.mem_range.mpr hv'.1
  exact hv.degSum_le_two_mul_m hsub

theorem growCheckShell_meets {w : ℕ} {p : Program} {f scanP accP sdP advP : ℕ}
    (hp : p.procs[f]? = some (growCheckShell scanP accP sdP advP))
    (hscan : Meets w p scanP ((dijIsScanningSpec w).withCost fun _ _ => dijQueryCost))
    (hacc : Meets w p accP ((dijAccessesSpec w).withCost fun _ _ => dijQueryCost))
    (hsd : Meets w p sdP ((growShellDoneSpec w).withCost fun _ _ => growShellDoneCost))
    (hadv : Meets w p advP ((growAdvanceShellSpec w).withCost fun _ _ => growAdvanceShellCost)) :
    Meets w p f ((growCheckShellSpec w).withCost fun _ _ => growCheckShellCost) := by
  sep_enter ⟨G, W, A, u, d, a, b, idx, prevDeg, core⟩ with hpre
  obtain ⟨hfit, hmd, hrad_fit, hm_fit, hinv, hhw, ha, hab, hidx_le, hsub, hprevDeg, hprevSub⟩ := hpre
  have h1w : 1 < 2 ^ w := by unfold dijStateSize at hfit; wr_omega
  have hseen : ∀ v d', core.tent v = some d' → v < G.n :=
    fun v d' ht => (hinv.seen_lt v d' ht).1
  have hstop_mul := stopOut_mul_d_le hinv.nonneg A u d a b hab
  have hstop_le := stopOut_le hinv.nonneg A u d a b hab
  have hsub_nm : (G.n - 1) * G.maxWeight ≤ G.n * G.maxWeight :=
    Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have hrad_lt : idx * d < 2 ^ w := by
    have h1 : idx * d ≤ stopOut G A u d a b * d := Nat.mul_le_mul_right d hidx_le
    wr_omega
  sep_step from (G.n, W, core) with hsc_eq
  sep_step
  · -- Branch: `sc == 0` (`core.scanning = false`)
    have hns : core.scanning = false := by cases h1 : core.scanning <;> simp_all
    sep_step
    have hidx_eq : idx_1 = idx := by simpa using hidx_1
    subst idx_1
    sep_step
    sep_step from (G.n, W, core, idx * d) with hsd_or hsd_yes hsd_no
    sep_step
    · -- Subbranch: `sd == 0` (`¬ shellDone (idx * d)`)
      obtain ⟨v, dv, hnv, htv, hdv⟩ := hsd_no hcond_1
      have hgs' : GrowSideInv G W A u d a b ⟨core, idx, prevDeg, false⟩ := {
        dij := hinv, hasWork := hhw, a_pos := ha, ab_le := hab,
        idx_le := hidx_le, sett_sub := hsub, prevDeg_eq := hprevDeg, prev_sub := hprevSub,
        done_spec := by simp, not_done_spec := fun _ => Or.inr ⟨v, dv, hnv, htv, hdv⟩
      }
      sep_apply (show Assn.list md [idx, prevDeg, 0] =
        Assn.list md (growMeta ⟨core, idx, prevDeg, false⟩) from rfl)
      sep_run
      · simp only [growCheckShellCost, dijQueryCost, growShellDoneCost, growAdvanceShellCost]
        wr_omega
      · intro _ hemp; rw [hemp v hnv] at htv; simp at htv
    · -- Subbranch: `sd == 1` (`shellDone (idx * d)`)
      have hsd1 : sd = 1 := by rcases hsd_or with h0 | h1 <;> [exact absurd h0 hcond_1; exact h1]
      have hshell := hsd_yes hsd1
      have hbr := growSideInv_after_shellDone hinv hhw ha hab hidx_le hsub hprevDeg hprevSub
        hns hshell
      have hcur_le : core.accesses ≤ 2 * G.m := by
        have h1 := hinv.degSum_eq.2
        have h2 : G.degSum core.sett.toFinset ≤ G.degSum (outBall G A u (d : ℝ) idx) :=
          Finset.sum_le_sum_of_subset hsub
        have h3 := outBall_degSum_le_two_m hinv.valid A u d idx
        wr_omega
      sep_step from (G.n, W, core)
      sep_step
      have hpd_eq : prevDeg_1 = prevDeg := by simpa using hprevDeg_1
      subst prevDeg_1
      sep_step
      · -- `idx == 0`: advance to `1`
        have hi0 : idx = 0 := by wr_omega
        have hidx1_le : idx + 1 ≤ stopOut G A u d a b := by
          rw [hi0]; exact one_le_stopOut G A u d a b
        have hidx1_lt : idx + 1 < 2 ^ w := by wr_omega
        have hrad1_lt : (idx + 1) * d < 2 ^ w := by
          have h1 : (idx + 1) * d ≤ stopOut G A u d a b * d := Nat.mul_le_mul_right d hidx1_le
          wr_omega
        sep_step from (G.n, W, core, d, idx, core.accesses, prevDeg) with hr_or hr_yes hr_no
        rcases hr_or with hr0 | hr1
        · subst hr0
          obtain ⟨v, dv, hnv, htv, hdv⟩ := hr_no rfl
          have hgs' := (hbr.2 (Or.inl hi0)).2 ⟨v, dv, hnv, htv, hdv⟩
          have hmeq : [idx + 1, core.accesses, 0] = growMeta ⟨core, idx + 1, core.accesses, false⟩ := rfl
          rw [hmeq]
          sep_run
          · simp only [growCheckShellCost, dijQueryCost, growShellDoneCost, growAdvanceShellCost]
            wr_omega
          · intro _ hemp; rw [hemp v hnv] at htv; simp at htv
        · subst hr1
          have hgs' := (hbr.2 (Or.inl hi0)).1 (hr_yes rfl)
          have hmeq : [idx + 1, core.accesses, 1] = growMeta ⟨core, idx + 1, core.accesses, true⟩ := rfl
          rw [hmeq]
          sep_run
          simp only [growCheckShellCost, dijQueryCost, growShellDoneCost, growAdvanceShellCost]
          wr_omega
      · -- `idx != 0`
        have hi1 : 1 ≤ idx := by wr_omega
        have hprev_le : prevDeg ≤ 2 * G.m := by
          rw [hprevDeg hi1]; exact outBall_degSum_le_two_m hinv.valid A u d (idx - 1)
        have ha_cur_lt : a * core.accesses < 2 ^ w := by
          have h1 : a * core.accesses ≤ b * (2 * G.m) := Nat.mul_le_mul hab hcur_le
          wr_omega
        have hb_prev_lt : b * prevDeg < 2 ^ w := by
          have h1 : b * prevDeg ≤ b * (2 * G.m) := Nat.mul_le_mul_left b hprev_le
          wr_omega
        sep_step
        sep_step
        sep_step
        · -- `rhs < lhs` (`b * prevDeg < a * curDeg`): advance to `idx + 1`
          have hgt : b * prevDeg < a * core.accesses := by wr_omega
          have hidx1_le : idx + 1 ≤ stopOut G A u d a b := by
            have hne : idx ≠ stopOut G A u d a b := by
              intro heq
              have hcast : ((idx * d : ℕ) : ℝ) = (idx : ℝ) * (d : ℝ) := by push_cast; rfl
              have hsub' : core.sett.toFinset ⊆ (G.induce A).ballOut u ((idx * d : ℕ) : ℝ) := by
                rw [hcast]; exact hsub
              have hseq := hinv.settled_eq_ballOut_of_sub hns hsub' hshell
              rw [hcast] at hseq
              have hdeq : core.accesses = G.degSum (outBall G A u (d : ℝ) idx) := by
                rw [hinv.degSum_eq.1 hns, outBall, hseq]
              have hsp := stopOut_spec hinv.nonneg A u d a b hab
              rw [← heq] at hsp
              rw [hdeq, hprevDeg hi1] at hgt
              wr_omega
            wr_omega
          have hidx1_lt : idx + 1 < 2 ^ w := by wr_omega
          have hrad1_lt : (idx + 1) * d < 2 ^ w := by
            have h1 : (idx + 1) * d ≤ stopOut G A u d a b * d := Nat.mul_le_mul_right d hidx1_le
            wr_omega
          sep_step from (G.n, W, core, d, idx, core.accesses, prevDeg) with hr_or hr_yes hr_no
          rcases hr_or with hr0 | hr1
          · subst hr0
            obtain ⟨v, dv, hnv, htv, hdv⟩ := hr_no rfl
            have hgs' := (hbr.2 (Or.inr hgt)).2 ⟨v, dv, hnv, htv, hdv⟩
            have hmeq : [idx + 1, core.accesses, 0] = growMeta ⟨core, idx + 1, core.accesses, false⟩ := rfl
            rw [hmeq]
            sep_run
            · simp only [growCheckShellCost, dijQueryCost, growShellDoneCost, growAdvanceShellCost]
              wr_omega
            · intro _ hemp; rw [hemp v hnv] at htv; simp at htv
          · subst hr1
            have hgs' := (hbr.2 (Or.inr hgt)).1 (hr_yes rfl)
            have hmeq : [idx + 1, core.accesses, 1] = growMeta ⟨core, idx + 1, core.accesses, true⟩ := rfl
            rw [hmeq]
            sep_run
            simp only [growCheckShellCost, dijQueryCost, growShellDoneCost, growAdvanceShellCost]
            wr_omega
        · -- `lhs ≤ rhs` (`a * curDeg ≤ b * prevDeg`): stop at `idx`
          have hgs' := hbr.1 ⟨hi1, by wr_omega⟩
          sep_step
          have hmeq : [idx, prevDeg, 0].set 2 1 =
              growMeta ⟨core, idx, prevDeg, true⟩ := rfl
          rw [hmeq]
          sep_run
          simp only [growCheckShellCost, dijQueryCost, growShellDoneCost, growAdvanceShellCost]
          wr_omega
  · -- Branch: `sc != 0` (`core.scanning = true`)
    have hsc : core.scanning = true := by cases h1 : core.scanning <;> simp_all
    have hgs' : GrowSideInv G W A u d a b ⟨core, idx, prevDeg, false⟩ := {
      dij := hinv, hasWork := hhw, a_pos := ha, ab_le := hab,
      idx_le := hidx_le, sett_sub := hsub, prevDeg_eq := hprevDeg, prev_sub := hprevSub,
      done_spec := by simp, not_done_spec := fun _ => Or.inl hsc
    }
    have hmeq : [idx, prevDeg, 0] = growMeta ⟨core, idx, prevDeg, false⟩ := rfl
    rw [hmeq]
    sep_run
    · simp only [growCheckShellCost, dijQueryCost, growShellDoneCost, growAdvanceShellCost]
      wr_omega
    · simp [hsc]

theorem growCheckShell_meetsO {w : ℕ} {p : Program} {f scanP accP sdP advP : ℕ}
    (hp : p.procs[f]? = some (growCheckShell scanP accP sdP advP))
    (hscan : Meets w p scanP ((dijIsScanningSpec w).withCost fun _ _ => dijQueryCost))
    (hacc : Meets w p accP ((dijAccessesSpec w).withCost fun _ _ => dijQueryCost))
    (hsd : Meets w p sdP ((growShellDoneSpec w).withCost fun _ _ => growShellDoneCost))
    (hadv : Meets w p advP ((growAdvanceShellSpec w).withCost fun _ _ => growAdvanceShellCost)) :
    MeetsO w p f (growCheckShellSpec w) fun _ _ => 1 :=
  MeetsO.of_meets (growCheckShell_meets hp hscan hacc hsd hadv)
    ⟨growCheckShellCost, fun _ => by dsimp only; wr_omega⟩

/-! ### `growOneStep`: one Dijkstra step + shell check -/

/-- Perform one stepwise Dijkstra step and update the growing-side metadata.
Returns `1` iff this side reached `stopOut`. -/
wram_def growOneStep (stepP checkP : ℕ)
    (off1, tgt1, wt1, off2, mark, st, md, n, d, a, b) {
  r := stepP(off1, tgt1, wt1, off2, mark, st, n)
  done := checkP(st, md, n, d, a, b)
  return done
}

/-- Precondition facts for `growOneStep` on a non-finished growing side. -/
def GrowOneStepPre (w : ℕ) (G : Graph) (W : ℕ → List (ℕ × ℕ)) (off2L : List ℕ)
    (A : Finset ℕ) (u d a b : ℕ) (marks : List ℕ) (gs : GrowSide)
    (st md : ℕ) : Prop :=
  st + dijStateSize G.n < 2 ^ w ∧
  md + 3 < 2 ^ w ∧
  G.n * G.maxWeight + 2 * d + 2 < 2 ^ w ∧
  b * (2 * G.m) + 1 < 2 ^ w ∧
  G.m + off2L.getD G.n 0 + 1 < 2 ^ w ∧
  ValidOff2 G.n off2L G.inDeg ∧
  ValidMarks G.n A marks ∧
  GrowSideInv G W A u d a b gs ∧
  gs.done = false

/-- Specification of `growOneStep`. -/
def growOneStepSpec (w : ℕ) :
    Spec (Graph × (ℕ → List (ℕ × ℕ)) × List ℕ × Finset ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × GrowSide) where
  pre := fun (G, W, off2L, A, u, d, a, b, marks, gs) args =>
    ⨆ (off1 : ℕ) (tgt1 : ℕ) (wt1 : ℕ) (off2 : ℕ) (mark : ℕ) (st : ℕ) (md : ℕ),
      ⌜args = [off1, tgt1, wt1, off2, mark, st, md, G.n, d, a, b] ∧
        GrowOneStepPre w G W off2L A u d a b marks gs st md⌝ *
      wadj off1 tgt1 wt1 G.n W *
      Assn.list off2 off2L *
      Assn.list mark marks *
      dijState st G.n W gs.core *
      Assn.list md (growMeta gs)
  post := fun (G, W, off2L, A, u, d, a, b, marks, gs) args ret =>
    ⨆ (off1 : ℕ) (tgt1 : ℕ) (wt1 : ℕ) (off2 : ℕ) (mark : ℕ) (st : ℕ) (md : ℕ) (gs' : GrowSide),
      ⌜args = [off1, tgt1, wt1, off2, mark, st, md, G.n, d, a, b] ∧
        GrowSideInv G W A u d a b gs' ∧
        ret = (if gs'.done then 1 else 0) ∧
        (0 < G.deg u → gs'.core.accesses = gs.core.accesses + 1) ∧
        (G.deg u = 0 → gs'.done = true ∧ gs'.core.accesses = 0)⌝ *
      wadj off1 tgt1 wt1 G.n W *
      Assn.list off2 off2L *
      Assn.list mark marks *
      dijState st G.n W gs'.core *
      Assn.list md (growMeta gs')

def growOneStepCost (Tstep : ℕ → ℕ) (n : ℕ) : ℕ := Tstep n + growCheckShellCost + 40

theorem growOneStep_meets {w : ℕ} {p : Program} {f stepP checkP : ℕ} {Tstep : ℕ → ℕ}
    (hp : p.procs[f]? = some (growOneStep stepP checkP))
    (hstep : Meets w p stepP ((dijStepSpec w).withCost fun x _ => Tstep x.1.n))
    (hcheck : Meets w p checkP ((growCheckShellSpec w).withCost fun _ _ => growCheckShellCost)) :
    Meets w p f ((growOneStepSpec w).withCost fun x _ => growOneStepCost Tstep x.1.n) := by
  sep_enter ⟨G, W, off2L, A, u, d, a, b, marks, gs⟩ with hpre
  obtain ⟨hfit, hmd, hrad_fit, hm_fit, htot, hoff2, hmarks, hgs, hnd⟩ := hpre
  have hpre_step : DijStepPre w G W off2L G.inDeg A u marks gs.core off1 tgt1 wt1 off2 mark st
      [off1, tgt1, wt1, off2, mark, st, G.n] :=
    ⟨rfl, hfit, hoff2, hmarks, hgs.dij, hgs.hasWork, by wr_omega, htot⟩
  sep_step from (G, W, off2L, G.inDeg, A, u, marks, gs.core) with hpost
  obtain ⟨-, hinv', hhw', hsub', hprevSub', hacc_pos, hdeg0⟩ := hgs.after_dijStep hnd hpost
  have hmeta_eq : growMeta gs = [gs.idx, gs.prevDeg, 0] := by simp [growMeta, hnd]
  rw [hmeta_eq]
  have hpre_chk : GrowCheckPre w G W A u d a b gs.idx gs.prevDeg core' st md :=
    ⟨hfit, hmd, hrad_fit, hm_fit, hinv', hhw', hgs.a_pos, hgs.ab_le, hgs.idx_le,
      hsub', hgs.prevDeg_eq, hprevSub'⟩
  sep_step from (G, W, A, u, d, a, b, gs.idx, gs.prevDeg, core')
  rw [← h] at hacc_pos hdeg0 h_3 ⊢
  have hdeg0' : G.deg u = 0 → gs'.done = true ∧ gs'.core.accesses = 0 := fun hdeg => by
    obtain ⟨hns', hemp', -, hacc0⟩ := hdeg0 hdeg
    exact ⟨h_3 hns' hemp', hacc0⟩
  sep_run
  simp only [growOneStepCost]; wr_omega

end NegSSSP.Dijkstra
