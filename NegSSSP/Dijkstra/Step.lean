module

public import NegSSSP.Dijkstra.PopSettle
public import NegSSSP.Dijkstra.RelaxEdge

/-!
# One step of stepwise Dijkstra (`dijStepWork` and `dijStep`)

* `dijStepWork (relaxEdgeP) (tgt1, wt1, mark, st, n)`: given `core.scanning = true`, performs one
  edge access of `cur` (either relaxing primary edge `edgePos` via `dijRelaxEdge`, or consuming one
  secondary access `extraRem` when primary edges are finished), and clears `scanning` to `0` once
  all `deg_1(cur) + extraDeg(cur)` accesses of `cur` are complete.
* `dijStep (popSettleP, stepWorkP) (off1, tgt1, wt1, off2, mark, st, n)`: performs one stepwise
  Dijkstra step:
  - if `scanning = 0` and the heap is empty, returns `0` with the state unchanged;
  - otherwise, if `scanning = 0`, calls `dijPopSettle` to pop and settle the next vertex; then calls
    `dijStepWork` to execute one edge access (if `cur` has any) and update `scanning`, returning `1`.

Every call runs in `O(log₂ n + 1)` steps, preserves `DijInv G W extraDeg A u`, maintains
`core'.scanning = true → core'.hasWork W`, and when returning `1` strictly increases
`core.sett.length + core.accesses` (and increases `core.accesses` by `1` whenever the vertex has
positive degree, in particular on every step whenever `deg_G(u) > 0` and `extraDeg = G.inDeg`).
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace NegSSSP.Dijkstra

open NegSSSP

/-! ### Pure step relation and helper bounds -/

/-- The post-step abstract state of `dijStepWork` when `core.scanning = true`. -/
noncomputable def dijCoreStepWork (W : ℕ → List (ℕ × ℕ)) (A : Finset ℕ) (core : DijCore) :
    DijCore :=
  let core1 :=
    if core.edgePos < (W core.cur).length then
      dijCoreRelax A core ((W core.cur).getD core.edgePos (0, 0)).1
        ((W core.cur).getD core.edgePos (0, 0)).2
    else if 0 < core.extraRem then
      dijCoreExtra core
    else
      core
  if core1.edgePos < (W core1.cur).length ∨ 0 < core1.extraRem then core1 else dijCoreFinish core1

theorem dijInv_stepWork {G : Graph} {W : ℕ → List (ℕ × ℕ)} {extraDeg : ℕ → ℕ}
    {A : Finset ℕ} {u : ℕ} {core : DijCore}
    (h : DijInv G W extraDeg A u core) (hscan : core.scanning = true) :
    let core' := dijCoreStepWork W A core
    DijInv G W extraDeg A u core' ∧
    core'.sett = core.sett ∧
    (core'.scanning = true → core'.hasWork W) ∧
    (core.hasWork W → core'.accesses = core.accesses + 1) ∧
    core.accesses ≤ core'.accesses ∧ core'.accesses ≤ core.accesses + 1 := by
  obtain ⟨hcur_sett, -, -, hedge_le, hextra_le⟩ := h.scan_spec hscan
  dsimp only [dijCoreStepWork]
  -- Analyze `core1`
  have h1 : ∀ (core1 : DijCore),
      (core1 = if core.edgePos < (W core.cur).length then
        dijCoreRelax A core ((W core.cur).getD core.edgePos (0, 0)).1
          ((W core.cur).getD core.edgePos (0, 0)).2
      else if 0 < core.extraRem then dijCoreExtra core else core) →
      DijInv G W extraDeg A u core1 ∧ core1.scanning = true ∧ core1.sett = core.sett ∧
      (core.hasWork W → core1.accesses = core.accesses + 1) ∧
      core.accesses ≤ core1.accesses ∧ core1.accesses ≤ core.accesses + 1 := by
    intro core1 hc1
    subst hc1
    split_ifs with he hr
    · have he_eq : (W core.cur).getD core.edgePos (0, 0) = (W core.cur)[core.edgePos] :=
        List.getD_eq_getElem _ _ he
      have hrel := h.relax hscan he
      rw [← he_eq] at hrel
      refine ⟨hrel, ?_, ?_, fun _ => ?_, ?_, ?_⟩
      · unfold dijCoreRelax; split_ifs <;> simpa [dijCoreRelaxImprove, dijCoreRelaxSkip] using hscan
      · unfold dijCoreRelax; split_ifs <;> rfl
      · unfold dijCoreRelax; split_ifs <;> rfl
      · unfold dijCoreRelax; split_ifs <;> simp [dijCoreRelaxImprove, dijCoreRelaxSkip]
      · unfold dijCoreRelax; split_ifs <;> simp [dijCoreRelaxImprove, dijCoreRelaxSkip]
    · exact ⟨h.extra hscan hr, hscan, rfl, fun _ => rfl, by simp [dijCoreExtra], by simp [dijCoreExtra]⟩
    · refine ⟨h, hscan, rfl, fun hw => ?_, le_rfl, by omega⟩
      rcases hw with h1 | h2
      · exact absurd h1 he
      · exact absurd h2 hr
  set core1 := if core.edgePos < (W core.cur).length then
      dijCoreRelax A core ((W core.cur).getD core.edgePos (0, 0)).1
        ((W core.cur).getD core.edgePos (0, 0)).2
    else if 0 < core.extraRem then dijCoreExtra core else core
  obtain ⟨hinv1, hscan1, hsett1, hacc1, hle1, hle2⟩ := h1 core1 rfl
  split_ifs with hwork
  · exact ⟨hinv1, hsett1, fun _ => hwork, hacc1, hle1, hle2⟩
  · obtain ⟨-, -, -, he1, -⟩ := hinv1.scan_spec hscan1
    have hfin := hinv1.finishScan hscan1 (by omega) (by omega)
    exact ⟨hfin, hsett1, by simp [dijCoreFinish], hacc1, hle1, hle2⟩

/-- Telescoping bound on `∑ v < n, extraDeg v` from `ValidOff2`. -/
theorem sum_extraDeg_le {n : ℕ} {off2L : List ℕ} {extraDeg : ℕ → ℕ}
    (ho : ValidOff2 n off2L extraDeg) :
    ∑ v ∈ Finset.range n, extraDeg v ≤ off2L.getD n 0 := by
  have haux : ∀ k ≤ n, ∑ v ∈ Finset.range k, extraDeg v + off2L.getD 0 0 = off2L.getD k 0 := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have h1 := ih (by omega)
      have h2 := ho.2 k (by omega)
      omega
  have := haux n le_rfl
  omega

/-- Any `DijInv` state satisfies `core.accesses ≤ G.m + off2L.getD G.n 0`. -/
theorem DijInv.accesses_le_total {G : Graph} {W : ℕ → List (ℕ × ℕ)} {off2L : List ℕ}
    {extraDeg : ℕ → ℕ} {A : Finset ℕ} {u : ℕ} {core : DijCore}
    (h : DijInv G W extraDeg A u core) (ho : ValidOff2 G.n off2L extraDeg) :
    core.accesses ≤ G.m + off2L.getD G.n 0 := by
  have hsub : core.sett.toFinset ⊆ Finset.range G.n := fun x hx =>
    Finset.mem_range.mpr (h.sett_lt x (List.mem_toFinset.mp hx))
  have hsum_W : ∑ v ∈ Finset.range G.n, (W v).length = G.m := by
    rw [← start_adjOfW_eq_m h.valid h.rep, start, ← List.sum_toFinset _ List.nodup_range,
      List.toFinset_range]
    refine Finset.sum_congr rfl fun v _ => (length_adjOfW W v).symm
  have hsum_le : ∑ v ∈ core.sett.toFinset, ((W v).length + extraDeg v) ≤
      G.m + off2L.getD G.n 0 := by
    calc ∑ v ∈ core.sett.toFinset, ((W v).length + extraDeg v)
        ≤ ∑ v ∈ Finset.range G.n, ((W v).length + extraDeg v) :=
          Finset.sum_le_sum_of_subset hsub
      _ = (∑ v ∈ Finset.range G.n, (W v).length) + (∑ v ∈ Finset.range G.n, extraDeg v) :=
          Finset.sum_add_distrib
      _ ≤ G.m + off2L.getD G.n 0 := Nat.add_le_add (le_of_eq hsum_W) (sum_extraDeg_le ho)
  have hacc := h.accesses_eq
  cases hsc : core.scanning <;> simp only [hsc, Bool.false_eq_true, ↓reduceIte] at hacc <;> omega

theorem DijInv.sett_length_lt_of_nonempty {G : Graph} {W : ℕ → List (ℕ × ℕ)} {extraDeg : ℕ → ℕ}
    {A : Finset ℕ} {u : ℕ} {core : DijCore}
    (h : DijInv G W extraDeg A u core) (hne : ¬ core.heapEmpty) :
    core.sett.length < G.n := by
  have hex : ∃ v, v ∉ core.sett ∧ core.tent v ≠ none := by
    by_contra hall
    apply hne
    intro v hnv
    by_contra htn
    exact hall ⟨v, hnv, htn⟩
  obtain ⟨v, hnv, htn⟩ := hex
  obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.mp htn
  have hv_lt : v < G.n := (h.seen_lt v d hd).1
  have hnd : (v :: core.sett).Nodup := List.nodup_cons.mpr ⟨hnv, h.sett_nodup⟩
  have hlt : ∀ x ∈ v :: core.sett, x < G.n := fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hv_lt
    · exact h.sett_lt x hx
  have hlen_le : (v :: core.sett).length ≤ G.n := by
    have hsub : (v :: core.sett).toFinset ⊆ Finset.range G.n := fun x hx =>
      Finset.mem_range.mpr (hlt x (List.mem_toFinset.mp hx))
    calc (v :: core.sett).length = (v :: core.sett).toFinset.card :=
          (List.toFinset_card_of_nodup hnd).symm
      _ ≤ (Finset.range G.n).card := Finset.card_le_card hsub
      _ = G.n := Finset.card_range G.n
  simp only [List.length_cons] at hlen_le
  omega

/-! ### Pure `DijRep` lemmas for `dijCoreExtra` and `dijCoreFinish` -/

theorem dijRep_extra {n : ℕ} {W : ℕ → List (ℕ × ℕ)} {core : DijCore} {raw : DijRaw}
    (hr : DijRep n W core raw) :
    DijRep n W (dijCoreExtra core) raw :=
  ⟨hr.dist_len, hr.par_len, hr.state_len, hr.settled_len, hr.touched_len,
   hr.heap_bij, hr.heap_ord, hr.unseen_spec, hr.queued_spec, hr.settled_spec,
   hr.sett_le, hr.sett_vals, hr.sett_tail, hr.touched_le, hr.touched_nodup,
   hr.touched_lt, hr.touched_complete, hr.touched_tail, hr.hdr_scan⟩

theorem dijRep_finish {n : ℕ} {W : ℕ → List (ℕ × ℕ)} {core : DijCore} {raw : DijRaw}
    (hr : DijRep n W core raw) :
    DijRep n W (dijCoreFinish core) raw :=
  ⟨hr.dist_len, hr.par_len, hr.state_len, hr.settled_len, hr.touched_len,
   hr.heap_bij, hr.heap_ord, hr.unseen_spec, hr.queued_spec, hr.settled_spec,
   hr.sett_le, hr.sett_vals, hr.sett_tail, hr.touched_le, hr.touched_nodup,
   hr.touched_lt, hr.touched_complete, hr.touched_tail, by simp [dijCoreFinish]⟩

/-! ### `dijCheckFinish` and `dijStepWork` procedures -/

/-- Precondition facts for `dijStepWork`. -/
def DijStepWorkPre (w : ℕ) (G : Graph) (W : ℕ → List (ℕ × ℕ)) (extraDeg : ℕ → ℕ)
    (A : Finset ℕ) (u : ℕ) (marks : List ℕ) (core : DijCore)
    (tgt1 wt1 mark st : ℕ) (args : List ℕ) : Prop :=
  args = [tgt1, wt1, mark, st, G.n] ∧
  st + dijStateSize G.n < 2 ^ w ∧
  ValidMarks G.n A marks ∧
  DijInv G W extraDeg A u core ∧
  core.scanning = true ∧
  G.n * G.maxWeight < 2 ^ w ∧
  start (adjOfW W) G.n < 2 ^ w ∧
  core.accesses + 1 < 2 ^ w

/-- Specification of `dijStepWork`. -/
def dijStepWorkSpec (w : ℕ) :
    Spec (Graph × (ℕ → List (ℕ × ℕ)) × (ℕ → ℕ) × Finset ℕ × ℕ × List ℕ × DijCore) where
  pre := fun (G, W, extraDeg, A, u, marks, core) args =>
    ⨆ (tgt1 : ℕ) (wt1 : ℕ) (mark : ℕ) (st : ℕ),
      ⌜DijStepWorkPre w G W extraDeg A u marks core tgt1 wt1 mark st args⌝ *
      Assn.list tgt1 (targets G.n (adjOfW W)) *
      Assn.list wt1 (targets G.n (wtOfW W)) *
      Assn.list mark marks *
      dijState st G.n W core
  post := fun (G, W, _, A, _, marks, core) args ret =>
    ⨆ (tgt1 : ℕ) (wt1 : ℕ) (mark : ℕ) (st : ℕ),
      ⌜args = [tgt1, wt1, mark, st, G.n] ∧ ret = 1⌝ *
      Assn.list tgt1 (targets G.n (adjOfW W)) *
      Assn.list wt1 (targets G.n (wtOfW W)) *
      Assn.list mark marks *
      dijState st G.n W (dijCoreStepWork W A core)

/-- Helper procedure: given `scanning = true`, clear `scanning` to `0` if no more work remains. -/
wram_def dijCheckFinish (st, n) {
  hdr := st + n + n + n + n + n + n + n
  ePos := mem[hdr + 5]
  eEnd := mem[hdr + 6]
  eRem := mem[hdr + 7]
  if ePos < eEnd {
    mem[hdr + 3] := 1
  } else {
    if 0 < eRem {
      mem[hdr + 3] := 1
    } else {
      mem[hdr + 3] := 0
    }
  }
  return 1
}

def dijCheckFinishSpec (w : ℕ) : Spec (ℕ × (ℕ → List (ℕ × ℕ)) × DijCore) where
  pre := fun (n, W, core) args =>
    ⨆ (st : ℕ),
      ⌜args = [st, n] ∧ st + dijStateSize n < 2 ^ w ∧ core.scanning = true ∧
        core.edgePos ≤ (W core.cur).length⌝ *
      dijState st n W core
  post := fun (n, W, core) args ret =>
    ⨆ (st : ℕ),
      ⌜args = [st, n] ∧ ret = 1⌝ *
      dijState st n W (if core.edgePos < (W core.cur).length ∨ 0 < core.extraRem
        then core else dijCoreFinish core)

def dijCheckFinishCost : ℕ := 80

theorem dijCheckFinish_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some dijCheckFinish) :
    Meets w p f ((dijCheckFinishSpec w).withCost fun _ _ => dijCheckFinishCost) := by
  refine meets_of_dijRaw_only
    (nOf := fun x => x.1) (WOf := fun x => x.2.1) (coreOf := fun x => x.2.2)
    (P := fun x args st => args = [st, x.1] ∧ st + dijStateSize x.1 < 2 ^ w ∧
      x.2.2.scanning = true ∧ x.2.2.edgePos ≤ (x.2.1 x.2.2.cur).length)
    (fun ⟨_, _, _⟩ _ => rfl) ?_
  sep_enter ⟨n, W, core⟩ with hfit hscan hepos_le hrep
  have hfit' : st + 7 * n + 10 < 2 ^ w := by unfold dijStateSize at hfit; wr_omega
  obtain ⟨hpos, hend⟩ := hrep.hdr_scan hscan
  have hsucc : start (adjOfW W) (core.cur + 1) = start (adjOfW W) core.cur + (W core.cur).length := by
    rw [start_succ, length_adjOfW]
  sep_apply dijRawAssn_eq st n core raw
  sep_step; sep_step; sep_step; sep_step
  have h5 : hdr + 5 - (st + 7 * n) = 5 := by wr_omega
  have h6 : hdr + 6 - (st + 7 * n) = 6 := by wr_omega
  have h7 : hdr + 7 - (st + 7 * n) = 7 := by wr_omega
  have hepos_eq : ePos = raw.hdrEdgePos := by simp only [hePos, h5, dijHdr]; rfl
  have heend_eq : eEnd = raw.hdrEdgeEnd := by simp only [heEnd, h6, dijHdr]; rfl
  have herem_eq : eRem = core.extraRem := by simp only [heRem, h7, dijHdr]; rfl
  subst hepos_eq heend_eq herem_eq
  sep_step
  · -- `ePos < eEnd`
    have hlt : core.edgePos < (W core.cur).length := by wr_omega
    have hif : (if core.edgePos < (W core.cur).length ∨ 0 < core.extraRem then core
        else dijCoreFinish core) = core := by simp [hlt]
    sep_run
    rw [hif]
    have h3 : hdr + 3 - (st + 7 * n) = 3 := by wr_omega
    rw [h3]
    have hhdr : (dijHdr core raw).set 3 1 = dijHdr core raw := by simp [dijHdr, hscan]
    rw [hhdr]
    sep_apply (dijRawAssn_eq st n core raw).symm
    sep_apply dijRawAssn_le_dijState hrep
    sep_entail
    simp only [dijCheckFinishCost]; wr_omega
  · -- `eEnd ≤ ePos`
    have hge : ¬ core.edgePos < (W core.cur).length := by wr_omega
    sep_step
    · -- `0 < eRem`
      have hif : (if core.edgePos < (W core.cur).length ∨ 0 < core.extraRem then core
          else dijCoreFinish core) = core := by simp [hcond_1]
      sep_run
      rw [hif]
      have h3 : hdr + 3 - (st + 7 * n) = 3 := by wr_omega
      rw [h3]
      have hhdr : (dijHdr core raw).set 3 1 = dijHdr core raw := by simp [dijHdr, hscan]
      rw [hhdr]
      sep_apply (dijRawAssn_eq st n core raw).symm
      sep_apply dijRawAssn_le_dijState hrep
      sep_entail
      simp only [dijCheckFinishCost]; wr_omega
    · -- `eRem = 0`: finish scan!
      have hif : (if core.edgePos < (W core.cur).length ∨ 0 < core.extraRem then core
          else dijCoreFinish core) = dijCoreFinish core := by
        simp [hge, show ¬ 0 < core.extraRem by wr_omega]
      have hrep' := dijRep_finish hrep
      sep_run
      rw [hif]
      have h3 : hdr + 3 - (st + 7 * n) = 3 := by wr_omega
      rw [h3]
      have hhdr : (dijHdr core raw).set 3 0 = dijHdr (dijCoreFinish core) raw := by
        simp [dijHdr, dijCoreFinish]
      rw [hhdr]
      sep_apply (dijRawAssn_eq st n (dijCoreFinish core) raw).symm
      sep_apply dijRawAssn_le_dijState hrep'
      sep_entail
      simp only [dijCheckFinishCost]; wr_omega

/-- Perform one edge access of `cur`, then call `checkFinP` (`dijCheckFinish`). -/
wram_def dijStepWork (relaxEdgeP checkFinP : ℕ) (tgt1, wt1, mark, st, n) {
  hdr := st + n + n + n + n + n + n + n
  ePos := mem[hdr + 5]
  eEnd := mem[hdr + 6]
  if ePos < eEnd {
    x := relaxEdgeP(tgt1, wt1, mark, st, n)
  } else {
    eRem := mem[hdr + 7]
    if 0 < eRem {
      mem[hdr + 7] := eRem - 1
      mem[hdr + 8] := mem[hdr + 8] + 1
    }
  }
  r := checkFinP(st, n)
  return 1
}

def dijStepWorkCost (Trel : ℕ → ℕ) (n : ℕ) : ℕ := Trel n + dijCheckFinishCost + 120

theorem dijStepWork_meets {w : ℕ} {p : Program} {f relaxEdgeP checkFinP : ℕ} {Trel : ℕ → ℕ}
    (hp : p.procs[f]? = some (dijStepWork relaxEdgeP checkFinP))
    (hrel : Meets w p relaxEdgeP ((dijRelaxEdgeSpec w).withCost fun x _ => Trel x.1))
    (hfin : Meets w p checkFinP ((dijCheckFinishSpec w).withCost fun _ _ => dijCheckFinishCost)) :
    Meets w p f ((dijStepWorkSpec w).withCost fun x _ => dijStepWorkCost Trel x.1.n) := by
  have hS' : Meets w p f
      { pre := fun (G, W, extraDeg, A, u, marks, core) args =>
          ⨆ (tgt1 : ℕ) (wt1 : ℕ) (mark : ℕ) (st : ℕ) (raw : DijRaw),
            ⌜args = [tgt1, wt1, mark, st, G.n] ∧ st + dijStateSize G.n < 2 ^ w ∧
              ValidMarks G.n A marks ∧ DijInv G W extraDeg A u core ∧
              core.scanning = true ∧ G.n * G.maxWeight < 2 ^ w ∧
              start (adjOfW W) G.n < 2 ^ w ∧ core.accesses + 1 < 2 ^ w ∧
              DijRep G.n W core raw⌝ *
            Assn.list tgt1 (targets G.n (adjOfW W)) *
            Assn.list wt1 (targets G.n (wtOfW W)) *
            Assn.list mark marks *
            dijRawAssn st G.n core raw * $ (dijStepWorkCost Trel G.n : ℤ)
        post := (dijStepWorkSpec w).post } := by
    sep_enter ⟨G, W, extraDeg, A, u, marks, core⟩ with hfit hmk hinv hscan hmw hstart hacc hrep
    have hfit' : st + 7 * G.n + 10 < 2 ^ w := by unfold dijStateSize at hfit; wr_omega
    obtain ⟨hcur_sett, -, -, hedge_le, hextra_le⟩ := hinv.scan_spec hscan
    have hcur_lt : core.cur < G.n := hinv.sett_lt core.cur hcur_sett
    obtain ⟨hpos, hend⟩ := hrep.hdr_scan hscan
    have hsucc : start (adjOfW W) (core.cur + 1) = start (adjOfW W) core.cur + (W core.cur).length := by
      rw [start_succ, length_adjOfW]
    sep_apply dijRawAssn_eq st G.n core raw
    sep_step; sep_step; sep_step
    have h5 : hdr + 5 - (st + 7 * G.n) = 5 := by wr_omega
    have h6 : hdr + 6 - (st + 7 * G.n) = 6 := by wr_omega
    have hepos_eq : ePos = raw.hdrEdgePos := by simp only [hePos, h5, dijHdr]; rfl
    have heend_eq : eEnd = raw.hdrEdgeEnd := by simp only [heEnd, h6, dijHdr]; rfl
    subst hepos_eq heend_eq
    sep_step
    · -- `ePos < eEnd`: call `dijRelaxEdge` then `dijCheckFinish`
      have hlt : core.edgePos < (W core.cur).length := by wr_omega
      have he_eq : (W core.cur).getD core.edgePos (0, 0) = (W core.cur)[core.edgePos] :=
        List.getD_eq_getElem _ _ hlt
      have hw_le : ((W core.cur).getD core.edgePos (0, 0)).2 ≤ G.maxWeight := by
        rw [he_eq]
        set e := (W core.cur)[core.edgePos]
        have hmem : (e.1, e.2) ∈ W core.cur := List.getElem_mem hlt
        have hedge := (hinv.rep.2.1 core.cur hcur_lt e.1 e.2).mp hmem
        have hwt := hinv.valid.wt_eq_of_mem hedge
        have habs := Graph.natAbs_wt_le_maxWeight G core.cur e.1
        rw [hwt] at habs
        simpa using habs
      have hnd_lt : core.L + ((W core.cur).getD core.edgePos (0, 0)).2 < 2 ^ w := by
        have h1 := hinv.L_bound
        have hgn : 1 ≤ G.n := by wr_omega
        have hmul : (G.n - 1) * G.maxWeight + G.maxWeight = G.n * G.maxWeight := by
          cases hn : G.n with
          | zero => wr_omega
          | succ m => simp [Nat.succ_mul]
        wr_omega
      have hstent : ∀ x ∈ core.sett, core.tent x ≠ none := fun x hx => by
        obtain ⟨d, hd, -, -⟩ := hinv.sett_tent x hx; simp [hd]
      -- Re-pack `dijState` for `dijRelaxEdge`
      have hpre_rel : DijRelaxEdgePre w G.n W A marks core tgt1 wt1 mark st [tgt1, wt1, mark, st, G.n] :=
        ⟨rfl, hfit, hmk, hscan, hcur_lt, hlt, hinv.rep.1 core.cur hcur_lt, hstent, hstart,
          hacc, hnd_lt⟩
      sep_apply (dijRawAssn_eq st G.n core raw).symm
      sep_apply dijRawAssn_le_dijState hrep
      sep_step from (G.n, W, A, marks, core)
      set core1 := dijCoreRelax A core ((W core.cur).getD core.edgePos (0, 0)).1
          ((W core.cur).getD core.edgePos (0, 0)).2
      have hscan1 : core1.scanning = true := by
        dsimp only [core1]; unfold dijCoreRelax; split_ifs <;>
          simpa [dijCoreRelaxImprove, dijCoreRelaxSkip] using hscan
      have hepos1 : core1.edgePos ≤ (W core1.cur).length := by
        dsimp only [core1]; unfold dijCoreRelax; split_ifs <;>
          simp only [dijCoreRelaxImprove, dijCoreRelaxSkip] <;> wr_omega
      sep_step from (G.n, W, core1)
      have hstep_eq : (if core1.edgePos < (W core1.cur).length ∨ 0 < core1.extraRem
          then core1 else dijCoreFinish core1) = dijCoreStepWork W A core := by
        unfold dijCoreStepWork; simp [hlt, core1]
      rw [hstep_eq]
      sep_run
      simp only [dijStepWorkCost]; push_cast; wr_omega
    · -- `eEnd ≤ ePos`: check `0 < extraRem`
      have hge : ¬ core.edgePos < (W core.cur).length := by wr_omega
      sep_step; sep_step
      have h7 : hdr + 7 - (st + 7 * G.n) = 7 := by wr_omega
      have herem_eq : eRem = core.extraRem := by simp only [heRem, h7, dijHdr]; rfl
      subst herem_eq
      sep_step
      · -- `0 < core.extraRem`
        sep_step; sep_step
        have h7' : hdr + 7 - (st + 7 * G.n) = 7 := by wr_omega
        have h8' : hdr + 8 - (st + 7 * G.n) = 8 := by wr_omega
        have hhdr_acc :
            ((dijHdr core raw).set (hdr + 7 - (st + 7 * G.n)) (core.extraRem - 1))[hdr + 8 - (st + 7 * G.n)]'(by simp [dijHdr]; wr_omega) =
            core.accesses := by
          simp [h7', h8', dijHdr]
        have hhdr_acc_lt :
            ((dijHdr core raw).set (hdr + 7 - (st + 7 * G.n)) (core.extraRem - 1))[hdr + 8 - (st + 7 * G.n)]'(by simp [dijHdr]; wr_omega) + 1 < 2 ^ w := by
          rw [hhdr_acc]; exact hacc
        sep_step
        have hhdr :
            ((dijHdr core raw).set (hdr + 7 - (st + 7 * G.n)) (core.extraRem - 1)).set
              (hdr + 8 - (st + 7 * G.n))
              (((dijHdr core raw).set (hdr + 7 - (st + 7 * G.n)) (core.extraRem - 1))[hdr + 8 - (st + 7 * G.n)]'(by simp [dijHdr]; wr_omega) + 1) =
            dijHdr (dijCoreExtra core) raw := by
          rw [hhdr_acc]; simp only [h7', h8', dijHdr, dijCoreExtra]; rfl
        rw [hhdr]
        have hscan_ex : (dijCoreExtra core).scanning = true := hscan
        have hepos_ex : (dijCoreExtra core).edgePos ≤ (W (dijCoreExtra core).cur).length := hedge_le
        sep_apply (dijRawAssn_eq st G.n (dijCoreExtra core) raw).symm
        sep_apply dijRawAssn_le_dijState (dijRep_extra hrep)
        sep_step from (G.n, W, dijCoreExtra core)
        have hstep_eq : (if (dijCoreExtra core).edgePos < (W (dijCoreExtra core).cur).length ∨
            0 < (dijCoreExtra core).extraRem then dijCoreExtra core
            else dijCoreFinish (dijCoreExtra core)) = dijCoreStepWork W A core := by
          unfold dijCoreStepWork; simp [hge, hcond_1]
        rw [hstep_eq]
        sep_run
        simp only [dijStepWorkCost]; push_cast; wr_omega
      · -- `core.extraRem = 0`
        sep_step
        sep_apply (dijRawAssn_eq st G.n core raw).symm
        sep_apply dijRawAssn_le_dijState hrep
        sep_step from (G.n, W, core)
        have hstep_eq : (if core.edgePos < (W core.cur).length ∨ 0 < core.extraRem
            then core else dijCoreFinish core) = dijCoreStepWork W A core := by
          unfold dijCoreStepWork; simp [hge, show ¬ 0 < core.extraRem by wr_omega]
        rw [hstep_eq]
        sep_run
        simp only [dijStepWorkCost]; push_cast; wr_omega
  refine hS'.conseq (fun ⟨G, W, extraDeg, A, u, marks, core⟩ args => ?_)
    (fun _ _ _ => Assn.le_mul_gc _)
  simp only [Spec.withCost, dijStepWorkSpec]
  rw [Assn.iSup_mul]
  refine iSup_le fun tgt1 => ?_
  rw [Assn.iSup_mul]
  refine iSup_le fun wt1 => ?_
  rw [Assn.iSup_mul]
  refine iSup_le fun mark => ?_
  rw [Assn.iSup_mul]
  refine iSup_le fun st => ?_
  have hre : ⌜DijStepWorkPre w G W extraDeg A u marks core tgt1 wt1 mark st args⌝ *
      Assn.list tgt1 (targets G.n (adjOfW W)) * Assn.list wt1 (targets G.n (wtOfW W)) *
      Assn.list mark marks * dijState st G.n W core * $ (dijStepWorkCost Trel G.n : ℤ) =
      ⌜DijStepWorkPre w G W extraDeg A u marks core tgt1 wt1 mark st args⌝ * dijState st G.n W core *
      (Assn.list tgt1 (targets G.n (adjOfW W)) * Assn.list wt1 (targets G.n (wtOfW W)) *
        Assn.list mark marks * $ (dijStepWorkCost Trel G.n : ℤ)) := by ac_rfl
  rw [hre]
  refine le_trans dijState_unfold_le ?_
  refine Assn.mul_le_mul_of_le (iSup_le fun raw => ?_) le_rfl
  refine le_trans ?_
    (Assn.le_iSup_of tgt1 (Assn.le_iSup_of wt1 (Assn.le_iSup_of mark (Assn.le_iSup_of st
      (Assn.le_iSup_of raw le_rfl)))))
  have hpure : ⌜DijStepWorkPre w G W extraDeg A u marks core tgt1 wt1 mark st args ∧
      DijRep G.n W core raw⌝ =
      ⌜args = [tgt1, wt1, mark, st, G.n] ∧ st + dijStateSize G.n < 2 ^ w ∧
        ValidMarks G.n A marks ∧ DijInv G W extraDeg A u core ∧
        core.scanning = true ∧ G.n * G.maxWeight < 2 ^ w ∧
        start (adjOfW W) G.n < 2 ^ w ∧ core.accesses + 1 < 2 ^ w ∧
        DijRep G.n W core raw⌝ := by
    congr 1; unfold DijStepWorkPre; simp only [and_assoc]
  rw [hpure]; exact le_of_eq (by ac_rfl)

/-! ### `dijStep` procedure -/

/-- Perform one stepwise Dijkstra step (at most one pop + one edge access).
Returns `0` if done (`scanning = false ∧ heapEmpty`), or `1` otherwise. -/
wram_def dijStep (popSettleP stepWorkP : ℕ) (off1, tgt1, wt1, off2, mark, st, n) {
  hdr := st + n + n + n + n + n + n + n
  sc := mem[hdr + 3]
  if sc == 0 {
    sz := mem[hdr + 0]
    if sz == 0 {
      return 0
    }
    x := popSettleP(off1, off2, st, n)
  }
  r := stepWorkP(tgt1, wt1, mark, st, n)
  return 1
}

/-- Precondition facts for `dijStep`. -/
def DijStepPre (w : ℕ) (G : Graph) (W : ℕ → List (ℕ × ℕ)) (off2L : List ℕ) (extraDeg : ℕ → ℕ)
    (A : Finset ℕ) (u : ℕ) (marks : List ℕ) (core : DijCore)
    (off1 tgt1 wt1 off2 mark st : ℕ) (args : List ℕ) : Prop :=
  args = [off1, tgt1, wt1, off2, mark, st, G.n] ∧
  st + dijStateSize G.n < 2 ^ w ∧
  ValidOff2 G.n off2L extraDeg ∧
  ValidMarks G.n A marks ∧
  DijInv G W extraDeg A u core ∧
  (core.scanning = true → core.hasWork W) ∧
  G.n * G.maxWeight < 2 ^ w ∧
  G.m + off2L.getD G.n 0 + 1 < 2 ^ w

/-- Postcondition relation between `core`, `core'`, and return value `ret` of `dijStep`. -/
def DijStepPost (G : Graph) (W : ℕ → List (ℕ × ℕ)) (extraDeg : ℕ → ℕ)
    (A : Finset ℕ) (u : ℕ) (core core' : DijCore) (ret : ℕ) : Prop :=
  DijInv G W extraDeg A u core' ∧
  (core'.scanning = true → core'.hasWork W) ∧
  (ret = 0 ∨ ret = 1) ∧
  (ret = 0 → core' = core ∧ core.scanning = false ∧ core.heapEmpty) ∧
  (ret = 1 →
    core.sett.length + core.accesses < core'.sett.length + core'.accesses ∧
    (core.scanning = true → core'.accesses = core.accesses + 1 ∧ core'.sett = core.sett) ∧
    (core.scanning = false →
      ∃ v dv, core.IsMinUnsettled v dv ∧ core'.sett = core.sett ++ [v] ∧
        (0 < (W v).length + extraDeg v → core'.accesses = core.accesses + 1)))

/-- Specification of `dijStep`. -/
def dijStepSpec (w : ℕ) :
    Spec (Graph × (ℕ → List (ℕ × ℕ)) × List ℕ × (ℕ → ℕ) × Finset ℕ × ℕ × List ℕ × DijCore) where
  pre := fun (G, W, off2L, extraDeg, A, u, marks, core) args =>
    ⨆ (off1 : ℕ) (tgt1 : ℕ) (wt1 : ℕ) (off2 : ℕ) (mark : ℕ) (st : ℕ),
      ⌜DijStepPre w G W off2L extraDeg A u marks core off1 tgt1 wt1 off2 mark st args⌝ *
      wadj off1 tgt1 wt1 G.n W *
      Assn.list off2 off2L *
      Assn.list mark marks *
      dijState st G.n W core
  post := fun (G, W, off2L, extraDeg, A, u, marks, core) args ret =>
    ⨆ (off1 : ℕ) (tgt1 : ℕ) (wt1 : ℕ) (off2 : ℕ) (mark : ℕ) (st : ℕ) (core' : DijCore),
      ⌜args = [off1, tgt1, wt1, off2, mark, st, G.n] ∧
        DijStepPost G W extraDeg A u core core' ret⌝ *
      wadj off1 tgt1 wt1 G.n W *
      Assn.list off2 off2L *
      Assn.list mark marks *
      dijState st G.n W core'

/-- Explicit step bound for `dijStep`. -/
def dijStepCost (Tpop Twork : ℕ → ℕ) (n : ℕ) : ℕ := Tpop n + Twork n + 90

theorem dijStep_meets {w : ℕ} {p : Program} {f popSettleP stepWorkP : ℕ}
    {Tpop Twork : ℕ → ℕ}
    (hp : p.procs[f]? = some (dijStep popSettleP stepWorkP))
    (hpop : Meets w p popSettleP ((dijPopSettleSpec w).withCost fun x _ => Tpop x.1))
    (hwork : Meets w p stepWorkP ((dijStepWorkSpec w).withCost fun x _ => Twork x.1.n)) :
    Meets w p f ((dijStepSpec w).withCost fun x _ => dijStepCost Tpop Twork x.1.n) := by
  have hS' : Meets w p f
      { pre := fun (G, W, off2L, extraDeg, A, u, marks, core) args =>
          ⨆ (off1 : ℕ) (tgt1 : ℕ) (wt1 : ℕ) (off2 : ℕ) (mark : ℕ) (st : ℕ) (raw : DijRaw),
            ⌜args = [off1, tgt1, wt1, off2, mark, st, G.n] ∧
              st + dijStateSize G.n < 2 ^ w ∧
              ValidOff2 G.n off2L extraDeg ∧
              ValidMarks G.n A marks ∧
              DijInv G W extraDeg A u core ∧
              (core.scanning = true → core.hasWork W) ∧
              G.n * G.maxWeight < 2 ^ w ∧
              G.m + off2L.getD G.n 0 + 1 < 2 ^ w ∧
              DijRep G.n W core raw⌝ *
            wadj off1 tgt1 wt1 G.n W *
            Assn.list off2 off2L *
            Assn.list mark marks *
            dijRawAssn st G.n core raw * $ (dijStepCost Tpop Twork G.n : ℤ)
        post := (dijStepSpec w).post } := by
    sep_enter ⟨G, W, off2L, extraDeg, A, u, marks, core⟩
      with hfit hoff2 hmk hinv hhw hmw htot hrep
    have hfit' : st + 7 * G.n + 10 < 2 ^ w := by unfold dijStateSize at hfit; wr_omega
    have hstart : start (adjOfW W) G.n < 2 ^ w := by
      rw [start_adjOfW_eq_m hinv.valid hinv.rep]; wr_omega
    have hacc : core.accesses + 1 < 2 ^ w := by
      have := hinv.accesses_le_total hoff2; wr_omega
    have hseen : ∀ v d, core.tent v = some d → v < G.n := fun v d hd => (hinv.seen_lt v d hd).1
    sep_apply wadj_eq off1 tgt1 wt1 G.n W
    sep_apply dijRawAssn_eq st G.n core raw
    sep_step; sep_step
    have h3 : hdr + 3 - (st + 7 * G.n) = 3 := by wr_omega
    have hsc_eq : sc = if core.scanning then 1 else 0 := by simp only [hsc, h3, dijHdr]; rfl
    subst hsc_eq
    sep_step
    · -- `sc = 0`, i.e., `core.scanning = false`
      have hns : core.scanning = false := by
        cases hsc' : core.scanning <;> simp [hsc'] at hcond ⊢
      sep_step; sep_step
      have hsz_eq : sz = raw.sz := by simp only [hsz, dijHdr]; rfl
      subst hsz_eq
      sep_step; sep_step
      · -- `raw.sz = 0`: heap empty, return `0`
        have hemp : core.heapEmpty := (hrep.heapEmpty_iff hseen).mp hcond_1
        sep_apply (dijRawAssn_eq st G.n core raw).symm
        sep_apply dijRawAssn_le_dijState hrep
        sep_apply (wadj_eq off1 tgt1 wt1 G.n W).symm
        sep_run
        simp only [dijStepCost]; push_cast; wr_omega
      · -- `raw.sz ≠ 0`: call `dijPopSettle` then `dijStepWork`
        have hne : ¬ core.heapEmpty := fun hemp => hcond_1 ((hrep.heapEmpty_iff hseen).mpr hemp)
        have hsett_lt : core.sett.length < G.n := hinv.sett_length_lt_of_nonempty hne
        sep_step
        sep_apply (dijRawAssn_eq st G.n core raw).symm
        sep_apply dijRawAssn_le_dijState hrep
        sep_step from (G.n, W, off2L, extraDeg, core) with hmin
        set core1 := dijCorePop extraDeg core x dv
        have hinv1 : DijInv G W extraDeg A u core1 := hinv.pop hns hmin
        have hscan1 : core1.scanning = true := rfl
        have hacc1 : core1.accesses + 1 < 2 ^ w := hacc
        have hpre1 : DijStepWorkPre w G W extraDeg A u marks core1 tgt1 wt1 mark st [tgt1, wt1, mark, st, G.n] :=
          ⟨rfl, hfit, hmk, hinv1, hscan1, hmw, hstart, hacc1⟩
        sep_step from (G, W, extraDeg, A, u, marks, core1)
        obtain ⟨hinv2, hsett2, hhw2, hacc_w, hacc_le, _⟩ := dijInv_stepWork hinv1 hscan1
        sep_apply (wadj_eq off1 tgt1 wt1 G.n W).symm
        sep_run
        · simp only [dijStepCost]; push_cast; wr_omega
        · refine ⟨hinv2, hhw2, Or.inr rfl, fun h => by wr_omega, fun _ => ?_⟩
          have hlen2 : (dijCoreStepWork W A core1).sett.length = core.sett.length + 1 := by
            rw [hsett2]; simp [core1, dijCorePop]
          have hacc_eq1 : core1.accesses = core.accesses := rfl
          refine ⟨by wr_omega, fun hc => by simp [hns] at hc, fun _ => ⟨x, dv, hmin, ?_, ?_⟩⟩
          · rw [hsett2]; rfl
          · intro hpos
            have hw1 : core1.hasWork W := by
              unfold DijCore.hasWork; simp only [core1, dijCorePop]; wr_omega
            exact hacc_w hw1
    · -- `sc ≠ 0`, i.e., `core.scanning = true`: call `dijStepWork`
      have hscan : core.scanning = true := by
        cases hsc' : core.scanning <;> simp [hsc'] at hcond ⊢
      sep_step
      have hpre0 : DijStepWorkPre w G W extraDeg A u marks core tgt1 wt1 mark st [tgt1, wt1, mark, st, G.n] :=
        ⟨rfl, hfit, hmk, hinv, hscan, hmw, hstart, hacc⟩
      sep_apply (dijRawAssn_eq st G.n core raw).symm
      sep_apply dijRawAssn_le_dijState hrep
      sep_step from (G, W, extraDeg, A, u, marks, core)
      obtain ⟨hinv2, hsett2, hhw2, hacc_w, _, _⟩ := dijInv_stepWork hinv hscan
      have hacc_inc : (dijCoreStepWork W A core).accesses = core.accesses + 1 :=
        hacc_w (hhw hscan)
      sep_apply (wadj_eq off1 tgt1 wt1 G.n W).symm
      sep_run
      · simp only [dijStepCost]; push_cast; wr_omega
      · refine ⟨hinv2, hhw2, Or.inr rfl, fun h => by wr_omega, fun _ => ?_⟩
        refine ⟨by rw [hsett2, hacc_inc]; wr_omega, fun _ => ⟨hacc_inc, hsett2⟩,
          fun hc => by simp [hscan] at hc⟩
  refine hS'.conseq (fun ⟨G, W, off2L, extraDeg, A, u, marks, core⟩ args => ?_)
    (fun _ _ _ => Assn.le_mul_gc _)
  simp only [Spec.withCost, dijStepSpec]
  rw [Assn.iSup_mul]; refine iSup_le fun off1 => ?_
  rw [Assn.iSup_mul]; refine iSup_le fun tgt1 => ?_
  rw [Assn.iSup_mul]; refine iSup_le fun wt1 => ?_
  rw [Assn.iSup_mul]; refine iSup_le fun off2 => ?_
  rw [Assn.iSup_mul]; refine iSup_le fun mark => ?_
  rw [Assn.iSup_mul]; refine iSup_le fun st => ?_
  have hre : ⌜DijStepPre w G W off2L extraDeg A u marks core off1 tgt1 wt1 off2 mark st args⌝ *
      wadj off1 tgt1 wt1 G.n W * Assn.list off2 off2L * Assn.list mark marks *
      dijState st G.n W core * $ (dijStepCost Tpop Twork G.n : ℤ) =
      ⌜DijStepPre w G W off2L extraDeg A u marks core off1 tgt1 wt1 off2 mark st args⌝ *
      dijState st G.n W core *
      (wadj off1 tgt1 wt1 G.n W * Assn.list off2 off2L * Assn.list mark marks *
        $ (dijStepCost Tpop Twork G.n : ℤ)) := by ac_rfl
  rw [hre]
  refine le_trans dijState_unfold_le ?_
  refine Assn.mul_le_mul_of_le (iSup_le fun raw => ?_) le_rfl
  refine le_trans ?_
    (Assn.le_iSup_of off1 (Assn.le_iSup_of tgt1 (Assn.le_iSup_of wt1 (Assn.le_iSup_of off2
      (Assn.le_iSup_of mark (Assn.le_iSup_of st (Assn.le_iSup_of raw le_rfl)))))))
  have hpure : ⌜DijStepPre w G W off2L extraDeg A u marks core off1 tgt1 wt1 off2 mark st args ∧
      DijRep G.n W core raw⌝ =
      ⌜args = [off1, tgt1, wt1, off2, mark, st, G.n] ∧
        st + dijStateSize G.n < 2 ^ w ∧
        ValidOff2 G.n off2L extraDeg ∧
        ValidMarks G.n A marks ∧
        DijInv G W extraDeg A u core ∧
        (core.scanning = true → core.hasWork W) ∧
        G.n * G.maxWeight < 2 ^ w ∧
        G.m + off2L.getD G.n 0 + 1 < 2 ^ w ∧
        DijRep G.n W core raw⌝ := by
    congr 1; unfold DijStepPre; simp only [and_assoc]
  rw [hpure]; exact le_of_eq (by ac_rfl)

theorem dijStep_meetsO {w : ℕ} {p : Program}
    {f popSettleP stepWorkP popP siftDownP bestP relaxEdgeP unseenP decKeyP checkFinP pushP siftUpP : ℕ}
    (hp : p.procs[f]? = some (dijStep popSettleP stepWorkP))
    (hpopS : p.procs[popSettleP]? = some (dijPopSettle popP))
    (hpop : p.procs[popP]? = some (heapPop siftDownP))
    (hsd : p.procs[siftDownP]? = some (heapSiftDown bestP))
    (hbest : p.procs[bestP]? = some heapBestChild)
    (hwork : p.procs[stepWorkP]? = some (dijStepWork relaxEdgeP checkFinP))
    (hrel : p.procs[relaxEdgeP]? = some (dijRelaxEdge unseenP decKeyP))
    (hunseen : p.procs[unseenP]? = some (dijRelaxUnseen pushP))
    (hdec : p.procs[decKeyP]? = some (dijRelaxDecKey siftUpP))
    (hpush : p.procs[pushP]? = some (heapPush siftUpP))
    (hsu : p.procs[siftUpP]? = some heapSiftUp)
    (hfin : p.procs[checkFinP]? = some dijCheckFinish) :
    MeetsO w p f (dijStepSpec w) fun x _ => Nat.log 2 x.1.n + 1 := by
  have h1 := dijPopSettle_meets (w := w) hpopS
    (heapPop_meets hpop (heapSiftDown_meets hsd (heapBestChild_meets hbest)))
  have h2 := dijStepWork_meets (w := w) hwork
    (dijRelaxEdge_meets hrel
      (dijRelaxUnseen_meets hunseen (heapPush_meets hpush (heapSiftUp_meets hsu)))
      (dijRelaxDecKey_meets hdec (heapSiftUp_meets hsu)))
    (dijCheckFinish_meets hfin)
  refine MeetsO.of_meets (dijStep_meets hp h1 h2) ⟨1200, fun x => ?_⟩
  simp only [dijStepCost, dijPopSettleCost, heapPopCost, heapSiftDownCost, heapBestChildCost,
    dijStepWorkCost, dijRelaxEdgeCost, dijRelaxUnseenCost, dijRelaxDecKeyCost, heapPushCost,
    heapSiftUpCost, dijCheckFinishCost]
  wr_omega

end NegSSSP.Dijkstra
