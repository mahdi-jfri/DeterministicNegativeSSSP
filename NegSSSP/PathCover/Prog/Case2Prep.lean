module

public import NegSSSP.PathCover.Prog.Case1Bwd
public import NegSSSP.PathCover.Prog.MidGraph
public import NegSSSP.PathCover.Prog.ArenaMid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shared Case 2 preparation procedures for `PathCover` (`Case2Prep`)

This file implements and verifies the shared Case 2 preparation steps used by both `Case2Fwd` and
`Case2Bwd`, factored into small (≤ 4-call) procedures:

* `mkRootChoiceSpt`: pure witness constructor producing a `PathCoverChoices G d lam` whose
  `pivot A = u`, `parOut A = parOutFn`, and `parIn A = parInFn` from SPT witnesses on `Bout` and
  `Bin`.
* `pcCase2FinishIn` (1 call): finishes the in-side Dijkstra ball (`st2, md + 3`) via `dijGrowFinish`.
* `pcCase2FinishOut` (1 call): finishes the out-side Dijkstra ball (`st1, md`) via `dijGrowFinish`.
* `pcCase2ReadBoth` (4 calls): counts and reads both settled balls (`Bout, BoutPrev, parOutList`
  and `Bin, BinPrev, parInList`) into a tank-carved block of `8 + 3 * |Bout| + 3 * |Bin|` words,
  writing `[bOut, nOut, bOutPrev, lenOutPrev, bIn, nIn, bInPrev, lenInPrev]` at `rec8` and
  returning `rec8`.
* `pcCase2CleanupScatter` (3 calls): cleans up `(st1, st2, md)` to zero and scatters
  `parOutList, parInList` into `parOut, parIn`.
* `pcCase2ComputeMid` (4 calls): carves `4 + 3 * |Bout| + 2 * |Bin|` words from the tank, computes
  `M = Bout ∩ Bin` and `Vmid = midVertices parOutFn parInFn u Bout Bin` via `setInter` and
  `midVertsFromM`, clears `parOut, parIn` back to all zeros, writes `[mBuf, mLen, midBuf, midLen]`
  at `rec4`, and returns `rec4`.

All procedures are collected in `case2PrepMod : Module String` with `case2PrepMod_noRand`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std NegSSSP.Graph NegSSSP.Dijkstra NegSSSP.Wram

namespace NegSSSP.PathCover

/-! ## Pure root-choice constructor with exact `pivot`, `parOut`, `parIn` -/

/-- Build a `PathCoverChoices G d lam` whose `pivot A = u`, `parOut A = parOutFn`, and
`parIn A = parInFn` (using arbitrary canonical choices on sets `B ≠ A`). -/
noncomputable def mkRootChoiceSpt {G : Graph} (hnn : G.IsNonneg) (d lam : ℝ)
    (A : Finset ℕ) (u : ℕ) (hu : u ∈ A)
    (parOutFn parInFn : ℕ → ℕ)
    (hsptOut : (G.induce (outBall G A u d (iOut G A u d lam))).IsSPT u parOutFn)
    (hsptIn : ((G.induce (inBall G A u d (iIn G A u d lam))).reverse).IsSPT u parInFn) :
    PathCoverChoices G d lam :=
  open Classical in
  let piv : Finset ℕ → ℕ := fun B =>
    if B = A then u else if h : B.Nonempty then h.choose else 0
  have hpiv_mem : ∀ B : Finset ℕ, B.Nonempty → piv B ∈ B := fun B hB => by
    dsimp only [piv]
    by_cases hBA : B = A
    · subst hBA; simp [hu]
    · simp [hBA, hB, hB.choose_spec]
  have hexOut : ∀ B : Finset ℕ, ∃ par,
      (G.induce (outBall G B (piv B) d (iOut G B (piv B) d lam))).IsSPT (piv B) par :=
    fun B => exists_isSPT_of_no_negCycle
      (no_negCycle_of_isNonneg (isNonneg_induce hnn _)) (piv B)
  have hexIn : ∀ B : Finset ℕ, ∃ par,
      ((G.induce (inBall G B (piv B) d (iIn G B (piv B) d lam))).reverse).IsSPT (piv B) par :=
    fun B => exists_isSPT_of_no_negCycle
      (no_negCycle_of_isNonneg (isNonneg_reverse (isNonneg_induce hnn _))) (piv B)
  { pivot := piv
    pivot_mem := hpiv_mem
    parOut := fun B => if B = A then parOutFn else (hexOut B).choose
    parOut_spt := fun B _ _ => by
      by_cases hBA : B = A
      · subst hBA
        have hpA : piv B = u := by simp [piv]
        simpa [hpA] using hsptOut
      · simp only [hBA, ↓reduceIte]
        exact (hexOut B).choose_spec
    parIn := fun B => if B = A then parInFn else (hexIn B).choose
    parIn_spt := fun B _ _ => by
      by_cases hBA : B = A
      · subst hBA
        have hpA : piv B = u := by simp [piv]
        simpa [hpA] using hsptIn
      · simp only [hBA, ↓reduceIte]
        exact (hexIn B).choose_spec }

theorem mkRootChoiceSpt_eqs {G : Graph} (hnn : G.IsNonneg) (d lam : ℝ)
    (A : Finset ℕ) (u : ℕ) (hu : u ∈ A)
    (parOutFn parInFn : ℕ → ℕ)
    (hsptOut : (G.induce (outBall G A u d (iOut G A u d lam))).IsSPT u parOutFn)
    (hsptIn : ((G.induce (inBall G A u d (iIn G A u d lam))).reverse).IsSPT u parInFn) :
    let ch := mkRootChoiceSpt hnn d lam A u hu parOutFn parInFn hsptOut hsptIn
    ch.pivot A = u ∧ ch.parOut A = parOutFn ∧ ch.parIn A = parInFn := by
  simp [mkRootChoiceSpt]

/-! ## `pcCase2FinishIn` and `pcCase2FinishOut` (1 call each) -/

/-- Finish growing the in-side Dijkstra ball (`st2, md + 3`) on `Grev` (used in Case 2 forward). -/
wram_def pcCase2FinishIn (finP : ℕ) (ctx, ssBase) {
  oG := mem[ctx + 0]
  oRev := mem[ctx + 3]
  bRev := mem[ctx + 4]
  wtRev := mem[ctx + 5]
  n := mem[ctx + 6]
  dEff := mem[ctx + 8]
  lam := mem[ctx + 9]
  bStop := mem[ctx + 11]
  st2 := mem[ctx + 13]
  md := mem[ctx + 14]
  md2 := md + 3
  x := finP(oRev, bRev, wtRev, oG, ssBase, st2, md2, n, dEff, lam, bStop)
  return 0
}

structure FinishSideIn where
  G : Graph
  Grev : Graph
  dEff : ℕ
  lam : ℕ
  nCap : ℕ
  mCap : ℕ
  c : PcCtx
  ssBase : ℕ
  A : Finset ℕ
  u : ℕ
  gs1 : GrowSide
  gs2 : GrowSide

def pcCase2FinishInSpec (w : ℕ) : Spec FinishSideIn where
  pre := fun x args =>
    let bStop := x.lam + 9 * Nat.clog 2 x.G.n
    ⌜args = [x.c.ctx, x.ssBase] ∧
      PcCtxValid w x.G x.Grev x.dEff x.lam x.nCap x.mCap x.c ∧
      x.A ⊆ Finset.range x.G.n ∧ x.u ∈ x.A ∧
      GrowSideInv x.G.reverse (graphWAdj x.Grev) x.A x.u x.dEff x.lam bStop x.gs2⌝ *
      pcReadOnly x.c x.G x.Grev x.dEff x.lam *
      dijState x.c.st2 x.G.n (graphWAdj x.Grev) x.gs2.core *
      Assn.list x.c.md (growMeta x.gs1 ++ growMeta x.gs2) *
      sparseSet x.ssBase x.G.n x.A
  post := fun x args ret => ⨆ (gs2' : GrowSide),
    let bStop := x.lam + 9 * Nat.clog 2 x.G.n
    let Bin := inBall x.G x.A x.u (x.dEff : ℝ) (stopIn x.G x.A x.u x.dEff x.lam bStop)
    ⌜args = [x.c.ctx, x.ssBase] ∧ ret = 0 ∧
      GrowSideInv x.G.reverse (graphWAdj x.Grev) x.A x.u x.dEff x.lam bStop gs2' ∧
      gs2'.done = true ∧
      gs2'.core.sett.toFinset = Bin ∧
      gs2'.core.accesses = x.G.degSum Bin⌝ *
      pcReadOnly x.c x.G x.Grev x.dEff x.lam *
      dijState x.c.st2 x.G.n (graphWAdj x.Grev) gs2'.core *
      Assn.list x.c.md (growMeta x.gs1 ++ growMeta gs2') *
      sparseSet x.ssBase x.G.n x.A

attribute [local irreducible] wadjNat offsets targets wTargetsNat outAdj in
theorem pcCase2FinishIn_meets {w : ℕ} {p : Program} {f finP Kfin : ℕ}
    (hp : p.procs[f]? = some (pcCase2FinishIn finP))
    (hfin : Meets w p finP ((dijGrowFinishSpec w).withCost fun x _ =>
      Kfin * (Nat.log 2 x.1.n + 1) *
        (x.1.degSum (outBall x.1 x.2.2.2.1 x.2.2.2.2.1 (x.2.2.2.2.2.1 : ℝ)
          (stopOut x.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1)) + 1))) :
    Meets w p f ((pcCase2FinishInSpec w).withCost fun x _ =>
      let bStop := x.lam + 9 * Nat.clog 2 x.G.n
      let Bin := inBall x.G x.A x.u (x.dEff : ℝ) (stopIn x.G x.A x.u x.dEff x.lam bStop)
      Kfin * (Nat.log 2 x.G.n + 1) * (x.G.degSum Bin + 1) + 120) := by
  sep_enter x with hctxV hAsub huA hgs2
  have hGval : x.G.IsValid := hctxV.1
  have hGnn : x.G.IsNonneg := hctxV.2.1
  have hGrev : SameGraph x.Grev x.G.reverse := hctxV.2.2.1
  have hlam1 : 1 ≤ x.lam := by have := hctxV.lam_ge_10000; omega
  have hst2_lt : x.c.st2 + dijStateSize x.G.n < 2 ^ w := hctxV.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hmd_lt : x.c.md + 6 < 2 ^ w := hctxV.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hrad_fit : x.G.n * x.G.maxWeight + 2 * x.dEff + 2 < 2 ^ w := hctxV.2.2.2.2.2.2.2.2.2.2.1
  have hm_fit : (x.lam + 9 * Nat.clog 2 x.G.n) * (2 * x.G.m) + 1 < 2 ^ w := hctxV.2.2.2.2.2.2.2.2.2.2.2.1
  set bStop := x.lam + 9 * Nat.clog 2 x.G.n
  set Bin := inBall x.G x.A x.u (x.dEff : ℝ) (stopIn x.G x.A x.u x.dEff x.lam bStop)
  have hrev_ball : outBall x.G.reverse x.A x.u (x.dEff : ℝ) (stopOut x.G.reverse x.A x.u x.dEff x.lam bStop) = Bin := by
    dsimp only [Bin]; rw [stopOut_reverse hGval, outBall_reverse hGval]
  have hdeg_rev : ∀ S : Finset ℕ, x.G.reverse.degSum S = x.G.degSum S := fun S => by
    unfold Graph.degSum Graph.deg
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [outDeg_reverse, inDeg_reverse]; omega
  -- Unpack `pcReadOnly`, `md`, `sparseSet`
  sep_apply (show pcReadOnly x.c x.G x.Grev x.dEff x.lam =
    Assn.list x.c.ctx (x.c.toList x.G x.dEff x.lam) *
    wadjNat x.c.oG x.c.bG x.c.wtG x.G * wadjNat x.c.oRev x.c.bRev x.c.wtRev x.Grev from rfl)
  sep_apply wadjNat_eq_dijWadj x.c.oG x.c.bG x.c.wtG x.G
  sep_apply Dijkstra.wadj_eq x.c.oG x.c.bG x.c.wtG x.G.n (graphWAdj x.G)
  sep_apply wadjNat_eq_dijWadj x.c.oRev x.c.bRev x.c.wtRev x.Grev
  have hGrev_n : x.Grev.n = x.G.reverse.n := hGrev.1
  sep_apply (show wadj x.c.oRev x.c.bRev x.c.wtRev x.Grev.n (graphWAdj x.Grev) =
    wadj x.c.oRev x.c.bRev x.c.wtRev x.G.reverse.n (graphWAdj x.Grev) by rw [hGrev_n])
  sep_apply (show dijState x.c.st2 x.G.n (graphWAdj x.Grev) x.gs2.core =
    dijState x.c.st2 x.G.reverse.n (graphWAdj x.Grev) x.gs2.core from rfl)
  sep_apply (show Assn.list x.c.md (growMeta x.gs1 ++ growMeta x.gs2) =
    Assn.list x.c.md (growMeta x.gs1) * Assn.list (x.c.md + 3) (growMeta x.gs2) by
      rw [Assn.list_append, length_growMeta])
  sep_apply (show sparseSet x.ssBase x.G.n x.A =
    ⨆ ssRaw : SparseSetRaw, ⌜IsSparseSet x.G.n x.A ssRaw⌝ *
      Assn.list x.ssBase ssRaw.mark * Assn.list (x.ssBase + x.G.n) ssRaw.elems *
      Assn.list (x.ssBase + 2 * x.G.n) ssRaw.pos from rfl)
  have hss_inv : IsSparseSet x.G.n x.A ssRaw := by assumption
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  have hoG_v : oG = x.c.oG := by simpa [PcCtx.toList] using hoG
  have hoRev_v : oRev = x.c.oRev := by simpa [PcCtx.toList] using hoRev
  have hbRev_v : bRev = x.c.bRev := by simpa [PcCtx.toList] using hbRev
  have hwtRev_v : wtRev = x.c.wtRev := by simpa [PcCtx.toList] using hwtRev
  have hn_v : n = x.G.n := by simpa [PcCtx.toList] using hn
  have hdEff_v : dEff = x.dEff := by simpa [PcCtx.toList] using hdEff
  have hlam_v : lam = x.lam := by simpa [PcCtx.toList] using hlam
  have hbStop_v : bStop_1 = bStop := by simpa [PcCtx.toList] using hbStop_1
  have hst2_v : st2 = x.c.st2 := by simpa [PcCtx.toList] using hst2
  have hmd_v : md = x.c.md := by simpa [PcCtx.toList] using hmd
  subst hoG_v; subst hoRev_v; subst hbRev_v; subst hwtRev_v; subst hn_v
  subst hdEff_v; subst hlam_v; subst hbStop_v; subst hst2_v; subst hmd_v
  sep_step
  have hmd2_v : md2 = x.c.md + 3 := hmd2
  subst hmd2_v
  have hoff2 : ValidOff2 x.G.reverse.n (offsets x.G.n (adjOfW (graphWAdj x.G))) x.G.reverse.inDeg :=
    validOff2_reverse_self hGval hGnn
  have hend_fwd : (offsets x.G.n (adjOfW (graphWAdj x.G))).getD x.G.n 0 = x.G.m :=
    offsets_end_graphWAdj (SameGraph.refl x.G) hGval hGnn
  have htot_in : x.G.reverse.m + (offsets x.G.n (adjOfW (graphWAdj x.G))).getD x.G.reverse.n 0 + 1 < 2 ^ w := by
    rw [Graph.m_reverse]
    change x.G.m + (offsets x.G.n (adjOfW (graphWAdj x.G))).getD x.G.n 0 + 1 < 2 ^ w
    rw [hend_fwd]
    have h1 : 2 * x.G.m ≤ bStop * (2 * x.G.m) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hfin_pre : GrowFinishPre w x.G.reverse (graphWAdj x.Grev)
      (offsets x.G.n (adjOfW (graphWAdj x.G))) x.A x.u x.dEff x.lam bStop ssRaw.mark x.gs2
      x.c.st2 (x.c.md + 3) := by
    refine ⟨hst2_lt, by omega, ?_, ?_, htot_in, hoff2, hss_inv.2.1, hgs2⟩
    · change x.G.n * x.G.reverse.maxWeight + 2 * x.dEff + 2 < 2 ^ w
      rw [maxWeight_reverse]; exact hrad_fit
    · rw [Graph.m_reverse]; exact hm_fit
  sep_step from (x.G.reverse, graphWAdj x.Grev, offsets x.G.n (adjOfW (graphWAdj x.G)),
    x.A, x.u, x.dEff, x.lam, bStop, ssRaw.mark, x.gs2)
  rename GrowSide => gs2'
  have hgs2'_inv : GrowSideInv x.G.reverse (graphWAdj x.Grev) x.A x.u x.dEff x.lam bStop gs2' := by assumption
  have hgs2'_done : gs2'.done = true := by assumption
  have hgs2'_sett : gs2'.core.sett.toFinset = Bin := by
    have h : gs2'.core.sett.toFinset = outBall x.G.reverse x.A x.u (x.dEff : ℝ)
        (stopOut x.G.reverse x.A x.u x.dEff x.lam bStop) := by assumption
    rwa [hrev_ball] at h
  have hgs2'_acc : gs2'.core.accesses = x.G.degSum Bin := by
    have h : gs2'.core.accesses = x.G.reverse.degSum (outBall x.G.reverse x.A x.u (x.dEff : ℝ)
        (stopOut x.G.reverse x.A x.u x.dEff x.lam bStop)) := by assumption
    rwa [hrev_ball, hdeg_rev] at h
  -- Repack everything
  sep_apply lists_le_sparseSet hss_inv
  sep_apply (show Assn.list x.c.md (growMeta x.gs1) * Assn.list (x.c.md + 3) (growMeta gs2') =
    Assn.list x.c.md (growMeta x.gs1 ++ growMeta gs2') by rw [Assn.list_append, length_growMeta])
  sep_apply (show dijState x.c.st2 x.G.reverse.n (graphWAdj x.Grev) gs2'.core =
    dijState x.c.st2 x.G.n (graphWAdj x.Grev) gs2'.core from rfl)
  sep_apply (show wadj x.c.oRev x.c.bRev x.c.wtRev x.G.reverse.n (graphWAdj x.Grev) =
    wadj x.c.oRev x.c.bRev x.c.wtRev x.Grev.n (graphWAdj x.Grev) by rw [hGrev_n])
  sep_apply (wadjNat_eq_dijWadj x.c.oRev x.c.bRev x.c.wtRev x.Grev).symm
  sep_apply (Dijkstra.wadj_eq x.c.oG x.c.bG x.c.wtG x.G.n (graphWAdj x.G)).symm
  sep_apply (wadjNat_eq_dijWadj x.c.oG x.c.bG x.c.wtG x.G).symm
  sep_apply (show Assn.list x.c.ctx (x.c.toList x.G x.dEff x.lam) *
    wadjNat x.c.oG x.c.bG x.c.wtG x.G * wadjNat x.c.oRev x.c.bRev x.c.wtRev x.Grev =
    pcReadOnly x.c x.G x.Grev x.dEff x.lam from rfl)
  sep_step
  rw [hrev_ball, hdeg_rev, show x.G.reverse.n = x.G.n from rfl]; omega

/-- Finish growing the out-side Dijkstra ball (`st1, md`) on `G` (used in Case 2 backward). -/
wram_def pcCase2FinishOut (finP : ℕ) (ctx, ssBase) {
  oG := mem[ctx + 0]
  bG := mem[ctx + 1]
  wtG := mem[ctx + 2]
  oRev := mem[ctx + 3]
  n := mem[ctx + 6]
  dEff := mem[ctx + 8]
  lam := mem[ctx + 9]
  bStop := mem[ctx + 11]
  st1 := mem[ctx + 12]
  md := mem[ctx + 14]
  x := finP(oG, bG, wtG, oRev, ssBase, st1, md, n, dEff, lam, bStop)
  return 0
}

def pcCase2FinishOutSpec (w : ℕ) : Spec FinishSideIn where
  pre := fun x args =>
    let bStop := x.lam + 9 * Nat.clog 2 x.G.n
    ⌜args = [x.c.ctx, x.ssBase] ∧
      PcCtxValid w x.G x.Grev x.dEff x.lam x.nCap x.mCap x.c ∧
      x.A ⊆ Finset.range x.G.n ∧ x.u ∈ x.A ∧
      GrowSideInv x.G (graphWAdj x.G) x.A x.u x.dEff x.lam bStop x.gs1⌝ *
      pcReadOnly x.c x.G x.Grev x.dEff x.lam *
      dijState x.c.st1 x.G.n (graphWAdj x.G) x.gs1.core *
      Assn.list x.c.md (growMeta x.gs1 ++ growMeta x.gs2) *
      sparseSet x.ssBase x.G.n x.A
  post := fun x args ret => ⨆ (gs1' : GrowSide),
    let bStop := x.lam + 9 * Nat.clog 2 x.G.n
    let Bout := outBall x.G x.A x.u (x.dEff : ℝ) (stopOut x.G x.A x.u x.dEff x.lam bStop)
    ⌜args = [x.c.ctx, x.ssBase] ∧ ret = 0 ∧
      GrowSideInv x.G (graphWAdj x.G) x.A x.u x.dEff x.lam bStop gs1' ∧
      gs1'.done = true ∧
      gs1'.core.sett.toFinset = Bout ∧
      gs1'.core.accesses = x.G.degSum Bout⌝ *
      pcReadOnly x.c x.G x.Grev x.dEff x.lam *
      dijState x.c.st1 x.G.n (graphWAdj x.G) gs1'.core *
      Assn.list x.c.md (growMeta gs1' ++ growMeta x.gs2) *
      sparseSet x.ssBase x.G.n x.A

attribute [local irreducible] wadjNat offsets targets wTargetsNat outAdj in
theorem pcCase2FinishOut_meets {w : ℕ} {p : Program} {f finP Kfin : ℕ}
    (hp : p.procs[f]? = some (pcCase2FinishOut finP))
    (hfin : Meets w p finP ((dijGrowFinishSpec w).withCost fun x _ =>
      Kfin * (Nat.log 2 x.1.n + 1) *
        (x.1.degSum (outBall x.1 x.2.2.2.1 x.2.2.2.2.1 (x.2.2.2.2.2.1 : ℝ)
          (stopOut x.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1)) + 1))) :
    Meets w p f ((pcCase2FinishOutSpec w).withCost fun x _ =>
      let bStop := x.lam + 9 * Nat.clog 2 x.G.n
      let Bout := outBall x.G x.A x.u (x.dEff : ℝ) (stopOut x.G x.A x.u x.dEff x.lam bStop)
      Kfin * (Nat.log 2 x.G.n + 1) * (x.G.degSum Bout + 1) + 120) := by
  sep_enter x with hctxV hAsub huA hgs1
  have hGval : x.G.IsValid := hctxV.1
  have hGnn : x.G.IsNonneg := hctxV.2.1
  have hGrev : SameGraph x.Grev x.G.reverse := hctxV.2.2.1
  have hlam1 : 1 ≤ x.lam := by have := hctxV.lam_ge_10000; omega
  have hst1_lt : x.c.st1 + dijStateSize x.G.n < 2 ^ w := hctxV.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hmd_lt : x.c.md + 6 < 2 ^ w := hctxV.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hrad_fit : x.G.n * x.G.maxWeight + 2 * x.dEff + 2 < 2 ^ w := hctxV.2.2.2.2.2.2.2.2.2.2.1
  have hm_fit : (x.lam + 9 * Nat.clog 2 x.G.n) * (2 * x.G.m) + 1 < 2 ^ w := hctxV.2.2.2.2.2.2.2.2.2.2.2.1
  set bStop := x.lam + 9 * Nat.clog 2 x.G.n
  set Bout := outBall x.G x.A x.u (x.dEff : ℝ) (stopOut x.G x.A x.u x.dEff x.lam bStop)
  have hGrev_n : x.Grev.n = x.G.n := hGrev.1
  -- Unpack `pcReadOnly`, `md`, `sparseSet`
  sep_apply (show pcReadOnly x.c x.G x.Grev x.dEff x.lam =
    Assn.list x.c.ctx (x.c.toList x.G x.dEff x.lam) *
    wadjNat x.c.oG x.c.bG x.c.wtG x.G * wadjNat x.c.oRev x.c.bRev x.c.wtRev x.Grev from rfl)
  sep_apply wadjNat_eq_dijWadj x.c.oG x.c.bG x.c.wtG x.G
  sep_apply wadjNat_eq_dijWadj x.c.oRev x.c.bRev x.c.wtRev x.Grev
  sep_apply (show Dijkstra.wadj x.c.oRev x.c.bRev x.c.wtRev x.Grev.n (graphWAdj x.Grev) =
    Dijkstra.wadj x.c.oRev x.c.bRev x.c.wtRev x.G.n (graphWAdj x.Grev) by rw [hGrev_n])
  sep_apply Dijkstra.wadj_eq x.c.oRev x.c.bRev x.c.wtRev x.G.n (graphWAdj x.Grev)
  sep_apply (show Assn.list x.c.md (growMeta x.gs1 ++ growMeta x.gs2) =
    Assn.list x.c.md (growMeta x.gs1) * Assn.list (x.c.md + 3) (growMeta x.gs2) by
      rw [Assn.list_append, length_growMeta])
  sep_apply (show sparseSet x.ssBase x.G.n x.A =
    ⨆ ssRaw : SparseSetRaw, ⌜IsSparseSet x.G.n x.A ssRaw⌝ *
      Assn.list x.ssBase ssRaw.mark * Assn.list (x.ssBase + x.G.n) ssRaw.elems *
      Assn.list (x.ssBase + 2 * x.G.n) ssRaw.pos from rfl)
  have hss_inv : IsSparseSet x.G.n x.A ssRaw := by assumption
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  have hoG_v : oG = x.c.oG := by simpa [PcCtx.toList] using hoG
  have hbG_v : bG = x.c.bG := by simpa [PcCtx.toList] using hbG
  have hwtG_v : wtG = x.c.wtG := by simpa [PcCtx.toList] using hwtG
  have hoRev_v : oRev = x.c.oRev := by simpa [PcCtx.toList] using hoRev
  have hn_v : n = x.G.n := by simpa [PcCtx.toList] using hn
  have hdEff_v : dEff = x.dEff := by simpa [PcCtx.toList] using hdEff
  have hlam_v : lam = x.lam := by simpa [PcCtx.toList] using hlam
  have hbStop_v : bStop_1 = bStop := by simpa [PcCtx.toList] using hbStop_1
  have hst1_v : st1 = x.c.st1 := by simpa [PcCtx.toList] using hst1
  have hmd_v : md = x.c.md := by simpa [PcCtx.toList] using hmd
  subst hoG_v; subst hbG_v; subst hwtG_v; subst hoRev_v; subst hn_v
  subst hdEff_v; subst hlam_v; subst hbStop_v; subst hst1_v; subst hmd_v
  have hoff2 : ValidOff2 x.G.n (offsets x.G.n (adjOfW (graphWAdj x.Grev))) x.G.inDeg :=
    validOff2_sameGraph_reverse hGrev hGval hGnn
  have hend_rev : (offsets x.G.n (adjOfW (graphWAdj x.Grev))).getD x.G.n 0 = x.G.m := by
    have := offsets_end_graphWAdj hGrev hGval.reverse (Graph.isNonneg_reverse hGnn)
    change (offsets x.G.n (adjOfW (graphWAdj x.Grev))).getD x.G.n 0 = x.G.reverse.m at this
    rwa [Graph.m_reverse] at this
  have htot_out : x.G.m + (offsets x.G.n (adjOfW (graphWAdj x.Grev))).getD x.G.n 0 + 1 < 2 ^ w := by
    rw [hend_rev]
    have h1 : 2 * x.G.m ≤ bStop * (2 * x.G.m) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hfin_pre : GrowFinishPre w x.G (graphWAdj x.G)
      (offsets x.G.n (adjOfW (graphWAdj x.Grev))) x.A x.u x.dEff x.lam bStop ssRaw.mark x.gs1
      x.c.st1 x.c.md :=
    ⟨hst1_lt, by omega, hrad_fit, hm_fit, htot_out, hoff2, hss_inv.2.1, hgs1⟩
  sep_step from (x.G, graphWAdj x.G, offsets x.G.n (adjOfW (graphWAdj x.Grev)),
    x.A, x.u, x.dEff, x.lam, bStop, ssRaw.mark, x.gs1)
  rename GrowSide => gs1'
  -- Repack everything
  sep_apply lists_le_sparseSet hss_inv
  sep_apply (show Assn.list x.c.md (growMeta gs1') * Assn.list (x.c.md + 3) (growMeta x.gs2) =
    Assn.list x.c.md (growMeta gs1' ++ growMeta x.gs2) by rw [Assn.list_append, length_growMeta])
  sep_apply (Dijkstra.wadj_eq x.c.oRev x.c.bRev x.c.wtRev x.G.n (graphWAdj x.Grev)).symm
  sep_apply (show Dijkstra.wadj x.c.oRev x.c.bRev x.c.wtRev x.G.n (graphWAdj x.Grev) =
    Dijkstra.wadj x.c.oRev x.c.bRev x.c.wtRev x.Grev.n (graphWAdj x.Grev) by rw [hGrev_n])
  sep_apply (wadjNat_eq_dijWadj x.c.oRev x.c.bRev x.c.wtRev x.Grev).symm
  sep_apply (wadjNat_eq_dijWadj x.c.oG x.c.bG x.c.wtG x.G).symm
  sep_apply (show Assn.list x.c.ctx (x.c.toList x.G x.dEff x.lam) *
    wadjNat x.c.oG x.c.bG x.c.wtG x.G * wadjNat x.c.oRev x.c.bRev x.c.wtRev x.Grev =
    pcReadOnly x.c x.G x.Grev x.dEff x.lam from rfl)
  sep_step
  dsimp only [Bout]; omega

/-! ## `pcCase2ReadBoth` (4 calls: `sctP` ×2, `readP` ×2) -/

/-- Read both finished balls (`st1, md` and `st2, md + 3`) into tank-carved buffers
(`8 + 3 * nOut + 3 * nIn` words), write `[bOut, nOut, bOutPrev, lenOutPrev, bIn, nIn, bInPrev, lenInPrev]`
at `rec8 = tankPtr`, advance `mem[state + 2]`, and return `rec8`. -/
wram_def pcCase2ReadBoth (sctP readP : ℕ) (ctx, state) {
  n := mem[ctx + 6]
  dEff := mem[ctx + 8]
  st1 := mem[ctx + 12]
  st2 := mem[ctx + 13]
  md := mem[ctx + 14]
  nOut := sctP(st1, n)
  nIn := sctP(st2, n)
  rec8 := mem[state + 2]
  bOut := rec8 + 8
  bOutPrev := bOut + nOut
  bParOut := bOutPrev + nOut
  bIn := bParOut + nOut
  bInPrev := bIn + nIn
  bParIn := bInPrev + nIn
  mem[state + 2] := bParIn + nIn
  lenOutPrev := readP(st1, md, n, dEff, bOut, bOutPrev, bParOut)
  md2 := md + 3
  lenInPrev := readP(st2, md2, n, dEff, bIn, bInPrev, bParIn)
  mem[rec8 + 0] := bOut
  mem[rec8 + 1] := nOut
  mem[rec8 + 2] := bOutPrev
  mem[rec8 + 3] := lenOutPrev
  mem[rec8 + 4] := bIn
  mem[rec8 + 5] := nIn
  mem[rec8 + 6] := bInPrev
  mem[rec8 + 7] := lenInPrev
  return rec8
}

structure ReadBothOut where
  bOutL : List ℕ
  prevOutL : List ℕ
  parOutL : List ℕ
  lenOutPrev : ℕ
  bInL : List ℕ
  prevInL : List ℕ
  parInL : List ℕ
  lenInPrev : ℕ

def pcCase2ReadBothSpec (w : ℕ) : Spec ReadSideIn where
  pre := fun x args =>
    let bStop := x.lam + 9 * Nat.clog 2 x.G.n
    let Bout := outBall x.G x.A x.u (x.dEff : ℝ) (stopOut x.G x.A x.u x.dEff x.lam bStop)
    let Bin := inBall x.G x.A x.u (x.dEff : ℝ) (stopIn x.G x.A x.u x.dEff x.lam bStop)
    ⌜args = [x.c.ctx, x.state] ∧
      PcCtxValid w x.G x.Grev x.dEff x.lam x.nCap x.mCap x.c ∧
      x.A ⊆ Finset.range x.G.n ∧ x.u ∈ x.A ∧
      GrowSideInv x.G (graphWAdj x.G) x.A x.u x.dEff x.lam bStop x.gs1 ∧
      GrowSideInv x.G.reverse (graphWAdj x.Grev) x.A x.u x.dEff x.lam bStop x.gs2 ∧
      x.gs1.done = true ∧ x.gs2.done = true ∧
      8 + 3 * Bout.card + 3 * Bin.card ≤ x.tankRem ∧
      x.tankPtr + x.tankRem < 2 ^ w⌝ *
      pcReadOnly x.c x.G x.Grev x.dEff x.lam *
      dijState x.c.st1 x.G.n (graphWAdj x.G) x.gs1.core *
      dijState x.c.st2 x.G.n (graphWAdj x.Grev) x.gs2.core *
      Assn.list x.c.md (growMeta x.gs1 ++ growMeta x.gs2) *
      Assn.list x.state [x.curN, x.curM, x.tankPtr] *
      Assn.list x.tankPtr (List.replicate x.tankRem 0)
  post := fun x args ret => ⨆ (res : ReadBothOut),
    let bStop := x.lam + 9 * Nat.clog 2 x.G.n
    let io := iOut x.G x.A x.u (x.dEff : ℝ) (x.lam : ℝ)
    let ii := iIn x.G x.A x.u (x.dEff : ℝ) (x.lam : ℝ)
    let Bout := outBall x.G x.A x.u (x.dEff : ℝ) io
    let BoutPrev := outBall x.G x.A x.u (x.dEff : ℝ) (io - 1)
    let Bin := inBall x.G x.A x.u (x.dEff : ℝ) ii
    let BinPrev := inBall x.G x.A x.u (x.dEff : ℝ) (ii - 1)
    let bOut := x.tankPtr + 8
    let bOutPrev := bOut + Bout.card
    let bParOut := bOutPrev + Bout.card
    let bIn := bParOut + Bout.card
    let bInPrev := bIn + Bin.card
    let bParIn := bInPrev + Bin.card
    let used := 8 + 3 * Bout.card + 3 * Bin.card
    ⌜args = [x.c.ctx, x.state] ∧ ret = x.tankPtr ∧
      GrowReadPost x.G x.A x.u x.dEff x.lam bStop x.gs1
        res.bOutL res.prevOutL res.parOutL res.lenOutPrev ∧
      GrowReadPost x.G.reverse x.A x.u x.dEff x.lam bStop x.gs2
        res.bInL res.prevInL res.parInL res.lenInPrev⌝ *
      pcReadOnly x.c x.G x.Grev x.dEff x.lam *
      dijState x.c.st1 x.G.n (graphWAdj x.G) x.gs1.core *
      dijState x.c.st2 x.G.n (graphWAdj x.Grev) x.gs2.core *
      Assn.list x.c.md (growMeta x.gs1 ++ growMeta x.gs2) *
      Assn.list x.state [x.curN, x.curM, x.tankPtr + used] *
      Assn.list x.tankPtr [bOut, Bout.card, bOutPrev, BoutPrev.card, bIn, Bin.card, bInPrev, BinPrev.card] *
      Assn.list bOut res.bOutL *
      Assn.list bOutPrev res.prevOutL *
      Assn.list bParOut res.parOutL *
      Assn.list bIn res.bInL *
      Assn.list bInPrev res.prevInL *
      Assn.list bParIn res.parInL *
      Assn.list (x.tankPtr + used) (List.replicate (x.tankRem - used) 0) *
      Assn.gc

attribute [local irreducible] wadjNat offsets targets wTargetsNat outAdj in
theorem pcCase2ReadBoth_meets {w : ℕ} {p : Program} {f sctP readP Ks Kr : ℕ}
    (hp : p.procs[f]? = some (pcCase2ReadBoth sctP readP))
    (hsct : Meets w p sctP ((dijSettledCountSpec w).withCost fun _ _ => Ks))
    (hread : Meets w p readP ((dijGrowReadSpec w).withCost fun x _ =>
      Kr * ((outBall x.1 x.2.2.1 x.2.2.2.1 (x.2.2.2.2.1 : ℝ)
        (stopOut x.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1)).card + 1))) :
    Meets w p f ((pcCase2ReadBothSpec w).withCost fun x _ =>
      let bStop := x.lam + 9 * Nat.clog 2 x.G.n
      let Bout := outBall x.G x.A x.u (x.dEff : ℝ) (stopOut x.G x.A x.u x.dEff x.lam bStop)
      let Bin := inBall x.G x.A x.u (x.dEff : ℝ) (stopIn x.G x.A x.u x.dEff x.lam bStop)
      Kr * (Bout.card + Bin.card + 2) + 2 * Ks + 260) := by
  sep_enter x with hctxV hAsub huA hgs1 hgs2 hdone1 hdone2 hrem hfitT
  have hGval : x.G.IsValid := hctxV.1
  have hlam1 : 1 ≤ x.lam := by have := hctxV.lam_ge_10000; omega
  have hst1_lt : x.c.st1 + dijStateSize x.G.n < 2 ^ w := hctxV.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hst2_lt : x.c.st2 + dijStateSize x.G.n < 2 ^ w := hctxV.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hmd_lt : x.c.md + 6 < 2 ^ w := hctxV.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hw8 : 8 < 2 ^ w := by
    have := hrem; omega
  set bStop := x.lam + 9 * Nat.clog 2 x.G.n
  set io := iOut x.G x.A x.u (x.dEff : ℝ) (x.lam : ℝ)
  set ii := iIn x.G x.A x.u (x.dEff : ℝ) (x.lam : ℝ)
  have hstopO : stopOut x.G x.A x.u x.dEff x.lam bStop = io := stopOut_eq_iOut hlam1
  have hstopI : stopIn x.G x.A x.u x.dEff x.lam bStop = ii := stopIn_eq_iIn hlam1
  set Bout := outBall x.G x.A x.u (x.dEff : ℝ) io
  set BoutPrev := outBall x.G x.A x.u (x.dEff : ℝ) (io - 1)
  set Bin := inBall x.G x.A x.u (x.dEff : ℝ) ii
  set BinPrev := inBall x.G x.A x.u (x.dEff : ℝ) (ii - 1)
  have hrem_io : 8 + 3 * Bout.card + 3 * Bin.card ≤ x.tankRem := by
    dsimp only [Bout, Bin]; rw [← hstopO, ← hstopI]; exact hrem
  have hrev_ball : outBall x.G.reverse x.A x.u (x.dEff : ℝ) (stopOut x.G.reverse x.A x.u x.dEff x.lam bStop) = Bin := by
    dsimp only [Bin]; rw [← hstopI, stopOut_reverse hGval, outBall_reverse hGval]
  have hrev_prev : outBall x.G.reverse x.A x.u (x.dEff : ℝ) (stopOut x.G.reverse x.A x.u x.dEff x.lam bStop - 1) = BinPrev := by
    dsimp only [BinPrev]; rw [← hstopI, stopOut_reverse hGval, outBall_reverse hGval]
  have hnOut_eq : x.gs1.core.sett.length = Bout.card := by
    dsimp only [Bout]; rw [← hstopO, ← hgs1.done_sett_eq hdone1, List.toFinset_card_of_nodup hgs1.dij.sett_nodup]
  have hnIn_eq : x.gs2.core.sett.length = Bin.card := by
    rw [← hrev_ball, ← hgs2.done_sett_eq hdone2, List.toFinset_card_of_nodup hgs2.dij.sett_nodup]
  sep_apply (show pcReadOnly x.c x.G x.Grev x.dEff x.lam =
    Assn.list x.c.ctx (x.c.toList x.G x.dEff x.lam) *
    wadjNat x.c.oG x.c.bG x.c.wtG x.G * wadjNat x.c.oRev x.c.bRev x.c.wtRev x.Grev from rfl)
  sep_step; sep_step; sep_step; sep_step; sep_step
  have hn_v : n = x.G.n := by simpa [PcCtx.toList] using hn
  have hdEff_v : dEff = x.dEff := by simpa [PcCtx.toList] using hdEff
  have hst1_v : st1 = x.c.st1 := by simpa [PcCtx.toList] using hst1
  have hst2_v : st2 = x.c.st2 := by simpa [PcCtx.toList] using hst2
  have hmd_v : md = x.c.md := by simpa [PcCtx.toList] using hmd
  subst hn_v; subst hdEff_v; subst hst1_v; subst hst2_v; subst hmd_v
  sep_step from (x.G.n, graphWAdj x.G, x.gs1.core)
  have hnOut_v : nOut = Bout.card := by rw [hnOut, hnOut_eq]
  subst hnOut_v
  sep_step from (x.G.n, graphWAdj x.Grev, x.gs2.core)
  have hnIn_v : nIn = Bin.card := by rw [hnIn, hnIn_eq]
  subst hnIn_v
  -- Carve tank into `rec8(8) + bOut + bOutPrev + bParOut + bIn + bInPrev + bParIn`
  set used := 8 + 3 * Bout.card + 3 * Bin.card
  sep_apply list_replicate_zero_carve x.tankPtr used x.tankRem hrem_io
  have hsplit : used = 8 + (Bout.card + (Bout.card + (Bout.card + (Bin.card + (Bin.card + Bin.card))))) := by
    dsimp only [used]; omega
  sep_apply (congrArg (fun k => Assn.list x.tankPtr (List.replicate k 0)) hsplit)
  sep_apply list_replicate_split x.tankPtr 8 (Bout.card + (Bout.card + (Bout.card + (Bin.card + (Bin.card + Bin.card)))))
  sep_apply list_replicate_split (x.tankPtr + 8) Bout.card (Bout.card + (Bout.card + (Bin.card + (Bin.card + Bin.card))))
  sep_apply list_replicate_split (x.tankPtr + 8 + Bout.card) Bout.card (Bout.card + (Bin.card + (Bin.card + Bin.card)))
  sep_apply list_replicate_split (x.tankPtr + 8 + Bout.card + Bout.card) Bout.card (Bin.card + (Bin.card + Bin.card))
  sep_apply list_replicate_split (x.tankPtr + 8 + Bout.card + Bout.card + Bout.card) Bin.card (Bin.card + Bin.card)
  sep_apply list_replicate_split (x.tankPtr + 8 + Bout.card + Bout.card + Bout.card + Bin.card) Bin.card Bin.card
  sep_apply (show Assn.list x.c.md (growMeta x.gs1 ++ growMeta x.gs2) =
    Assn.list x.c.md (growMeta x.gs1) * Assn.list (x.c.md + 3) (growMeta x.gs2) by
      rw [Assn.list_append, length_growMeta])
  sep_step
  have hrec8_v : rec8 = x.tankPtr := by simpa using hrec8
  subst hrec8_v
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  have hbOut_v : bOut = x.tankPtr + 8 := hbOut
  have hbOutPrev_v : bOutPrev = x.tankPtr + 8 + Bout.card := by rw [hbOutPrev, hbOut_v]
  have hbParOut_v : bParOut = x.tankPtr + 8 + Bout.card + Bout.card := by rw [hbParOut, hbOutPrev_v]
  have hbIn_v : bIn = x.tankPtr + 8 + Bout.card + Bout.card + Bout.card := by rw [hbIn, hbParOut_v]
  have hbInPrev_v : bInPrev = x.tankPtr + 8 + Bout.card + Bout.card + Bout.card + Bin.card := by rw [hbInPrev, hbIn_v]
  have hbParIn_v : bParIn = x.tankPtr + 8 + Bout.card + Bout.card + Bout.card + Bin.card + Bin.card := by rw [hbParIn, hbInPrev_v]
  subst hbOut_v; subst hbOutPrev_v; subst hbParOut_v; subst hbIn_v; subst hbInPrev_v; subst hbParIn_v
  -- Read out-side
  have hread1_pre : GrowReadPre w x.G (graphWAdj x.G) x.A x.u x.dEff x.lam bStop x.gs1
      (List.replicate Bout.card 0) (List.replicate Bout.card 0) (List.replicate Bout.card 0)
      x.c.st1 x.c.md (x.tankPtr + 8) (x.tankPtr + 8 + Bout.card) (x.tankPtr + 8 + Bout.card + Bout.card) :=
    ⟨hst1_lt, by omega, hctxV.2.2.2.2.2.2.2.2.2.2.1, hgs1, hdone1,
     by simp [hnOut_eq], by simp [hnOut_eq], by simp [hnOut_eq], by omega, by omega, by omega⟩
  sep_step from (x.G, graphWAdj x.G, x.A, x.u, x.dEff, x.lam, bStop, x.gs1,
    List.replicate Bout.card 0, List.replicate Bout.card 0, List.replicate Bout.card 0)
  have hpost1 : GrowReadPost x.G x.A x.u x.dEff x.lam bStop x.gs1 ballList prevList parList lenOutPrev := by assumption
  -- Read in-side
  sep_step
  have hmd2_v : md2 = x.c.md + 3 := hmd2
  subst hmd2_v
  sep_apply (show dijState x.c.st2 x.G.n (graphWAdj x.Grev) x.gs2.core =
    dijState x.c.st2 x.G.reverse.n (graphWAdj x.Grev) x.gs2.core from rfl)
  have hread2_pre : GrowReadPre w x.G.reverse (graphWAdj x.Grev) x.A x.u x.dEff x.lam bStop x.gs2
      (List.replicate Bin.card 0) (List.replicate Bin.card 0) (List.replicate Bin.card 0)
      x.c.st2 (x.c.md + 3) (x.tankPtr + 8 + Bout.card + Bout.card + Bout.card)
      (x.tankPtr + 8 + Bout.card + Bout.card + Bout.card + Bin.card)
      (x.tankPtr + 8 + Bout.card + Bout.card + Bout.card + Bin.card + Bin.card) := by
    refine ⟨hst2_lt, by omega, ?_, hgs2, hdone2,
      by simp [hnIn_eq], by simp [hnIn_eq], by simp [hnIn_eq], by omega, by omega, by omega⟩
    change x.G.n * x.G.reverse.maxWeight + 2 * x.dEff + 2 < 2 ^ w
    rw [maxWeight_reverse]; exact hctxV.2.2.2.2.2.2.2.2.2.2.1
  sep_step from (x.G.reverse, graphWAdj x.Grev, x.A, x.u, x.dEff, x.lam, bStop, x.gs2,
    List.replicate Bin.card 0, List.replicate Bin.card 0, List.replicate Bin.card 0)
  have hpost2 : GrowReadPost x.G.reverse x.A x.u x.dEff x.lam bStop x.gs2 ballList_1 prevList_1 parList_1 lenInPrev := by assumption
  sep_apply (show dijState x.c.st2 x.G.reverse.n (graphWAdj x.Grev) x.gs2.core =
    dijState x.c.st2 x.G.n (graphWAdj x.Grev) x.gs2.core from rfl)
  sep_apply (show Assn.list x.c.md (growMeta x.gs1) * Assn.list (x.c.md + 3) (growMeta x.gs2) =
    Assn.list x.c.md (growMeta x.gs1 ++ growMeta x.gs2) by rw [Assn.list_append, length_growMeta])
  sep_apply (show Assn.list x.c.ctx (x.c.toList x.G x.dEff x.lam) *
    wadjNat x.c.oG x.c.bG x.c.wtG x.G * wadjNat x.c.oRev x.c.bRev x.c.wtRev x.Grev =
    pcReadOnly x.c x.G x.Grev x.dEff x.lam from rfl)
  have hlenOutP_eq : lenOutPrev = BoutPrev.card := by
    have := hpost1.2.2.2.2.2.2.2.1; rwa [hstopO] at this
  have hlenInP_eq : lenInPrev = BinPrev.card := by
    have := hpost2.2.2.2.2.2.2.2.1; rwa [hrev_prev] at this
  subst hlenOutP_eq; subst hlenInP_eq
  -- Write 8-word header at `rec8`
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_apply (show Assn.list x.tankPtr
      (((((((((List.replicate 8 0).set 0 (x.tankPtr + 8)).set 1 Bout.card).set 2
        (x.tankPtr + 8 + Bout.card)).set 3 BoutPrev.card).set 4
        (x.tankPtr + 8 + Bout.card + Bout.card + Bout.card)).set 5 Bin.card).set 6
        (x.tankPtr + 8 + Bout.card + Bout.card + Bout.card + Bin.card)).set 7 BinPrev.card) =
    Assn.list x.tankPtr
      [x.tankPtr + 8, Bout.card, x.tankPtr + 8 + Bout.card, BoutPrev.card,
       x.tankPtr + 8 + Bout.card + Bout.card + Bout.card, Bin.card,
       x.tankPtr + 8 + Bout.card + Bout.card + Bout.card + Bin.card, BinPrev.card] from rfl)
  sep_apply (show Assn.list x.state
      ([x.curN, x.curM, x.tankPtr].set 2
        (x.tankPtr + 8 + Bout.card + Bout.card + Bout.card + Bin.card + Bin.card + Bin.card)) =
    Assn.list x.state [x.curN, x.curM, x.tankPtr + used] by
      simp only [List.set, used, show x.tankPtr + 8 + Bout.card + Bout.card + Bout.card +
        Bin.card + Bin.card + Bin.card = x.tankPtr + (8 + 3 * Bout.card + 3 * Bin.card) by omega])
  let res : ReadBothOut := ⟨ballList, prevList, parList, BoutPrev.card, ballList_1, prevList_1, parList_1, BinPrev.card⟩
  refine SE.ret (EvalsTo.reg _) rfl rfl ?_
  refine le_trans ?_ (Assn.mul_le_mul_of_le (Assn.le_iSup_of res le_rfl) le_rfl)
  dsimp only [argRegs, List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.getD_some, Expr.size, res]
  sep_entail
  · rw [hstopO, hstopI, hrev_ball]
    have hmul : Kr * (Bout.card + Bin.card + 2) = Kr * (Bout.card + 1) + Kr * (Bin.card + 1) := by ring
    dsimp only [Bout, Bin] at hmul ⊢
    omega

/-! ## `pcCase2CleanupScatter` (3 calls: `clnP`, `scatP` ×2) -/

/-- Clean up `(st1, st2, md)` back to all zeros and scatter `parOutL, parInL` into `parOut, parIn`. -/
wram_def pcCase2CleanupScatter (clnP scatP : ℕ) (ctx, rec8) {
  n := mem[ctx + 6]
  st1 := mem[ctx + 12]
  st2 := mem[ctx + 13]
  md := mem[ctx + 14]
  parOut := mem[ctx + 17]
  parIn := mem[ctx + 18]
  x := clnP(st1, st2, md, n)
  bOut := mem[rec8 + 0]
  nOut := mem[rec8 + 1]
  bOutPrev := mem[rec8 + 2]
  bParOut := bOutPrev + nOut
  x := scatP(bOut, bParOut, nOut, parOut)
  bIn := mem[rec8 + 4]
  nIn := mem[rec8 + 5]
  bInPrev := mem[rec8 + 6]
  bParIn := bInPrev + nIn
  x := scatP(bIn, bParIn, nIn, parIn)
  return 0
}

structure CleanupScatterIn where
  G : Graph
  Grev : Graph
  dEff : ℕ
  lam : ℕ
  nCap : ℕ
  mCap : ℕ
  c : PcCtx
  rec8 : ℕ
  A : Finset ℕ
  u : ℕ
  gs1 : GrowSide
  gs2 : GrowSide
  rb : ReadBothOut

def pcCase2CleanupScatterSpec (w : ℕ) : Spec CleanupScatterIn where
  pre := fun x args =>
    let bStop := x.lam + 9 * Nat.clog 2 x.G.n
    let io := iOut x.G x.A x.u (x.dEff : ℝ) (x.lam : ℝ)
    let ii := iIn x.G x.A x.u (x.dEff : ℝ) (x.lam : ℝ)
    let Bout := outBall x.G x.A x.u (x.dEff : ℝ) io
    let BoutPrev := outBall x.G x.A x.u (x.dEff : ℝ) (io - 1)
    let Bin := inBall x.G x.A x.u (x.dEff : ℝ) ii
    let BinPrev := inBall x.G x.A x.u (x.dEff : ℝ) (ii - 1)
    let bOut := x.rec8 + 8
    let bOutPrev := bOut + Bout.card
    let bParOut := bOutPrev + Bout.card
    let bIn := bParOut + Bout.card
    let bInPrev := bIn + Bin.card
    let bParIn := bInPrev + Bin.card
    ⌜args = [x.c.ctx, x.rec8] ∧
      PcCtxValid w x.G x.Grev x.dEff x.lam x.nCap x.mCap x.c ∧
      x.A ⊆ Finset.range x.G.n ∧ x.u ∈ x.A ∧
      GrowSideInv x.G (graphWAdj x.G) x.A x.u x.dEff x.lam bStop x.gs1 ∧
      GrowSideInv x.G.reverse (graphWAdj x.Grev) x.A x.u x.dEff x.lam bStop x.gs2 ∧
      GrowReadPost x.G x.A x.u x.dEff x.lam bStop x.gs1
        x.rb.bOutL x.rb.prevOutL x.rb.parOutL x.rb.lenOutPrev ∧
      GrowReadPost x.G.reverse x.A x.u x.dEff x.lam bStop x.gs2
        x.rb.bInL x.rb.prevInL x.rb.parInL x.rb.lenInPrev ∧
      bParIn + Bin.card < 2 ^ w⌝ *
      pcReadOnly x.c x.G x.Grev x.dEff x.lam *
      dijState x.c.st1 x.G.n (graphWAdj x.G) x.gs1.core *
      dijState x.c.st2 x.G.n (graphWAdj x.Grev) x.gs2.core *
      Assn.list x.c.md (growMeta x.gs1 ++ growMeta x.gs2) *
      Assn.list x.c.parOut (List.replicate x.G.n 0) *
      Assn.list x.c.parIn (List.replicate x.G.n 0) *
      Assn.list x.rec8 [bOut, Bout.card, bOutPrev, BoutPrev.card, bIn, Bin.card, bInPrev, BinPrev.card] *
      Assn.list bOut x.rb.bOutL *
      Assn.list bParOut x.rb.parOutL *
      Assn.list bIn x.rb.bInL *
      Assn.list bParIn x.rb.parInL
  post := fun x args ret =>
    let io := iOut x.G x.A x.u (x.dEff : ℝ) (x.lam : ℝ)
    let ii := iIn x.G x.A x.u (x.dEff : ℝ) (x.lam : ℝ)
    let Bout := outBall x.G x.A x.u (x.dEff : ℝ) io
    let BoutPrev := outBall x.G x.A x.u (x.dEff : ℝ) (io - 1)
    let Bin := inBall x.G x.A x.u (x.dEff : ℝ) ii
    let BinPrev := inBall x.G x.A x.u (x.dEff : ℝ) (ii - 1)
    let bOut := x.rec8 + 8
    let bOutPrev := bOut + Bout.card
    let bParOut := bOutPrev + Bout.card
    let bIn := bParOut + Bout.card
    let bInPrev := bIn + Bin.card
    let bParIn := bInPrev + Bin.card
    let parOutArr := scatterPrefix (List.replicate x.G.n 0) x.rb.bOutL x.rb.parOutL x.rb.bOutL.length
    let parInArr := scatterPrefix (List.replicate x.G.n 0) x.rb.bInL x.rb.parInL x.rb.bInL.length
    let parOutFn : ℕ → ℕ := fun v => parOutArr.getD v 0
    let parInFn : ℕ → ℕ := fun v => parInArr.getD v 0
    ⌜args = [x.c.ctx, x.rec8] ∧ ret = 0 ∧
      parOutArr.length = x.G.n ∧
      (∀ v < x.G.n, v ∉ x.rb.bOutL → parOutArr.getD v 0 = 0) ∧
      (x.G.induce Bout).IsSPT x.u parOutFn ∧
      IsParentTree parOutFn x.u Bout ∧
      parInArr.length = x.G.n ∧
      (∀ v < x.G.n, v ∉ x.rb.bInL → parInArr.getD v 0 = 0) ∧
      ((x.G.induce Bin).reverse).IsSPT x.u parInFn ∧
      IsParentTree parInFn x.u Bin⌝ *
      pcReadOnly x.c x.G x.Grev x.dEff x.lam *
      Assn.list x.c.st1 (List.replicate (dijStateSize x.G.n) 0) *
      Assn.list x.c.st2 (List.replicate (dijStateSize x.G.n) 0) *
      Assn.list x.c.md (List.replicate 6 0) *
      Assn.list x.c.parOut parOutArr *
      Assn.list x.c.parIn parInArr *
      Assn.list x.rec8 [bOut, Bout.card, bOutPrev, BoutPrev.card, bIn, Bin.card, bInPrev, BinPrev.card] *
      Assn.list bOut x.rb.bOutL *
      Assn.list bParOut x.rb.parOutL *
      Assn.list bIn x.rb.bInL *
      Assn.list bParIn x.rb.parInL

attribute [local irreducible] wadjNat offsets targets wTargetsNat outAdj in
theorem pcCase2CleanupScatter_meets {w : ℕ} {p : Program} {f clnP scatP Kc Ks : ℕ}
    (hp : p.procs[f]? = some (pcCase2CleanupScatter clnP scatP))
    (hcln : Meets w p clnP ((dijGrowCleanupSpec w).withCost fun x _ =>
      Kc * (seenCard x.1 x.2.2.2.1 + seenCard x.1 x.2.2.2.2.1 + 1)))
    (hscat : Meets w p scatP ((scatterArrSpec w).withCost fun x _ => Ks * (x.2.1.length + 1))) :
    Meets w p f ((pcCase2CleanupScatterSpec w).withCost fun x _ =>
      let io := iOut x.G x.A x.u (x.dEff : ℝ) (x.lam : ℝ)
      let ii := iIn x.G x.A x.u (x.dEff : ℝ) (x.lam : ℝ)
      let Bout := outBall x.G x.A x.u (x.dEff : ℝ) io
      let Bin := inBall x.G x.A x.u (x.dEff : ℝ) ii
      Kc * (seenCard x.G.n x.gs1.core + seenCard x.G.n x.gs2.core + 1) +
        Ks * (Bout.card + Bin.card + 2) + 180) := by
  sep_enter x with hctxV hAsub huA hgs1 hgs2 hpost1 hpost2 hfit
  have hGval : x.G.IsValid := hctxV.1
  have hGnn : x.G.IsNonneg := hctxV.2.1
  have hlam1 : 1 ≤ x.lam := by have := hctxV.lam_ge_10000; omega
  have hd_nn : (0 : ℝ) ≤ (x.dEff : ℝ) := Nat.cast_nonneg x.dEff
  have hw1 : 1 < 2 ^ w := hctxV.2.2.2.2.2.2.2.2.1
  have hst1_lt : x.c.st1 + dijStateSize x.G.n < 2 ^ w := hctxV.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hst2_lt : x.c.st2 + dijStateSize x.G.n < 2 ^ w := hctxV.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hmd_lt : x.c.md + 6 < 2 ^ w := hctxV.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hu_lt : x.u < x.G.n := Finset.mem_range.1 (hAsub huA)
  set bStop := x.lam + 9 * Nat.clog 2 x.G.n
  set io := iOut x.G x.A x.u (x.dEff : ℝ) (x.lam : ℝ)
  set ii := iIn x.G x.A x.u (x.dEff : ℝ) (x.lam : ℝ)
  have hstopO : stopOut x.G x.A x.u x.dEff x.lam bStop = io := stopOut_eq_iOut hlam1
  have hstopI : stopIn x.G x.A x.u x.dEff x.lam bStop = ii := stopIn_eq_iIn hlam1
  set Bout := outBall x.G x.A x.u (x.dEff : ℝ) io
  set Bin := inBall x.G x.A x.u (x.dEff : ℝ) ii
  have hbOut_nd : x.rb.bOutL.Nodup := hpost1.2.1
  have hbOut_set : x.rb.bOutL.toFinset = Bout := by dsimp only [Bout]; rw [← hstopO]; exact hpost1.2.2.1
  have hbOut_len : x.rb.bOutL.length = Bout.card := by dsimp only [Bout]; rw [← hstopO]; exact hpost1.2.2.2.1
  have hparOut_len : x.rb.parOutL.length = x.rb.bOutL.length := hpost1.2.2.2.2.2.2.2.2.2.2.1
  have hbOut_lt : ∀ v ∈ x.rb.bOutL, v < x.G.n := fun v hv =>
    Finset.mem_range.1 (hAsub (outBall_subset_of_mem huA (hbOut_set ▸ List.mem_toFinset.2 hv)))
  have hpi := growRead_post_in hGval hpost2
  have hbIn_nd : x.rb.bInL.Nodup := hpi.1
  have hbIn_set : x.rb.bInL.toFinset = Bin := by dsimp only [Bin]; rw [← hstopI]; exact hpi.2.1
  have hbIn_len : x.rb.bInL.length = Bin.card := by dsimp only [Bin]; rw [← hstopI]; exact hpi.2.2.1
  have hparIn_len : x.rb.parInL.length = x.rb.bInL.length := hpost2.2.2.2.2.2.2.2.2.2.2.1
  have hbIn_lt : ∀ v ∈ x.rb.bInL, v < x.G.n := fun v hv =>
    Finset.mem_range.1 (hAsub (inBall_subset_of_mem huA (hbIn_set ▸ List.mem_toFinset.2 hv)))
  -- Unpack `pcReadOnly`
  sep_apply (show pcReadOnly x.c x.G x.Grev x.dEff x.lam =
    Assn.list x.c.ctx (x.c.toList x.G x.dEff x.lam) *
    wadjNat x.c.oG x.c.bG x.c.wtG x.G * wadjNat x.c.oRev x.c.bRev x.c.wtRev x.Grev from rfl)
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  have hn_v : n = x.G.n := by simpa [PcCtx.toList] using hn
  have hst1_v : st1 = x.c.st1 := by simpa [PcCtx.toList] using hst1
  have hst2_v : st2 = x.c.st2 := by simpa [PcCtx.toList] using hst2
  have hmd_v : md = x.c.md := by simpa [PcCtx.toList] using hmd
  have hparOut_v : parOut = x.c.parOut := by simpa [PcCtx.toList] using hparOut
  have hparIn_v : parIn = x.c.parIn := by simpa [PcCtx.toList] using hparIn
  subst hn_v; subst hst1_v; subst hst2_v; subst hmd_v; subst hparOut_v; subst hparIn_v
  -- Call 1: `dijGrowCleanup`
  have hsett1 : ∀ v ∈ x.gs1.core.sett, v < x.G.n ∧ x.gs1.core.tent v ≠ none := fun v hv =>
    ⟨hgs1.dij.sett_lt v hv, by obtain ⟨d, hd, _⟩ := hgs1.dij.sett_tent v hv; simp [hd]⟩
  have hsett2 : ∀ v ∈ x.gs2.core.sett, v < x.G.n ∧ x.gs2.core.tent v ≠ none := fun v hv =>
    ⟨hgs2.dij.sett_lt v hv, by obtain ⟨d, hd, _⟩ := hgs2.dij.sett_tent v hv; simp [hd]⟩
  have hnd1 := hgs1.dij.sett_nodup
  have hnd2 := hgs2.dij.sett_nodup
  sep_step from (x.G.n, graphWAdj x.G, graphWAdj x.Grev, x.gs1.core, x.gs2.core,
    growMeta x.gs1 ++ growMeta x.gs2)
  -- Call 2: `scatterArr` on `Bout`
  sep_step; sep_step; sep_step
  have hbOut_v : bOut = x.rec8 + 8 := by simpa using hbOut
  have hnOut_v : nOut = Bout.card := by simpa using hnOut
  have hbOutPrev_v : bOutPrev = x.rec8 + 8 + Bout.card := by simpa using hbOutPrev
  subst hbOut_v; subst hnOut_v; subst hbOutPrev_v
  sep_step
  have hbParOut_v : bParOut = x.rec8 + 8 + Bout.card + Bout.card := hbParOut
  subst hbParOut_v
  have hbOut_len' : Bout.card = x.rb.bOutL.length := hbOut_len.symm
  sep_step from (x.G.n, x.rb.bOutL, x.rb.parOutL)
  have hscatOut_get : ∀ j < x.rb.bOutL.length,
      (scatterPrefix (List.replicate x.G.n 0) x.rb.bOutL x.rb.parOutL x.rb.bOutL.length).getD
        (x.rb.bOutL.getD j 0) 0 = x.rb.parOutL.getD j 0 := by assumption
  -- Call 3: `scatterArr` on `Bin`
  sep_step; sep_step; sep_step
  have hbIn_v : bIn = x.rec8 + 8 + Bout.card + Bout.card + Bout.card := by simpa using hbIn
  have hnIn_v : nIn = Bin.card := by simpa using hnIn
  have hbInPrev_v : bInPrev = x.rec8 + 8 + Bout.card + Bout.card + Bout.card + Bin.card := by simpa using hbInPrev
  subst hbIn_v; subst hnIn_v; subst hbInPrev_v
  sep_step
  have hbParIn_v : bParIn = x.rec8 + 8 + Bout.card + Bout.card + Bout.card + Bin.card + Bin.card := hbParIn
  subst hbParIn_v
  have hbIn_len' : Bin.card = x.rb.bInL.length := hbIn_len.symm
  sep_step from (x.G.n, x.rb.bInL, x.rb.parInL)
  have hscatIn_get : ∀ j < x.rb.bInL.length,
      (scatterPrefix (List.replicate x.G.n 0) x.rb.bInL x.rb.parInL x.rb.bInL.length).getD
        (x.rb.bInL.getD j 0) 0 = x.rb.parInL.getD j 0 := by assumption
  -- Prove SPT + IsParentTree witnesses
  have hsptOut_fn := hpost1.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hsptOut : (x.G.induce Bout).IsSPT x.u
      (fun v => (scatterPrefix (List.replicate x.G.n 0) x.rb.bOutL x.rb.parOutL x.rb.bOutL.length).getD v 0) := by
    have h := hsptOut_fn
      (fun v => (scatterPrefix (List.replicate x.G.n 0) x.rb.bOutL x.rb.parOutL x.rb.bOutL.length).getD v 0)
      hscatOut_get
    rwa [hstopO] at h
  have hptOut : IsParentTree
      (fun v => (scatterPrefix (List.replicate x.G.n 0) x.rb.bOutL x.rb.parOutL x.rb.bOutL.length).getD v 0)
      x.u Bout :=
    isParentTree_of_isSPT_outBall hGnn huA hu_lt hd_nn hsptOut
  have hsptIn_fn := hpi.2.2.2.2.2.2.2.2
  have hsptIn : ((x.G.induce Bin).reverse).IsSPT x.u
      (fun v => (scatterPrefix (List.replicate x.G.n 0) x.rb.bInL x.rb.parInL x.rb.bInL.length).getD v 0) := by
    have h := hsptIn_fn
      (fun v => (scatterPrefix (List.replicate x.G.n 0) x.rb.bInL x.rb.parInL x.rb.bInL.length).getD v 0)
      hscatIn_get
    rwa [hstopI] at h
  have hptIn : IsParentTree
      (fun v => (scatterPrefix (List.replicate x.G.n 0) x.rb.bInL x.rb.parInL x.rb.bInL.length).getD v 0)
      x.u Bin :=
    isParentTree_of_isSPT_inBall hGval hGnn huA hsptIn
  sep_apply (show Assn.list x.c.ctx (x.c.toList x.G x.dEff x.lam) *
    wadjNat x.c.oG x.c.bG x.c.wtG x.G * wadjNat x.c.oRev x.c.bRev x.c.wtRev x.Grev =
    pcReadOnly x.c x.G x.Grev x.dEff x.lam from rfl)
  sep_step
  · rw [hbOut_len, hbIn_len]
    have hmul : Ks * (Bout.card + Bin.card + 2) = Ks * (Bout.card + 1) + Ks * (Bin.card + 1) := by ring
    omega

/-! ## `pcCase2ComputeMid` (4 calls: `setInter`, `midVertsFromM`, `clearVerts` ×2) -/

/-- Compute `M = Bout ∩ Bin` and `Vmid = midVertices parOutFn parInFn u Bout Bin` into tank-carved
buffers (`4 + 3 * nOut + 2 * nIn` words), clear `parOut, parIn` back to zeros, write
`[mBuf, mLen, midBuf, midLen]` at `rec4`, and return `rec4`. -/
wram_def pcCase2ComputeMid (interP fromMP clearP : ℕ) (ctx, state, rec8, u) {
  tmpMark := mem[ctx + 15]
  parOut := mem[ctx + 17]
  parIn := mem[ctx + 18]
  bOut := mem[rec8 + 0]
  nOut := mem[rec8 + 1]
  bIn := mem[rec8 + 4]
  nIn := mem[rec8 + 5]
  rec4 := mem[state + 2]
  mBuf := rec4 + 4
  tOut := mBuf + nOut
  tIn := tOut + nOut
  midBuf := tIn + nIn
  tEnd := midBuf + nOut
  mem[state + 2] := tEnd + nIn
  mLen := interP(bOut, nOut, bIn, nIn, tmpMark, mBuf)
  midLen := fromMP(mBuf, mLen, parOut, parIn, u, tmpMark, tOut, tIn, midBuf)
  x := clearP(bOut, nOut, parOut)
  x := clearP(bIn, nIn, parIn)
  mem[rec4 + 0] := mBuf
  mem[rec4 + 1] := mLen
  mem[rec4 + 2] := midBuf
  mem[rec4 + 3] := midLen
  return rec4
}

structure ComputeMidIn where
  G : Graph
  Grev : Graph
  dEff : ℕ
  lam : ℕ
  nCap : ℕ
  mCap : ℕ
  c : PcCtx
  state : ℕ
  rec8 : ℕ
  A : Finset ℕ
  u : ℕ
  bOutL : List ℕ
  bInL : List ℕ
  parOutArr : List ℕ
  parInArr : List ℕ
  curN : ℕ
  curM : ℕ
  tankPtr : ℕ
  tankRem : ℕ

structure ComputeMidOut where
  bOutL' : List ℕ
  bInL' : List ℕ
  mList : List ℕ
  midList : List ℕ

def pcCase2ComputeMidSpec (w : ℕ) : Spec ComputeMidIn where
  pre := fun x args =>
    let io := iOut x.G x.A x.u (x.dEff : ℝ) (x.lam : ℝ)
    let ii := iIn x.G x.A x.u (x.dEff : ℝ) (x.lam : ℝ)
    let Bout := outBall x.G x.A x.u (x.dEff : ℝ) io
    let BoutPrev := outBall x.G x.A x.u (x.dEff : ℝ) (io - 1)
    let Bin := inBall x.G x.A x.u (x.dEff : ℝ) ii
    let BinPrev := inBall x.G x.A x.u (x.dEff : ℝ) (ii - 1)
    let bOut := x.rec8 + 8
    let bOutPrev := bOut + Bout.card
    let bParOut := bOutPrev + Bout.card
    let bIn := bParOut + Bout.card
    let bInPrev := bIn + Bin.card
    let parOutFn : ℕ → ℕ := fun v => x.parOutArr.getD v 0
    let parInFn : ℕ → ℕ := fun v => x.parInArr.getD v 0
    let usedMid := 4 + 3 * Bout.card + 2 * Bin.card
    ⌜args = [x.c.ctx, x.state, x.rec8, x.u] ∧
      PcCtxValid w x.G x.Grev x.dEff x.lam x.nCap x.mCap x.c ∧
      x.A ⊆ Finset.range x.G.n ∧ x.u ∈ x.A ∧
      x.bOutL.Nodup ∧ x.bOutL.toFinset = Bout ∧
      x.bInL.Nodup ∧ x.bInL.toFinset = Bin ∧
      x.parOutArr.length = x.G.n ∧
      (∀ v < x.G.n, v ∉ x.bOutL → x.parOutArr.getD v 0 = 0) ∧
      IsParentTree parOutFn x.u Bout ∧
      x.parInArr.length = x.G.n ∧
      (∀ v < x.G.n, v ∉ x.bInL → x.parInArr.getD v 0 = 0) ∧
      IsParentTree parInFn x.u Bin ∧
      usedMid ≤ x.tankRem ∧
      x.tankPtr + x.tankRem < 2 ^ w⌝ *
      pcReadOnly x.c x.G x.Grev x.dEff x.lam *
      Assn.list x.c.tmpMark (List.replicate x.G.n 0) *
      Assn.list x.c.parOut x.parOutArr *
      Assn.list x.c.parIn x.parInArr *
      Assn.list x.state [x.curN, x.curM, x.tankPtr] *
      Assn.list x.rec8 [bOut, Bout.card, bOutPrev, BoutPrev.card, bIn, Bin.card, bInPrev, BinPrev.card] *
      Assn.list bOut x.bOutL *
      Assn.list bIn x.bInL *
      Assn.list x.tankPtr (List.replicate x.tankRem 0)
  post := fun x args ret => ⨆ (res : ComputeMidOut),
    let io := iOut x.G x.A x.u (x.dEff : ℝ) (x.lam : ℝ)
    let ii := iIn x.G x.A x.u (x.dEff : ℝ) (x.lam : ℝ)
    let Bout := outBall x.G x.A x.u (x.dEff : ℝ) io
    let BoutPrev := outBall x.G x.A x.u (x.dEff : ℝ) (io - 1)
    let Bin := inBall x.G x.A x.u (x.dEff : ℝ) ii
    let BinPrev := inBall x.G x.A x.u (x.dEff : ℝ) (ii - 1)
    let bOut := x.rec8 + 8
    let bOutPrev := bOut + Bout.card
    let bParOut := bOutPrev + Bout.card
    let bIn := bParOut + Bout.card
    let bInPrev := bIn + Bin.card
    let parOutFn : ℕ → ℕ := fun v => x.parOutArr.getD v 0
    let parInFn : ℕ → ℕ := fun v => x.parInArr.getD v 0
    let M := Bout ∩ Bin
    let Vmid := midVertices parOutFn parInFn x.u Bout Bin
    let mBuf := x.tankPtr + 4
    let midBuf := mBuf + Bout.card + Bout.card + Bin.card
    let usedMid := 4 + 3 * Bout.card + 2 * Bin.card
    ⌜args = [x.c.ctx, x.state, x.rec8, x.u] ∧ ret = x.tankPtr ∧
      res.bOutL'.Nodup ∧ res.bOutL'.toFinset = Bout ∧ res.bOutL'.length = Bout.card ∧
      res.bInL'.Nodup ∧ res.bInL'.toFinset = Bin ∧ res.bInL'.length = Bin.card ∧
      res.mList.Nodup ∧ res.mList.toFinset = M ∧ res.mList.length = M.card ∧
      res.midList.Nodup ∧ res.midList.toFinset = Vmid ∧ res.midList.length = Vmid.card⌝ *
      pcReadOnly x.c x.G x.Grev x.dEff x.lam *
      Assn.list x.c.tmpMark (List.replicate x.G.n 0) *
      Assn.list x.c.parOut (List.replicate x.G.n 0) *
      Assn.list x.c.parIn (List.replicate x.G.n 0) *
      Assn.list x.state [x.curN, x.curM, x.tankPtr + usedMid] *
      Assn.list x.rec8 [bOut, Bout.card, bOutPrev, BoutPrev.card, bIn, Bin.card, bInPrev, BinPrev.card] *
      Assn.list bOut res.bOutL' *
      Assn.list bIn res.bInL' *
      Assn.list x.tankPtr [mBuf, M.card, midBuf, Vmid.card] *
      Assn.list mBuf res.mList *
      Assn.list midBuf res.midList *
      Assn.list (x.tankPtr + usedMid) (List.replicate (x.tankRem - usedMid) 0) *
      Assn.gc

attribute [local irreducible] wadjNat offsets targets wTargetsNat outAdj in
theorem pcCase2ComputeMid_meets {w : ℕ} {p : Program} {f interP fromMP clearP Ki Kf Kc : ℕ}
    (hp : p.procs[f]? = some (pcCase2ComputeMid interP fromMP clearP))
    (hinter : Meets w p interP ((setInterSpec w).withCost fun x _ =>
      Ki * (x.2.1.card + x.2.2.card + 1)))
    (hfrom : Meets w p fromMP ((midVertsFromMSpec w).withCost fun x _ =>
      Kf * (x.2.2.2.2.2.2.1.card + x.2.2.2.2.2.2.2.card + 1)))
    (hclear : Meets w p clearP ((clearVertsSpec w).withCost fun x _ =>
      Kc * (x.1.length + 1))) :
    Meets w p f ((pcCase2ComputeMidSpec w).withCost fun x _ =>
      let io := iOut x.G x.A x.u (x.dEff : ℝ) (x.lam : ℝ)
      let ii := iIn x.G x.A x.u (x.dEff : ℝ) (x.lam : ℝ)
      let Bout := outBall x.G x.A x.u (x.dEff : ℝ) io
      let Bin := inBall x.G x.A x.u (x.dEff : ℝ) ii
      (Ki + Kf + Kc) * (Bout.card + Bin.card + 2) + 220) := by
  sep_enter x with hctxV hAsub huA hbO_nd hbO_set hbI_nd hbI_set hpO_len hpO_z hptO
    hpI_len hpI_z hptI hrem hfitT
  have hw1 : 1 < 2 ^ w := hctxV.2.2.2.2.2.2.2.2.1
  set io := iOut x.G x.A x.u (x.dEff : ℝ) (x.lam : ℝ)
  set ii := iIn x.G x.A x.u (x.dEff : ℝ) (x.lam : ℝ)
  set Bout := outBall x.G x.A x.u (x.dEff : ℝ) io
  set Bin := inBall x.G x.A x.u (x.dEff : ℝ) ii
  set parOutFn : ℕ → ℕ := fun v => x.parOutArr.getD v 0
  set parInFn : ℕ → ℕ := fun v => x.parInArr.getD v 0
  set M := Bout ∩ Bin
  set Vmid := midVertices parOutFn parInFn x.u Bout Bin
  set usedMid := 4 + 3 * Bout.card + 2 * Bin.card
  have hBout_n : Bout ⊆ Finset.range x.G.n := Finset.Subset.trans (outBall_subset_of_mem huA) hAsub
  have hBin_n : Bin ⊆ Finset.range x.G.n := Finset.Subset.trans (inBall_subset_of_mem huA) hAsub
  -- Unpack `pcReadOnly` and carve tank
  sep_apply (show pcReadOnly x.c x.G x.Grev x.dEff x.lam =
    Assn.list x.c.ctx (x.c.toList x.G x.dEff x.lam) *
    wadjNat x.c.oG x.c.bG x.c.wtG x.G * wadjNat x.c.oRev x.c.bRev x.c.wtRev x.Grev from rfl)
  sep_apply list_replicate_zero_carve x.tankPtr usedMid x.tankRem hrem
  have hsplit : usedMid = 4 + (Bout.card + (Bout.card + (Bin.card + (Bout.card + Bin.card)))) := by
    dsimp only [usedMid]; omega
  sep_apply (congrArg (fun k => Assn.list x.tankPtr (List.replicate k 0)) hsplit)
  sep_apply list_replicate_split x.tankPtr 4 (Bout.card + (Bout.card + (Bin.card + (Bout.card + Bin.card))))
  sep_apply list_replicate_split (x.tankPtr + 4) Bout.card (Bout.card + (Bin.card + (Bout.card + Bin.card)))
  sep_apply list_replicate_split (x.tankPtr + 4 + Bout.card) Bout.card (Bin.card + (Bout.card + Bin.card))
  sep_apply list_replicate_split (x.tankPtr + 4 + Bout.card + Bout.card) Bin.card (Bout.card + Bin.card)
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  have htmpMark_v : tmpMark = x.c.tmpMark := by simpa [PcCtx.toList] using htmpMark
  have hparOut_v : parOut = x.c.parOut := by simpa [PcCtx.toList] using hparOut
  have hparIn_v : parIn = x.c.parIn := by simpa [PcCtx.toList] using hparIn
  have hbOut_v : bOut = x.rec8 + 8 := by simpa using hbOut
  have hnOut_v : nOut = Bout.card := by simpa using hnOut
  have hbIn_v : bIn = x.rec8 + 8 + Bout.card + Bout.card + Bout.card := by simpa using hbIn
  have hnIn_v : nIn = Bin.card := by simpa using hnIn
  have hrec4_v : rec4 = x.tankPtr := by simpa using hrec4
  subst htmpMark_v; subst hparOut_v; subst hparIn_v; subst hbOut_v; subst hnOut_v
  subst hbIn_v; subst hnIn_v; subst hrec4_v
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  have hmBuf_v : mBuf = x.tankPtr + 4 := hmBuf
  have htOut_v : tOut = x.tankPtr + 4 + Bout.card := by rw [htOut, hmBuf_v]
  have htIn_v : tIn = x.tankPtr + 4 + Bout.card + Bout.card := by rw [htIn, htOut_v]
  have hmidBuf_v : midBuf = x.tankPtr + 4 + Bout.card + Bout.card + Bin.card := by rw [hmidBuf, htIn_v]
  have htEnd_v : tEnd = x.tankPtr + 4 + Bout.card + Bout.card + Bin.card + Bout.card := by rw [htEnd, hmidBuf_v]
  subst hmBuf_v; subst htOut_v; subst htIn_v; subst hmidBuf_v; subst htEnd_v
  -- Call 1: `setInter`
  sep_apply list_le_vset (a := x.rec8 + 8) (⟨hbO_nd, hbO_set⟩ : IsVertList Bout x.bOutL)
  sep_apply list_le_vset (a := x.rec8 + 8 + Bout.card + Bout.card + Bout.card)
    (⟨hbI_nd, hbI_set⟩ : IsVertList Bin x.bInL)
  sep_step from (x.G.n, Bout, Bin)
  have hmLen_v : mLen = M.card := hmLen
  subst hmLen_v
  -- Call 2: `midVertsFromM`
  have hmid_fit : x.tankPtr + 4 + Bout.card + Bout.card + Bin.card + Bout.card + Bin.card < 2 ^ w := by
    dsimp only [usedMid] at hrem; omega
  have hpO_eq : ∀ v ∈ Bout, x.parOutArr.getD v 0 = parOutFn v := fun _ _ => rfl
  have hpI_eq : ∀ v ∈ Bin, x.parInArr.getD v 0 = parInFn v := fun _ _ => rfl
  sep_step from (x.G.n, parOutFn, parInFn, x.parOutArr, x.parInArr, x.u, Bout, Bin)
  have hmidLen_v : midLen = Vmid.card := hmidLen
  subst hmidLen_v
  -- Unpack `vset`s for `Bout`, `Bin`, `M`, `Vmid`
  sep_apply (show vset (x.rec8 + 8) Bout =
    ⨆ l : List ℕ, ⌜IsVertList Bout l⌝ * Assn.list (x.rec8 + 8) l from rfl)
  rename List ℕ => bOutL'
  have hbO'_iv : IsVertList Bout bOutL' := by assumption
  sep_apply (show vset (x.rec8 + 8 + Bout.card + Bout.card + Bout.card) Bin =
    ⨆ l : List ℕ, ⌜IsVertList Bin l⌝ * Assn.list (x.rec8 + 8 + Bout.card + Bout.card + Bout.card) l from rfl)
  rename List ℕ => bInL'
  have hbI'_iv : IsVertList Bin bInL' := by assumption
  sep_apply (show vset (x.tankPtr + 4) M =
    ⨆ l : List ℕ, ⌜IsVertList M l⌝ * Assn.list (x.tankPtr + 4) l from rfl)
  rename List ℕ => mList
  have hm_iv : IsVertList M mList := by assumption
  sep_apply (show vset (x.tankPtr + 4 + Bout.card + Bout.card + Bin.card) Vmid =
    ⨆ l : List ℕ, ⌜IsVertList Vmid l⌝ * Assn.list (x.tankPtr + 4 + Bout.card + Bout.card + Bin.card) l from rfl)
  rename List ℕ => midList
  have hmid_iv : IsVertList Vmid midList := by assumption
  -- Call 3 & 4: `clearVerts` on `parOut` and `parIn`
  have hbO'_len : Bout.card = bOutL'.length := hbO'_iv.length_eq.symm
  have hbO'_lt : ∀ v ∈ bOutL', v < x.parOutArr.length := fun v hv => by
    rw [hpO_len]; exact hbO'_iv.lt_of_subset_range hBout_n hv
  have hbO'_z : ∀ v < x.parOutArr.length, v ∉ bOutL' → x.parOutArr.getD v 0 = 0 := by
    intro v hv hnot
    apply hpO_z v (by omega)
    intro hmem
    have hvB : v ∈ Bout := hbO_set ▸ List.mem_toFinset.2 hmem
    exact hnot (hbO'_iv.mem_iff.2 hvB)
  sep_step from (bOutL', x.parOutArr)
  have hbI'_len : Bin.card = bInL'.length := hbI'_iv.length_eq.symm
  have hbI'_lt : ∀ v ∈ bInL', v < x.parInArr.length := fun v hv => by
    rw [hpI_len]; exact hbI'_iv.lt_of_subset_range hBin_n hv
  have hbI'_z : ∀ v < x.parInArr.length, v ∉ bInL' → x.parInArr.getD v 0 = 0 := by
    intro v hv hnot
    apply hpI_z v (by omega)
    intro hmem
    have hvB : v ∈ Bin := hbI_set ▸ List.mem_toFinset.2 hmem
    exact hnot (hbI'_iv.mem_iff.2 hvB)
  sep_step from (bInL', x.parInArr)
  -- Write `[mBuf, mLen, midBuf, midLen]` at `rec4`
  sep_step; sep_step; sep_step; sep_step
  sep_apply (show Assn.list x.c.parOut (List.replicate x.parOutArr.length 0) =
    Assn.list x.c.parOut (List.replicate x.G.n 0) by rw [hpO_len])
  sep_apply (show Assn.list x.c.parIn (List.replicate x.parInArr.length 0) =
    Assn.list x.c.parIn (List.replicate x.G.n 0) by rw [hpI_len])
  sep_apply (show Assn.list x.c.ctx (x.c.toList x.G x.dEff x.lam) *
    wadjNat x.c.oG x.c.bG x.c.wtG x.G * wadjNat x.c.oRev x.c.bRev x.c.wtRev x.Grev =
    pcReadOnly x.c x.G x.Grev x.dEff x.lam from rfl)
  sep_apply (show Assn.list x.state
      ([x.curN, x.curM, x.tankPtr].set 2
        (x.tankPtr + 4 + Bout.card + Bout.card + Bin.card + Bout.card + Bin.card)) =
    Assn.list x.state [x.curN, x.curM, x.tankPtr + usedMid] by
      simp only [List.set, usedMid,
        show x.tankPtr + 4 + Bout.card + Bout.card + Bin.card + Bout.card + Bin.card =
          x.tankPtr + (4 + 3 * Bout.card + 2 * Bin.card) by omega])
  sep_apply (show Assn.list x.tankPtr
      (((((List.replicate 4 0).set 0 (x.tankPtr + 4)).set 1 M.card).set 2
        (x.tankPtr + 4 + Bout.card + Bout.card + Bin.card)).set 3 Vmid.card) =
    Assn.list x.tankPtr [x.tankPtr + 4, M.card, x.tankPtr + 4 + Bout.card + Bout.card + Bin.card, Vmid.card] from rfl)
  let res : ComputeMidOut := ⟨bOutL', bInL', mList, midList⟩
  have hres_nd1 : res.bOutL'.Nodup := hbO'_iv.1
  have hres_s1 : res.bOutL'.toFinset = Bout := hbO'_iv.2
  have hres_l1 : res.bOutL'.length = Bout.card := hbO'_iv.length_eq
  have hres_nd2 : res.bInL'.Nodup := hbI'_iv.1
  have hres_s2 : res.bInL'.toFinset = Bin := hbI'_iv.2
  have hres_l2 : res.bInL'.length = Bin.card := hbI'_iv.length_eq
  have hres_nd3 : res.mList.Nodup := hm_iv.1
  have hres_s3 : res.mList.toFinset = M := hm_iv.2
  have hres_l3 : res.mList.length = M.card := hm_iv.length_eq
  have hres_nd4 : res.midList.Nodup := hmid_iv.1
  have hres_s4 : res.midList.toFinset = Vmid := hmid_iv.2
  have hres_l4 : res.midList.length = Vmid.card := hmid_iv.length_eq
  refine SE.ret (EvalsTo.reg _) rfl rfl ?_
  refine le_trans ?_ (Assn.mul_le_mul_of_le (Assn.le_iSup_of res le_rfl) le_rfl)
  dsimp only [argRegs, List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.getD_some, Expr.size, res]
  sep_entail
  · rw [← hbO'_len, ← hbI'_len]
    have hmul : (Ki + Kf + Kc) * (Bout.card + Bin.card + 2) =
        Ki * (Bout.card + Bin.card + 2) + Kf * (Bout.card + Bin.card + 2) +
          Kc * (Bout.card + 1) + Kc * (Bin.card + 1) := by ring
    have h1 : Ki * (Bout.card + Bin.card + 1) ≤ Ki * (Bout.card + Bin.card + 2) :=
      Nat.mul_le_mul_left _ (by omega)
    have h2 : Kf * (Bout.card + Bin.card + 1) ≤ Kf * (Bout.card + Bin.card + 2) :=
      Nat.mul_le_mul_left _ (by omega)
    omega

/-! ## Module -/

def case2PrepMod : Module String := ⟨[
  ("pcCase2FinishIn", fun idx => pcCase2FinishIn (idx "dijGrowFinish")),
  ("pcCase2FinishOut", fun idx => pcCase2FinishOut (idx "dijGrowFinish")),
  ("pcCase2ReadBoth", fun idx => pcCase2ReadBoth (idx "dijSettledCount") (idx "dijGrowRead")),
  ("pcCase2CleanupScatter", fun idx => pcCase2CleanupScatter (idx "dijGrowCleanup") (idx "scatterArr")),
  ("pcCase2ComputeMid", fun idx => pcCase2ComputeMid (idx "setInter") (idx "midVertsFromM") (idx "clearVerts"))
]⟩

theorem case2PrepMod_noRand : case2PrepMod.NoRand := by
  unfold case2PrepMod
  wram_no_rand

end NegSSSP.PathCover
