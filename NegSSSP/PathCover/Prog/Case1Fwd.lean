module

public import WordRAM.Sep.Tactic
public import WordRAM.Sep.CostSpec
public import WordRAM.Syntax
public import WordRAM.Module
public import NegSSSP.PathCover.Prog.CaseHelpers

/-!
# Case 1 (forward) of `PathCover`: `pcCase1Fwd`

Handles the branch where `deg_G(B^out) ≤ deg_G(B^in)` and
`deg_G(B^out) < (1 - ε(λ)) * deg_G(A)`, factored into two 3-call stages composed by `pcCase1Fwd`:
* `pcCase1FwdStage1`: `pcReadOutSide`, `pcRunSmallChild` on `B^out`, `arenaDetach` on `B^out`.
* `pcCase1FwdStage2`: `pcRunLargeChild` on `A \ B^out_{i-1}`, `addInterFwd` on `B^out_{i-1}`,
  `arenaMerge` on `B^out`.
* `pcCase1Fwd`: calls `pcCase1FwdStage1` then `pcCase1FwdStage2`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std NegSSSP.Graph NegSSSP.Wram NegSSSP.Dijkstra

namespace NegSSSP.PathCover

/-! ## Pure model and arena helpers for Case 1 (forward) -/

/-- Build a `PathCoverChoices` that chooses pivot `u` on set `A` (and falls back to an arbitrary
valid choice elsewhere). -/
noncomputable def mkRootChoice {G : Graph} (hnn : G.IsNonneg) (d lam : ℝ)
    (A : Finset ℕ) (u : ℕ) (hu : u ∈ A) : PathCoverChoices G d lam := by
  classical
  let ch0 : PathCoverChoices G d lam := (exists_pathCoverChoices hnn d lam).some
  let piv : Finset ℕ → ℕ := fun B => if B = A then u else ch0.pivot B
  have hpiv : ∀ B : Finset ℕ, B.Nonempty → piv B ∈ B := by
    intro B hB
    simp only [piv]
    split_ifs with h
    · exact h ▸ hu
    · exact ch0.pivot_mem B hB
  have hexOut : ∀ B : Finset ℕ, ∃ par,
      (G.induce (outBall G B (piv B) d (iOut G B (piv B) d lam))).IsSPT (piv B) par :=
    fun B => exists_isSPT_of_no_negCycle
      (no_negCycle_of_isNonneg (isNonneg_induce hnn _)) (piv B)
  have hexIn : ∀ B : Finset ℕ, ∃ par,
      ((G.induce (inBall G B (piv B) d (iIn G B (piv B) d lam))).reverse).IsSPT (piv B) par :=
    fun B => exists_isSPT_of_no_negCycle
      (no_negCycle_of_isNonneg (isNonneg_reverse (isNonneg_induce hnn _))) (piv B)
  exact {
    pivot := piv
    pivot_mem := hpiv
    parOut := fun B => (hexOut B).choose
    parOut_spt := fun B _ _ => (hexOut B).choose_spec
    parIn := fun B => (hexIn B).choose
    parIn_spt := fun B _ _ => (hexIn B).choose_spec
  }

@[simp] theorem mkRootChoice_pivot {G : Graph} (hnn : G.IsNonneg) (d lam : ℝ)
    (A : Finset ℕ) (u : ℕ) (hu : u ∈ A) :
    (mkRootChoice hnn d lam A u hu).pivot A = u := by
  simp [mkRootChoice]

/-- Unfolding of `pathCoverInterWorkAt` in Case 1 (forward). -/
theorem interWorkAt_case1_fwd {G : Graph} {d lam : ℝ} (chs : List ℕ → PathCoverChoices G d lam)
    (pos : List ℕ) {A : Finset ℕ} (hd : 0 ≤ d) (hlam : 0 < lam) (hA : A ⊆ Finset.range G.n)
    (hcard : 2 ≤ A.card)
    (hfwd : G.degSum (outBall G A ((chs pos).pivot A) d (iOut G A ((chs pos).pivot A) d lam)) ≤
      G.degSum (inBall G A ((chs pos).pivot A) d (iIn G A ((chs pos).pivot A) d lam)))
    (hcase1 : (G.degSum (outBall G A ((chs pos).pivot A) d
        (iOut G A ((chs pos).pivot A) d lam)) : ℝ) < (1 - eps lam) * (G.degSum A : ℝ)) :
    let u := (chs pos).pivot A
    let io := iOut G A u d lam
    let Bout := outBall G A u d io
    let BoutBar := A \ outBall G A u d (io - 1)
    let HoutBar := pathCoverAt G d lam chs (pos ++ [0]) BoutBar
    let Hout := pathCoverAt G d lam chs (pos ++ [1]) Bout
    pathCoverInterWorkAt G d lam chs pos A =
      (layeredInterEdges (G.induce A) [HoutBar, Hout]).length +
        pathCoverInterWorkAt G d lam chs (pos ++ [1]) Bout +
        pathCoverInterWorkAt G d lam chs (pos ++ [0]) BoutBar := by
  have hu : (chs pos).pivot A ∈ A := (chs pos).pivot_mem A (Finset.card_pos.1 (by omega))
  have hu_lt : (chs pos).pivot A < G.n := Finset.mem_range.1 (hA hu)
  have h0 : A.card ≠ 0 := by omega
  have h1 : A.card ≠ 1 := by omega
  have hlt1 := card_outBall_lt_of_case1 hlam hu hcase1
  have hlt2 := card_sdiff_outBall_lt (i := iOut G A ((chs pos).pivot A) d lam - 1) hu hu_lt hd
  dsimp only
  conv_lhs => rw [pathCoverInterWorkAt]
  simp only [h0, h1, hfwd, hcase1, hlt1, hlt2, ↓reduceIte, ↓reduceDIte]

/-- Combined model/size/tank/credit equations for Case 1 (forward) at `chs := combineChoices ch chs0 chs1`. -/
theorem case1Fwd_combine_eqs {G : Graph} {dEff lam K : ℕ}
    (hlam : 0 < (lam : ℝ)) {A : Finset ℕ} (hA : A ⊆ Finset.range G.n) (hcard : 2 ≤ A.card)
    (ch : PathCoverChoices G (dEff : ℝ) (lam : ℝ))
    (chs0 chs1 : List ℕ → PathCoverChoices G (dEff : ℝ) (lam : ℝ))
    (hfwd : G.degSum (outBall G A (ch.pivot A) (dEff : ℝ) (iOut G A (ch.pivot A) (dEff : ℝ) (lam : ℝ))) ≤
      G.degSum (inBall G A (ch.pivot A) (dEff : ℝ) (iIn G A (ch.pivot A) (dEff : ℝ) (lam : ℝ))))
    (hcase1 : (G.degSum (outBall G A (ch.pivot A) (dEff : ℝ)
        (iOut G A (ch.pivot A) (dEff : ℝ) (lam : ℝ))) : ℝ) < (1 - eps (lam : ℝ)) * (G.degSum A : ℝ)) :
    let u := ch.pivot A
    let io := iOut G A u (dEff : ℝ) (lam : ℝ)
    let Bout := outBall G A u (dEff : ℝ) io
    let BoutBar := A \ outBall G A u (dEff : ℝ) (io - 1)
    let chs := combineChoices ch chs0 chs1
    let HoutBar := pathCoverAt G (dEff : ℝ) (lam : ℝ) chs0 [] BoutBar
    let Hout := pathCoverAt G (dEff : ℝ) (lam : ℝ) chs1 [] Bout
    let P := pathCoverAt G (dEff : ℝ) (lam : ℝ) chs [] A
    P = layeredProj (G.induce A) [HoutBar, Hout] ∧
    P.graph.n = HoutBar.graph.n + Hout.graph.n ∧
    P.graph.m = HoutBar.graph.m + Hout.graph.m + (layeredInterEdges (G.induce A) [HoutBar, Hout]).length ∧
    pcTankCharge G dEff lam chs A =
      64 * (3 * G.degSum Bout + 1) +
        pcTankCharge G dEff lam chs0 BoutBar + pcTankCharge G dEff lam chs1 Bout ∧
    pcRecCharge K G dEff lam chs A =
      K * (Nat.log 2 G.n + 1) *
        (3 * G.degSum Bout + (layeredInterEdges (G.induce A) [HoutBar, Hout]).length + 1) +
        pcRecCharge K G dEff lam chs0 BoutBar + pcRecCharge K G dEff lam chs1 Bout := by
  have hd : (0 : ℝ) ≤ (dEff : ℝ) := Nat.cast_nonneg dEff
  set chs := combineChoices ch chs0 chs1
  have hshiftP0 : pathCoverAt G (dEff : ℝ) (lam : ℝ) chs [0]
      (A \ outBall G A (ch.pivot A) (dEff : ℝ) (iOut G A (ch.pivot A) (dEff : ℝ) (lam : ℝ) - 1)) =
      pathCoverAt G (dEff : ℝ) (lam : ℝ) chs0 []
      (A \ outBall G A (ch.pivot A) (dEff : ℝ) (iOut G A (ch.pivot A) (dEff : ℝ) (lam : ℝ) - 1)) := by
    rw [pathCoverAt_shift]; rfl
  have hshiftP1 : pathCoverAt G (dEff : ℝ) (lam : ℝ) chs [1]
      (outBall G A (ch.pivot A) (dEff : ℝ) (iOut G A (ch.pivot A) (dEff : ℝ) (lam : ℝ))) =
      pathCoverAt G (dEff : ℝ) (lam : ℝ) chs1 []
      (outBall G A (ch.pivot A) (dEff : ℝ) (iOut G A (ch.pivot A) (dEff : ℝ) (lam : ℝ))) := by
    rw [pathCoverAt_shift]; rfl
  have hP := pathCoverAt_case1_fwd chs [] hd hlam hA hcard hfwd hcase1
  have hS := scanWorkAt_case1_fwd chs [] hd hlam hA hcard hfwd hcase1
  have hI := interWorkAt_case1_fwd chs [] hd hlam hA hcard hfwd hcase1
  have hC := pathCoverCallsAt_case1_fwd chs [] hd hlam hA hcard hfwd hcase1
  simp only [List.nil_append, chs, combineChoices_nil] at hP hS hI hC
  change pathCoverAt G (dEff : ℝ) (lam : ℝ) chs [] A =
    layeredProj (G.induce A)
      [pathCoverAt G (dEff : ℝ) (lam : ℝ) chs [0]
          (A \ outBall G A (ch.pivot A) (dEff : ℝ) (iOut G A (ch.pivot A) (dEff : ℝ) (lam : ℝ) - 1)),
        pathCoverAt G (dEff : ℝ) (lam : ℝ) chs [1]
          (outBall G A (ch.pivot A) (dEff : ℝ) (iOut G A (ch.pivot A) (dEff : ℝ) (lam : ℝ)))] at hP
  change pathCoverInterWorkAt G (dEff : ℝ) (lam : ℝ) chs [] A =
    (layeredInterEdges (G.induce A)
      [pathCoverAt G (dEff : ℝ) (lam : ℝ) chs [0]
          (A \ outBall G A (ch.pivot A) (dEff : ℝ) (iOut G A (ch.pivot A) (dEff : ℝ) (lam : ℝ) - 1)),
        pathCoverAt G (dEff : ℝ) (lam : ℝ) chs [1]
          (outBall G A (ch.pivot A) (dEff : ℝ) (iOut G A (ch.pivot A) (dEff : ℝ) (lam : ℝ)))]).length +
      pathCoverInterWorkAt G (dEff : ℝ) (lam : ℝ) chs [1]
        (outBall G A (ch.pivot A) (dEff : ℝ) (iOut G A (ch.pivot A) (dEff : ℝ) (lam : ℝ))) +
      pathCoverInterWorkAt G (dEff : ℝ) (lam : ℝ) chs [0]
        (A \ outBall G A (ch.pivot A) (dEff : ℝ) (iOut G A (ch.pivot A) (dEff : ℝ) (lam : ℝ) - 1)) at hI
  rw [hshiftP0, hshiftP1] at hP hI
  change pathCoverScanWorkAt G (dEff : ℝ) (lam : ℝ) chs [] A = _ at hS
  change pathCoverCallsAt G (dEff : ℝ) (lam : ℝ) chs [] A = _ at hC
  rw [pathCoverScanWorkAt_shift G _ _ chs [0], pathCoverScanWorkAt_shift G _ _ chs [1]] at hS
  rw [pathCoverInterWorkAt_shift G _ _ chs [0], pathCoverInterWorkAt_shift G _ _ chs [1]] at hI
  rw [pathCoverCallsAt_shift G _ _ chs [0], pathCoverCallsAt_shift G _ _ chs [1]] at hC
  have hS' : pathCoverScanWorkAt G (dEff : ℝ) (lam : ℝ) chs [] A =
      2 * G.degSum (outBall G A (ch.pivot A) (dEff : ℝ) (iOut G A (ch.pivot A) (dEff : ℝ) (lam : ℝ))) +
      G.degSum (outBall G A (ch.pivot A) (dEff : ℝ) (iOut G A (ch.pivot A) (dEff : ℝ) (lam : ℝ))) +
      pathCoverScanWorkAt G (dEff : ℝ) (lam : ℝ) chs1 []
        (outBall G A (ch.pivot A) (dEff : ℝ) (iOut G A (ch.pivot A) (dEff : ℝ) (lam : ℝ))) +
      pathCoverScanWorkAt G (dEff : ℝ) (lam : ℝ) chs0 []
        (A \ outBall G A (ch.pivot A) (dEff : ℝ) (iOut G A (ch.pivot A) (dEff : ℝ) (lam : ℝ) - 1)) := hS
  have hI' : pathCoverInterWorkAt G (dEff : ℝ) (lam : ℝ) chs [] A =
      (layeredInterEdges (G.induce A)
        [pathCoverAt G (dEff : ℝ) (lam : ℝ) chs0 []
          (A \ outBall G A (ch.pivot A) (dEff : ℝ) (iOut G A (ch.pivot A) (dEff : ℝ) (lam : ℝ) - 1)),
         pathCoverAt G (dEff : ℝ) (lam : ℝ) chs1 []
          (outBall G A (ch.pivot A) (dEff : ℝ) (iOut G A (ch.pivot A) (dEff : ℝ) (lam : ℝ)))]).length +
      pathCoverInterWorkAt G (dEff : ℝ) (lam : ℝ) chs1 []
        (outBall G A (ch.pivot A) (dEff : ℝ) (iOut G A (ch.pivot A) (dEff : ℝ) (lam : ℝ))) +
      pathCoverInterWorkAt G (dEff : ℝ) (lam : ℝ) chs0 []
        (A \ outBall G A (ch.pivot A) (dEff : ℝ) (iOut G A (ch.pivot A) (dEff : ℝ) (lam : ℝ) - 1)) := hI
  have hC' : pathCoverCallsAt G (dEff : ℝ) (lam : ℝ) chs [] A =
      1 + pathCoverCallsAt G (dEff : ℝ) (lam : ℝ) chs0 []
            (A \ outBall G A (ch.pivot A) (dEff : ℝ) (iOut G A (ch.pivot A) (dEff : ℝ) (lam : ℝ) - 1)) +
          pathCoverCallsAt G (dEff : ℝ) (lam : ℝ) chs1 []
            (outBall G A (ch.pivot A) (dEff : ℝ) (iOut G A (ch.pivot A) (dEff : ℝ) (lam : ℝ))) := hC
  refine ⟨hP, ?_, ?_, ?_, ?_⟩
  · rw [hP]; simp [layeredProj, layeredN]
  · rw [hP]; simp [layeredProj, Graph.m, layeredIntraEdges, List.range_succ]; omega
  · unfold pcTankCharge; rw [hS', hC']; ring
  · unfold pcRecCharge pathCoverWorkAt; rw [hS', hI', hC']; ring

theorem mul_le_mul_log {a b L : ℕ} (hL : 1 ≤ L) : a * b ≤ a * L * b := by
  calc a * b = a * 1 * b := by ring
    _ ≤ a * L * b := Nat.mul_le_mul_right b (Nat.mul_le_mul_left a hL)

theorem le_mul_log_S {c L S : ℕ} (hL : 1 ≤ L) (hS : 1 ≤ S) : c ≤ c * L * S := by
  calc c = c * 1 * 1 := by ring
    _ ≤ c * L * S := Nat.mul_le_mul (Nat.mul_le_mul_left c hL) hS

/-- Pure arena composition helper shared by Case 1 (forward) and Case 2 (backward outer):
given `P2` allocated first on `Bout`, detached on `ballList`, then `P1` allocated second on
`BoutBar = A \ BoutPrev`, proves the `interFwdEdges` permutation and final `ArenaSlice` for
`layeredProj (G.induce A) [P1, P2]`. -/
theorem layer2_swap_interFwd_and_slice {G Grev : Graph} (hGval : G.IsValid) (hGnn : G.IsNonneg)
    (hGrev : SameGraph Grev G.reverse)
    {A Bout BoutPrev : Finset ℕ} (hAsub : A ⊆ Finset.range G.n)
    (hBout_sub_A : Bout ⊆ A) (hBoutPrev_sub_Bout : BoutPrev ⊆ Bout)
    {ballList prevList : List ℕ}
    (hball_set : ballList.toFinset = Bout) (hprev_nd : prevList.Nodup) (hprev_set : prevList.toFinset = BoutPrev)
    {P1 P2 : RepProj}
    (hP1_inv : P1.IsValid (G.induce (A \ BoutPrev)) ∧ P1.ProjIn (A \ BoutPrev) ∧
      (∀ v, (P1.rep v).isSome ↔ v ∈ A \ BoutPrev))
    (hP2_inv : P2.IsValid (G.induce Bout) ∧ P2.ProjIn Bout ∧ (∀ v, (P2.rep v).isSome ↔ v ∈ Bout))
    {n0 : ℕ} {pis1 pis2 : List ℕ} {e1 e2 : List (ℕ × ℕ × ℕ)}
    {b0 b2 b1 : ℕ → List ℕ} {r0 r2 r1 : List ℕ} {σ1 σ2 : ℕ → ℕ}
    (_hbuck_nil0 : ∀ v ∈ A, b0 v = [])
    (hslice2 : ArenaSlice G Bout n0 pis2 e2 b0 b2 r0 r2 P2 σ2)
    (hslice1 : ArenaSlice G (A \ BoutPrev) (n0 + pis2.length) pis1 e1
      (fun v => if v ∈ ballList then [] else b2 v) b1 r2 r1 P1 σ1)
    (hdisj12 : ∀ u' < G.n, ∀ v ∈ ballList, ∀ z ∈ b1 u', z ∉ b2 v) :
    let σ := swapBij P1.graph.n P2.graph.n σ1 σ2
    let eInter := interFwdEdges Grev b1 A r1 prevList prevList.length
    let bEnd := fun v => if v ∈ ballList then b1 v ++ b2 v else b1 v
    (∀ a ∈ A, (b1 a).Nodup ∧
      ∀ z, z ∈ b1 a ↔ ∃ x < P1.graph.n, P1.proj x = a ∧ z = n0 + P2.graph.n + σ1 x) ∧
    (castEdges eInter).Perm
      (mapEdgeEnds (fun x => n0 + σ x) (layeredInterEdges (G.induce A) [P1, P2])) ∧
    ArenaSlice G A n0 (pis2 ++ pis1) (e2 ++ e1 ++ eInter) b0 bEnd r0 r1
      (layeredProj (G.induce A) [P1, P2]) σ := by
  set BoutBar := A \ BoutPrev
  set bucketsDet : ℕ → List ℕ := fun v => if v ∈ ballList then [] else b2 v
  have hBoutPrev_sub_A : BoutPrev ⊆ A := Finset.Subset.trans hBoutPrev_sub_Bout hBout_sub_A
  have hBoutBar_sub_A : BoutBar ⊆ A := Finset.sdiff_subset
  have hP1_validA : P1.IsValid (G.induce A) := RepProj.isValid_induce_mono hP1_inv.1 hBoutBar_sub_A
  have hP2_validA : P2.IsValid (G.induce A) := RepProj.isValid_induce_mono hP2_inv.1 hBout_sub_A
  rcases hslice2 with ⟨h2_n, h2_bij, h2_proj, h2_edges, h2_bin, h2_bout, h2_rlen, h2_rval⟩
  rcases hslice1 with ⟨h1_n, h1_bij, h1_proj, h1_edges, h1_bin, h1_bout, h1_rlen, h1_rval⟩
  have hA_sdiff_Bar : A \ BoutBar = BoutPrev := by
    dsimp only [BoutBar]; ext v; simp only [Finset.mem_sdiff]
    constructor
    · intro ⟨hvA, hnot⟩; by_contra hnp; exact hnot ⟨hvA, hnp⟩
    · intro hvp; exact ⟨hBoutPrev_sub_A hvp, fun h => h.2 hvp⟩
  have hbuck_b1 : ∀ a ∈ A, (b1 a).Nodup ∧
      ∀ z, z ∈ b1 a ↔ ∃ x < P1.graph.n, P1.proj x = a ∧ z = n0 + P2.graph.n + σ1 x := by
    intro a ha
    by_cases haB : a ∈ BoutBar
    · exact h2_n ▸ h1_bin a haB
    · have ha_prev : a ∈ BoutPrev := by rw [← hA_sdiff_Bar]; exact Finset.mem_sdiff.2 ⟨ha, haB⟩
      have ha_bout : a ∈ ballList := List.mem_toFinset.1 (hball_set ▸ hBoutPrev_sub_Bout ha_prev)
      have hb_nil : b1 a = [] := by rw [h1_bout a haB]; simp [bucketsDet, ha_bout]
      rw [hb_nil]
      refine ⟨List.nodup_nil, fun z => ?_⟩
      simp only [List.not_mem_nil, false_iff, not_exists, not_and]
      intro x hx hpx _
      exact haB (hpx ▸ hP1_inv.2.1 x hx)
  have hreps_r1 : ∀ v ∈ A \ BoutBar, ∀ y, P2.rep v = some y → r1.getD v 0 = n0 + σ2 y := by
    intro v hv y hy
    have hv_lt : v < G.n := Finset.mem_range.1 (hAsub (Finset.mem_sdiff.1 hv).1)
    have hv_notBar : v ∉ BoutBar := (Finset.mem_sdiff.1 hv).2
    have hP1_none : P1.rep v = none := by
      cases h : P1.rep v with
      | none => rfl
      | some x => exact absurd ((hP1_inv.2.2 v).1 (by simp [h])) hv_notBar
    have hr1_eq := h1_rval v hv_lt
    rw [hP1_none] at hr1_eq
    have hr2_eq := h2_rval v hv_lt
    rw [hy] at hr2_eq
    rw [hr1_eq, hr2_eq]
  have hinter_perm_rev :=
    interFwdEdges_perm_layer2 hGval hGnn hAsub hBoutBar_sub_A hP1_validA hP2_validA
      hP1_inv.2.1 hP1_inv.2.2
      (fun v hv => (hP2_inv.2.2 v).2 (hBoutPrev_sub_Bout (hA_sdiff_Bar ▸ hv)))
      h1_bij h2_bij hbuck_b1 hreps_r1 hprev_nd (by rw [hprev_set, hA_sdiff_Bar])
  have hinter_perm :
      (castEdges (interFwdEdges Grev b1 A r1 prevList prevList.length)).Perm
        (mapEdgeEnds (fun x => n0 + swapBij P1.graph.n P2.graph.n σ1 σ2 x)
          (layeredInterEdges (G.induce A) [P1, P2])) :=
    ((sameGraph_interFwdEdges_perm hGrev b1 A r1 prevList).map _).trans hinter_perm_rev
  refine ⟨hbuck_b1, hinter_perm, ?_⟩
  refine arenaSlice_layer2_swap hP1_validA hP2_validA
    h1_n h2_n h1_bij h2_bij h1_proj h2_proj
    (h2_n ▸ h1_edges) h2_edges hinter_perm ?_ ?_ h1_rlen ?_
  · intro v hv
    have h1 := hbuck_b1 v hv
    by_cases hvB : v ∈ ballList
    · simp only [hvB, ↓reduceIte]
      have hvBout : v ∈ Bout := hball_set ▸ List.mem_toFinset.2 hvB
      have h2 := h2_bin v hvBout
      refine ⟨List.nodup_append.2 ⟨h1.1, h2.1, fun z1 hz1 z2 hz2 heq =>
        hdisj12 v (Finset.mem_range.1 (hAsub hv)) v hvB z1 hz1 (heq ▸ hz2)⟩, fun z => ?_⟩
      rw [List.mem_append, h1.2 z, h2.2 z]
    · simp only [hvB, ↓reduceIte]
      have hv_notBout : v ∉ Bout := by rwa [← hball_set, List.mem_toFinset]
      refine ⟨h1.1, fun z => ?_⟩
      rw [h1.2 z]
      constructor
      · exact Or.inl
      · rintro (h | ⟨x, hx, hpx, _⟩)
        · exact h
        · exact absurd (hpx ▸ hP2_inv.2.1 x hx) hv_notBout
  · intro v hv
    have hv_notBout : v ∉ Bout := fun h => hv (hBout_sub_A h)
    have hv_notList : v ∉ ballList := fun h => hv_notBout (hball_set ▸ List.mem_toFinset.2 h)
    have hv_notBar : v ∉ BoutBar := fun h => hv (hBoutBar_sub_A h)
    simp only [hv_notList, ↓reduceIte]
    rw [h1_bout v hv_notBar]
    dsimp only [bucketsDet]
    simp only [hv_notList, ↓reduceIte]
    exact h2_bout v hv_notBout
  · intro v hv
    simp only [layeredRep]
    cases h1 : P1.rep v with
    | some x =>
      have hxlt : x < P1.graph.n := (hP1_inv.1.2.2 v x h1).1
      have hr1_eq := h1_rval v hv
      rw [h1] at hr1_eq
      simp only [swapBij, hxlt, ↓reduceIte, h2_n] at hr1_eq ⊢
      omega
    | none =>
      have hr1_eq := h1_rval v hv
      rw [h1] at hr1_eq
      have hr2_eq := h2_rval v hv
      cases h2 : P2.rep v with
      | some y =>
        rw [h2] at hr2_eq
        simp only [Option.map_some, swapBij, show ¬ (y + P1.graph.n < P1.graph.n) by omega,
          ↓reduceIte, Nat.add_sub_cancel]
        rw [hr1_eq, hr2_eq]
      | none =>
        rw [h2] at hr2_eq
        simp only [Option.map_none]
        rw [hr1_eq, hr2_eq]

/-! ## Stage 1: `pcReadOutSide` + `pcRunSmallChild` on `B^out` + `arenaDetach` -/

/-- Stage 1 of Case 1 (forward): reads `B^out`, `B^out_{i-1}`, cleans up Dijkstra states,
recurses on `B^out`, detaches `B^out`'s copy chains into `(savedH, savedH + nOut)`, and
returns `savedH`. -/
wram_def pcCase1FwdStage1 (readOutP smallP detachP : ℕ) (ctx, state, framePtr) {
  out4 := readOutP(ctx, state)
  bOut := mem[out4 + 0]
  nOut := mem[out4 + 1]
  x := smallP(ctx, state, framePtr, bOut, nOut)
  savedH := mem[state + 2]
  savedT := savedH + nOut
  mem[state + 2] := savedT + nOut
  headArr := mem[ctx + 21]
  tailArr := mem[ctx + 22]
  x := detachP(headArr, tailArr, bOut, nOut, savedH, savedT)
  return savedH
}

/-- Input for `pcCase1FwdStage1`. -/
structure Case1FwdS1In where
  recIn : PcRecIn
  u : ℕ
  gs1 : GrowSide
  gs2 : GrowSide
  b1 : ℕ

/-- Output witness for `pcCase1FwdStage1`. -/
structure Case1FwdS1Out (G : Graph) (dEff lam : ℕ) where
  ballList : List ℕ
  prevList : List ℕ
  out1 : PcRecOut G dEff lam

def pcCase1FwdStage1Spec (w K N : ℕ) : Spec Case1FwdS1In where
  pre := fun x args =>
    let r := x.recIn
    let bStop := r.lam + 9 * Nat.clog 2 r.G.n
    let Bout := outBall r.G r.A x.u (r.dEff : ℝ) (stopOut r.G r.A x.u r.dEff r.lam bStop)
    let BoutBar := r.A \ outBall r.G r.A x.u (r.dEff : ℝ) (stopOut r.G r.A x.u r.dEff r.lam bStop - 1)
    let Bin := inBall r.G r.A x.u (r.dEff : ℝ) (stopIn r.G r.A x.u r.dEff r.lam bStop)
    ⌜args = [r.c.ctx, r.state, r.framePtr] ∧
      PcRecPrePure w K r [r.c.ctx, r.state, r.ssBase, r.A.card, r.G.degSum r.A, r.framePtr] ∧
      r.A.card = N ∧ 2 ≤ r.A.card ∧ x.u ∈ r.A ∧
      GrowSideInv r.G (graphWAdj r.G) r.A x.u r.dEff r.lam bStop x.gs1 ∧
      GrowSideInv r.G.reverse (graphWAdj r.Grev) r.A x.u r.dEff r.lam bStop x.gs2 ∧
      x.gs1.done = true ∧
      r.G.degSum Bout ≤ r.G.degSum Bin ∧
      (r.G.degSum Bout : ℝ) < (1 - eps (r.lam : ℝ)) * (r.G.degSum r.A : ℝ) ∧
      (∀ chs1, pcRecCharge K r.G r.dEff r.lam chs1 Bout ≤ x.b1) ∧
      BoutBar.card < N⌝ *
      pcReadOnly r.c r.G r.Grev r.dEff r.lam *
      dijState r.c.st1 r.G.n (graphWAdj r.G) x.gs1.core *
      dijState r.c.st2 r.G.n (graphWAdj r.Grev) x.gs2.core *
      Assn.list r.c.md (growMeta x.gs1 ++ growMeta x.gs2) *
      Assn.list r.c.tmpMark (List.replicate r.G.n 0) *
      Assn.list r.c.tmpMark2 (List.replicate r.G.n 0) *
      Assn.list r.c.parOut (List.replicate r.G.n 0) *
      Assn.list r.c.parIn (List.replicate r.G.n 0) *
      pcArena r.c r.nCap r.mCap r.state r.pis0 r.nexts0 r.heads0 r.tails0 r.reps0 r.edges0 r.tankPtr0 *
      Assn.list r.framePtr (List.replicate (r.A.card * (3 * r.G.n)) 0) *
      Assn.list r.tankPtr0 (List.replicate r.tankRem0 0) *
      Assn.credits (x.b1 : ℤ)
  post := fun x args ret =>
    ⨆ (s1 : Case1FwdS1Out x.recIn.G x.recIn.dEff x.recIn.lam),
      let r := x.recIn
      let io := iOut r.G r.A x.u (r.dEff : ℝ) (r.lam : ℝ)
      let Bout := outBall r.G r.A x.u (r.dEff : ℝ) io
      let BoutPrev := outBall r.G r.A x.u (r.dEff : ℝ) (io - 1)
      let bOut := r.tankPtr0 + 4
      let bOutPrev := bOut + Bout.card
      let usedRO := 4 + 3 * Bout.card
      let savedH := r.tankPtr0 + usedRO + s1.out1.tankUsed
      let savedT := savedH + Bout.card
      let used1 := usedRO + s1.out1.tankUsed + 2 * Bout.card
      let headsDet := (List.range r.G.n).map fun v => if v ∈ s1.ballList then 0 else s1.out1.heads1.getD v 0
      let tailsDet := (List.range r.G.n).map fun v => if v ∈ s1.ballList then 0 else s1.out1.tails1.getD v 0
      let sHList := s1.ballList.map fun v => s1.out1.heads1.getD v 0
      let sTList := s1.ballList.map fun v => s1.out1.tails1.getD v 0
      let r1 : PcRecIn := {
        G := r.G, Grev := r.Grev, dEff := r.dEff, lam := r.lam,
        nCap := r.nCap, mCap := r.mCap, c := r.c, state := r.state,
        ssBase := r.framePtr, framePtr := r.framePtr + 3 * r.G.n,
        A := Bout, pis0 := r.pis0, nexts0 := r.nexts0, heads0 := r.heads0,
        tails0 := r.tails0, reps0 := r.reps0, buckets0 := r.buckets0,
        edges0 := r.edges0, tankPtr0 := r.tankPtr0 + usedRO,
        tankRem0 := r.tankRem0 - usedRO, budget := x.b1 }
      ⌜args = [r.c.ctx, r.state, r.framePtr] ∧ ret = savedH ∧
        s1.ballList.Nodup ∧ s1.ballList.toFinset = Bout ∧ s1.ballList.length = Bout.card ∧
        s1.prevList.Nodup ∧ s1.prevList.toFinset = BoutPrev ∧ s1.prevList.length = BoutPrev.card ∧
        PcRecPostPure K r1 [r.c.ctx, r.state, r1.ssBase, Bout.card, r.G.degSum Bout, r1.framePtr] 0 s1.out1 ∧
        used1 ≤ r.tankRem0⌝ *
      pcReadOnly r.c r.G r.Grev r.dEff r.lam *
      pcScratch r.c r.G.n *
      pcArena r.c r.nCap r.mCap r.state (r.pis0 ++ s1.out1.newPis) s1.out1.nexts1 headsDet tailsDet
        s1.out1.reps1 (r.edges0 ++ s1.out1.newEdges) (r.tankPtr0 + used1) *
      Assn.list r.framePtr (List.replicate (r.A.card * (3 * r.G.n)) 0) *
      Assn.list (r.tankPtr0 + used1) (List.replicate (r.tankRem0 - used1) 0) *
      Assn.list r.tankPtr0 [bOut, Bout.card, bOutPrev, BoutPrev.card] *
      Assn.list bOut s1.ballList *
      Assn.list bOutPrev s1.prevList *
      Assn.list savedH sHList *
      Assn.list savedT sTList *
      Assn.credits ((x.b1 - pcRecCharge K r.G r.dEff r.lam s1.out1.chs Bout : ℕ) : ℤ) *
      Assn.gc

private def pcArenaBody1F (c : PcCtx) (nCap mCap : ℕ)
    (pis nexts heads tails reps : List ℕ) (edges : List (ℕ × ℕ × ℕ)) : Assn :=
  Assn.list c.piArr (pis ++ List.replicate (nCap - pis.length) 0) *
  Assn.list c.nextArr nexts * Assn.list c.headArr heads *
  Assn.list c.tailArr tails * Assn.list c.repArr reps *
  Assn.list c.edgeU (edges.map (·.1) ++ List.replicate (mCap - edges.length) 0) *
  Assn.list c.edgeV (edges.map (·.2.1) ++ List.replicate (mCap - edges.length) 0) *
  Assn.list c.edgeW (edges.map (·.2.2) ++ List.replicate (mCap - edges.length) 0)

private theorem pcArena_eq_body1F (c : PcCtx) (nCap mCap state : ℕ)
    (pis nexts heads tails reps : List ℕ) (edges : List (ℕ × ℕ × ℕ)) (tankPtr : ℕ) :
    pcArena c nCap mCap state pis nexts heads tails reps edges tankPtr =
      pcArenaBody1F c nCap mCap pis nexts heads tails reps edges *
      Assn.list state [pis.length, edges.length, tankPtr] := rfl

private def pcArenaNoHT1F (c : PcCtx) (nCap mCap : ℕ)
    (pis nexts reps : List ℕ) (edges : List (ℕ × ℕ × ℕ)) : Assn :=
  Assn.list c.piArr (pis ++ List.replicate (nCap - pis.length) 0) *
  Assn.list c.nextArr nexts * Assn.list c.repArr reps *
  Assn.list c.edgeU (edges.map (·.1) ++ List.replicate (mCap - edges.length) 0) *
  Assn.list c.edgeV (edges.map (·.2.1) ++ List.replicate (mCap - edges.length) 0) *
  Assn.list c.edgeW (edges.map (·.2.2) ++ List.replicate (mCap - edges.length) 0)

private theorem pcArena_eq_noHT1F (c : PcCtx) (nCap mCap state : ℕ)
    (pis nexts heads tails reps : List ℕ) (edges : List (ℕ × ℕ × ℕ)) (tankPtr : ℕ) :
    pcArena c nCap mCap state pis nexts heads tails reps edges tankPtr =
      pcArenaNoHT1F c nCap mCap pis nexts reps edges *
      Assn.list c.headArr heads * Assn.list c.tailArr tails *
      Assn.list state [pis.length, edges.length, tankPtr] := by
  unfold pcArena pcArenaNoHT1F; ac_rfl

private def stmtTail : ℕ → Stmt → Stmt
  | 0, s => s
  | n + 1, .seq _ t => stmtTail n t
  | _, s => s

private theorem spec_withCost_post {α : Type*} (S : Spec α) (T : α → List ℕ → ℕ) :
    (S.withCost T).post = S.post := rfl

private theorem se_of_le {w : ℕ} {p : Program} {names names' : List String}
    {l l' : List ℕ} {c c' : ℤ} {Hs Hs' : List Assn} {s : Stmt} {Q : Outcome → Regs → Assn}
    (hl : argRegs l = argRegs l')
    (h : SE w p names' l' c' (Hs' ++ [Assn.gc]) s Q)
    (hle : $ c * Hs.prod ≤ $ c' * Hs'.prod * Assn.gc) :
    SE w p names l c Hs s Q :=
  h.tri.mono_pre fun ρ => by
    rw [hl]
    have hprod : (Hs' ++ [Assn.gc]).prod = Hs'.prod * Assn.gc := by simp [List.prod_append]
    rw [hprod]
    simpa [mul_assoc] using Assn.mul_le_mul_of_le le_rfl hle

attribute [local irreducible] wadjNat offsets targets wTargetsNat outAdj
  dijState sparseSet growMeta pcArenaBody1F pcArenaNoHT1F in
private theorem pcCase1FwdStage1_tail {w K N : ℕ} {p : Program}
    {readOutP smallP detachP Kdet : ℕ}
    (hdet : Meets w p detachP ((arenaDetachSpec w).withCost fun x _ =>
      Kdet * (x.2.2.2.length + 1)))
    (r : PcRecIn) (u b1 xVal : ℕ) (gs1 gs2 : GrowSide)
    (ballList prevList : List ℕ) (out1 : PcRecOut r.G r.dEff r.lam)
    (hAsub : r.A ⊆ Finset.range r.G.n)
    (huA : u ∈ r.A)
    (htank_lt : r.tankPtr0 + r.tankRem0 < 2 ^ w)
    (hball_nd : ballList.Nodup)
    (hball_set : ballList.toFinset = outBall r.G r.A u (r.dEff : ℝ) (iOut r.G r.A u (r.dEff : ℝ) (r.lam : ℝ)))
    (hball_len : ballList.length = (outBall r.G r.A u (r.dEff : ℝ) (iOut r.G r.A u (r.dEff : ℝ) (r.lam : ℝ))).card)
    (hprev_nd : prevList.Nodup)
    (hprev_set : prevList.toFinset = outBall r.G r.A u (r.dEff : ℝ) (iOut r.G r.A u (r.dEff : ℝ) (r.lam : ℝ) - 1))
    (hprev_len : prevList.length = (outBall r.G r.A u (r.dEff : ℝ) (iOut r.G r.A u (r.dEff : ℝ) (r.lam : ℝ) - 1)).card)
    (hout1_post : PcRecPostPure K {
        G := r.G, Grev := r.Grev, dEff := r.dEff, lam := r.lam,
        nCap := r.nCap, mCap := r.mCap, c := r.c, state := r.state,
        ssBase := r.framePtr, framePtr := r.framePtr + 3 * r.G.n,
        A := outBall r.G r.A u (r.dEff : ℝ) (iOut r.G r.A u (r.dEff : ℝ) (r.lam : ℝ)),
        pis0 := r.pis0, nexts0 := r.nexts0, heads0 := r.heads0,
        tails0 := r.tails0, reps0 := r.reps0, buckets0 := r.buckets0,
        edges0 := r.edges0,
        tankPtr0 := r.tankPtr0 + (4 + 3 * (outBall r.G r.A u (r.dEff : ℝ) (iOut r.G r.A u (r.dEff : ℝ) (r.lam : ℝ))).card),
        tankRem0 := r.tankRem0 - (4 + 3 * (outBall r.G r.A u (r.dEff : ℝ) (iOut r.G r.A u (r.dEff : ℝ) (r.lam : ℝ))).card),
        budget := b1 }
      [r.c.ctx, r.state, r.framePtr,
       (outBall r.G r.A u (r.dEff : ℝ) (iOut r.G r.A u (r.dEff : ℝ) (r.lam : ℝ))).card,
       r.G.degSum (outBall r.G r.A u (r.dEff : ℝ) (iOut r.G r.A u (r.dEff : ℝ) (r.lam : ℝ))),
       r.framePtr + 3 * r.G.n] 0 out1)
    (hused1_le : 4 + 3 * (outBall r.G r.A u (r.dEff : ℝ) (iOut r.G r.A u (r.dEff : ℝ) (r.lam : ℝ))).card +
      out1.tankUsed + 2 * (outBall r.G r.A u (r.dEff : ℝ) (iOut r.G r.A u (r.dEff : ℝ) (r.lam : ℝ))).card ≤ r.tankRem0) :
    let Bout := outBall r.G r.A u (r.dEff : ℝ) (iOut r.G r.A u (r.dEff : ℝ) (r.lam : ℝ))
    let BoutPrev := outBall r.G r.A u (r.dEff : ℝ) (iOut r.G r.A u (r.dEff : ℝ) (r.lam : ℝ) - 1)
    let usedRO := 4 + 3 * Bout.card
    let savedHPtr := r.tankPtr0 + usedRO + out1.tankUsed
    SE w p ["ctx", "state", "framePtr", "out4", "bOut", "nOut", "x", "savedH", "savedT", "headArr", "tailArr"]
      [r.c.ctx, r.state, r.framePtr, r.tankPtr0, r.tankPtr0 + 4, Bout.card, xVal, 0, 0, 0, 0]
      (((b1 - pcRecCharge K r.G r.dEff r.lam out1.chs Bout : ℕ) : ℤ) + (Kdet * (Bout.card + 1) + 60 : ℕ))
      ([pcReadOnly r.c r.G r.Grev r.dEff r.lam,
       pcScratch r.c r.G.n,
       pcArena r.c r.nCap r.mCap r.state (r.pis0 ++ out1.newPis) out1.nexts1 out1.heads1
         out1.tails1 out1.reps1 (r.edges0 ++ out1.newEdges) savedHPtr,
       Assn.list r.framePtr (List.replicate (r.A.card * (3 * r.G.n)) 0),
       Assn.list savedHPtr (List.replicate (r.tankRem0 - usedRO - out1.tankUsed) 0),
       Assn.list r.tankPtr0 [r.tankPtr0 + 4, Bout.card, r.tankPtr0 + 4 + Bout.card, BoutPrev.card],
       Assn.list (r.tankPtr0 + 4) ballList,
       Assn.list (r.tankPtr0 + 4 + Bout.card) prevList] ++ [Assn.gc])
      (stmtTail 4 (pcCase1FwdStage1 readOutP smallP detachP))
      (fun o _ => (pcCase1FwdStage1Spec w K N).post ⟨r, u, gs1, gs2, b1⟩ [r.c.ctx, r.state, r.framePtr] o.value) := by
  dsimp only [stmtTail, pcCase1FwdStage1]
  set io := iOut r.G r.A u (r.dEff : ℝ) (r.lam : ℝ)
  set Bout := outBall r.G r.A u (r.dEff : ℝ) io
  set BoutPrev := outBall r.G r.A u (r.dEff : ℝ) (io - 1)
  set usedRO := 4 + 3 * Bout.card
  set savedHPtr := r.tankPtr0 + usedRO + out1.tankUsed
  set used1 := usedRO + out1.tankUsed + 2 * Bout.card
  have hBout_sub_A : Bout ⊆ r.A := outBall_subset_of_mem huA
  have hBout_sub : Bout ⊆ Finset.range r.G.n := Finset.Subset.trans hBout_sub_A hAsub
  have hrem_det : 2 * Bout.card ≤ r.tankRem0 - usedRO - out1.tankUsed := by omega
  sep_apply list_replicate_zero_carve savedHPtr (2 * Bout.card)
    (r.tankRem0 - usedRO - out1.tankUsed) hrem_det
  have h2b : 2 * Bout.card = Bout.card + Bout.card := by omega
  sep_apply (congrArg (fun k => Assn.list savedHPtr (List.replicate k 0)) h2b)
  sep_apply list_replicate_split savedHPtr Bout.card Bout.card
  sep_apply pcArena_eq_noHT1F r.c r.nCap r.mCap r.state (r.pis0 ++ out1.newPis) out1.nexts1 out1.heads1
      out1.tails1 out1.reps1 (r.edges0 ++ out1.newEdges) savedHPtr
  sep_apply (show pcReadOnly r.c r.G r.Grev r.dEff r.lam =
    Assn.list r.c.ctx (r.c.toList r.G r.dEff r.lam) *
    wadjNat r.c.oG r.c.bG r.c.wtG r.G * wadjNat r.c.oRev r.c.bRev r.c.wtRev r.Grev from rfl)
  have hsavedH_lt : savedHPtr + Bout.card + Bout.card < 2 ^ w := by
    dsimp only [savedHPtr, usedRO] at *; omega
  sep_step
  have hsavedH_val : savedH = savedHPtr := by simpa using hsavedH
  subst hsavedH_val
  sep_step; sep_step; sep_step; sep_step
  have hheadArr_val : headArr = r.c.headArr := by simpa [PcCtx.toList] using hheadArr
  have htailArr_val : tailArr = r.c.tailArr := by simpa [PcCtx.toList] using htailArr
  subst hheadArr_val; subst htailArr_val
  have hball_lt : ∀ v ∈ ballList, v < r.G.n := fun v hv =>
    Finset.mem_range.1 (hBout_sub (by rw [← hball_set]; exact List.mem_toFinset.2 hv))
  have hout1_vb : ValidBuckets r.G.n out1.nexts1 out1.heads1 out1.tails1 out1.buckets1 :=
    hout1_post.2.2.2.2.1
  have hout1_hlen : out1.heads1.length = r.G.n := hout1_vb.1
  have hout1_tlen : out1.tails1.length = r.G.n := hout1_vb.2.1
  sep_step from (r.G.n, out1.heads1, out1.tails1, ballList)
  have hst2_eq : [(r.pis0 ++ out1.newPis).length, (r.edges0 ++ out1.newEdges).length, savedHPtr].set 2
      (savedHPtr + Bout.card + Bout.card) =
      [(r.pis0 ++ out1.newPis).length, (r.edges0 ++ out1.newEdges).length, r.tankPtr0 + used1] := by
    simp only [List.set, show savedHPtr + Bout.card + Bout.card = r.tankPtr0 + used1 by omega]
  sep_apply (congrArg (Assn.list r.state) hst2_eq)
  set headsDet := (List.range r.G.n).map fun v => if v ∈ ballList then 0 else out1.heads1.getD v 0
  set tailsDet := (List.range r.G.n).map fun v => if v ∈ ballList then 0 else out1.tails1.getD v 0
  sep_apply (pcArena_eq_noHT1F r.c r.nCap r.mCap r.state (r.pis0 ++ out1.newPis) out1.nexts1
    headsDet tailsDet out1.reps1 (r.edges0 ++ out1.newEdges) (r.tankPtr0 + used1)).symm
  sep_apply (show Assn.list r.c.ctx (r.c.toList r.G r.dEff r.lam) *
    wadjNat r.c.oG r.c.bG r.c.wtG r.G * wadjNat r.c.oRev r.c.bRev r.c.wtRev r.Grev =
    pcReadOnly r.c r.G r.Grev r.dEff r.lam from rfl)
  sep_apply (show Assn.list (savedHPtr + 2 * Bout.card)
      (List.replicate (r.tankRem0 - usedRO - out1.tankUsed - 2 * Bout.card) 0) =
    Assn.list (r.tankPtr0 + used1) (List.replicate (r.tankRem0 - used1) 0) by
      rw [show savedHPtr + 2 * Bout.card = r.tankPtr0 + used1 by omega,
        show r.tankRem0 - usedRO - out1.tankUsed - 2 * Bout.card = r.tankRem0 - used1 by omega])
  let s1Out : Case1FwdS1Out r.G r.dEff r.lam := ⟨ballList, prevList, out1⟩
  refine SE.ret (EvalsTo.reg _) rfl rfl ?_
  refine le_trans ?_ (Assn.mul_le_mul_of_le (Assn.le_iSup_of s1Out le_rfl) le_rfl)
  dsimp only [argRegs, List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.getD_some, Expr.size, s1Out]
  sep_entail
  · rw [show outBall r.G r.A u (r.dEff : ℝ) (iOut r.G r.A u (r.dEff : ℝ) (r.lam : ℝ)) = Bout from rfl, hball_len]
    clear * -; omega

attribute [local irreducible] wadjNat offsets targets wTargetsNat outAdj
  dijState sparseSet growMeta pcArenaBody1F pcArenaNoHT1F in
theorem pcCase1FwdStage1_meets {w K N : ℕ} {p : Program}
    {f readOutP smallP detachP Kro Ksm Kdet : ℕ}
    (hp : p.procs[f]? = some (pcCase1FwdStage1 readOutP smallP detachP))
    (hro : Meets w p readOutP ((pcReadOutSideSpec w).withCost fun x _ =>
      let Bout := outBall x.G x.A x.u (x.dEff : ℝ)
        (stopOut x.G x.A x.u x.dEff x.lam (x.lam + 9 * Nat.clog 2 x.G.n))
      Kro * (Bout.card + seenCard x.G.n x.gs1.core + seenCard x.G.n x.gs2.core + 1)))
    (hsm : Meets w p smallP ((pcRunSmallChildSpec w K N).withCost fun x _ =>
      Ksm * (x.sList.length + 1)))
    (hdet : Meets w p detachP ((arenaDetachSpec w).withCost fun x _ =>
      Kdet * (x.2.2.2.length + 1))) :
    Meets w p f ((pcCase1FwdStage1Spec w K N).withCost fun x _ =>
      let r := x.recIn
      let Bout := outBall r.G r.A x.u (r.dEff : ℝ)
        (stopOut r.G r.A x.u r.dEff r.lam (r.lam + 9 * Nat.clog 2 r.G.n))
      Kro * (Bout.card + seenCard r.G.n x.gs1.core + seenCard r.G.n x.gs2.core + 1) +
        (Ksm + Kdet) * (Bout.card + 1) + 150) := by
  sep_enter ⟨r, u, gs1, gs2, b1⟩ with hpre hcardN hcard2 huA hgs1 hgs2 hdone hfwd hcase1 hb1_all _
  rcases hpre with ⟨_, hctxV, hAsub, hnext_len, hrep_len, hvb0, hbuck_lt0, hbuck_nil0,
    _, hfp_lt, htank_lt, hboundAll⟩
  have hGval : r.G.IsValid := hctxV.1
  have hGnn : r.G.IsNonneg := hctxV.2.1
  have hlam1 : 1 ≤ r.lam := by have := hctxV.lam_ge_10000; omega
  have hlam_pos : (0 : ℝ) < (r.lam : ℝ) := hctxV.lam_pos_real
  have hd_nn : (0 : ℝ) ≤ (r.dEff : ℝ) := Nat.cast_nonneg r.dEff
  have hw1 : 1 < 2 ^ w := hctxV.2.2.2.2.2.2.2.2.1
  have hw6 : 6 < 2 ^ w := by have := hctxV.2.2.2.2.2.2.2.2.2.2.2.2.2.2; omega
  set bStop := r.lam + 9 * Nat.clog 2 r.G.n
  set io := iOut r.G r.A u (r.dEff : ℝ) (r.lam : ℝ)
  set ii := iIn r.G r.A u (r.dEff : ℝ) (r.lam : ℝ)
  have hstopO : stopOut r.G r.A u r.dEff r.lam (r.lam + 9 * Nat.clog 2 r.G.n) = io :=
    stopOut_eq_iOut hlam1
  have hstopI : stopIn r.G r.A u r.dEff r.lam (r.lam + 9 * Nat.clog 2 r.G.n) = ii :=
    stopIn_eq_iIn hlam1
  set Bout := outBall r.G r.A u (r.dEff : ℝ) io
  set BoutPrev := outBall r.G r.A u (r.dEff : ℝ) (io - 1)
  set BoutBar := r.A \ BoutPrev
  rw [hstopO, hstopI] at hfwd
  rw [hstopO] at hcase1 hb1_all
  change r.G.degSum Bout ≤ r.G.degSum (inBall r.G r.A u (r.dEff : ℝ) ii) at hfwd
  change (r.G.degSum Bout : ℝ) < (1 - eps (r.lam : ℝ)) * (r.G.degSum r.A : ℝ) at hcase1
  obtain ⟨chRoot, hpiv⟩ :
      ∃ ch : PathCoverChoices r.G (r.dEff : ℝ) (r.lam : ℝ), ch.pivot r.A = u :=
    ⟨mkRootChoice hGnn (r.dEff : ℝ) (r.lam : ℝ) r.A u huA,
     mkRootChoice_pivot hGnn (r.dEff : ℝ) (r.lam : ℝ) r.A u huA⟩
  let chsDummy : List ℕ → PathCoverChoices r.G (r.dEff : ℝ) (r.lam : ℝ) := fun _ => chRoot
  have hfwd_ch : r.G.degSum (outBall r.G r.A (chRoot.pivot r.A) (r.dEff : ℝ)
      (iOut r.G r.A (chRoot.pivot r.A) (r.dEff : ℝ) (r.lam : ℝ))) ≤
      r.G.degSum (inBall r.G r.A (chRoot.pivot r.A) (r.dEff : ℝ)
      (iIn r.G r.A (chRoot.pivot r.A) (r.dEff : ℝ) (r.lam : ℝ))) := by simpa [hpiv] using hfwd
  have hcase1_ch : (r.G.degSum (outBall r.G r.A (chRoot.pivot r.A) (r.dEff : ℝ)
      (iOut r.G r.A (chRoot.pivot r.A) (r.dEff : ℝ) (r.lam : ℝ))) : ℝ) <
      (1 - eps (r.lam : ℝ)) * (r.G.degSum r.A : ℝ) := by simpa [hpiv] using hcase1
  have hBout_eq : outBall r.G r.A u (r.dEff : ℝ) (iOut r.G r.A u (r.dEff : ℝ) (r.lam : ℝ)) = Bout := rfl
  have hBoutBar_eq : r.A \ outBall r.G r.A u (r.dEff : ℝ) (iOut r.G r.A u (r.dEff : ℝ) (r.lam : ℝ) - 1) = BoutBar := rfl
  have hBout_sub_A : Bout ⊆ r.A := outBall_subset_of_mem huA
  have hBout_sub : Bout ⊆ Finset.range r.G.n := Finset.Subset.trans hBout_sub_A hAsub
  have hBout_lt_A : Bout.card < r.A.card := card_outBall_lt_of_case1 hlam_pos huA hcase1
  have hBout_card_le : Bout.card ≤ r.G.degSum Bout + 1 := card_outBall_le_degSum_add_one hGval
  have hcombDummy := case1Fwd_combine_eqs (K := K) hlam_pos hAsub hcard2 chRoot chsDummy chsDummy
    hfwd_ch hcase1_ch
  simp only [hpiv, hBout_eq, hBoutBar_eq] at hcombDummy
  have hboundDummy := hboundAll (combineChoices chRoot chsDummy chsDummy)
  have hrem_ro : 4 + 3 * Bout.card ≤ r.tankRem0 := by
    have ht1 := hboundDummy.2.2.1; rw [hcombDummy.2.2.2.1] at ht1; omega
  have hrem_ro' : 4 + 3 * (outBall r.G r.A u (r.dEff : ℝ)
      (stopOut r.G r.A u r.dEff r.lam (r.lam + 9 * Nat.clog 2 r.G.n))).card ≤ r.tankRem0 := by
    rw [hstopO]; exact hrem_ro
  -- 1. Call `readOutP(ctx, state)`
  sep_apply pcArena_eq_body1F r.c r.nCap r.mCap r.state r.pis0 r.nexts0 r.heads0 r.tails0 r.reps0
    r.edges0 r.tankPtr0
  let roIn : ReadSideIn := ⟨r.G, r.Grev, r.dEff, r.lam, r.nCap, r.mCap, r.c, r.state, r.A, u,
    gs1, gs2, r.pis0.length, r.edges0.length, r.tankPtr0, r.tankRem0⟩
  sep_step from roIn
  sep_apply (show Assn.list r.c.st1 (List.replicate (dijStateSize r.G.n) 0) *
    Assn.list r.c.st2 (List.replicate (dijStateSize r.G.n) 0) *
    Assn.list r.c.md (List.replicate 6 0) *
    Assn.list r.c.tmpMark (List.replicate r.G.n 0) *
    Assn.list r.c.tmpMark2 (List.replicate r.G.n 0) *
    Assn.list r.c.parOut (List.replicate r.G.n 0) *
    Assn.list r.c.parIn (List.replicate r.G.n 0) = pcScratch r.c r.G.n from rfl)
  set usedRO := 4 + 3 * Bout.card
  sep_apply (show Assn.list roIn.tankPtr [roIn.tankPtr + 4,
      (outBall roIn.G roIn.A roIn.u (roIn.dEff : ℝ)
        (stopOut roIn.G roIn.A roIn.u roIn.dEff roIn.lam (roIn.lam + 9 * Nat.clog 2 roIn.G.n))).card,
      roIn.tankPtr + 4 + (outBall roIn.G roIn.A roIn.u (roIn.dEff : ℝ)
        (stopOut roIn.G roIn.A roIn.u roIn.dEff roIn.lam (roIn.lam + 9 * Nat.clog 2 roIn.G.n))).card,
      (outBall roIn.G roIn.A roIn.u (roIn.dEff : ℝ)
        (stopOut roIn.G roIn.A roIn.u roIn.dEff roIn.lam (roIn.lam + 9 * Nat.clog 2 roIn.G.n) - 1)).card] =
    Assn.list r.tankPtr0 [r.tankPtr0 + 4, Bout.card, r.tankPtr0 + 4 + Bout.card, BoutPrev.card] by
      dsimp only [roIn]; rw [hstopO])
  sep_apply (show Assn.list (roIn.tankPtr + 4 + (outBall roIn.G roIn.A roIn.u (roIn.dEff : ℝ)
      (stopOut roIn.G roIn.A roIn.u roIn.dEff roIn.lam (roIn.lam + 9 * Nat.clog 2 roIn.G.n))).card) res.prevList =
    Assn.list (r.tankPtr0 + 4 + Bout.card) res.prevList by dsimp only [roIn]; rw [hstopO])
  sep_apply (show Assn.list (roIn.tankPtr + (4 + 3 * (outBall roIn.G roIn.A roIn.u (roIn.dEff : ℝ)
      (stopOut roIn.G roIn.A roIn.u roIn.dEff roIn.lam (roIn.lam + 9 * Nat.clog 2 roIn.G.n))).card))
      (List.replicate (roIn.tankRem - (4 + 3 * (outBall roIn.G roIn.A roIn.u (roIn.dEff : ℝ)
        (stopOut roIn.G roIn.A roIn.u roIn.dEff roIn.lam (roIn.lam + 9 * Nat.clog 2 roIn.G.n))).card)) 0) =
    Assn.list (r.tankPtr0 + usedRO) (List.replicate (r.tankRem0 - usedRO) 0) by
      dsimp only [roIn, usedRO]; rw [hstopO])
  sep_apply (show Assn.list r.state [roIn.curN, roIn.curM, roIn.tankPtr + (4 + 3 * (outBall roIn.G roIn.A roIn.u (roIn.dEff : ℝ)
      (stopOut roIn.G roIn.A roIn.u roIn.dEff roIn.lam (roIn.lam + 9 * Nat.clog 2 roIn.G.n))).card)] =
    Assn.list r.state [r.pis0.length, r.edges0.length, r.tankPtr0 + usedRO] by
      dsimp only [roIn, usedRO]; rw [hstopO])
  sep_apply (pcArena_eq_body1F r.c r.nCap r.mCap r.state r.pis0 r.nexts0 r.heads0 r.tails0 r.reps0
    r.edges0 (r.tankPtr0 + usedRO)).symm
  have hres_post : GrowReadPost r.G r.A u r.dEff r.lam bStop gs1
      res.ballList res.prevList res.parList res.prevLen := by assumption
  rcases hres_post with ⟨_, hball_nd, hball_set0, hball_len0, hprev_nd, hprev_set0, hprev_len1, hprev_len2, _⟩
  have hball_set : res.ballList.toFinset = Bout := by rwa [show stopOut r.G r.A u r.dEff r.lam bStop = io from hstopO] at hball_set0
  have hball_len : res.ballList.length = Bout.card := by rwa [show stopOut r.G r.A u r.dEff r.lam bStop = io from hstopO] at hball_len0
  have hprev_set : res.prevList.toFinset = BoutPrev := by rwa [show stopOut r.G r.A u r.dEff r.lam bStop = io from hstopO] at hprev_set0
  have hprev_len : res.prevList.length = BoutPrev.card := by
    rw [hprev_len1, hprev_len2, show stopOut r.G r.A u r.dEff r.lam bStop = io from hstopO]
  sep_step; sep_step
  have hbOut_val : bOut = r.tankPtr0 + 4 := by simpa [roIn] using hbOut
  have hnOut_val : nOut = Bout.card := by simpa [roIn, hstopO] using hnOut
  subst hbOut_val; subst hnOut_val
  -- 2. Call `smallP(ctx, state, framePtr, bOut, nOut)`
  have hfp_carve_sm : (Bout.card + 1) * (3 * r.G.n) ≤ r.A.card * (3 * r.G.n) :=
    Nat.mul_le_mul_right _ (by omega)
  sep_apply list_replicate_zero_carve r.framePtr ((Bout.card + 1) * (3 * r.G.n))
    (r.A.card * (3 * r.G.n)) hfp_carve_sm
  let r1 : PcRecIn := {
    G := r.G, Grev := r.Grev, dEff := r.dEff, lam := r.lam,
    nCap := r.nCap, mCap := r.mCap, c := r.c, state := r.state,
    ssBase := r.framePtr, framePtr := r.framePtr + 3 * r.G.n,
    A := Bout, pis0 := r.pis0, nexts0 := r.nexts0, heads0 := r.heads0,
    tails0 := r.tails0, reps0 := r.reps0, buckets0 := r.buckets0,
    edges0 := r.edges0, tankPtr0 := r.tankPtr0 + usedRO,
    tankRem0 := r.tankRem0 - usedRO, budget := b1
  }
  have hr1_pre : PcRecPrePure w K r1
      [r.c.ctx, r.state, r1.ssBase, r1.A.card, r.G.degSum r1.A, r1.framePtr] := by
    refine ⟨rfl, hctxV, hBout_sub, hnext_len, hrep_len, hvb0, hbuck_lt0,
      fun v hv => hbuck_nil0 v (hBout_sub_A hv), ?_, ?_, by dsimp only [r1]; omega, ?_⟩
    · dsimp only [r1]
      have : 1 * (3 * r.G.n) ≤ r.A.card * (3 * r.G.n) := Nat.mul_le_mul_right _ (by omega)
      omega
    · dsimp only [r1]
      have : 3 * r.G.n + Bout.card * (3 * r.G.n) = (Bout.card + 1) * (3 * r.G.n) := by ring
      omega
    · intro chs1
      have hcomb1 := case1Fwd_combine_eqs (K := K) hlam_pos hAsub hcard2 chRoot chsDummy chs1
        hfwd_ch hcase1_ch
      simp only [hpiv, hBout_eq, hBoutBar_eq] at hcomb1
      have hb := hboundAll (combineChoices chRoot chsDummy chs1)
      refine ⟨?_, ?_, ?_, hb1_all chs1⟩
      · have := hb.1; rw [hcomb1.2.1] at this; dsimp only [r1]; omega
      · have := hb.2.1; rw [hcomb1.2.2.1] at this; dsimp only [r1]; omega
      · have := hb.2.2.1; rw [hcomb1.2.2.2.1] at this; dsimp only [r1]; omega
  have hsm_len : Bout.card = res.ballList.length := hball_len.symm
  let smIn : SmallChildIn := ⟨r1, r.framePtr, res.ballList⟩
  sep_step from smIn
  rename PcRecOut _ _ _ => out1
  have hout1_post : PcRecPostPure K r1
      [r.c.ctx, r.state, r1.ssBase, Bout.card, r.G.degSum Bout, r1.framePtr] 0 out1 := by assumption
  sep_apply (list_replicate_zero_carve r.framePtr ((Bout.card + 1) * (3 * r.G.n))
    (r.A.card * (3 * r.G.n)) hfp_carve_sm).symm
  -- 3. Hand off `detachP` + return to `pcCase1FwdStage1_tail`
  have hcomb1d := case1Fwd_combine_eqs (K := K) hlam_pos hAsub hcard2 chRoot chsDummy out1.chs
    hfwd_ch hcase1_ch
  simp only [hpiv, hBout_eq, hBoutBar_eq] at hcomb1d
  have hbound1d := hboundAll (combineChoices chRoot chsDummy out1.chs)
  have hout1_tank : out1.tankUsed ≤ pcTankCharge r.G r.dEff r.lam out1.chs Bout :=
    hout1_post.2.2.2.2.2.2.2
  have hused1_le : usedRO + out1.tankUsed + 2 * Bout.card ≤ r.tankRem0 := by
    have ht := hbound1d.2.2.1; rw [hcomb1d.2.2.2.1] at ht; omega
  rw [spec_withCost_post]
  refine se_of_le (by rfl)
    (pcCase1FwdStage1_tail (N := N) (readOutP := readOutP) (smallP := smallP) hdet
      r u b1 0 gs1 gs2 res.ballList res.prevList out1 hAsub huA htank_lt
      hball_nd hball_set hball_len hprev_nd hprev_set hprev_len hout1_post hused1_le) ?_
  dsimp only [roIn, smIn, r1]
  sep_entail
  · have hsum : (Ksm + Kdet) * (Bout.card + 1) = Ksm * (Bout.card + 1) + Kdet * (Bout.card + 1) :=
      Nat.add_mul ..
    have hstopO' : outBall r.G r.A u (r.dEff : ℝ)
        (stopOut r.G r.A u r.dEff r.lam (r.lam + 9 * Nat.clog 2 r.G.n)) = Bout := by
      dsimp only [Bout]; rw [hstopO]
    rw [hstopO', hBout_eq, hball_len]
    clear * - hsum
    omega

/-! ## Stage 2: `pcRunLargeChild` on `A \ B^out_{i-1}` + `addInterFwd` + `arenaMerge` -/

/-- Stage 2 of Case 1 (forward): reads `[bOut, nOut, bOutPrev, lenOutPrev]` from `out4`,
recurses on `A \ B^out_{i-1}` via `largeP`, emits inter-layer edges via `interFwdP`,
and merges `B^out`'s saved chains back via `mergeP`. -/
wram_def pcCase1FwdStage2 (largeP interFwdP mergeP : ℕ)
    (ctx, state, ssBase, lenA, degA, framePtr, out4, savedH) {
  bOut := mem[out4 + 0]
  nOut := mem[out4 + 1]
  bOutPrev := mem[out4 + 2]
  lenOutPrev := mem[out4 + 3]
  savedT := savedH + nOut
  x := largeP(ctx, state, ssBase, lenA, degA, framePtr, bOutPrev, lenOutPrev)
  oRev := mem[ctx + 3]
  bRev := mem[ctx + 4]
  wtRev := mem[ctx + 5]
  nextArr := mem[ctx + 20]
  headArr := mem[ctx + 21]
  tailArr := mem[ctx + 22]
  repArr := mem[ctx + 23]
  edgeU := mem[ctx + 24]
  edgeV := mem[ctx + 25]
  edgeW := mem[ctx + 26]
  x := interFwdP(oRev, bRev, wtRev, nextArr, headArr, ssBase, repArr, edgeU, edgeV, edgeW, state, bOutPrev, lenOutPrev)
  x := mergeP(nextArr, headArr, tailArr, bOut, nOut, savedH, savedT)
  return 0
}

/-- Input for `pcCase1FwdStage2`. -/
structure Case1FwdS2In where
  recIn : PcRecIn
  u : ℕ
  b1 : ℕ
  s1 : Case1FwdS1Out recIn.G recIn.dEff recIn.lam
  preCost2 : ℕ

def pcCase1FwdStage2Spec (w K Kpre2 N : ℕ) : Spec Case1FwdS2In where
  pre := fun x args =>
    let r := x.recIn
    let io := iOut r.G r.A x.u (r.dEff : ℝ) (r.lam : ℝ)
    let ii := iIn r.G r.A x.u (r.dEff : ℝ) (r.lam : ℝ)
    let Bout := outBall r.G r.A x.u (r.dEff : ℝ) io
    let BoutPrev := outBall r.G r.A x.u (r.dEff : ℝ) (io - 1)
    let Bin := inBall r.G r.A x.u (r.dEff : ℝ) ii
    let bOut := r.tankPtr0 + 4
    let bOutPrev := bOut + Bout.card
    let usedRO := 4 + 3 * Bout.card
    let savedH := r.tankPtr0 + usedRO + x.s1.out1.tankUsed
    let savedT := savedH + Bout.card
    let used1 := usedRO + x.s1.out1.tankUsed + 2 * Bout.card
    let headsDet := (List.range r.G.n).map fun v => if v ∈ x.s1.ballList then 0 else x.s1.out1.heads1.getD v 0
    let tailsDet := (List.range r.G.n).map fun v => if v ∈ x.s1.ballList then 0 else x.s1.out1.tails1.getD v 0
    let sHList := x.s1.ballList.map fun v => x.s1.out1.heads1.getD v 0
    let sTList := x.s1.ballList.map fun v => x.s1.out1.tails1.getD v 0
    let r1 : PcRecIn := {
      G := r.G, Grev := r.Grev, dEff := r.dEff, lam := r.lam,
      nCap := r.nCap, mCap := r.mCap, c := r.c, state := r.state,
      ssBase := r.framePtr, framePtr := r.framePtr + 3 * r.G.n,
      A := Bout, pis0 := r.pis0, nexts0 := r.nexts0, heads0 := r.heads0,
      tails0 := r.tails0, reps0 := r.reps0, buckets0 := r.buckets0,
      edges0 := r.edges0, tankPtr0 := r.tankPtr0 + usedRO,
      tankRem0 := r.tankRem0 - usedRO, budget := x.b1 }
    ⌜args = [r.c.ctx, r.state, r.ssBase, r.A.card, r.G.degSum r.A, r.framePtr, r.tankPtr0, savedH] ∧
      PcRecPrePure w K r [r.c.ctx, r.state, r.ssBase, r.A.card, r.G.degSum r.A, r.framePtr] ∧
      r.A.card = N ∧ 2 ≤ r.A.card ∧ x.u ∈ r.A ∧
      r.G.degSum Bout ≤ r.G.degSum Bin ∧
      (r.G.degSum Bout : ℝ) < (1 - eps (r.lam : ℝ)) * (r.G.degSum r.A : ℝ) ∧
      x.s1.ballList.Nodup ∧ x.s1.ballList.toFinset = Bout ∧ x.s1.ballList.length = Bout.card ∧
      x.s1.prevList.Nodup ∧ x.s1.prevList.toFinset = BoutPrev ∧ x.s1.prevList.length = BoutPrev.card ∧
      PcRecPostPure K r1 [r.c.ctx, r.state, r1.ssBase, Bout.card, r.G.degSum Bout, r1.framePtr] 0 x.s1.out1 ∧
      used1 ≤ r.tankRem0 ∧
      x.preCost2 ≤ Kpre2 * (Nat.log 2 r.G.n + 1) * (3 * r.G.degSum Bout + 1)⌝ *
      pcReadOnly r.c r.G r.Grev r.dEff r.lam *
      pcScratch r.c r.G.n *
      pcArena r.c r.nCap r.mCap r.state (r.pis0 ++ x.s1.out1.newPis) x.s1.out1.nexts1 headsDet tailsDet
        x.s1.out1.reps1 (r.edges0 ++ x.s1.out1.newEdges) (r.tankPtr0 + used1) *
      sparseSet r.ssBase r.G.n r.A *
      Assn.list r.framePtr (List.replicate (r.A.card * (3 * r.G.n)) 0) *
      Assn.list (r.tankPtr0 + used1) (List.replicate (r.tankRem0 - used1) 0) *
      Assn.list r.tankPtr0 [bOut, Bout.card, bOutPrev, BoutPrev.card] *
      Assn.list bOut x.s1.ballList *
      Assn.list bOutPrev x.s1.prevList *
      Assn.list savedH sHList *
      Assn.list savedT sTList *
      Assn.credits ((r.budget - x.preCost2 - pcRecCharge K r.G r.dEff r.lam x.s1.out1.chs Bout : ℕ) : ℤ)
  post := fun x args ret =>
    ⨆ (out : PcRecOut x.recIn.G x.recIn.dEff x.recIn.lam),
      let r := x.recIn
      let Bout := outBall r.G r.A x.u (r.dEff : ℝ) (iOut r.G r.A x.u (r.dEff : ℝ) (r.lam : ℝ))
      let usedRO := 4 + 3 * Bout.card
      let savedH := r.tankPtr0 + usedRO + x.s1.out1.tankUsed
      ⌜args = [r.c.ctx, r.state, r.ssBase, r.A.card, r.G.degSum r.A, r.framePtr, r.tankPtr0, savedH] ∧
        PcRecPostPure K r [r.c.ctx, r.state, r.ssBase, r.A.card, r.G.degSum r.A, r.framePtr] ret out⌝ *
      pcReadOnly r.c r.G r.Grev r.dEff r.lam *
      pcScratch r.c r.G.n *
      pcArena r.c r.nCap r.mCap r.state (r.pis0 ++ out.newPis) out.nexts1 out.heads1 out.tails1
        out.reps1 (r.edges0 ++ out.newEdges) (r.tankPtr0 + out.tankUsed) *
      sparseSet r.ssBase r.G.n r.A *
      Assn.list r.framePtr (List.replicate (r.A.card * (3 * r.G.n)) 0) *
      Assn.list (r.tankPtr0 + out.tankUsed) (List.replicate (r.tankRem0 - out.tankUsed) 0) *
      Assn.credits ((r.budget - pcRecCharge K r.G r.dEff r.lam out.chs r.A : ℕ) : ℤ) *
      Assn.gc

private theorem case1FwdStage2_credit_nat
    {K Kpre2 Klg Kif Kmrg logN degB cardB cardP revD nI preCost2 : ℕ}
    (hK : Kpre2 + 2 * Klg + 2 * Kif + 2 * Kmrg + 200 ≤ K)
    (hlogN : 1 ≤ logN)
    (hcardB : cardB ≤ degB + 1)
    (hcardP : cardP ≤ cardB)
    (hrevD : revD ≤ degB)
    (hpre : preCost2 ≤ Kpre2 * logN * (3 * degB + 1)) :
    preCost2 + Klg * (cardP + 1) + Kif * (cardP + revD + nI + 1) +
      Kmrg * (cardB + 1) + 200 ≤ K * logN * (3 * degB + nI + 1) := by
  set S0 := 3 * degB + 1
  set SAll := 3 * degB + nI + 1
  have hSAll : 1 ≤ SAll := by omega
  have hS0_le : S0 ≤ SAll := by omega
  have hcLG : Klg * (cardP + 1) ≤ 2 * Klg * SAll := by
    have : cardP + 1 ≤ 2 * SAll := by omega
    calc Klg * (cardP + 1) ≤ Klg * (2 * SAll) := Nat.mul_le_mul_left _ this
      _ = 2 * Klg * SAll := by ring
  have hcIF : Kif * (cardP + revD + nI + 1) ≤ 2 * Kif * SAll := by
    have : cardP + revD + nI + 1 ≤ 2 * SAll := by omega
    calc Kif * (cardP + revD + nI + 1) ≤ Kif * (2 * SAll) := Nat.mul_le_mul_left _ this
      _ = 2 * Kif * SAll := by ring
  have hcMRG : Kmrg * (cardB + 1) ≤ 2 * Kmrg * SAll := by
    have : cardB + 1 ≤ 2 * SAll := by omega
    calc Kmrg * (cardB + 1) ≤ Kmrg * (2 * SAll) := Nat.mul_le_mul_left _ this
      _ = 2 * Kmrg * SAll := by ring
  have hmulK : (Kpre2 + 2 * Klg + 2 * Kif + 2 * Kmrg + 200) * logN * SAll ≤ K * logN * SAll :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hK)
  have h200 : 200 ≤ 200 * logN * SAll := le_mul_log_S hlogN hSAll
  have hpre1 : preCost2 ≤ Kpre2 * logN * SAll :=
    le_trans hpre (Nat.mul_le_mul_left _ hS0_le)
  have hlg1 : Klg * (cardP + 1) ≤ 2 * Klg * logN * SAll := le_trans hcLG (mul_le_mul_log hlogN)
  have hif1 : Kif * (cardP + revD + nI + 1) ≤ 2 * Kif * logN * SAll := le_trans hcIF (mul_le_mul_log hlogN)
  have hmrg1 : Kmrg * (cardB + 1) ≤ 2 * Kmrg * logN * SAll := le_trans hcMRG (mul_le_mul_log hlogN)
  have hexp : (Kpre2 + 2 * Klg + 2 * Kif + 2 * Kmrg + 200) * logN * SAll =
      Kpre2 * logN * SAll + 2 * Klg * logN * SAll + 2 * Kif * logN * SAll +
      2 * Kmrg * logN * SAll + 200 * logN * SAll := by ring
  omega

attribute [local irreducible] wadjNat offsets targets wTargetsNat outAdj
  dijState pcScratch growMeta pcArenaBody1F in
private theorem pcCase1FwdStage2_tail {w K Kpre2 N : ℕ} {p : Program}
    {largeP interFwdP mergeP Kif Kmrg : ℕ}
    (hif : Meets w p interFwdP ((addInterFwdSpec w).withCost fun x _ =>
      let Grev := x.1
      let buckets := x.2.2.2.2.2.2.2.1
      let A := x.2.2.2.2.2.2.2.2.1
      let reps := x.2.2.2.2.2.2.1
      let prevs := x.2.2.2.2.2.2.2.2.2.2.2.2
      Kif * (prevs.length + revDegPrefix Grev prevs prevs.length +
        (interFwdEdges Grev buckets A reps prevs prevs.length).length + 1)))
    (hmrg : Meets w p mergeP ((arenaMergeSpec w).withCost fun x _ =>
      Kmrg * (x.2.2.2.2.2.1.length + 1)))
    (r : PcRecIn) (u b1 preCost2 xVal : ℕ)
    (s1 : Case1FwdS1Out r.G r.dEff r.lam) (out0 : PcRecOut r.G r.dEff r.lam)
    (chRoot : PathCoverChoices r.G (r.dEff : ℝ) (r.lam : ℝ))
    (cTail : ℤ)
    (hctxV : PcCtxValid w r.G r.Grev r.dEff r.lam r.nCap r.mCap r.c)
    (hAsub : r.A ⊆ Finset.range r.G.n)
    (hcard2 : 2 ≤ r.A.card)
    (huA : u ∈ r.A)
    (hpiv : chRoot.pivot r.A = u)
    (hfwd : r.G.degSum (outBall r.G r.A u (r.dEff : ℝ) (iOut r.G r.A u (r.dEff : ℝ) (r.lam : ℝ))) ≤
      r.G.degSum (inBall r.G r.A u (r.dEff : ℝ) (iIn r.G r.A u (r.dEff : ℝ) (r.lam : ℝ))))
    (hcase1 : (r.G.degSum (outBall r.G r.A u (r.dEff : ℝ) (iOut r.G r.A u (r.dEff : ℝ) (r.lam : ℝ))) : ℝ) <
      (1 - eps (r.lam : ℝ)) * (r.G.degSum r.A : ℝ))
    (hbuck_nil0 : ∀ v ∈ r.A, r.buckets0 v = [])
    (hboundAll : ∀ chs, r.pis0.length + (pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) chs [] r.A).graph.n ≤ r.nCap ∧
      r.edges0.length + (pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) chs [] r.A).graph.m ≤ r.mCap ∧
      pcTankCharge r.G r.dEff r.lam chs r.A ≤ r.tankRem0 ∧
      pcRecCharge K r.G r.dEff r.lam chs r.A ≤ r.budget)
    (hball_nd : s1.ballList.Nodup)
    (hball_set : s1.ballList.toFinset = outBall r.G r.A u (r.dEff : ℝ) (iOut r.G r.A u (r.dEff : ℝ) (r.lam : ℝ)))
    (hball_len : s1.ballList.length = (outBall r.G r.A u (r.dEff : ℝ) (iOut r.G r.A u (r.dEff : ℝ) (r.lam : ℝ))).card)
    (hprev_nd : s1.prevList.Nodup)
    (hprev_set : s1.prevList.toFinset = outBall r.G r.A u (r.dEff : ℝ) (iOut r.G r.A u (r.dEff : ℝ) (r.lam : ℝ) - 1))
    (hprev_len : s1.prevList.length = (outBall r.G r.A u (r.dEff : ℝ) (iOut r.G r.A u (r.dEff : ℝ) (r.lam : ℝ) - 1)).card)
    (hout1_post : PcRecPostPure K {
        G := r.G, Grev := r.Grev, dEff := r.dEff, lam := r.lam,
        nCap := r.nCap, mCap := r.mCap, c := r.c, state := r.state,
        ssBase := r.framePtr, framePtr := r.framePtr + 3 * r.G.n,
        A := outBall r.G r.A u (r.dEff : ℝ) (iOut r.G r.A u (r.dEff : ℝ) (r.lam : ℝ)),
        pis0 := r.pis0, nexts0 := r.nexts0, heads0 := r.heads0,
        tails0 := r.tails0, reps0 := r.reps0, buckets0 := r.buckets0,
        edges0 := r.edges0,
        tankPtr0 := r.tankPtr0 + (4 + 3 * (outBall r.G r.A u (r.dEff : ℝ) (iOut r.G r.A u (r.dEff : ℝ) (r.lam : ℝ))).card),
        tankRem0 := r.tankRem0 - (4 + 3 * (outBall r.G r.A u (r.dEff : ℝ) (iOut r.G r.A u (r.dEff : ℝ) (r.lam : ℝ))).card),
        budget := b1 }
      [r.c.ctx, r.state, r.framePtr,
       (outBall r.G r.A u (r.dEff : ℝ) (iOut r.G r.A u (r.dEff : ℝ) (r.lam : ℝ))).card,
       r.G.degSum (outBall r.G r.A u (r.dEff : ℝ) (iOut r.G r.A u (r.dEff : ℝ) (r.lam : ℝ))),
       r.framePtr + 3 * r.G.n] 0 s1.out1)
    (b0 : ℕ)
    (hout0_post : PcRecPostPure K {
        G := r.G, Grev := r.Grev, dEff := r.dEff, lam := r.lam,
        nCap := r.nCap, mCap := r.mCap, c := r.c, state := r.state,
        ssBase := r.ssBase, framePtr := r.framePtr,
        A := r.A \ outBall r.G r.A u (r.dEff : ℝ) (iOut r.G r.A u (r.dEff : ℝ) (r.lam : ℝ) - 1),
        pis0 := r.pis0 ++ s1.out1.newPis, nexts0 := s1.out1.nexts1,
        heads0 := (List.range r.G.n).map fun v => if v ∈ s1.ballList then 0 else s1.out1.heads1.getD v 0,
        tails0 := (List.range r.G.n).map fun v => if v ∈ s1.ballList then 0 else s1.out1.tails1.getD v 0,
        reps0 := s1.out1.reps1,
        buckets0 := fun v => if v ∈ s1.ballList then [] else s1.out1.buckets1 v,
        edges0 := r.edges0 ++ s1.out1.newEdges,
        tankPtr0 := r.tankPtr0 + (4 + 3 * (outBall r.G r.A u (r.dEff : ℝ) (iOut r.G r.A u (r.dEff : ℝ) (r.lam : ℝ))).card + s1.out1.tankUsed + 2 * (outBall r.G r.A u (r.dEff : ℝ) (iOut r.G r.A u (r.dEff : ℝ) (r.lam : ℝ))).card),
        tankRem0 := r.tankRem0 - (4 + 3 * (outBall r.G r.A u (r.dEff : ℝ) (iOut r.G r.A u (r.dEff : ℝ) (r.lam : ℝ))).card + s1.out1.tankUsed + 2 * (outBall r.G r.A u (r.dEff : ℝ) (iOut r.G r.A u (r.dEff : ℝ) (r.lam : ℝ))).card),
        budget := b0 }
      [r.c.ctx, r.state, r.ssBase,
       (r.A \ outBall r.G r.A u (r.dEff : ℝ) (iOut r.G r.A u (r.dEff : ℝ) (r.lam : ℝ) - 1)).card,
       r.G.degSum (r.A \ outBall r.G r.A u (r.dEff : ℝ) (iOut r.G r.A u (r.dEff : ℝ) (r.lam : ℝ) - 1)),
       r.framePtr] 0 out0)
    (hcTail : ((r.budget - pcRecCharge K r.G r.dEff r.lam (combineChoices chRoot out0.chs s1.out1.chs) r.A : ℕ) : ℤ) +
      ((Kif * (s1.prevList.length + revDegPrefix r.Grev s1.prevList s1.prevList.length +
        (interFwdEdges r.Grev out0.buckets1 r.A out0.reps1 s1.prevList s1.prevList.length).length + 1) : ℕ) : ℤ) +
      ((Kmrg * (s1.ballList.length + 1) : ℕ) : ℤ) + 120 ≤ cTail) :
    let io := iOut r.G r.A u (r.dEff : ℝ) (r.lam : ℝ)
    let Bout := outBall r.G r.A u (r.dEff : ℝ) io
    let BoutPrev := outBall r.G r.A u (r.dEff : ℝ) (io - 1)
    let usedRO := 4 + 3 * Bout.card
    let savedHPtr := r.tankPtr0 + usedRO + s1.out1.tankUsed
    let used1 := usedRO + s1.out1.tankUsed + 2 * Bout.card
    let sHList := s1.ballList.map fun v => s1.out1.heads1.getD v 0
    let sTList := s1.ballList.map fun v => s1.out1.tails1.getD v 0
    SE w p
      ["ctx", "state", "ssBase", "lenA", "degA", "framePtr", "out4", "savedH",
       "bOut", "nOut", "bOutPrev", "lenOutPrev", "savedT", "x",
       "oRev", "bRev", "wtRev", "nextArr", "headArr", "tailArr", "repArr", "edgeU", "edgeV", "edgeW"]
      [r.c.ctx, r.state, r.ssBase, r.A.card, r.G.degSum r.A, r.framePtr, r.tankPtr0, savedHPtr,
       r.tankPtr0 + 4, Bout.card, r.tankPtr0 + 4 + Bout.card, BoutPrev.card, savedHPtr + Bout.card, xVal,
       0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
      cTail
      ([pcReadOnly r.c r.G r.Grev r.dEff r.lam,
       pcScratch r.c r.G.n,
       pcArena r.c r.nCap r.mCap r.state (r.pis0 ++ s1.out1.newPis ++ out0.newPis) out0.nexts1
         out0.heads1 out0.tails1 out0.reps1 (r.edges0 ++ s1.out1.newEdges ++ out0.newEdges)
         (r.tankPtr0 + used1 + out0.tankUsed),
       sparseSet r.ssBase r.G.n r.A,
       Assn.list r.framePtr (List.replicate (r.A.card * (3 * r.G.n)) 0),
       Assn.list (r.tankPtr0 + used1 + out0.tankUsed) (List.replicate (r.tankRem0 - used1 - out0.tankUsed) 0),
       Assn.list r.tankPtr0 [r.tankPtr0 + 4, Bout.card, r.tankPtr0 + 4 + Bout.card, BoutPrev.card],
       Assn.list (r.tankPtr0 + 4) s1.ballList,
       Assn.list (r.tankPtr0 + 4 + Bout.card) s1.prevList,
       Assn.list savedHPtr sHList,
       Assn.list (savedHPtr + Bout.card) sTList] ++ [Assn.gc])
      (stmtTail 6 (pcCase1FwdStage2 largeP interFwdP mergeP))
      (fun o _ => (pcCase1FwdStage2Spec w K Kpre2 N).post ⟨r, u, b1, s1, preCost2⟩
        [r.c.ctx, r.state, r.ssBase, r.A.card, r.G.degSum r.A, r.framePtr, r.tankPtr0, savedHPtr] o.value) := by
  dsimp only [stmtTail, pcCase1FwdStage2]
  have hGval : r.G.IsValid := hctxV.1
  have hGnn : r.G.IsNonneg := hctxV.2.1
  have hGrev : SameGraph r.Grev r.G.reverse := hctxV.2.2.1
  have hGrev_val : r.Grev.IsValid := hGrev.isValid.mpr hGval.reverse
  have hGrev_n : r.Grev.n = r.G.n := hGrev.1
  have hlam_pos : (0 : ℝ) < (r.lam : ℝ) := hctxV.lam_pos_real
  have hd_nn : (0 : ℝ) ≤ (r.dEff : ℝ) := Nat.cast_nonneg r.dEff
  have hw1 : 1 < 2 ^ w := hctxV.2.2.2.2.2.2.2.2.1
  have hncap_lt : r.nCap < 2 ^ w := hctxV.2.2.2.2.2.2.1
  have hmcap_lt : r.mCap < 2 ^ w := hctxV.2.2.2.2.2.2.2.1
  set io := iOut r.G r.A u (r.dEff : ℝ) (r.lam : ℝ)
  set Bout := outBall r.G r.A u (r.dEff : ℝ) io
  set BoutPrev := outBall r.G r.A u (r.dEff : ℝ) (io - 1)
  set BoutBar := r.A \ BoutPrev
  have hBout_sub_A : Bout ⊆ r.A := outBall_subset_of_mem huA
  have hBout_sub : Bout ⊆ Finset.range r.G.n := Finset.Subset.trans hBout_sub_A hAsub
  have hBoutPrev_sub_Bout : BoutPrev ⊆ Bout := outBall_mono hd_nn (Nat.sub_le io 1)
  have hBoutPrev_sub_A : BoutPrev ⊆ r.A := Finset.Subset.trans hBoutPrev_sub_Bout hBout_sub_A
  have hBoutBar_sub_A : BoutBar ⊆ r.A := Finset.sdiff_subset
  have hBoutBar_sub : BoutBar ⊆ Finset.range r.G.n := Finset.Subset.trans hBoutBar_sub_A hAsub
  have hfwd_ch : r.G.degSum (outBall r.G r.A (chRoot.pivot r.A) (r.dEff : ℝ)
      (iOut r.G r.A (chRoot.pivot r.A) (r.dEff : ℝ) (r.lam : ℝ))) ≤
      r.G.degSum (inBall r.G r.A (chRoot.pivot r.A) (r.dEff : ℝ)
      (iIn r.G r.A (chRoot.pivot r.A) (r.dEff : ℝ) (r.lam : ℝ))) := by simpa [hpiv] using hfwd
  have hcase1_ch : (r.G.degSum (outBall r.G r.A (chRoot.pivot r.A) (r.dEff : ℝ)
      (iOut r.G r.A (chRoot.pivot r.A) (r.dEff : ℝ) (r.lam : ℝ))) : ℝ) <
      (1 - eps (r.lam : ℝ)) * (r.G.degSum r.A : ℝ) := by simpa [hpiv] using hcase1
  have hBout_eq : outBall r.G r.A u (r.dEff : ℝ) (iOut r.G r.A u (r.dEff : ℝ) (r.lam : ℝ)) = Bout := rfl
  have hBoutBar_eq : r.A \ outBall r.G r.A u (r.dEff : ℝ) (iOut r.G r.A u (r.dEff : ℝ) (r.lam : ℝ) - 1) = BoutBar := rfl
  set out1 := s1.out1
  set usedRO := 4 + 3 * Bout.card
  set used1 := usedRO + out1.tankUsed + 2 * Bout.card
  set sHList := s1.ballList.map fun v => out1.heads1.getD v 0
  set sTList := s1.ballList.map fun v => out1.tails1.getD v 0
  set bucketsDet : ℕ → List ℕ := fun v => if v ∈ s1.ballList then [] else out1.buckets1 v
  have hout1_slice : ArenaSlice r.G Bout r.pis0.length out1.newPis out1.newEdges
      r.buckets0 out1.buckets1 r.reps0 out1.reps1
      (pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) out1.chs [] Bout) out1.σ := hout1_post.2.2.1
  have hout1_vb : ValidBuckets r.G.n out1.nexts1 out1.heads1 out1.tails1 out1.buckets1 := hout1_post.2.2.2.2.1
  have hdet_vb_ch := validBuckets_detach (xs := s1.ballList) hout1_vb
  have hout1_m : out1.newEdges.length = (pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) out1.chs [] Bout).graph.m := by
    have hpe := hout1_slice.2.2.2.1.length_eq; simpa [castEdges, mapEdgeEnds, Graph.m] using hpe
  have hout0_slice : ArenaSlice r.G BoutBar (r.pis0 ++ out1.newPis).length out0.newPis out0.newEdges
      bucketsDet out0.buckets1 out1.reps1 out0.reps1
      (pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) out0.chs [] BoutBar) out0.σ := hout0_post.2.2.1
  set chsAll := combineChoices chRoot out0.chs out1.chs
  have hcombAll := case1Fwd_combine_eqs (K := K) hlam_pos hAsub hcard2 chRoot out0.chs out1.chs
    hfwd_ch hcase1_ch
  simp only [hpiv, hBout_eq, hBoutBar_eq] at hcombAll
  have hboundAct := hboundAll chsAll
  set P1 := pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) out0.chs [] BoutBar
  set P2 := pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) out1.chs [] Bout
  have hP1_inv := pathCoverAt_invariants hGval hGnn hd_nn hlam_pos out0.chs [] BoutBar hBoutBar_sub
  have hP2_inv := pathCoverAt_invariants hGval hGnn hd_nn hlam_pos out1.chs [] Bout hBout_sub
  have hball_lt : ∀ v ∈ s1.ballList, v < r.G.n := fun v hv =>
    Finset.mem_range.1 (hBout_sub (by rw [← hball_set]; exact List.mem_toFinset.2 hv))
  have hmerge_disj12 : ∀ u' < r.G.n, ∀ v ∈ s1.ballList, ∀ z ∈ out0.buckets1 u', z ∉ out1.buckets1 v := by
    intro u' hu' v hv z hz1 hz2
    have hz2_lt : z < (r.pis0 ++ out1.newPis).length := hout1_post.2.2.2.2.2.1 v (hball_lt v hv) z hz2
    by_cases hu'B : u' ∈ BoutBar
    · obtain ⟨x, _, _, hz_ge⟩ := (hout0_slice.2.2.2.2.1 u' hu'B).2 z |>.1 hz1; omega
    · rw [hout0_slice.2.2.2.2.2.1 u' hu'B] at hz1
      dsimp only [bucketsDet] at hz1
      split_ifs at hz1 with hu'mem
      · simp at hz1
      · exact hout1_vb.2.2.2 u' hu' v (hball_lt v hv) (fun heq => hu'mem (heq ▸ hv)) z hz1 hz2
  have hbridge := layer2_swap_interFwd_and_slice hGval hGnn hGrev hAsub hBout_sub_A hBoutPrev_sub_Bout
    hball_set hprev_nd hprev_set hP1_inv hP2_inv hbuck_nil0 hout1_slice
    (by simpa [List.length_append] using hout0_slice) hmerge_disj12
  have hbuck_out0 := hbridge.1
  have hinter_perm := hbridge.2.1
  have hinter_len :
      (interFwdEdges r.Grev out0.buckets1 r.A out0.reps1 s1.prevList s1.prevList.length).length =
      (layeredInterEdges (r.G.induce r.A) [P1, P2]).length := by
    have hpe := hinter_perm.length_eq; simpa [castEdges, mapEdgeEnds] using hpe
  have hout0_m : out0.newEdges.length = P1.graph.m := by
    have hpe := hout0_slice.2.2.2.1.length_eq; simpa [castEdges, mapEdgeEnds, Graph.m] using hpe
  have hmcap_if :
      (r.edges0 ++ out1.newEdges ++ out0.newEdges).length +
        (interFwdEdges r.Grev out0.buckets1 r.A out0.reps1 s1.prevList s1.prevList.length).length ≤ r.mCap := by
    have hb := hboundAct.2.1; rw [hcombAll.2.2.1] at hb
    simp only [List.length_append, hout1_m, hout0_m, hinter_len]; omega
  -- Unpack `pcReadOnly` first so the 10 ctx reads don't permute `pcArena` / `sparseSet`
  sep_apply (show pcReadOnly r.c r.G r.Grev r.dEff r.lam =
    Assn.list r.c.ctx (r.c.toList r.G r.dEff r.lam) *
    wadjNat r.c.oG r.c.bG r.c.wtG r.G * wadjNat r.c.oRev r.c.bRev r.c.wtRev r.Grev from rfl)
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  have hoRev_val : oRev = r.c.oRev := by simpa [PcCtx.toList] using hoRev
  have hbRev_val : bRev = r.c.bRev := by simpa [PcCtx.toList] using hbRev
  have hwtRev_val : wtRev = r.c.wtRev := by simpa [PcCtx.toList] using hwtRev
  have hnextArr_val : nextArr = r.c.nextArr := by simpa [PcCtx.toList] using hnextArr
  have hheadArr_val : headArr = r.c.headArr := by simpa [PcCtx.toList] using hheadArr
  have htailArr_val : tailArr = r.c.tailArr := by simpa [PcCtx.toList] using htailArr
  have hrepArr_val : repArr = r.c.repArr := by simpa [PcCtx.toList] using hrepArr
  have hedgeU_val : edgeU = r.c.edgeU := by simpa [PcCtx.toList] using hedgeU
  have hedgeV_val : edgeV = r.c.edgeV := by simpa [PcCtx.toList] using hedgeV
  have hedgeW_val : edgeW = r.c.edgeW := by simpa [PcCtx.toList] using hedgeW
  subst hoRev_val; subst hbRev_val; subst hwtRev_val; subst hnextArr_val; subst hheadArr_val
  subst htailArr_val; subst hrepArr_val; subst hedgeU_val; subst hedgeV_val; subst hedgeW_val
  sep_apply (show pcArena r.c r.nCap r.mCap r.state (r.pis0 ++ out1.newPis ++ out0.newPis)
      out0.nexts1 out0.heads1 out0.tails1 out0.reps1
      (r.edges0 ++ out1.newEdges ++ out0.newEdges) (r.tankPtr0 + used1 + out0.tankUsed) =
    Assn.list r.c.piArr ((r.pis0 ++ out1.newPis ++ out0.newPis) ++
      List.replicate (r.nCap - (r.pis0 ++ out1.newPis ++ out0.newPis).length) 0) *
    Assn.list r.c.nextArr out0.nexts1 *
    Assn.list r.c.headArr out0.heads1 *
    Assn.list r.c.tailArr out0.tails1 *
    Assn.list r.c.repArr out0.reps1 *
    Assn.list r.c.edgeU ((r.edges0 ++ out1.newEdges ++ out0.newEdges).map (·.1) ++
      List.replicate (r.mCap - (r.edges0 ++ out1.newEdges ++ out0.newEdges).length) 0) *
    Assn.list r.c.edgeV ((r.edges0 ++ out1.newEdges ++ out0.newEdges).map (·.2.1) ++
      List.replicate (r.mCap - (r.edges0 ++ out1.newEdges ++ out0.newEdges).length) 0) *
    Assn.list r.c.edgeW ((r.edges0 ++ out1.newEdges ++ out0.newEdges).map (·.2.2) ++
      List.replicate (r.mCap - (r.edges0 ++ out1.newEdges ++ out0.newEdges).length) 0) *
    Assn.list r.state [(r.pis0 ++ out1.newPis ++ out0.newPis).length,
      (r.edges0 ++ out1.newEdges ++ out0.newEdges).length, r.tankPtr0 + used1 + out0.tankUsed] from rfl)
  sep_apply (show sparseSet r.ssBase r.G.n r.A =
    ⨆ ssRaw : SparseSetRaw, ⌜IsSparseSet r.G.n r.A ssRaw⌝ *
      Assn.list r.ssBase ssRaw.mark * Assn.list (r.ssBase + r.G.n) ssRaw.elems *
      Assn.list (r.ssBase + 2 * r.G.n) ssRaw.pos from rfl)
  have hss_inv : IsSparseSet r.G.n r.A ssRaw := by assumption
  have hprev_lt : ∀ v ∈ s1.prevList, v < r.Grev.n := fun v hv => by
    rw [hGrev_n]; exact Finset.mem_range.1 (hAsub (hBoutPrev_sub_A (by rw [← hprev_set]; exact List.mem_toFinset.2 hv)))
  have hout0_vb_rev : ValidBuckets r.Grev.n out0.nexts1 out0.heads1 out0.tails1 out0.buckets1 :=
    hGrev_n.symm ▸ hout0_post.2.2.2.2.1
  have hmark_rev : ValidMarks r.Grev.n r.A ssRaw.mark := hGrev_n.symm ▸ hss_inv.2.1
  have hrep0_len_rev : out0.reps1.length = r.Grev.n := by rw [hGrev_n]; exact hout0_slice.2.2.2.2.2.2.1
  sep_step from (r.Grev, r.mCap, (r.pis0 ++ out1.newPis ++ out0.newPis).length,
    out0.nexts1, out0.heads1, out0.tails1, out0.reps1, out0.buckets1, r.A, ssRaw.mark,
    r.edges0 ++ out1.newEdges ++ out0.newEdges, r.tankPtr0 + used1 + out0.tankUsed, s1.prevList)
  sep_apply lists_le_sparseSet hss_inv
  have hmerge_chains : ∀ j < s1.ballList.length,
      Chain out0.nexts1 (sHList.getD j 0) (sTList.getD j 0)
        (out1.buckets1 (s1.ballList.getD j 0)) ∧
      (out1.buckets1 (s1.ballList.getD j 0)).Nodup := by
    intro j hj
    have hvj_lt : s1.ballList.getD j 0 < r.G.n := hball_lt _ (by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj)
    refine ⟨(hdet_vb_ch.2 j hj hvj_lt).mono (by rw [hout0_post.2.2.2.1, hout1_post.2.2.2.1]) ?_,
      (hout1_vb.2.2.1 _ hvj_lt).2⟩
    intro z hz
    exact hout0_post.2.2.2.2.2.2.1 z (hout1_post.2.2.2.2.2.1 _ hvj_lt z hz) fun v hv => by
      dsimp only [bucketsDet]; split_ifs
      · simp
      · have hv_notBout : v ∉ Bout := by rwa [← hball_set, List.mem_toFinset]
        rw [hout1_slice.2.2.2.2.2.1 v hv_notBout, hbuck_nil0 v (hBoutBar_sub_A hv)]; simp
  have hmerge_disj22 : ∀ v₁ ∈ s1.ballList, ∀ v₂ ∈ s1.ballList, v₁ ≠ v₂ →
      ∀ z ∈ out1.buckets1 v₁, z ∉ out1.buckets1 v₂ := fun v₁ hv₁ v₂ hv₂ hne =>
    hout1_vb.2.2.2 v₁ (hball_lt v₁ hv₁) v₂ (hball_lt v₂ hv₂) hne
  have hout0_nlen : out0.nexts1.length = r.nCap := hout0_post.2.2.2.1
  have hout0_vb : ValidBuckets r.G.n out0.nexts1 out0.heads1 out0.tails1 out0.buckets1 := hout0_post.2.2.2.2.1
  have hsH_len : sHList.length = s1.ballList.length := List.length_map ..
  have hsT_len : sTList.length = s1.ballList.length := List.length_map ..
  sep_step from (r.G.n, r.nCap, out0.nexts1, out0.heads1, out0.tails1, s1.ballList,
    sHList, sTList, out0.buckets1, out1.buckets1)
  rename MergeRes => mres
  have hmres_len : mres.nexts.length = r.nCap := by assumption
  have hmres_vb : ValidBuckets r.G.n mres.nexts mres.heads mres.tails
      (fun v => if v ∈ s1.ballList then out0.buckets1 v ++ out1.buckets1 v else out0.buckets1 v) := by assumption
  have hmres_pres : ∀ z < r.nCap, (∀ v ∈ s1.ballList, z ∉ out0.buckets1 v) →
      mres.nexts.getD z 0 = out0.nexts1.getD z 0 := by assumption
  set eInter := interFwdEdges r.Grev out0.buckets1 r.A out0.reps1 s1.prevList s1.prevList.length
  set newPisAll := out1.newPis ++ out0.newPis
  set newEdgesAll := out1.newEdges ++ out0.newEdges ++ eInter
  set usedAll := used1 + out0.tankUsed
  have hpis_assoc : r.pis0 ++ out1.newPis ++ out0.newPis = r.pis0 ++ newPisAll := List.append_assoc ..
  have hedges_assoc : r.edges0 ++ out1.newEdges ++ out0.newEdges ++ eInter = r.edges0 ++ newEdgesAll := by
    simp only [newEdgesAll, List.append_assoc]
  sep_apply (show Assn.list r.c.ctx (r.c.toList r.G r.dEff r.lam) *
    wadjNat r.c.oG r.c.bG r.c.wtG r.G * wadjNat r.c.oRev r.c.bRev r.c.wtRev r.Grev =
    pcReadOnly r.c r.G r.Grev r.dEff r.lam from rfl)
  sep_apply (show Assn.list r.c.piArr ((r.pis0 ++ out1.newPis ++ out0.newPis) ++
      List.replicate (r.nCap - (r.pis0 ++ out1.newPis ++ out0.newPis).length) 0) *
    Assn.list r.c.nextArr mres.nexts *
    Assn.list r.c.headArr mres.heads *
    Assn.list r.c.tailArr mres.tails *
    Assn.list r.c.repArr out0.reps1 *
    Assn.list r.c.edgeU ((r.edges0 ++ out1.newEdges ++ out0.newEdges ++ eInter).map (·.1) ++
      List.replicate (r.mCap - (r.edges0 ++ out1.newEdges ++ out0.newEdges ++ eInter).length) 0) *
    Assn.list r.c.edgeV ((r.edges0 ++ out1.newEdges ++ out0.newEdges ++ eInter).map (·.2.1) ++
      List.replicate (r.mCap - (r.edges0 ++ out1.newEdges ++ out0.newEdges ++ eInter).length) 0) *
    Assn.list r.c.edgeW ((r.edges0 ++ out1.newEdges ++ out0.newEdges ++ eInter).map (·.2.2) ++
      List.replicate (r.mCap - (r.edges0 ++ out1.newEdges ++ out0.newEdges ++ eInter).length) 0) *
    Assn.list r.state [(r.pis0 ++ out1.newPis ++ out0.newPis).length,
      (r.edges0 ++ out1.newEdges ++ out0.newEdges ++ eInter).length, r.tankPtr0 + used1 + out0.tankUsed] =
    pcArena r.c r.nCap r.mCap r.state (r.pis0 ++ newPisAll) mres.nexts mres.heads mres.tails
      out0.reps1 (r.edges0 ++ newEdgesAll) (r.tankPtr0 + usedAll) by
      rw [hpis_assoc, hedges_assoc, show r.tankPtr0 + used1 + out0.tankUsed = r.tankPtr0 + usedAll by omega]; rfl)
  sep_apply (show Assn.list (r.tankPtr0 + used1 + out0.tankUsed)
      (List.replicate (r.tankRem0 - used1 - out0.tankUsed) 0) =
    Assn.list (r.tankPtr0 + usedAll) (List.replicate (r.tankRem0 - usedAll) 0) by
      rw [show r.tankPtr0 + used1 + out0.tankUsed = r.tankPtr0 + usedAll by omega,
        show r.tankRem0 - used1 - out0.tankUsed = r.tankRem0 - usedAll by omega])
  have hnexts_pres : ∀ z < r.pis0.length, (∀ v ∈ r.A, z ∉ r.buckets0 v) →
      mres.nexts.getD z 0 = r.nexts0.getD z 0 := by
    intro z hz hnot
    have hz_lt_cap : z < r.nCap := by have := hboundAct.1; omega
    have h1 := hout1_post.2.2.2.2.2.2.1 z hz fun v hv => hnot v (hBout_sub_A hv)
    have h2 := hout0_post.2.2.2.2.2.2.1 z (by rw [List.length_append]; omega) fun v hv => by
      dsimp only [bucketsDet]; split_ifs
      · simp
      · have hv_notBout : v ∉ Bout := by rwa [← hball_set, List.mem_toFinset]
        rw [hout1_slice.2.2.2.2.2.1 v hv_notBout]; exact hnot v (hBoutBar_sub_A hv)
    have h3 := hmres_pres z hz_lt_cap fun v hv hmem => by
      obtain ⟨x, _, _, hzeq⟩ := (hbuck_out0 v (hBout_sub_A (by rw [← hball_set]; exact List.mem_toFinset.2 hv))).2 z |>.1 hmem
      omega
    rw [h3, h2, h1]
  have hbuck_lt_all : ∀ u' < r.G.n, ∀ z ∈ (fun v => if v ∈ s1.ballList then out0.buckets1 v ++ out1.buckets1 v else out0.buckets1 v) u',
      z < (r.pis0 ++ newPisAll).length := by
    intro u' hu' z hz; dsimp only at hz; split_ifs at hz with hu'mem
    · rcases List.mem_append.1 hz with h0 | h1
      · rw [← hpis_assoc]; exact hout0_post.2.2.2.2.2.1 u' hu' z h0
      · have := hout1_post.2.2.2.2.2.1 u' hu' z h1; simp only [newPisAll, List.length_append] at this ⊢; omega
    · rw [← hpis_assoc]; exact hout0_post.2.2.2.2.2.1 u' hu' z hz
  have htank_all : usedAll ≤ pcTankCharge r.G r.dEff r.lam chsAll r.A := by
    have hBout_card_le : Bout.card ≤ r.G.degSum Bout + 1 := card_outBall_le_degSum_add_one hGval
    have ht1 : out1.tankUsed ≤ pcTankCharge r.G r.dEff r.lam out1.chs Bout := hout1_post.2.2.2.2.2.2.2
    have ht0 : out0.tankUsed ≤ pcTankCharge r.G r.dEff r.lam out0.chs BoutBar := hout0_post.2.2.2.2.2.2.2
    rw [hcombAll.2.2.2.1]; dsimp only [usedAll, used1, usedRO]; omega
  set outAll : PcRecOut r.G r.dEff r.lam := {
    chs := chsAll, σ := swapBij P1.graph.n P2.graph.n out0.σ out1.σ,
    newPis := newPisAll, nexts1 := mres.nexts, heads1 := mres.heads,
    tails1 := mres.tails, reps1 := out0.reps1,
    buckets1 := fun v => if v ∈ s1.ballList then out0.buckets1 v ++ out1.buckets1 v else out0.buckets1 v,
    newEdges := newEdgesAll, tankUsed := usedAll
  }
  have hpostAll : PcRecPostPure K r
      [r.c.ctx, r.state, r.ssBase, r.A.card, r.G.degSum r.A, r.framePtr] 0 outAll :=
    ⟨rfl, rfl, by rw [hcombAll.1]; exact hbridge.2.2, hmres_len, hmres_vb, hbuck_lt_all, hnexts_pres, htank_all⟩
  refine SE.ret (EvalsTo.const (Nat.lt_trans Nat.zero_lt_one hw1)) rfl rfl ?_
  refine le_trans ?_ (Assn.mul_le_mul_of_le (Assn.le_iSup_of outAll le_rfl) le_rfl)
  dsimp only [argRegs, List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.getD_some, Expr.size, outAll, out1, chsAll]
  sep_entail
  · dsimp only [eInter, chsAll, out1] at hcTail ⊢
    clear * - hcTail; omega

attribute [local irreducible] wadjNat offsets targets wTargetsNat outAdj
  dijState pcScratch growMeta pcArenaBody1F in
theorem pcCase1FwdStage2_meets {w K Kpre2 N : ℕ} {p : Program}
    {f largeP interFwdP mergeP Klg Kif Kmrg : ℕ}
    (hp : p.procs[f]? = some (pcCase1FwdStage2 largeP interFwdP mergeP))
    (hlg : Meets w p largeP ((pcRunLargeChildSpec w K N).withCost fun x _ =>
      Klg * (x.prevList.length + 1)))
    (hif : Meets w p interFwdP ((addInterFwdSpec w).withCost fun x _ =>
      let Grev := x.1
      let buckets := x.2.2.2.2.2.2.2.1
      let A := x.2.2.2.2.2.2.2.2.1
      let reps := x.2.2.2.2.2.2.1
      let prevs := x.2.2.2.2.2.2.2.2.2.2.2.2
      Kif * (prevs.length + revDegPrefix Grev prevs prevs.length +
        (interFwdEdges Grev buckets A reps prevs prevs.length).length + 1)))
    (hmrg : Meets w p mergeP ((arenaMergeSpec w).withCost fun x _ =>
      Kmrg * (x.2.2.2.2.2.1.length + 1)))
    (hK : Kpre2 + 2 * Klg + 2 * Kif + 2 * Kmrg + 200 ≤ K) :
    Meets w p f (pcCase1FwdStage2Spec w K Kpre2 N) := by
  sep_enter ⟨r, u, b1, s1, preCost2⟩
    with hpre hcardN hcard2 huA hfwd hcase1 hball_nd hball_set hball_len
      hprev_nd hprev_set hprev_len hout1_post hused1_le hpreCost2
  rcases hpre with ⟨_, hctxV, hAsub, hnext_len, hrep_len, hvb0, hbuck_lt0, hbuck_nil0,
    hss_lt, hfp_lt, htank_lt, hboundAll⟩
  have hGval : r.G.IsValid := hctxV.1
  have hGnn : r.G.IsNonneg := hctxV.2.1
  have hGrev : SameGraph r.Grev r.G.reverse := hctxV.2.2.1
  have hGrev_val : r.Grev.IsValid := hGrev.isValid.mpr hGval.reverse
  have hGrev_n : r.Grev.n = r.G.n := hGrev.1
  have hlam1 : 1 ≤ r.lam := by have := hctxV.lam_ge_10000; omega
  have hlam_pos : (0 : ℝ) < (r.lam : ℝ) := hctxV.lam_pos_real
  have hd_nn : (0 : ℝ) ≤ (r.dEff : ℝ) := Nat.cast_nonneg r.dEff
  have hw1 : 1 < 2 ^ w := hctxV.2.2.2.2.2.2.2.2.1
  have hw6 : 6 < 2 ^ w := by have := hctxV.2.2.2.2.2.2.2.2.2.2.2.2.2.2; omega
  have hmcap_lt : r.mCap < 2 ^ w := hctxV.2.2.2.2.2.2.2.1
  set io := iOut r.G r.A u (r.dEff : ℝ) (r.lam : ℝ)
  set ii := iIn r.G r.A u (r.dEff : ℝ) (r.lam : ℝ)
  set Bout := outBall r.G r.A u (r.dEff : ℝ) io
  set BoutPrev := outBall r.G r.A u (r.dEff : ℝ) (io - 1)
  set BoutBar := r.A \ BoutPrev
  obtain ⟨chRoot, hpiv⟩ :
      ∃ ch : PathCoverChoices r.G (r.dEff : ℝ) (r.lam : ℝ), ch.pivot r.A = u :=
    ⟨mkRootChoice hGnn (r.dEff : ℝ) (r.lam : ℝ) r.A u huA,
     mkRootChoice_pivot hGnn (r.dEff : ℝ) (r.lam : ℝ) r.A u huA⟩
  have hfwd_ch : r.G.degSum (outBall r.G r.A (chRoot.pivot r.A) (r.dEff : ℝ)
      (iOut r.G r.A (chRoot.pivot r.A) (r.dEff : ℝ) (r.lam : ℝ))) ≤
      r.G.degSum (inBall r.G r.A (chRoot.pivot r.A) (r.dEff : ℝ)
      (iIn r.G r.A (chRoot.pivot r.A) (r.dEff : ℝ) (r.lam : ℝ))) := by simpa [hpiv] using hfwd
  have hcase1_ch : (r.G.degSum (outBall r.G r.A (chRoot.pivot r.A) (r.dEff : ℝ)
      (iOut r.G r.A (chRoot.pivot r.A) (r.dEff : ℝ) (r.lam : ℝ))) : ℝ) <
      (1 - eps (r.lam : ℝ)) * (r.G.degSum r.A : ℝ) := by simpa [hpiv] using hcase1
  have hBout_eq : outBall r.G r.A u (r.dEff : ℝ) (iOut r.G r.A u (r.dEff : ℝ) (r.lam : ℝ)) = Bout := rfl
  have hBoutBar_eq : r.A \ outBall r.G r.A u (r.dEff : ℝ) (iOut r.G r.A u (r.dEff : ℝ) (r.lam : ℝ) - 1) = BoutBar := rfl
  have hu_lt : u < r.G.n := Finset.mem_range.1 (hAsub huA)
  have hBout_sub_A : Bout ⊆ r.A := outBall_subset_of_mem huA
  have hBout_sub : Bout ⊆ Finset.range r.G.n := Finset.Subset.trans hBout_sub_A hAsub
  have hBoutPrev_sub_Bout : BoutPrev ⊆ Bout := outBall_mono hd_nn (Nat.sub_le io 1)
  have hBoutPrev_sub_A : BoutPrev ⊆ r.A := Finset.Subset.trans hBoutPrev_sub_Bout hBout_sub_A
  have hBoutBar_sub_A : BoutBar ⊆ r.A := Finset.sdiff_subset
  have hBoutBar_sub : BoutBar ⊆ Finset.range r.G.n := Finset.Subset.trans hBoutBar_sub_A hAsub
  have hBoutBar_lt_A : BoutBar.card < r.A.card := card_sdiff_outBall_lt huA hu_lt hd_nn
  have hBout_card_le : Bout.card ≤ r.G.degSum Bout + 1 := card_outBall_le_degSum_add_one hGval
  have hBoutPrev_card_le : BoutPrev.card ≤ Bout.card := Finset.card_le_card hBoutPrev_sub_Bout
  set out1 := s1.out1
  set usedRO := 4 + 3 * Bout.card
  set savedHPtr := r.tankPtr0 + usedRO + out1.tankUsed
  set used1 := usedRO + out1.tankUsed + 2 * Bout.card
  set headsDet := (List.range r.G.n).map fun v => if v ∈ s1.ballList then 0 else out1.heads1.getD v 0
  set tailsDet := (List.range r.G.n).map fun v => if v ∈ s1.ballList then 0 else out1.tails1.getD v 0
  set sHList := s1.ballList.map fun v => out1.heads1.getD v 0
  set sTList := s1.ballList.map fun v => out1.tails1.getD v 0
  set bucketsDet : ℕ → List ℕ := fun v => if v ∈ s1.ballList then [] else out1.buckets1 v
  have hout1_slice : ArenaSlice r.G Bout r.pis0.length out1.newPis out1.newEdges
      r.buckets0 out1.buckets1 r.reps0 out1.reps1
      (pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) out1.chs [] Bout) out1.σ := hout1_post.2.2.1
  have hout1_vb : ValidBuckets r.G.n out1.nexts1 out1.heads1 out1.tails1 out1.buckets1 :=
    hout1_post.2.2.2.2.1
  have hdet_vb_ch := validBuckets_detach (xs := s1.ballList) hout1_vb
  have hout1_n : out1.newPis.length = (pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) out1.chs [] Bout).graph.n :=
    hout1_slice.1
  have hout1_m : out1.newEdges.length = (pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) out1.chs [] Bout).graph.m := by
    have hpe := hout1_slice.2.2.2.1.length_eq
    simpa [castEdges, mapEdgeEnds, Graph.m] using hpe
  -- Read `[bOut, nOut, bOutPrev, lenOutPrev]` from `out4` and compute `savedT := savedH + nOut`
  sep_step; sep_step; sep_step; sep_step
  have hbOut_v : bOut = r.tankPtr0 + 4 := by simpa using hbOut
  have hnOut_v : nOut = Bout.card := by simpa using hnOut
  have hbOutPrev_v : bOutPrev = r.tankPtr0 + 4 + Bout.card := by simpa using hbOutPrev
  have hlenOutPrev_v : lenOutPrev = BoutPrev.card := by simpa using hlenOutPrev
  subst hbOut_v; subst hnOut_v; subst hbOutPrev_v; subst hlenOutPrev_v
  have hsavedT_lt : savedHPtr + Bout.card < 2 ^ w := by dsimp only [savedHPtr, used1, usedRO] at *; omega
  sep_step
  have hsavedT_v : savedT = savedHPtr + Bout.card := hsavedT
  subst hsavedT_v
  -- 1. Call `largeP` on `BoutBar` (child 0)
  have hfp_carve_lg : BoutBar.card * (3 * r.G.n) ≤ r.A.card * (3 * r.G.n) :=
    Nat.mul_le_mul_right _ (by omega)
  sep_apply list_replicate_zero_carve r.framePtr (BoutBar.card * (3 * r.G.n))
    (r.A.card * (3 * r.G.n)) hfp_carve_lg
  set S0 := 3 * r.G.degSum Bout + 1
  set logN := Nat.log 2 r.G.n + 1
  have hlogN : 1 ≤ logN := Nat.succ_pos _
  have hS0_pos : 1 ≤ S0 := by omega
  set cLG := Klg * (BoutPrev.card + 1)
  have hcLG_le : cLG ≤ 2 * Klg * S0 := by
    have : BoutPrev.card + 1 ≤ 2 * S0 := by omega
    calc cLG ≤ Klg * (2 * S0) := Nat.mul_le_mul_left _ this
      _ = 2 * Klg * S0 := by ring
  set b0 := r.budget - (preCost2 + cLG + 80 + pcRecCharge K r.G r.dEff r.lam out1.chs Bout)
  let r0 : PcRecIn := {
    G := r.G, Grev := r.Grev, dEff := r.dEff, lam := r.lam,
    nCap := r.nCap, mCap := r.mCap, c := r.c, state := r.state,
    ssBase := r.ssBase, framePtr := r.framePtr,
    A := BoutBar, pis0 := r.pis0 ++ out1.newPis, nexts0 := out1.nexts1,
    heads0 := headsDet, tails0 := tailsDet, reps0 := out1.reps1,
    buckets0 := bucketsDet, edges0 := r.edges0 ++ out1.newEdges,
    tankPtr0 := r.tankPtr0 + used1,
    tankRem0 := r.tankRem0 - used1, budget := b0
  }
  have hr0_pre : PcRecPrePure w K r0
      [r.c.ctx, r.state, r0.ssBase, r0.A.card, r.G.degSum r0.A, r0.framePtr] := by
    refine ⟨rfl, hctxV, hBoutBar_sub, hout1_post.2.2.2.1, hout1_slice.2.2.2.2.2.2.1, hdet_vb_ch.1,
      ?_, ?_, hss_lt, by dsimp only [r0]; omega, by dsimp only [r0]; omega, ?_⟩
    · intro u' hu' z hz
      dsimp only [r0, bucketsDet] at hz
      split_ifs at hz
      · simp at hz
      · exact hout1_post.2.2.2.2.2.1 u' hu' z hz
    · intro v hv
      dsimp only [r0, bucketsDet]
      split_ifs with hmem
      · rfl
      · have hv_notBout : v ∉ Bout := by rwa [← hball_set, List.mem_toFinset]
        rw [hout1_slice.2.2.2.2.2.1 v hv_notBout]
        exact hbuck_nil0 v (hBoutBar_sub_A hv)
    · intro chs0
      have hcomb0 := case1Fwd_combine_eqs (K := K) hlam_pos hAsub hcard2 chRoot chs0 out1.chs
        hfwd_ch hcase1_ch
      simp only [hpiv, hBout_eq, hBoutBar_eq] at hcomb0
      have hb := hboundAll (combineChoices chRoot chs0 out1.chs)
      refine ⟨?_, ?_, ?_, ?_⟩
      · have := hb.1; rw [hcomb0.2.1] at this; dsimp only [r0]; rw [List.length_append, hout1_n]; omega
      · have := hb.2.1; rw [hcomb0.2.2.1] at this; dsimp only [r0]; rw [List.length_append, hout1_m]; omega
      · have := hb.2.2.1; rw [hcomb0.2.2.2.1] at this
        have ht1 : out1.tankUsed ≤ pcTankCharge r.G r.dEff r.lam out1.chs Bout := hout1_post.2.2.2.2.2.2.2
        dsimp only [r0, used1, usedRO]; omega
      · have := hb.2.2.2; rw [hcomb0.2.2.2.2] at this
        have hmulK : (Kpre2 + 2 * Klg + 80) * logN * S0 ≤ K * logN * S0 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
        have h80 : 80 ≤ 80 * logN * S0 := le_mul_log_S hlogN hS0_pos
        have hlg1 : 2 * Klg * S0 ≤ 2 * Klg * logN * S0 := mul_le_mul_log hlogN
        have hexp : (Kpre2 + 2 * Klg + 80) * logN * S0 =
            Kpre2 * logN * S0 + 2 * Klg * logN * S0 + 80 * logN * S0 := by ring
        have hS0_le : K * logN * S0 ≤
            K * logN * (3 * r.G.degSum Bout +
              (layeredInterEdges (r.G.induce r.A)
                [pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) chs0 [] BoutBar,
                 pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) out1.chs [] Bout]).length + 1) :=
          Nat.mul_le_mul_left _ (by omega)
        dsimp only [r0, b0, logN] at *
        omega
  have hlg_len : BoutPrev.card = s1.prevList.length := hprev_len.symm
  have hlg_sub : s1.prevList.toFinset ⊆ r.A := by rw [hprev_set]; exact hBoutPrev_sub_A
  have hlg_eq : r0.A = r.A \ s1.prevList.toFinset := by dsimp only [r0]; rw [hprev_set]
  let lgIn : LargeChildIn := ⟨r0, r.A, s1.prevList⟩
  sep_step from lgIn
  rename PcRecOut _ _ _ => out0
  have hout0_post : PcRecPostPure K r0
      [r.c.ctx, r.state, r0.ssBase, BoutBar.card, r.G.degSum BoutBar, r0.framePtr] 0 out0 := by assumption
  sep_apply (list_replicate_zero_carve r.framePtr (BoutBar.card * (3 * r.G.n))
    (r.A.card * (3 * r.G.n)) hfp_carve_lg).symm
  -- 2. Hand off ctx reads + `addInterFwd` + `arenaMerge` + return to `pcCase1FwdStage2_tail`
  have hout0_slice : ArenaSlice r.G BoutBar (r.pis0 ++ out1.newPis).length out0.newPis out0.newEdges
      bucketsDet out0.buckets1 out1.reps1 out0.reps1
      (pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) out0.chs [] BoutBar) out0.σ := hout0_post.2.2.1
  set chsAll := combineChoices chRoot out0.chs out1.chs
  have hcombAll := case1Fwd_combine_eqs (K := K) hlam_pos hAsub hcard2 chRoot out0.chs out1.chs
    hfwd_ch hcase1_ch
  simp only [hpiv, hBout_eq, hBoutBar_eq] at hcombAll
  have hboundAct := hboundAll chsAll
  set P1 := pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) out0.chs [] BoutBar
  set P2 := pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) out1.chs [] Bout
  have hP1_inv := pathCoverAt_invariants hGval hGnn hd_nn hlam_pos out0.chs [] BoutBar hBoutBar_sub
  have hP2_inv := pathCoverAt_invariants hGval hGnn hd_nn hlam_pos out1.chs [] Bout hBout_sub
  have hball_lt : ∀ v ∈ s1.ballList, v < r.G.n := fun v hv =>
    Finset.mem_range.1 (hBout_sub (by rw [← hball_set]; exact List.mem_toFinset.2 hv))
  have hmerge_disj12 : ∀ u' < r.G.n, ∀ v ∈ s1.ballList, ∀ z ∈ out0.buckets1 u', z ∉ out1.buckets1 v := by
    intro u' hu' v hv z hz1 hz2
    have hz2_lt : z < (r.pis0 ++ out1.newPis).length := hout1_post.2.2.2.2.2.1 v (hball_lt v hv) z hz2
    by_cases hu'B : u' ∈ BoutBar
    · obtain ⟨x, _, _, hz_ge⟩ := (hout0_slice.2.2.2.2.1 u' hu'B).2 z |>.1 hz1; omega
    · rw [hout0_slice.2.2.2.2.2.1 u' hu'B] at hz1
      dsimp only [bucketsDet] at hz1
      split_ifs at hz1 with hu'mem
      · simp at hz1
      · exact hout1_vb.2.2.2 u' hu' v (hball_lt v hv) (fun heq => hu'mem (heq ▸ hv)) z hz1 hz2
  have hbridge := layer2_swap_interFwd_and_slice hGval hGnn hGrev hAsub hBout_sub_A hBoutPrev_sub_Bout
    hball_set hprev_nd hprev_set hP1_inv hP2_inv hbuck_nil0 hout1_slice
    (by simpa [List.length_append] using hout0_slice) hmerge_disj12
  have hinter_len :
      (interFwdEdges r.Grev out0.buckets1 r.A out0.reps1 s1.prevList s1.prevList.length).length =
      (layeredInterEdges (r.G.induce r.A) [P1, P2]).length := by
    have hpe := hbridge.2.1.length_eq; simpa [castEdges, mapEdgeEnds] using hpe
  let cTailVal : ℤ :=
    ((r.budget - pcRecCharge K r.G r.dEff r.lam (combineChoices chRoot out0.chs s1.out1.chs) r.A : ℕ) : ℤ) +
    ((Kif * (s1.prevList.length + revDegPrefix r.Grev s1.prevList s1.prevList.length +
      (interFwdEdges r.Grev out0.buckets1 r.A out0.reps1 s1.prevList s1.prevList.length).length + 1) : ℕ) : ℤ) +
    ((Kmrg * (s1.ballList.length + 1) : ℕ) : ℤ) + 120
  refine se_of_le (by rfl)
    (pcCase1FwdStage2_tail (Kpre2 := Kpre2) (N := N) (largeP := largeP) hif hmrg
      r u b1 preCost2 0 s1 out0 chRoot cTailVal hctxV hAsub hcard2 huA hpiv hfwd hcase1
      hbuck_nil0 hboundAll hball_nd hball_set hball_len hprev_nd hprev_set hprev_len hout1_post b0 hout0_post le_rfl) ?_
  dsimp only [lgIn, r0, b0, cLG, out1, cTailVal]
  sep_entail
  · have hrev_deg : revDegPrefix r.Grev s1.prevList s1.prevList.length ≤ r.G.degSum Bout := by
      rw [sameGraph_revDegPrefix_eq hGrev]
      calc revDegPrefix r.G.reverse s1.prevList s1.prevList.length
          ≤ r.G.degSum BoutPrev := revDegPrefix_le_degSum hprev_nd (by rw [hprev_set])
        _ ≤ r.G.degSum Bout := Finset.sum_le_sum_of_subset hBoutPrev_sub_Bout
    have hchg_b0 : pcRecCharge K r.G r.dEff r.lam out0.chs BoutBar ≤
        r.budget - (preCost2 + Klg * (BoutPrev.card + 1) + 80 + pcRecCharge K r.G r.dEff r.lam s1.out1.chs Bout) :=
      (hr0_pre.2.2.2.2.2.2.2.2.2.2.2 out0.chs).2.2.2
    have hcomb_eq : pcRecCharge K r.G r.dEff r.lam (combineChoices chRoot out0.chs s1.out1.chs) r.A =
        K * logN * (3 * r.G.degSum Bout + (layeredInterEdges (r.G.induce r.A) [P1, P2]).length + 1) +
        pcRecCharge K r.G r.dEff r.lam out0.chs BoutBar +
        pcRecCharge K r.G r.dEff r.lam s1.out1.chs Bout := hcombAll.2.2.2.2
    have hbud_eq : pcRecCharge K r.G r.dEff r.lam (combineChoices chRoot out0.chs s1.out1.chs) r.A ≤ r.budget :=
      hboundAct.2.2.2
    rw [hball_len, hinter_len, hprev_len]
    rw [hprev_len] at hrev_deg
    have htot := case1FwdStage2_credit_nat (nI := (layeredInterEdges (r.G.induce r.A) [P1, P2]).length)
      hK hlogN hBout_card_le hBoutPrev_card_le hrev_deg hpreCost2
    clear * - htot hcomb_eq hbud_eq hchg_b0
    omega

/-! ## Top-level Case 1 (forward): 2-call composition -/

/-- Case 1 (forward) branch of `PathCover`: reads `out4 := mem[state + 2]`, runs Stage 1
(`readOut + small + detach`), then runs Stage 2 (`large + interFwd + merge`). -/
wram_def pcCase1Fwd (stage1P stage2P : ℕ) (ctx, state, ssBase, lenA, degA, framePtr) {
  out4 := mem[state + 2]
  savedH := stage1P(ctx, state, framePtr)
  x := stage2P(ctx, state, ssBase, lenA, degA, framePtr, out4, savedH)
  return 0
}

/-- Logical input for `pcCase1Fwd`. -/
structure Case1FwdIn where
  recIn : PcRecIn
  u : ℕ
  gs1 : GrowSide
  gs2 : GrowSide
  preCost : ℕ

/-- Specification of `pcCase1Fwd`. -/
def pcCase1FwdSpec (w K Kpre N : ℕ) : Spec Case1FwdIn where
  pre := fun x args =>
    let r := x.recIn
    let bStop := r.lam + 9 * Nat.clog 2 r.G.n
    let Bout := outBall r.G r.A x.u (r.dEff : ℝ) (stopOut r.G r.A x.u r.dEff r.lam bStop)
    let Bin := inBall r.G r.A x.u (r.dEff : ℝ) (stopIn r.G r.A x.u r.dEff r.lam bStop)
    ⌜args = [r.c.ctx, r.state, r.ssBase, r.A.card, r.G.degSum r.A, r.framePtr] ∧
      PcRecPrePure w K r args ∧
      r.A.card = N ∧ 2 ≤ r.A.card ∧ x.u ∈ r.A ∧
      GrowSideInv r.G (graphWAdj r.G) r.A x.u r.dEff r.lam bStop x.gs1 ∧
      GrowSideInv r.G.reverse (graphWAdj r.Grev) r.A x.u r.dEff r.lam bStop x.gs2 ∧
      x.gs1.done = true ∧
      r.G.degSum Bout ≤ r.G.degSum Bin ∧
      (r.G.degSum Bout : ℝ) < (1 - eps (r.lam : ℝ)) * (r.G.degSum r.A : ℝ) ∧
      x.gs1.core.accesses ≤ r.G.degSum Bout ∧
      x.gs2.core.accesses ≤ r.G.degSum Bout ∧
      x.preCost ≤ Kpre * (Nat.log 2 r.G.n + 1) * (r.G.degSum Bout + 1)⌝ *
      pcReadOnly r.c r.G r.Grev r.dEff r.lam *
      dijState r.c.st1 r.G.n (graphWAdj r.G) x.gs1.core *
      dijState r.c.st2 r.G.n (graphWAdj r.Grev) x.gs2.core *
      Assn.list r.c.md (growMeta x.gs1 ++ growMeta x.gs2) *
      Assn.list r.c.tmpMark (List.replicate r.G.n 0) *
      Assn.list r.c.tmpMark2 (List.replicate r.G.n 0) *
      Assn.list r.c.parOut (List.replicate r.G.n 0) *
      Assn.list r.c.parIn (List.replicate r.G.n 0) *
      pcArena r.c r.nCap r.mCap r.state r.pis0 r.nexts0 r.heads0 r.tails0 r.reps0 r.edges0 r.tankPtr0 *
      sparseSet r.ssBase r.G.n r.A *
      Assn.list r.framePtr (List.replicate (r.A.card * (3 * r.G.n)) 0) *
      Assn.list r.tankPtr0 (List.replicate r.tankRem0 0) *
      Assn.credits ((r.budget - x.preCost : ℕ) : ℤ)
  post := fun x args ret =>
    ⨆ (out : PcRecOut x.recIn.G x.recIn.dEff x.recIn.lam),
      let r := x.recIn
      ⌜PcRecPostPure K r args ret out⌝ *
      pcReadOnly r.c r.G r.Grev r.dEff r.lam *
      pcScratch r.c r.G.n *
      pcArena r.c r.nCap r.mCap r.state (r.pis0 ++ out.newPis) out.nexts1 out.heads1 out.tails1
        out.reps1 (r.edges0 ++ out.newEdges) (r.tankPtr0 + out.tankUsed) *
      sparseSet r.ssBase r.G.n r.A *
      Assn.list r.framePtr (List.replicate (r.A.card * (3 * r.G.n)) 0) *
      Assn.list (r.tankPtr0 + out.tankUsed) (List.replicate (r.tankRem0 - out.tankUsed) 0) *
      Assn.credits ((r.budget - pcRecCharge K r.G r.dEff r.lam out.chs r.A : ℕ) : ℤ) *
      Assn.gc

theorem pcCase1Fwd_meets {w K Kpre N : ℕ} {p : Program}
    {f stage1P stage2P Kro Ksm Kdet Kpre2 : ℕ}
    (hp : p.procs[f]? = some (pcCase1Fwd stage1P stage2P))
    (hs1 : Meets w p stage1P ((pcCase1FwdStage1Spec w K N).withCost fun x _ =>
      let r := x.recIn
      let Bout := outBall r.G r.A x.u (r.dEff : ℝ)
        (stopOut r.G r.A x.u r.dEff r.lam (r.lam + 9 * Nat.clog 2 r.G.n))
      Kro * (Bout.card + seenCard r.G.n x.gs1.core + seenCard r.G.n x.gs2.core + 1) +
        (Ksm + Kdet) * (Bout.card + 1) + 150))
    (hs2 : Meets w p stage2P (pcCase1FwdStage2Spec w K Kpre2 N))
    (hKpre2 : Kpre + 4 * Kro + 2 * (Ksm + Kdet) + 200 ≤ Kpre2)
    (hK : Kpre2 ≤ K) :
    Meets w p f (pcCase1FwdSpec w K Kpre N) := by
  sep_enter ⟨r, u, gs1, gs2, preCost⟩
    with hpre hcardN hcard2 huA hgs1 hgs2 hdone hfwd hcase1 hacc1 hacc2 hpreCost
  have hctxV := hpre.2.1
  have hAsub := hpre.2.2.1
  have hboundAll := hpre.2.2.2.2.2.2.2.2.2.2.2
  have hGval : r.G.IsValid := hctxV.1
  have hGnn : r.G.IsNonneg := hctxV.2.1
  have hlam1 : 1 ≤ r.lam := by have := hctxV.lam_ge_10000; omega
  have hlam_pos : (0 : ℝ) < (r.lam : ℝ) := hctxV.lam_pos_real
  have hd_nn : (0 : ℝ) ≤ (r.dEff : ℝ) := Nat.cast_nonneg r.dEff
  set io := iOut r.G r.A u (r.dEff : ℝ) (r.lam : ℝ)
  set ii := iIn r.G r.A u (r.dEff : ℝ) (r.lam : ℝ)
  have hstopO : stopOut r.G r.A u r.dEff r.lam (r.lam + 9 * Nat.clog 2 r.G.n) = io := stopOut_eq_iOut hlam1
  have hstopI : stopIn r.G r.A u r.dEff r.lam (r.lam + 9 * Nat.clog 2 r.G.n) = ii := stopIn_eq_iIn hlam1
  set Bout := outBall r.G r.A u (r.dEff : ℝ) io
  set BoutBar := r.A \ outBall r.G r.A u (r.dEff : ℝ) (io - 1)
  have hu_lt : u < r.G.n := Finset.mem_range.1 (hAsub huA)
  have hBoutBar_lt : BoutBar.card < N := by rw [← hcardN]; exact card_sdiff_outBall_lt huA hu_lt hd_nn
  have hBout_card_le : Bout.card ≤ r.G.degSum Bout + 1 := card_outBall_le_degSum_add_one hGval
  have hseen1 : seenCard r.G.n gs1.core ≤ r.G.degSum Bout + 1 := by
    have h1 := hacc1; rw [hstopO] at h1; change gs1.core.accesses ≤ r.G.degSum Bout at h1
    exact le_trans (seenCard_le_accesses_add_one hgs1.dij) (by omega)
  have hseen2 : seenCard r.G.n gs2.core ≤ r.G.degSum Bout + 1 := by
    have h2 := hacc2; rw [hstopO] at h2; change gs2.core.accesses ≤ r.G.degSum Bout at h2
    exact le_trans (seenCard_le_accesses_add_one (G := r.G.reverse) hgs2.dij) (by omega)
  set S0 := 3 * r.G.degSum Bout + 1
  set logN := Nat.log 2 r.G.n + 1
  have hlogN : 1 ≤ logN := Nat.succ_pos _
  have hS0_pos : 1 ≤ S0 := by omega
  set cS1 := Kro * (Bout.card + seenCard r.G.n gs1.core + seenCard r.G.n gs2.core + 1) +
      (Ksm + Kdet) * (Bout.card + 1) + 150
  set preCost2 := preCost + cS1 + 50
  have hpreCost2_le : preCost2 ≤ Kpre2 * logN * S0 := by
    have hpre_le : preCost ≤ Kpre * logN * S0 := by
      have := hpreCost; rw [hstopO] at this
      calc preCost ≤ Kpre * logN * (r.G.degSum Bout + 1) := this
        _ ≤ Kpre * logN * S0 := Nat.mul_le_mul_left _ (by omega)
    have hc1 : Kro * (Bout.card + seenCard r.G.n gs1.core + seenCard r.G.n gs2.core + 1) ≤ 4 * Kro * S0 := by
      have : Bout.card + seenCard r.G.n gs1.core + seenCard r.G.n gs2.core + 1 ≤ 4 * S0 := by omega
      calc _ ≤ Kro * (4 * S0) := Nat.mul_le_mul_left _ this
        _ = 4 * Kro * S0 := by ring
    have hc2 : (Ksm + Kdet) * (Bout.card + 1) ≤ 2 * (Ksm + Kdet) * S0 := by
      have : Bout.card + 1 ≤ 2 * S0 := by omega
      calc _ ≤ (Ksm + Kdet) * (2 * S0) := Nat.mul_le_mul_left _ this
        _ = 2 * (Ksm + Kdet) * S0 := by ring
    have hmulK : (Kpre + 4 * Kro + 2 * (Ksm + Kdet) + 200) * logN * S0 ≤ Kpre2 * logN * S0 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hKpre2)
    have h200 : 200 ≤ 200 * logN * S0 := le_mul_log_S hlogN hS0_pos
    have hc1L : 4 * Kro * S0 ≤ 4 * Kro * logN * S0 := mul_le_mul_log hlogN
    have hc2L : 2 * (Ksm + Kdet) * S0 ≤ 2 * (Ksm + Kdet) * logN * S0 := mul_le_mul_log hlogN
    have hexp : (Kpre + 4 * Kro + 2 * (Ksm + Kdet) + 200) * logN * S0 =
        Kpre * logN * S0 + 4 * Kro * logN * S0 + 2 * (Ksm + Kdet) * logN * S0 + 200 * logN * S0 := by ring
    omega
  set b1 := r.budget - preCost2
  obtain ⟨chRoot, hpiv⟩ :
      ∃ ch : PathCoverChoices r.G (r.dEff : ℝ) (r.lam : ℝ), ch.pivot r.A = u :=
    ⟨mkRootChoice hGnn (r.dEff : ℝ) (r.lam : ℝ) r.A u huA,
     mkRootChoice_pivot hGnn (r.dEff : ℝ) (r.lam : ℝ) r.A u huA⟩
  let chsDummy : List ℕ → PathCoverChoices r.G (r.dEff : ℝ) (r.lam : ℝ) := fun _ => chRoot
  have hfwd_ch : r.G.degSum (outBall r.G r.A (chRoot.pivot r.A) (r.dEff : ℝ)
      (iOut r.G r.A (chRoot.pivot r.A) (r.dEff : ℝ) (r.lam : ℝ))) ≤
      r.G.degSum (inBall r.G r.A (chRoot.pivot r.A) (r.dEff : ℝ)
      (iIn r.G r.A (chRoot.pivot r.A) (r.dEff : ℝ) (r.lam : ℝ))) := by simpa [hpiv, hstopO, hstopI] using hfwd
  have hcase1_ch : (r.G.degSum (outBall r.G r.A (chRoot.pivot r.A) (r.dEff : ℝ)
      (iOut r.G r.A (chRoot.pivot r.A) (r.dEff : ℝ) (r.lam : ℝ))) : ℝ) <
      (1 - eps (r.lam : ℝ)) * (r.G.degSum r.A : ℝ) := by simpa [hpiv, hstopO] using hcase1
  have hBout_eq : outBall r.G r.A u (r.dEff : ℝ) (iOut r.G r.A u (r.dEff : ℝ) (r.lam : ℝ)) = Bout := rfl
  have hBoutBar_eq : r.A \ outBall r.G r.A u (r.dEff : ℝ) (iOut r.G r.A u (r.dEff : ℝ) (r.lam : ℝ) - 1) = BoutBar := rfl
  have hb1_all : ∀ chs1, pcRecCharge K r.G r.dEff r.lam chs1 Bout ≤ b1 := by
    intro chs1
    have hcomb1 := case1Fwd_combine_eqs (K := K) hlam_pos hAsub hcard2 chRoot chsDummy chs1
      hfwd_ch hcase1_ch
    simp only [hpiv, hBout_eq, hBoutBar_eq] at hcomb1
    have hb := (hboundAll (combineChoices chRoot chsDummy chs1)).2.2.2
    rw [hcomb1.2.2.2.2] at hb
    have hmulK : Kpre2 * logN * S0 ≤ K * logN * S0 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hK)
    have hS0_le : K * logN * S0 ≤
        K * logN * (3 * r.G.degSum Bout +
          (layeredInterEdges (r.G.induce r.A)
            [pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) chsDummy [] BoutBar,
             pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) chs1 [] Bout]).length + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    dsimp only [b1, logN] at *
    omega
  have hpreCost2_le_bud : preCost2 ≤ r.budget := by
    have hcombD := case1Fwd_combine_eqs (K := K) hlam_pos hAsub hcard2 chRoot chsDummy chsDummy
      hfwd_ch hcase1_ch
    simp only [hpiv, hBout_eq, hBoutBar_eq] at hcombD
    have hb := (hboundAll (combineChoices chRoot chsDummy chsDummy)).2.2.2
    rw [hcombD.2.2.2.2] at hb
    have hmulK : Kpre2 * logN * S0 ≤ K * logN * S0 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hK)
    have hS0_le : K * logN * S0 ≤
        K * logN * (3 * r.G.degSum Bout +
          (layeredInterEdges (r.G.induce r.A)
            [pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) chsDummy [] BoutBar,
             pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) chsDummy [] Bout]).length + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    dsimp only [logN] at *
    omega
  have hfwd_io : r.G.degSum Bout ≤ r.G.degSum (inBall r.G r.A u (r.dEff : ℝ) ii) := by
    simpa [hstopO, hstopI] using hfwd
  have hcase1_io : (r.G.degSum Bout : ℝ) < (1 - eps (r.lam : ℝ)) * (r.G.degSum r.A : ℝ) := by
    simpa [hstopO] using hcase1
  have hBoutBar_lt' : (r.A \ outBall r.G r.A u (r.dEff : ℝ)
      (stopOut r.G r.A u r.dEff r.lam (r.lam + 9 * Nat.clog 2 r.G.n) - 1)).card < N := by
    rw [hstopO]; exact hBoutBar_lt
  have hb1_all' : ∀ chs1, pcRecCharge K r.G r.dEff r.lam chs1
      (outBall r.G r.A u (r.dEff : ℝ) (stopOut r.G r.A u r.dEff r.lam (r.lam + 9 * Nat.clog 2 r.G.n))) ≤ b1 :=
    fun chs1 => by rw [hstopO]; exact hb1_all chs1
  -- Read `out4 := mem[state + 2]`
  sep_apply (show pcArena r.c r.nCap r.mCap r.state r.pis0 r.nexts0 r.heads0 r.tails0 r.reps0
      r.edges0 r.tankPtr0 =
    Assn.list r.c.piArr (r.pis0 ++ List.replicate (r.nCap - r.pis0.length) 0) *
    Assn.list r.c.nextArr r.nexts0 *
    Assn.list r.c.headArr r.heads0 *
    Assn.list r.c.tailArr r.tails0 *
    Assn.list r.c.repArr r.reps0 *
    Assn.list r.c.edgeU (r.edges0.map (·.1) ++ List.replicate (r.mCap - r.edges0.length) 0) *
    Assn.list r.c.edgeV (r.edges0.map (·.2.1) ++ List.replicate (r.mCap - r.edges0.length) 0) *
    Assn.list r.c.edgeW (r.edges0.map (·.2.2) ++ List.replicate (r.mCap - r.edges0.length) 0) *
    Assn.list r.state [r.pis0.length, r.edges0.length, r.tankPtr0] from rfl)
  sep_step
  have hout4_v : out4 = r.tankPtr0 := by simpa using hout4
  subst hout4_v
  sep_apply (show Assn.list r.c.piArr (r.pis0 ++ List.replicate (r.nCap - r.pis0.length) 0) *
    Assn.list r.c.nextArr r.nexts0 *
    Assn.list r.c.headArr r.heads0 *
    Assn.list r.c.tailArr r.tails0 *
    Assn.list r.c.repArr r.reps0 *
    Assn.list r.c.edgeU (r.edges0.map (·.1) ++ List.replicate (r.mCap - r.edges0.length) 0) *
    Assn.list r.c.edgeV (r.edges0.map (·.2.1) ++ List.replicate (r.mCap - r.edges0.length) 0) *
    Assn.list r.c.edgeW (r.edges0.map (·.2.2) ++ List.replicate (r.mCap - r.edges0.length) 0) *
    Assn.list r.state [r.pis0.length, r.edges0.length, r.tankPtr0] =
    pcArena r.c r.nCap r.mCap r.state r.pis0 r.nexts0 r.heads0 r.tails0 r.reps0 r.edges0 r.tankPtr0 from rfl)
  let s1In : Case1FwdS1In := ⟨r, u, gs1, gs2, b1⟩
  sep_step from s1In
  rename Case1FwdS1Out _ _ _ => s1
  let s2In : Case1FwdS2In := ⟨r, u, b1, s1, preCost2⟩
  sep_step from s2In
  rename PcRecOut _ _ _ => outAll
  have houtAll_post : PcRecPostPure K r
      [r.c.ctx, r.state, r.ssBase, r.A.card, r.G.degSum r.A, r.framePtr] x outAll := by assumption
  have hx0 : x = 0 := houtAll_post.2.1
  have houtAll_post0 : PcRecPostPure K r
      [r.c.ctx, r.state, r.ssBase, r.A.card, r.G.degSum r.A, r.framePtr] 0 outAll := hx0 ▸ houtAll_post
  sep_step
  have hchg1 : pcRecCharge K r.G r.dEff r.lam s1.out1.chs Bout ≤ b1 := hb1_all s1.out1.chs
  dsimp only [s1In, s2In]
  rw [hstopO, show (outBall r.G r.A u (r.dEff : ℝ) io) = Bout from rfl]
  dsimp only [b1, preCost2, cS1] at hchg1 hpreCost2_le_bud ⊢
  omega

/-! ## Module -/

def case1FwdMod : Module String := ⟨[
  ("pcCase1FwdStage1", fun idx =>
    pcCase1FwdStage1 (idx "pcReadOutSide") (idx "pcRunSmallChild") (idx "arenaDetach")),
  ("pcCase1FwdStage2", fun idx =>
    pcCase1FwdStage2 (idx "pcRunLargeChild") (idx "addInterFwd") (idx "arenaMerge")),
  ("pcCase1Fwd", fun idx =>
    pcCase1Fwd (idx "pcCase1FwdStage1") (idx "pcCase1FwdStage2"))
]⟩

theorem case1FwdMod_noRand : case1FwdMod.NoRand := by
  unfold case1FwdMod
  wram_no_rand

end NegSSSP.PathCover
