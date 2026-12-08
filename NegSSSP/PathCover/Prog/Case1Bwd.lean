module

public import NegSSSP.PathCover.Prog.Case1Fwd
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Case 1 (backward) branch of `PathCover` (`pcCase1Bwd`)

This file implements and verifies the Case 1 backward branch of `PathCover(A)`, factored into two
3-call stages composed by a 2-call wrapper:

* `pcCase1BwdStage1` (`readIn + large + detach`): reads `Bin, BinPrev` from `(st2, md + 3)`, cleans
  up `(st1, st2, md)` to zero, runs the large recursive child `HinBar` on `BinBar = A \ BinPrev`
  in place on `ssBase`, and detaches `Bin`'s arena buckets into tank-carved `savedH, savedT`,
  returning `savedH`.
* `pcCase1BwdStage2` (`small + interMark + merge`): runs the small recursive child `Hin` on `Bin`
  in the frame scratch space, emits inter-layer edges from `Hin` (`[nLo, nHi)`) to `A \ Bin` via
  `pcAddInterMarked`, and merges `savedH, savedT` back into `headArr, tailArr`.
* `pcCase1Bwd`: reads `out4 := mem[state + 2]`, calls Stage 1 then Stage 2.

Also exports reusable pure helpers:
* `lam_ge_ten_thousand_log_pow4`: lowers `10000 * (log₂ (n + 2))^4 ≤ lam` to `10000 * (log₂ n)^4 ≤ lam`.
* `layer2_swap_interRange_and_slice`: 2-layer `interRangeEdges` + `arenaSlice_layer2_swap` bridge
  reused by both `Case1Bwd` and `Case2Bwd` (inner layer).
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std NegSSSP.Graph NegSSSP.Dijkstra NegSSSP.Wram

namespace NegSSSP.PathCover

/-! ## Pure model, work, and arena-slice helpers for Case 1 (backward) -/

/-- Lower `10000 * (log₂ (n + 2))^4 ≤ lam` (from `PcCtxValid`) to `10000 * (log₂ n)^4 ≤ lam`. -/
theorem lam_ge_ten_thousand_log_pow4 {n lam : ℕ}
    (hlam : 10000 * (Real.logb 2 ((n : ℝ) + 2)) ^ 4 ≤ (lam : ℝ)) :
    10000 * (Real.logb 2 (n : ℝ)) ^ 4 ≤ (lam : ℝ) := by
  by_cases hn0 : n = 0
  · subst hn0
    have hlog2 : (0 : ℝ) ≤ Real.logb 2 ((0 : ℝ) + 2) := by
      simp [Real.logb_self_eq_one]
    have hpow : (0 : ℝ) ≤ (Real.logb 2 ((0 : ℝ) + 2)) ^ 4 := by positivity
    simp only [Nat.cast_zero, Real.logb_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero]
    linarith
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
    have hlog_nn : 0 ≤ Real.logb 2 (n : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast Nat.pos_of_ne_zero hn0)
    have hlog_le : Real.logb 2 (n : ℝ) ≤ Real.logb 2 ((n : ℝ) + 2) :=
      Real.logb_le_logb_of_le (by norm_num) hn_pos (by linarith)
    have hpow_le : (Real.logb 2 (n : ℝ)) ^ 4 ≤ (Real.logb 2 ((n : ℝ) + 2)) ^ 4 :=
      pow_le_pow_left₀ hlog_nn hlog_le 4
    linarith

/-- One-step unfolding of `pathCoverInterWorkAt` in Case 1 (backward). -/
theorem interWorkAt_case1_bwd {G : Graph} {d lam : ℝ}
    (chs : List ℕ → PathCoverChoices G d lam) (pos : List ℕ)
    {A : Finset ℕ} (hd : 0 ≤ d) (hlam : 0 < lam) (hA : A ⊆ Finset.range G.n) (hge2 : 2 ≤ A.card)
    (hbwd : ¬ G.degSum (outBall G A ((chs pos).pivot A) d (iOut G A ((chs pos).pivot A) d lam)) ≤
      G.degSum (inBall G A ((chs pos).pivot A) d (iIn G A ((chs pos).pivot A) d lam)))
    (hcase1 : (G.degSum (inBall G A ((chs pos).pivot A) d (iIn G A ((chs pos).pivot A) d lam)) : ℝ) <
      (1 - eps lam) * (G.degSum A : ℝ)) :
    let u := (chs pos).pivot A
    let ii := iIn G A u d lam
    let Bin := inBall G A u d ii
    let BinBar := A \ inBall G A u d (ii - 1)
    let Hin := pathCoverAt G d lam chs (pos ++ [0]) Bin
    let HinBar := pathCoverAt G d lam chs (pos ++ [1]) BinBar
    pathCoverInterWorkAt G d lam chs pos A =
      (layeredInterEdges (G.induce A) [Hin, HinBar]).length +
        pathCoverInterWorkAt G d lam chs (pos ++ [0]) Bin +
        pathCoverInterWorkAt G d lam chs (pos ++ [1]) BinBar := by
  intro u ii Bin BinBar Hin HinBar
  have hu : u ∈ A := (chs pos).pivot_mem A (Finset.card_pos.1 (by omega))
  have hu_lt : u < G.n := Finset.mem_range.1 (hA hu)
  have hlt1 := card_inBall_lt_of_case1 hlam hu hcase1
  have hlt2 := card_sdiff_inBall_lt hu hu_lt hd (i := ii - 1)
  have hne0 : A.card ≠ 0 := by omega
  have hne1 : A.card ≠ 1 := by omega
  conv_lhs => rw [pathCoverInterWorkAt]
  simp only [hne0, hne1, ↓reduceIte, u, ii, Bin, BinBar, Hin, HinBar, hbwd, hcase1, hlt1, hlt2, ↓reduceDIte]

/-- Combine model, tank charge, and credit charge equations for Case 1 (backward). -/
theorem case1Bwd_combine_eqs {K : ℕ} {G : Graph} {dEff lam : ℕ}
    (hd : 0 ≤ (dEff : ℝ)) (hlam : 0 < (lam : ℝ))
    {A : Finset ℕ} (hA : A ⊆ Finset.range G.n) (hge2 : 2 ≤ A.card) {u : ℕ}
    (chRoot : PathCoverChoices G (dEff : ℝ) (lam : ℝ)) (hpiv : chRoot.pivot A = u)
    (chs0 chs1 : List ℕ → PathCoverChoices G (dEff : ℝ) (lam : ℝ))
    (hbwd : ¬ G.degSum (outBall G A u (dEff : ℝ) (iOut G A u (dEff : ℝ) (lam : ℝ))) ≤
      G.degSum (inBall G A u (dEff : ℝ) (iIn G A u (dEff : ℝ) (lam : ℝ))))
    (hcase1 : (G.degSum (inBall G A u (dEff : ℝ) (iIn G A u (dEff : ℝ) (lam : ℝ))) : ℝ) <
      (1 - eps (lam : ℝ)) * (G.degSum A : ℝ)) :
    let ii := iIn G A u (dEff : ℝ) (lam : ℝ)
    let Bin := inBall G A u (dEff : ℝ) ii
    let BinBar := A \ inBall G A u (dEff : ℝ) (ii - 1)
    let chsAll := combineChoices chRoot chs0 chs1
    let P1 := pathCoverAt G (dEff : ℝ) (lam : ℝ) chs0 [] Bin
    let P2 := pathCoverAt G (dEff : ℝ) (lam : ℝ) chs1 [] BinBar
    let sumDeg1 := ∑ v ∈ Finset.range P1.graph.n, G.deg (P1.proj v)
    pathCoverAt G (dEff : ℝ) (lam : ℝ) chsAll [] A = layeredProj (G.induce A) [P1, P2] ∧
    pathCoverScanWorkAt G (dEff : ℝ) (lam : ℝ) chsAll [] A =
      2 * G.degSum Bin + sumDeg1 +
        pathCoverScanWorkAt G (dEff : ℝ) (lam : ℝ) chs0 [] Bin +
        pathCoverScanWorkAt G (dEff : ℝ) (lam : ℝ) chs1 [] BinBar ∧
    pathCoverInterWorkAt G (dEff : ℝ) (lam : ℝ) chsAll [] A =
      (layeredInterEdges (G.induce A) [P1, P2]).length +
        pathCoverInterWorkAt G (dEff : ℝ) (lam : ℝ) chs0 [] Bin +
        pathCoverInterWorkAt G (dEff : ℝ) (lam : ℝ) chs1 [] BinBar ∧
    pathCoverCallsAt G (dEff : ℝ) (lam : ℝ) chsAll [] A =
      1 + pathCoverCallsAt G (dEff : ℝ) (lam : ℝ) chs0 [] Bin +
        pathCoverCallsAt G (dEff : ℝ) (lam : ℝ) chs1 [] BinBar ∧
    pcTankCharge G dEff lam chsAll A =
      64 * (2 * G.degSum Bin + sumDeg1 + 1) +
        pcTankCharge G dEff lam chs0 Bin +
        pcTankCharge G dEff lam chs1 BinBar ∧
    pcRecCharge K G dEff lam chsAll A =
      K * (Nat.log 2 G.n + 1) *
        (2 * G.degSum Bin + sumDeg1 + (layeredInterEdges (G.induce A) [P1, P2]).length + 1) +
        pcRecCharge K G dEff lam chs0 Bin +
        pcRecCharge K G dEff lam chs1 BinBar := by
  intro ii Bin BinBar chsAll P1 P2 sumDeg1
  have hroot : (chsAll []).pivot A = u := by simp [chsAll, hpiv]
  have hbwd' : ¬ G.degSum (outBall G A ((chsAll []).pivot A) (dEff : ℝ)
        (iOut G A ((chsAll []).pivot A) (dEff : ℝ) (lam : ℝ))) ≤
      G.degSum (inBall G A ((chsAll []).pivot A) (dEff : ℝ)
        (iIn G A ((chsAll []).pivot A) (dEff : ℝ) (lam : ℝ))) := by
    rw [hroot]; exact hbwd
  have hcase1' : (G.degSum (inBall G A ((chsAll []).pivot A) (dEff : ℝ)
      (iIn G A ((chsAll []).pivot A) (dEff : ℝ) (lam : ℝ))) : ℝ) <
      (1 - eps (lam : ℝ)) * (G.degSum A : ℝ) := by
    rw [hroot]; exact hcase1
  have hP1 : pathCoverAt G (dEff : ℝ) (lam : ℝ) chsAll [0] Bin = P1 := by
    rw [pathCoverAt_shift]; exact pathCoverAt_congr fun q => rfl
  have hP2 : pathCoverAt G (dEff : ℝ) (lam : ℝ) chsAll [1] BinBar = P2 := by
    rw [pathCoverAt_shift]; exact pathCoverAt_congr fun q => rfl
  have hsw1 : pathCoverScanWorkAt G (dEff : ℝ) (lam : ℝ) chsAll [0] Bin =
      pathCoverScanWorkAt G (dEff : ℝ) (lam : ℝ) chs0 [] Bin := by
    rw [pathCoverScanWorkAt_shift]; exact pathCoverScanWorkAt_congr fun q => rfl
  have hsw2 : pathCoverScanWorkAt G (dEff : ℝ) (lam : ℝ) chsAll [1] BinBar =
      pathCoverScanWorkAt G (dEff : ℝ) (lam : ℝ) chs1 [] BinBar := by
    rw [pathCoverScanWorkAt_shift]; exact pathCoverScanWorkAt_congr fun q => rfl
  have hiw1 : pathCoverInterWorkAt G (dEff : ℝ) (lam : ℝ) chsAll [0] Bin =
      pathCoverInterWorkAt G (dEff : ℝ) (lam : ℝ) chs0 [] Bin := by
    rw [pathCoverInterWorkAt_shift]; exact pathCoverInterWorkAt_congr fun q => rfl
  have hiw2 : pathCoverInterWorkAt G (dEff : ℝ) (lam : ℝ) chsAll [1] BinBar =
      pathCoverInterWorkAt G (dEff : ℝ) (lam : ℝ) chs1 [] BinBar := by
    rw [pathCoverInterWorkAt_shift]; exact pathCoverInterWorkAt_congr fun q => rfl
  have hc1 : pathCoverCallsAt G (dEff : ℝ) (lam : ℝ) chsAll [0] Bin =
      pathCoverCallsAt G (dEff : ℝ) (lam : ℝ) chs0 [] Bin := by
    rw [pathCoverCallsAt_shift]; exact pathCoverCallsAt_congr fun q => rfl
  have hc2 : pathCoverCallsAt G (dEff : ℝ) (lam : ℝ) chsAll [1] BinBar =
      pathCoverCallsAt G (dEff : ℝ) (lam : ℝ) chs1 [] BinBar := by
    rw [pathCoverCallsAt_shift]; exact pathCoverCallsAt_congr fun q => rfl
  have hpc : pathCoverAt G (dEff : ℝ) (lam : ℝ) chsAll [] A = layeredProj (G.induce A) [P1, P2] := by
    have h := pathCoverAt_case1_bwd chsAll [] hd hlam hA hge2 hbwd' hcase1'
    simp only [List.nil_append, hroot] at h
    rwa [hP1, hP2] at h
  have hsw : pathCoverScanWorkAt G (dEff : ℝ) (lam : ℝ) chsAll [] A =
      2 * G.degSum Bin + sumDeg1 +
        pathCoverScanWorkAt G (dEff : ℝ) (lam : ℝ) chs0 [] Bin +
        pathCoverScanWorkAt G (dEff : ℝ) (lam : ℝ) chs1 [] BinBar := by
    have hu : u ∈ A := by rw [← hroot]; exact (chsAll []).pivot_mem A (Finset.card_pos.1 (by omega))
    have hu_lt : u < G.n := Finset.mem_range.1 (hA hu)
    have hlt1 := card_inBall_lt_of_case1 hlam hu hcase1
    have hlt2 := card_sdiff_inBall_lt hu hu_lt hd (i := ii - 1)
    dsimp only [ii] at hlt2
    conv_lhs => rw [pathCoverScanWorkAt]
    simp only [show A.card ≠ 0 by omega, show A.card ≠ 1 by omega, ↓reduceIte, hroot, hbwd,
      hcase1, hlt1, hlt2, ↓reduceDIte, List.nil_append]
    rw [hP1, hsw1, hsw2]
  have hiw : pathCoverInterWorkAt G (dEff : ℝ) (lam : ℝ) chsAll [] A =
      (layeredInterEdges (G.induce A) [P1, P2]).length +
        pathCoverInterWorkAt G (dEff : ℝ) (lam : ℝ) chs0 [] Bin +
        pathCoverInterWorkAt G (dEff : ℝ) (lam : ℝ) chs1 [] BinBar := by
    have h := interWorkAt_case1_bwd chsAll [] hd hlam hA hge2 hbwd' hcase1'
    simp only [List.nil_append, hroot] at h
    rwa [hP1, hP2, hiw1, hiw2] at h
  have hcalls : pathCoverCallsAt G (dEff : ℝ) (lam : ℝ) chsAll [] A =
      1 + pathCoverCallsAt G (dEff : ℝ) (lam : ℝ) chs0 [] Bin +
        pathCoverCallsAt G (dEff : ℝ) (lam : ℝ) chs1 [] BinBar := by
    have hu : u ∈ A := by rw [← hroot]; exact (chsAll []).pivot_mem A (Finset.card_pos.1 (by omega))
    have hu_lt : u < G.n := Finset.mem_range.1 (hA hu)
    have hlt1 := card_inBall_lt_of_case1 hlam hu hcase1
    have hlt2 := card_sdiff_inBall_lt hu hu_lt hd (i := ii - 1)
    dsimp only [ii] at hlt2
    conv_lhs => rw [pathCoverCallsAt]
    simp only [show A.card ≠ 0 by omega, show A.card ≠ 1 by omega, ↓reduceIte, hroot, hbwd,
      hcase1, hlt1, hlt2, ↓reduceDIte, List.nil_append]
    rw [hc1, hc2]
  have htank : pcTankCharge G dEff lam chsAll A =
      64 * (2 * G.degSum Bin + sumDeg1 + 1) +
        pcTankCharge G dEff lam chs0 Bin +
        pcTankCharge G dEff lam chs1 BinBar := by
    unfold pcTankCharge; rw [hsw, hcalls]; ring
  have hrec : pcRecCharge K G dEff lam chsAll A =
      K * (Nat.log 2 G.n + 1) *
        (2 * G.degSum Bin + sumDeg1 + (layeredInterEdges (G.induce A) [P1, P2]).length + 1) +
        pcRecCharge K G dEff lam chs0 Bin +
        pcRecCharge K G dEff lam chs1 BinBar := by
    unfold pcRecCharge pathCoverWorkAt; rw [hsw, hiw, hcalls]; ring
  exact ⟨hpc, hsw, hiw, hcalls, htank, hrec⟩

/-- Pure 2-layer `interRangeEdges` + `arenaSlice_layer2_swap` bridge: combines a layer-1 slice `P2`
at `[n0, n0 + n2)` and a layer-0 slice `P1` at `[n0 + n2, n0 + n2 + n1)` (with `A1` detached
between them and merged back afterward) plus `interRangeEdges` over `[n0 + n2, n0 + n2 + n1)` into
an `ArenaSlice` for `layeredProj (G.induce A) [P1, P2]`.

Reused by both `Case1Bwd` (`[Hin, HinBar]`, `allow = A, forbid = Bin`) and `Case2Bwd` inner layer
(`[Hmid, HinTilde]`, `allow = Bout, forbid = Bin`). -/
theorem layer2_swap_interRange_and_slice {G : Graph} (hGval : G.IsValid) (hGnn : G.IsNonneg)
    {A A1 A2 allow forbid : Finset ℕ}
    (hA1_sub : A1 ⊆ A) (hA2_sub : A2 ⊆ A) (hA_union : A = A1 ∪ A2)
    (hallow_sub : allow ⊆ Finset.range G.n)
    {P1 P2 : RepProj}
    (hP1_v : P1.IsValid (G.induce A1)) (hP2_v : P2.IsValid (G.induce A2))
    (hP1_in : P1.ProjIn A1) (hP2_in : P2.ProjIn A2)
    (hallow_iff : ∀ v < G.n, (v ∈ allow ∧ v ∉ forbid) ↔ v ∈ A ∧ P1.rep v = none ∧ (P2.rep v).isSome)
    {n0 : ℕ} {pis0 newPis2 newPis1 : List ℕ}
    {newEdges2 newEdges1 : List (ℕ × ℕ × ℕ)}
    {buckets0 buckets2 bucketsDet buckets1 : ℕ → List ℕ}
    {reps0 reps2 reps1 : List ℕ} {σ2 σ1 : ℕ → ℕ}
    (hpis0_len : pis0.length = n0)
    (hbuck0_nil : ∀ v ∈ A, buckets0 v = [])
    (hslice2 : ArenaSlice G A2 n0 newPis2 newEdges2 buckets0 buckets2 reps0 reps2 P2 σ2)
    (hdet_eq : ∀ v, bucketsDet v = if v ∈ A1 then [] else buckets2 v)
    (hslice1 : ArenaSlice G A1 (n0 + P2.graph.n) newPis1 newEdges1 bucketsDet buckets1 reps2 reps1 P1 σ1)
    {detList : List ℕ} (hdet_set : detList.toFinset = A1) :
    let pisAll := pis0 ++ newPis2 ++ newPis1
    let eInter := interRangeEdges G pisAll reps1 allow forbid (n0 + P2.graph.n) P1.graph.n
    let σ := swapBij P1.graph.n P2.graph.n σ1 σ2
    let bEnd := fun v => if v ∈ detList then buckets1 v ++ buckets2 v else buckets1 v
    (castEdges eInter).Perm
      (mapEdgeEnds (fun x => n0 + σ x) (layeredInterEdges (G.induce A) [P1, P2])) ∧
    eInter.length = (layeredInterEdges (G.induce A) [P1, P2]).length ∧
    ArenaSlice G A n0 (newPis2 ++ newPis1) (newEdges2 ++ newEdges1 ++ eInter)
      buckets0 bEnd reps0 reps1 (layeredProj (G.induce A) [P1, P2]) σ := by
  intro pisAll eInter σ bEnd
  have hP1_A : P1.IsValid (G.induce A) := RepProj.isValid_induce_mono hP1_v hA1_sub
  have hP2_A : P2.IsValid (G.induce A) := RepProj.isValid_induce_mono hP2_v hA2_sub
  have hP1_inA : P1.ProjIn A := fun x hx => hA1_sub (hP1_in x hx)
  have hpis_get : ∀ x < P1.graph.n, pisAll.getD (n0 + P2.graph.n + σ1 x) 0 = P1.proj x := by
    intro x hx
    have hσ1_lt := hslice1.2.1.1 x hx
    have hlen2 : (pis0 ++ newPis2).length = n0 + P2.graph.n := by
      rw [List.length_append, hpis0_len, hslice2.1]
    have hidx : n0 + P2.graph.n + σ1 x < pisAll.length := by
      simp only [pisAll, List.length_append, hpis0_len, hslice2.1, hslice1.1]; omega
    rw [List.getD_eq_getElem _ _ hidx]
    simp only [pisAll]
    rw [List.getElem_append_right (by omega)]
    have hσ1_len : σ1 x < newPis1.length := hslice1.1.symm ▸ hσ1_lt
    have h1 := hslice1.2.2.1 x hx
    have hidx_eq : n0 + P2.graph.n + σ1 x - (pis0 ++ newPis2).length = σ1 x := by omega
    simp only [hidx_eq]
    rw [← List.getD_eq_getElem _ 0 hσ1_len]
    exact h1
  have hreps_for_inter : ∀ v ∈ allow, v ∉ forbid → ∀ y, P2.rep v = some y →
      reps1.getD v 0 = n0 + σ2 y := by
    intro v hv_al hv_nf y hy
    have hv_lt : v < G.n := Finset.mem_range.1 (hallow_sub hv_al)
    have hr1_none : P1.rep v = none := ((hallow_iff v hv_lt).1 ⟨hv_al, hv_nf⟩).2.1
    have h1 := hslice1.2.2.2.2.2.2.2 v hv_lt
    rw [hr1_none] at h1
    have h2 := hslice2.2.2.2.2.2.2.2 v hv_lt
    rw [hy] at h2
    rw [h1, h2]
  have hinter_perm : (castEdges eInter).Perm
      (mapEdgeEnds (fun x => n0 + σ x) (layeredInterEdges (G.induce A) [P1, P2])) :=
    interRangeEdges_perm_layer2 hGval hGnn hP1_A hP2_A hP1_inA hallow_iff
      hslice1.2.1 hslice2.2.1 hpis_get hreps_for_inter
  have hinter_len : eInter.length = (layeredInterEdges (G.induce A) [P1, P2]).length := by
    have := hinter_perm.length_eq
    simpa [castEdges, mapEdgeEnds] using this
  have hb_in : ∀ v ∈ A, (bEnd v).Nodup ∧
      ∀ z, z ∈ bEnd v ↔
        (∃ x < P1.graph.n, P1.proj x = v ∧ z = n0 + P2.graph.n + σ1 x) ∨
        (∃ x < P2.graph.n, P2.proj x = v ∧ z = n0 + σ2 x) := by
    intro v hvA
    have hv_mem_det : v ∈ detList ↔ v ∈ A1 := by rw [← List.mem_toFinset, hdet_set]
    by_cases hv1 : v ∈ A1
    · have hnd1 := (hslice1.2.2.2.2.1 v hv1).1
      have hiff1 := (hslice1.2.2.2.2.1 v hv1).2
      have hv_det : v ∈ detList := hv_mem_det.2 hv1
      by_cases hv2 : v ∈ A2
      · have hnd2 := (hslice2.2.2.2.2.1 v hv2).1
        have hiff2 := (hslice2.2.2.2.2.1 v hv2).2
        refine ⟨?_, ?_⟩
        · simp only [bEnd, hv_det, ↓reduceIte]
          rw [List.nodup_append]
          refine ⟨hnd1, hnd2, fun z hz1 z' hz2 hzz => ?_⟩
          subst hzz
          obtain ⟨x1, hx1, _, hz1_eq⟩ := (hiff1 z).1 hz1
          obtain ⟨x2, hx2, _, hz2_eq⟩ := (hiff2 z).1 hz2
          have := hslice2.2.1.1 x2 hx2; omega
        · intro z; simp only [bEnd, hv_det, ↓reduceIte, List.mem_append, hiff1, hiff2]
      · have hnot2 : ¬ ∃ x < P2.graph.n, P2.proj x = v := by
          rintro ⟨x, hx, rfl⟩; exact hv2 (hP2_in x hx)
        have hb2_nil : buckets2 v = [] := by
          rw [hslice2.2.2.2.2.2.1 v hv2, hbuck0_nil v hvA]
        refine ⟨by simp [bEnd, hv_det, hb2_nil, hnd1], ?_⟩
        intro z; simp only [bEnd, hv_det, hb2_nil, ↓reduceIte, List.append_nil, hiff1]
        constructor
        · exact Or.inl
        · rintro (h | ⟨x, hx, hpx, _⟩)
          · exact h
          · exact absurd ⟨x, hx, hpx⟩ hnot2
    · have hv2 : v ∈ A2 := by
        rw [hA_union] at hvA; rcases Finset.mem_union.1 hvA with h | h
        · exact absurd h hv1
        · exact h
      have hv_ndet : v ∉ detList := fun h => hv1 (hv_mem_det.1 h)
      have hb1_eq : buckets1 v = buckets2 v := by
        rw [hslice1.2.2.2.2.2.1 v hv1, hdet_eq v]; simp [hv1]
      have hnd2 := (hslice2.2.2.2.2.1 v hv2).1
      have hiff2 := (hslice2.2.2.2.2.1 v hv2).2
      have hnot1 : ¬ ∃ x < P1.graph.n, P1.proj x = v := by
        rintro ⟨x, hx, rfl⟩; exact hv1 (hP1_in x hx)
      refine ⟨by simp [bEnd, hv_ndet, hb1_eq, hnd2], ?_⟩
      intro z; simp only [bEnd, hv_ndet, hb1_eq, ↓reduceIte, hiff2]
      constructor
      · exact Or.inr
      · rintro (⟨x, hx, hpx, _⟩ | h)
        · exact absurd ⟨x, hx, hpx⟩ hnot1
        · exact h
  have hb_out : ∀ v, v ∉ A → bEnd v = buckets0 v := by
    intro v hvA
    have hv1 : v ∉ A1 := fun h => hvA (hA1_sub h)
    have hv2 : v ∉ A2 := fun h => hvA (hA2_sub h)
    have hv_ndet : v ∉ detList := fun h => hv1 (by rwa [← List.mem_toFinset, hdet_set] at h)
    simp only [bEnd, hv_ndet, ↓reduceIte]
    rw [hslice1.2.2.2.2.2.1 v hv1, hdet_eq v]; simp [hv1, hslice2.2.2.2.2.2.1 v hv2]
  have hr_val : ∀ v < G.n, match layeredRep [P1, P2] v with
      | some x => reps1.getD v 0 = n0 + σ x
      | none => reps1.getD v 0 = reps0.getD v 0 := by
    intro v hv
    have h1 := hslice1.2.2.2.2.2.2.2 v hv
    have h2 := hslice2.2.2.2.2.2.2.2 v hv
    cases hr1 : P1.rep v with
    | some x =>
      rw [hr1] at h1
      have hx_lt : x < P1.graph.n := (hP1_v.2.2 v x hr1).1
      simp only [layeredRep, hr1, σ, swapBij, hx_lt, ↓reduceIte]
      omega
    | none =>
      rw [hr1] at h1
      cases hr2 : P2.rep v with
      | some y =>
        rw [hr2] at h2
        simp only [layeredRep, hr1, hr2, Option.map_some, σ, swapBij,
          show ¬ (y + P1.graph.n < P1.graph.n) by omega, ↓reduceIte, Nat.add_sub_cancel]
        rw [h1, h2]
      | none =>
        rw [hr2] at h2
        simp only [layeredRep, hr1, hr2, Option.map_none]
        rw [h1, h2]
  exact ⟨hinter_perm, hinter_len,
    arenaSlice_layer2_swap hP1_A hP2_A hslice1.1 hslice2.1 hslice1.2.1 hslice2.2.1
      hslice1.2.2.1 hslice2.2.2.1 hslice1.2.2.2.1 hslice2.2.2.2.1 hinter_perm
      hb_in hb_out hslice1.2.2.2.2.2.2.1 hr_val⟩

/-! ## Stage 1 of Case 1 (backward): `readIn + large + detach` (3 calls) -/

/-- Stage 1 of Case 1 (backward): reads `Bin, BinPrev` from `(st2, md + 3)` and cleans up
`(st1, st2, md)` to zero, runs the large recursive child `HinBar` on `BinBar = A \ BinPrev` in
place on `ssBase`, and detaches `Bin`'s arena buckets into tank-carved `savedH, savedT`,
returning `savedH`. -/
wram_def pcCase1BwdStage1 (readInP largeP detachP : ℕ)
    (ctx, state, ssBase, lenA, degA, framePtr) {
  out4 := readInP(ctx, state)
  bIn := mem[out4 + 0]
  nIn := mem[out4 + 1]
  bInPrev := mem[out4 + 2]
  lenInPrev := mem[out4 + 3]
  x := largeP(ctx, state, ssBase, lenA, degA, framePtr, bInPrev, lenInPrev)
  headArr := mem[ctx + 21]
  tailArr := mem[ctx + 22]
  savedH := mem[state + 2]
  savedT := savedH + nIn
  mem[state + 2] := savedT + nIn
  x := detachP(headArr, tailArr, bIn, nIn, savedH, savedT)
  return savedH
}

/-- Input for `pcCase1BwdStage1`. -/
structure Case1BwdS1In where
  recIn : PcRecIn
  u : ℕ
  gs1 : GrowSide
  gs2 : GrowSide
  b1 : ℕ

/-- Existential output of `pcCase1BwdStage1`. -/
structure Case1BwdS1Out (G : Graph) (dEff lam : ℕ) where
  ballList : List ℕ
  prevList : List ℕ
  out1 : PcRecOut G dEff lam

def pcCase1BwdStage1Spec (w K N : ℕ) : Spec Case1BwdS1In where
  pre := fun x args =>
    let r := x.recIn
    let bStop := r.lam + 9 * Nat.clog 2 r.G.n
    let Bout := outBall r.G r.A x.u (r.dEff : ℝ) (stopOut r.G r.A x.u r.dEff r.lam bStop)
    let Bin := inBall r.G r.A x.u (r.dEff : ℝ) (stopIn r.G r.A x.u r.dEff r.lam bStop)
    let BinBar := r.A \ inBall r.G r.A x.u (r.dEff : ℝ) (stopIn r.G r.A x.u r.dEff r.lam bStop - 1)
    ⌜args = [r.c.ctx, r.state, r.ssBase, r.A.card, r.G.degSum r.A, r.framePtr] ∧
      PcRecPrePure w K r args ∧
      r.A.card = N ∧ 2 ≤ r.A.card ∧ x.u ∈ r.A ∧
      GrowSideInv r.G (graphWAdj r.G) r.A x.u r.dEff r.lam bStop x.gs1 ∧
      GrowSideInv r.G.reverse (graphWAdj r.Grev) r.A x.u r.dEff r.lam bStop x.gs2 ∧
      x.gs2.done = true ∧
      ¬ r.G.degSum Bout ≤ r.G.degSum Bin ∧
      (r.G.degSum Bin : ℝ) < (1 - eps (r.lam : ℝ)) * (r.G.degSum r.A : ℝ) ∧
      BinBar.card < N ∧
      (∀ chs1, pcRecCharge K r.G r.dEff r.lam chs1 BinBar ≤ x.b1)⌝ *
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
      Assn.credits (x.b1 : ℤ)
  post := fun x args ret =>
    ⨆ (s1 : Case1BwdS1Out x.recIn.G x.recIn.dEff x.recIn.lam),
      let r := x.recIn
      let ii := iIn r.G r.A x.u (r.dEff : ℝ) (r.lam : ℝ)
      let Bin := inBall r.G r.A x.u (r.dEff : ℝ) ii
      let BinPrev := inBall r.G r.A x.u (r.dEff : ℝ) (ii - 1)
      let BinBar := r.A \ BinPrev
      let bIn := r.tankPtr0 + 4
      let bInPrev := bIn + Bin.card
      let usedRI := 4 + 3 * Bin.card
      let savedH := r.tankPtr0 + usedRI + s1.out1.tankUsed
      let savedT := savedH + Bin.card
      let used1 := usedRI + s1.out1.tankUsed + 2 * Bin.card
      let headsDet := (List.range r.G.n).map fun v => if v ∈ s1.ballList then 0 else s1.out1.heads1.getD v 0
      let tailsDet := (List.range r.G.n).map fun v => if v ∈ s1.ballList then 0 else s1.out1.tails1.getD v 0
      let sHList := s1.ballList.map fun v => s1.out1.heads1.getD v 0
      let sTList := s1.ballList.map fun v => s1.out1.tails1.getD v 0
      let r1 : PcRecIn := {
        G := r.G, Grev := r.Grev, dEff := r.dEff, lam := r.lam,
        nCap := r.nCap, mCap := r.mCap, c := r.c, state := r.state,
        ssBase := r.ssBase, framePtr := r.framePtr,
        A := BinBar, pis0 := r.pis0, nexts0 := r.nexts0, heads0 := r.heads0,
        tails0 := r.tails0, reps0 := r.reps0, buckets0 := r.buckets0,
        edges0 := r.edges0, tankPtr0 := r.tankPtr0 + usedRI,
        tankRem0 := r.tankRem0 - usedRI, budget := x.b1 }
      ⌜args = [r.c.ctx, r.state, r.ssBase, r.A.card, r.G.degSum r.A, r.framePtr] ∧
        ret = savedH ∧
        s1.ballList.Nodup ∧ s1.ballList.toFinset = Bin ∧ s1.ballList.length = Bin.card ∧
        s1.prevList.Nodup ∧ s1.prevList.toFinset = BinPrev ∧ s1.prevList.length = BinPrev.card ∧
        PcRecPostPure K r1 [r.c.ctx, r.state, r.ssBase, BinBar.card, r.G.degSum BinBar, r.framePtr] 0 s1.out1 ∧
        used1 ≤ r.tankRem0⌝ *
      pcReadOnly r.c r.G r.Grev r.dEff r.lam *
      pcScratch r.c r.G.n *
      pcArena r.c r.nCap r.mCap r.state (r.pis0 ++ s1.out1.newPis) s1.out1.nexts1 headsDet tailsDet
        s1.out1.reps1 (r.edges0 ++ s1.out1.newEdges) (r.tankPtr0 + used1) *
      sparseSet r.ssBase r.G.n r.A *
      Assn.list r.framePtr (List.replicate (r.A.card * (3 * r.G.n)) 0) *
      Assn.list r.tankPtr0 [bIn, Bin.card, bInPrev, BinPrev.card] *
      Assn.list bIn s1.ballList *
      Assn.list bInPrev s1.prevList *
      Assn.list savedH sHList *
      Assn.list savedT sTList *
      Assn.list (r.tankPtr0 + used1) (List.replicate (r.tankRem0 - used1) 0) *
      Assn.credits ((x.b1 - pcRecCharge K r.G r.dEff r.lam s1.out1.chs BinBar : ℕ) : ℤ) *
      Assn.gc

private def pcArenaBody1B (c : PcCtx) (nCap mCap : ℕ)
    (pis nexts heads tails reps : List ℕ) (edges : List (ℕ × ℕ × ℕ)) : Assn :=
  Assn.list c.piArr (pis ++ List.replicate (nCap - pis.length) 0) *
  Assn.list c.nextArr nexts * Assn.list c.headArr heads *
  Assn.list c.tailArr tails * Assn.list c.repArr reps *
  Assn.list c.edgeU (edges.map (·.1) ++ List.replicate (mCap - edges.length) 0) *
  Assn.list c.edgeV (edges.map (·.2.1) ++ List.replicate (mCap - edges.length) 0) *
  Assn.list c.edgeW (edges.map (·.2.2) ++ List.replicate (mCap - edges.length) 0)

private theorem pcArena_eq_body1B (c : PcCtx) (nCap mCap state : ℕ)
    (pis nexts heads tails reps : List ℕ) (edges : List (ℕ × ℕ × ℕ)) (tankPtr : ℕ) :
    pcArena c nCap mCap state pis nexts heads tails reps edges tankPtr =
      pcArenaBody1B c nCap mCap pis nexts heads tails reps edges *
      Assn.list state [pis.length, edges.length, tankPtr] := rfl

private theorem pcArenaBody1B_def (c : PcCtx) (nCap mCap : ℕ)
    (pis nexts heads tails reps : List ℕ) (edges : List (ℕ × ℕ × ℕ)) :
    pcArenaBody1B c nCap mCap pis nexts heads tails reps edges =
      Assn.list c.piArr (pis ++ List.replicate (nCap - pis.length) 0) *
      Assn.list c.nextArr nexts * Assn.list c.headArr heads *
      Assn.list c.tailArr tails * Assn.list c.repArr reps *
      Assn.list c.edgeU (edges.map (·.1) ++ List.replicate (mCap - edges.length) 0) *
      Assn.list c.edgeV (edges.map (·.2.1) ++ List.replicate (mCap - edges.length) 0) *
      Assn.list c.edgeW (edges.map (·.2.2) ++ List.replicate (mCap - edges.length) 0) := rfl

private def pcArenaNoHT1B (c : PcCtx) (nCap mCap : ℕ)
    (pis nexts reps : List ℕ) (edges : List (ℕ × ℕ × ℕ)) : Assn :=
  Assn.list c.piArr (pis ++ List.replicate (nCap - pis.length) 0) *
  Assn.list c.nextArr nexts * Assn.list c.repArr reps *
  Assn.list c.edgeU (edges.map (·.1) ++ List.replicate (mCap - edges.length) 0) *
  Assn.list c.edgeV (edges.map (·.2.1) ++ List.replicate (mCap - edges.length) 0) *
  Assn.list c.edgeW (edges.map (·.2.2) ++ List.replicate (mCap - edges.length) 0)

private theorem pcArena_eq_noHT1B (c : PcCtx) (nCap mCap state : ℕ)
    (pis nexts heads tails reps : List ℕ) (edges : List (ℕ × ℕ × ℕ)) (tankPtr : ℕ) :
    pcArena c nCap mCap state pis nexts heads tails reps edges tankPtr =
      pcArenaNoHT1B c nCap mCap pis nexts reps edges *
      Assn.list c.headArr heads * Assn.list c.tailArr tails *
      Assn.list state [pis.length, edges.length, tankPtr] := by
  unfold pcArena pcArenaNoHT1B; ac_rfl

private def pcArenaNoNHT1B (c : PcCtx) (nCap mCap state : ℕ)
    (pis reps : List ℕ) (edges : List (ℕ × ℕ × ℕ)) (tankPtr : ℕ) : Assn :=
  Assn.list c.piArr (pis ++ List.replicate (nCap - pis.length) 0) *
  Assn.list c.repArr reps *
  Assn.list c.edgeU (edges.map (·.1) ++ List.replicate (mCap - edges.length) 0) *
  Assn.list c.edgeV (edges.map (·.2.1) ++ List.replicate (mCap - edges.length) 0) *
  Assn.list c.edgeW (edges.map (·.2.2) ++ List.replicate (mCap - edges.length) 0) *
  Assn.list state [pis.length, edges.length, tankPtr]

private theorem pcArena_eq_noNHT1B (c : PcCtx) (nCap mCap state : ℕ)
    (pis nexts heads tails reps : List ℕ) (edges : List (ℕ × ℕ × ℕ)) (tankPtr : ℕ) :
    pcArena c nCap mCap state pis nexts heads tails reps edges tankPtr =
      pcArenaNoNHT1B c nCap mCap state pis reps edges tankPtr *
      Assn.list c.nextArr nexts * Assn.list c.headArr heads * Assn.list c.tailArr tails := by
  unfold pcArena pcArenaNoNHT1B; ac_rfl

private def pcScratchNoTM1B (c : PcCtx) (n : ℕ) : Assn :=
  Assn.list c.st1 (List.replicate (dijStateSize n) 0) *
  Assn.list c.st2 (List.replicate (dijStateSize n) 0) *
  Assn.list c.md (List.replicate 6 0) *
  Assn.list c.tmpMark2 (List.replicate n 0) *
  Assn.list c.parOut (List.replicate n 0) *
  Assn.list c.parIn (List.replicate n 0)

private theorem pcScratch_eq_noTM1B (c : PcCtx) (n : ℕ) :
    pcScratch c n = pcScratchNoTM1B c n * Assn.list c.tmpMark (List.replicate n 0) := by
  unfold pcScratch pcScratchNoTM1B; ac_rfl

attribute [local irreducible] wadjNat offsets targets wTargetsNat outAdj
  dijState sparseSet growMeta pcArenaBody1B pcArenaNoHT1B pcScratchNoTM1B in
theorem pcCase1BwdStage1_meets {w K N : ℕ} {p : Program}
    {f readInP largeP detachP Kri Klg Kdet : ℕ}
    (hp : p.procs[f]? = some (pcCase1BwdStage1 readInP largeP detachP))
    (hri : Meets w p readInP ((pcReadInSideSpec w).withCost fun x _ =>
      let Bin := inBall x.G x.A x.u (x.dEff : ℝ)
        (stopIn x.G x.A x.u x.dEff x.lam (x.lam + 9 * Nat.clog 2 x.G.n))
      Kri * (Bin.card + seenCard x.G.n x.gs1.core + seenCard x.G.n x.gs2.core + 1)))
    (hlg : Meets w p largeP ((pcRunLargeChildSpec w K N).withCost fun x _ =>
      Klg * (x.prevList.length + 1)))
    (hdet : Meets w p detachP ((arenaDetachSpec w).withCost fun x _ =>
      Kdet * (x.2.2.2.length + 1))) :
    Meets w p f ((pcCase1BwdStage1Spec w K N).withCost fun x _ =>
      let r := x.recIn
      let Bin := inBall r.G r.A x.u (r.dEff : ℝ)
        (stopIn r.G r.A x.u r.dEff r.lam (r.lam + 9 * Nat.clog 2 r.G.n))
      Kri * (Bin.card + seenCard r.G.n x.gs1.core + seenCard r.G.n x.gs2.core + 1) +
        (Klg + Kdet) * (Bin.card + 1) + 150) := by
  sep_enter ⟨r, u, gs1, gs2, b1⟩
    with hpre hcardN hcard2 huA hgs1 hgs2 hdone hbwd hcase1 hBinBar_lt hb1_all
  have hctxV := hpre.2.1
  have hAsub := hpre.2.2.1
  have hnext_len := hpre.2.2.2.1
  have hrep_len := hpre.2.2.2.2.1
  have hvb0 := hpre.2.2.2.2.2.1
  have hbuck_lt0 := hpre.2.2.2.2.2.2.1
  have hbuck_nil0 := hpre.2.2.2.2.2.2.2.1
  have hss_lt := hpre.2.2.2.2.2.2.2.2.1
  have hfp_lt := hpre.2.2.2.2.2.2.2.2.2.1
  have htank_lt := hpre.2.2.2.2.2.2.2.2.2.2.1
  have hboundAll := hpre.2.2.2.2.2.2.2.2.2.2.2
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
  have hstopO : stopOut r.G r.A u r.dEff r.lam bStop = io := stopOut_eq_iOut hlam1
  have hstopI : stopIn r.G r.A u r.dEff r.lam bStop = ii := stopIn_eq_iIn hlam1
  set Bout := outBall r.G r.A u (r.dEff : ℝ) io
  set Bin := inBall r.G r.A u (r.dEff : ℝ) ii
  set BinPrev := inBall r.G r.A u (r.dEff : ℝ) (ii - 1)
  set BinBar := r.A \ BinPrev
  have hbwd_io : ¬ r.G.degSum Bout ≤ r.G.degSum Bin := by simpa [hstopO, hstopI] using hbwd
  have hcase1_io : (r.G.degSum Bin : ℝ) < (1 - eps (r.lam : ℝ)) * (r.G.degSum r.A : ℝ) := by
    simpa [hstopI] using hcase1
  have hBinBar_lt_io : BinBar.card < N := by simpa [hstopI] using hBinBar_lt
  have hb1_all_io : ∀ chs1, pcRecCharge K r.G r.dEff r.lam chs1 BinBar ≤ b1 := by
    simpa [hstopI] using hb1_all
  have hBin_sub_A : Bin ⊆ r.A := inBall_subset_of_mem huA
  have hBinPrev_sub_Bin : BinPrev ⊆ Bin := inBall_mono hd_nn (Nat.sub_le ii 1)
  have hBinPrev_sub_A : BinPrev ⊆ r.A := Finset.Subset.trans hBinPrev_sub_Bin hBin_sub_A
  have hBinBar_sub_A : BinBar ⊆ r.A := Finset.sdiff_subset
  have hBin_card_le : Bin.card ≤ r.G.degSum Bin + 1 := card_inBall_le_degSum_add_one hGval
  have hBinPrev_card_le : BinPrev.card ≤ Bin.card := Finset.card_le_card hBinPrev_sub_Bin
  obtain ⟨chRoot, hpiv⟩ :
      ∃ ch : PathCoverChoices r.G (r.dEff : ℝ) (r.lam : ℝ), ch.pivot r.A = u :=
    ⟨mkRootChoice hGnn (r.dEff : ℝ) (r.lam : ℝ) r.A u huA,
     mkRootChoice_pivot hGnn (r.dEff : ℝ) (r.lam : ℝ) r.A u huA⟩
  let chsDummy : List ℕ → PathCoverChoices r.G (r.dEff : ℝ) (r.lam : ℝ) := fun _ => chRoot
  have hBin_eq : inBall r.G r.A u (r.dEff : ℝ) (iIn r.G r.A u (r.dEff : ℝ) (r.lam : ℝ)) = Bin := rfl
  have hBinBar_eq : r.A \ inBall r.G r.A u (r.dEff : ℝ) (iIn r.G r.A u (r.dEff : ℝ) (r.lam : ℝ) - 1) = BinBar := rfl
  have hbound1 : ∀ chs1,
      r.pis0.length + (pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) chs1 [] BinBar).graph.n ≤ r.nCap ∧
      r.edges0.length + (pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) chs1 [] BinBar).graph.m ≤ r.mCap ∧
      4 + 5 * Bin.card + pcTankCharge r.G r.dEff r.lam chs1 BinBar ≤ r.tankRem0 := by
    intro chs1
    have hcomb := case1Bwd_combine_eqs (K := K) hd_nn hlam_pos hAsub hcard2 chRoot hpiv
      chsDummy chs1 hbwd_io hcase1_io
    simp only [hBin_eq, hBinBar_eq] at hcomb
    have hb := hboundAll (combineChoices chRoot chsDummy chs1)
    have hN : (pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) (combineChoices chRoot chsDummy chs1) [] r.A).graph.n =
        (pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) chsDummy [] Bin).graph.n +
        (pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) chs1 [] BinBar).graph.n := by
      rw [hcomb.1]; simp [layeredProj, layeredN]
    have hM : (pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) chs1 [] BinBar).graph.m ≤
        (pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) (combineChoices chRoot chsDummy chs1) [] r.A).graph.m := by
      rw [hcomb.1]; simp [layeredProj, Graph.m, layeredIntraEdges, List.range_succ]; omega
    have hT := hb.2.2.1; rw [hcomb.2.2.2.2.1] at hT
    exact ⟨by omega, by omega, by omega⟩
  set usedRI := 4 + 3 * Bin.card
  have hrem_RI : usedRI ≤ r.tankRem0 := by have := (hbound1 chsDummy).2.2; omega
  -- Call 1: `pcReadInSide`
  sep_apply pcArena_eq_body1B r.c r.nCap r.mCap r.state r.pis0 r.nexts0 r.heads0 r.tails0 r.reps0
    r.edges0 r.tankPtr0
  let riIn : ReadSideIn := ⟨r.G, r.Grev, r.dEff, r.lam, r.nCap, r.mCap, r.c, r.state, r.A, u,
    gs1, gs2, r.pis0.length, r.edges0.length, r.tankPtr0, r.tankRem0⟩
  have hrem_ri' : 4 + 3 * (inBall r.G r.A u (r.dEff : ℝ) (stopIn r.G r.A u r.dEff r.lam bStop)).card ≤ r.tankRem0 := by
    rw [hstopI]; exact hrem_RI
  sep_step from riIn
  rename ReadSideOut => res
  have hres_post : GrowReadPost r.G.reverse r.A u r.dEff r.lam bStop gs2
      res.ballList res.prevList res.parList res.prevLen := by assumption
  have hrev_ball : outBall r.G.reverse r.A u (r.dEff : ℝ) (stopOut r.G.reverse r.A u r.dEff r.lam bStop) = Bin := by
    dsimp only [Bin]; rw [← hstopI, stopOut_reverse hGval, outBall_reverse hGval]
  have hrev_prev : outBall r.G.reverse r.A u (r.dEff : ℝ) (stopOut r.G.reverse r.A u r.dEff r.lam bStop - 1) = BinPrev := by
    dsimp only [BinPrev]; rw [← hstopI, stopOut_reverse hGval, outBall_reverse hGval]
  rcases hres_post with ⟨_, hball_nd, hball_set0, hball_len0, hprev_nd, hprev_set0, hprev_len1, hprev_len2, _⟩
  have hball_set : res.ballList.toFinset = Bin := by rw [hball_set0, hrev_ball]
  have hball_len : res.ballList.length = Bin.card := by
    rw [← hball_set, List.toFinset_card_of_nodup hball_nd]
  have hprev_set : res.prevList.toFinset = BinPrev := by rw [hprev_set0, hrev_prev]
  have hprev_len : res.prevList.length = BinPrev.card := by
    rw [← hprev_set, List.toFinset_card_of_nodup hprev_nd]
  have hball_lt : ∀ v ∈ res.ballList, v < r.G.n := fun v hv =>
    Finset.mem_range.1 (hAsub (hBin_sub_A (by rw [← hball_set]; exact List.mem_toFinset.2 hv)))
  -- Unify `stopIn` back to `ii` in tank atoms
  have hri_ball_eq : inBall r.G r.A u (r.dEff : ℝ) (stopIn r.G r.A u r.dEff r.lam bStop) = Bin := by rw [hstopI]
  have hri_prev_eq : inBall r.G r.A u (r.dEff : ℝ) (stopIn r.G r.A u r.dEff r.lam bStop - 1) = BinPrev := by rw [hstopI]
  sep_apply (show Assn.list r.tankPtr0
      [r.tankPtr0 + 4, (inBall r.G r.A u (r.dEff : ℝ) (stopIn r.G r.A u r.dEff r.lam bStop)).card,
       r.tankPtr0 + 4 + (inBall r.G r.A u (r.dEff : ℝ) (stopIn r.G r.A u r.dEff r.lam bStop)).card,
       (inBall r.G r.A u (r.dEff : ℝ) (stopIn r.G r.A u r.dEff r.lam bStop - 1)).card] =
    Assn.list r.tankPtr0 [r.tankPtr0 + 4, Bin.card, r.tankPtr0 + 4 + Bin.card, BinPrev.card] by
      rw [hri_ball_eq, hri_prev_eq])
  sep_apply (show Assn.list (r.tankPtr0 + 4 + (inBall r.G r.A u (r.dEff : ℝ) (stopIn r.G r.A u r.dEff r.lam bStop)).card)
      res.prevList = Assn.list (r.tankPtr0 + 4 + Bin.card) res.prevList by rw [hri_ball_eq])
  sep_apply (show Assn.list r.state [r.pis0.length, r.edges0.length,
      r.tankPtr0 + (4 + 3 * (inBall r.G r.A u (r.dEff : ℝ) (stopIn r.G r.A u r.dEff r.lam bStop)).card)] =
    Assn.list r.state [r.pis0.length, r.edges0.length, r.tankPtr0 + usedRI] by rw [hri_ball_eq])
  sep_apply (show Assn.list (r.tankPtr0 + (4 + 3 * (inBall r.G r.A u (r.dEff : ℝ) (stopIn r.G r.A u r.dEff r.lam bStop)).card))
      (List.replicate (r.tankRem0 - (4 + 3 * (inBall r.G r.A u (r.dEff : ℝ) (stopIn r.G r.A u r.dEff r.lam bStop)).card)) 0) =
    Assn.list (r.tankPtr0 + usedRI) (List.replicate (r.tankRem0 - usedRI) 0) by rw [hri_ball_eq])
  -- Repack `pcScratch` and `pcArena`
  sep_apply (show Assn.list r.c.st1 (List.replicate (dijStateSize r.G.n) 0) *
    Assn.list r.c.st2 (List.replicate (dijStateSize r.G.n) 0) *
    Assn.list r.c.md (List.replicate 6 0) *
    Assn.list r.c.tmpMark (List.replicate r.G.n 0) *
    Assn.list r.c.tmpMark2 (List.replicate r.G.n 0) *
    Assn.list r.c.parOut (List.replicate r.G.n 0) *
    Assn.list r.c.parIn (List.replicate r.G.n 0) = pcScratch r.c r.G.n from rfl)
  sep_apply (pcArena_eq_body1B r.c r.nCap r.mCap r.state r.pis0 r.nexts0 r.heads0 r.tails0 r.reps0
    r.edges0 (r.tankPtr0 + usedRI)).symm
  -- Read `[bIn, nIn, bInPrev, lenInPrev]` from `out4`
  sep_step; sep_step; sep_step; sep_step
  have hbIn_v : bIn = r.tankPtr0 + 4 := by simpa using hbIn
  have hnIn_v : nIn = Bin.card := by simpa using hnIn
  have hbInPrev_v : bInPrev = r.tankPtr0 + 4 + Bin.card := by simpa using hbInPrev
  have hlenInPrev_v : lenInPrev = BinPrev.card := by simpa using hlenInPrev
  subst hbIn_v; subst hnIn_v; subst hbInPrev_v; subst hlenInPrev_v
  -- Split frame for `largeP` on `BinBar`
  have hfp_split : r.A.card * (3 * r.G.n) = BinBar.card * (3 * r.G.n) + (r.A.card - BinBar.card) * (3 * r.G.n) := by
    have : BinBar.card ≤ r.A.card := Finset.card_le_card hBinBar_sub_A
    calc r.A.card * (3 * r.G.n) = (BinBar.card + (r.A.card - BinBar.card)) * (3 * r.G.n) := by rw [Nat.add_sub_of_le this]
      _ = BinBar.card * (3 * r.G.n) + (r.A.card - BinBar.card) * (3 * r.G.n) := Nat.add_mul ..
  sep_apply (congrArg (fun k => Assn.list r.framePtr (List.replicate k 0)) hfp_split)
  sep_apply list_replicate_split r.framePtr (BinBar.card * (3 * r.G.n)) ((r.A.card - BinBar.card) * (3 * r.G.n))
  -- Call 2: `pcRunLargeChild` on `BinBar`
  let r1 : PcRecIn := {
    G := r.G, Grev := r.Grev, dEff := r.dEff, lam := r.lam,
    nCap := r.nCap, mCap := r.mCap, c := r.c, state := r.state,
    ssBase := r.ssBase, framePtr := r.framePtr,
    A := BinBar, pis0 := r.pis0, nexts0 := r.nexts0, heads0 := r.heads0,
    tails0 := r.tails0, reps0 := r.reps0, buckets0 := r.buckets0,
    edges0 := r.edges0, tankPtr0 := r.tankPtr0 + usedRI,
    tankRem0 := r.tankRem0 - usedRI, budget := b1 }
  have hr1_pre : PcRecPrePure w K r1 [r.c.ctx, r.state, r.ssBase, BinBar.card, r.G.degSum BinBar, r.framePtr] := by
    refine ⟨rfl, hctxV, Finset.Subset.trans hBinBar_sub_A hAsub, hnext_len, hrep_len,
      hvb0, hbuck_lt0, fun v hv => hbuck_nil0 v (hBinBar_sub_A hv),
      hss_lt, ?_, ?_, ?_⟩
    · dsimp only [r1]
      have : BinBar.card * (3 * r.G.n) ≤ r.A.card * (3 * r.G.n) :=
        Nat.mul_le_mul_right _ (Finset.card_le_card hBinBar_sub_A)
      omega
    · dsimp only [r1]; omega
    · intro chs1
      obtain ⟨h1, h2, h3⟩ := hbound1 chs1
      dsimp only [r1]
      exact ⟨h1, h2, by dsimp only [usedRI]; omega, hb1_all_io chs1⟩
  let lgIn : LargeChildIn := ⟨r1, r.A, res.prevList⟩
  have hlg_eq : BinPrev.card = lgIn.prevList.length := hprev_len.symm
  have hlg_sub : lgIn.prevList.toFinset ⊆ lgIn.parentA := by
    dsimp only [lgIn]; rw [hprev_set]; exact hBinPrev_sub_A
  have hlg_A : lgIn.recIn.A = lgIn.parentA \ lgIn.prevList.toFinset := by
    dsimp only [lgIn, r1, BinBar]; rw [hprev_set]
  sep_step from lgIn
  rename PcRecOut _ _ _ => out1
  have hout1_post : PcRecPostPure K r1 [r.c.ctx, r.state, r.ssBase, BinBar.card, r.G.degSum BinBar, r.framePtr] 0 out1 := by
    have h : PcRecPostPure K r1 [r.c.ctx, r.state, r.ssBase, BinBar.card, r.G.degSum BinBar, r.framePtr] 0 out1 := by assumption
    exact h
  -- Reassemble frame
  sep_apply (list_replicate_split r.framePtr (BinBar.card * (3 * r.G.n)) ((r.A.card - BinBar.card) * (3 * r.G.n))).symm
  sep_apply (congrArg (fun k => Assn.list r.framePtr (List.replicate k 0)) hfp_split.symm)
  -- Unpack `pcReadOnly` and `pcArena` for detach
  sep_apply (show pcReadOnly r.c r.G r.Grev r.dEff r.lam =
    Assn.list r.c.ctx (r.c.toList r.G r.dEff r.lam) *
    wadjNat r.c.oG r.c.bG r.c.wtG r.G * wadjNat r.c.oRev r.c.bRev r.c.wtRev r.Grev from rfl)
  sep_apply pcArena_eq_noHT1B r.c r.nCap r.mCap r.state (r.pis0 ++ out1.newPis) out1.nexts1
      out1.heads1 out1.tails1 out1.reps1 (r.edges0 ++ out1.newEdges) (r.tankPtr0 + usedRI + out1.tankUsed)
  set savedHPtr := r.tankPtr0 + usedRI + out1.tankUsed
  set savedTPtr := savedHPtr + Bin.card
  set used1 := usedRI + out1.tankUsed + 2 * Bin.card
  have hused1_le : used1 ≤ r.tankRem0 := by
    have ht1 : out1.tankUsed ≤ pcTankCharge r.G r.dEff r.lam out1.chs BinBar := hout1_post.2.2.2.2.2.2.2
    have hb1 := (hbound1 out1.chs).2.2
    dsimp only [used1, usedRI]; omega
  have htank1_rem : 2 * Bin.card ≤ r.tankRem0 - usedRI - out1.tankUsed := by
    dsimp only [used1, usedRI] at hused1_le ⊢; omega
  sep_apply list_replicate_zero_carve savedHPtr (2 * Bin.card) (r.tankRem0 - usedRI - out1.tankUsed) htank1_rem
  sep_apply (congrArg (fun k => Assn.list savedHPtr (List.replicate k 0)) (show 2 * Bin.card = Bin.card + Bin.card by omega))
  sep_apply list_replicate_split savedHPtr Bin.card Bin.card
  sep_step; sep_step; sep_step
  have hheadArr_v : headArr = r.c.headArr := by simpa [PcCtx.toList] using hheadArr
  have htailArr_v : tailArr = r.c.tailArr := by simpa [PcCtx.toList] using htailArr
  have hsavedH_v : savedH = savedHPtr := by simpa using hsavedH
  subst hheadArr_v; subst htailArr_v; subst hsavedH_v
  have hsavedH_fit : savedHPtr + Bin.card < 2 ^ w := by dsimp only [savedHPtr, used1, usedRI] at hused1_le ⊢; omega
  have hsavedT_fit : savedTPtr + Bin.card < 2 ^ w := by dsimp only [savedTPtr, savedHPtr, used1, usedRI] at hused1_le ⊢; omega
  sep_step
  have hsavedT_v : savedT = savedTPtr := hsavedT
  subst hsavedT_v
  sep_step
  -- Call 3: `arenaDetach`
  have hvb1 := hout1_post.2.2.2.2.1
  have hheads1_len : out1.heads1.length = r.G.n := hvb1.1
  have htails1_len : out1.tails1.length = r.G.n := hvb1.2.1
  sep_step from (r.G.n, out1.heads1, out1.tails1, res.ballList)
  -- Repack `pcReadOnly` and `pcArena`
  sep_apply (show Assn.list r.c.ctx (r.c.toList r.G r.dEff r.lam) *
    wadjNat r.c.oG r.c.bG r.c.wtG r.G * wadjNat r.c.oRev r.c.bRev r.c.wtRev r.Grev =
    pcReadOnly r.c r.G r.Grev r.dEff r.lam from rfl)
  sep_apply (show Assn.list r.state ([(r.pis0 ++ out1.newPis).length, (r.edges0 ++ out1.newEdges).length, savedHPtr].set 2 (savedTPtr + Bin.card)) =
    Assn.list r.state [(r.pis0 ++ out1.newPis).length, (r.edges0 ++ out1.newEdges).length, r.tankPtr0 + used1] by
      simp only [List.set, savedTPtr, savedHPtr, used1, show r.tankPtr0 + usedRI + out1.tankUsed + Bin.card + Bin.card =
        r.tankPtr0 + (usedRI + out1.tankUsed + 2 * Bin.card) by omega])
  sep_apply (show Assn.list (savedHPtr + 2 * Bin.card) (List.replicate (r.tankRem0 - usedRI - out1.tankUsed - 2 * Bin.card) 0) =
    Assn.list (r.tankPtr0 + used1) (List.replicate (r.tankRem0 - used1) 0) by
      rw [show savedHPtr + 2 * Bin.card = r.tankPtr0 + used1 by omega,
        show r.tankRem0 - usedRI - out1.tankUsed - 2 * Bin.card = r.tankRem0 - used1 by omega])
  let headsDet := (List.range r.G.n).map fun v => if v ∈ res.ballList then 0 else out1.heads1.getD v 0
  let tailsDet := (List.range r.G.n).map fun v => if v ∈ res.ballList then 0 else out1.tails1.getD v 0
  sep_apply (pcArena_eq_noHT1B r.c r.nCap r.mCap r.state (r.pis0 ++ out1.newPis) out1.nexts1
    headsDet tailsDet out1.reps1 (r.edges0 ++ out1.newEdges) (r.tankPtr0 + used1)).symm
  let s1 : Case1BwdS1Out r.G r.dEff r.lam := ⟨res.ballList, res.prevList, out1⟩
  refine SE.ret (EvalsTo.reg _) rfl rfl ?_
  refine le_trans ?_ (Assn.mul_le_mul_of_le (Assn.le_iSup_of s1 le_rfl) le_rfl)
  dsimp only [argRegs, List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.getD_some, Expr.size, s1, riIn, lgIn, r1]
  sep_entail
  · have hchg1 : pcRecCharge K r.G r.dEff r.lam out1.chs BinBar ≤ b1 := hb1_all_io out1.chs
    rw [hri_ball_eq, hball_len, hprev_len, hBinBar_eq]
    have hlg_le : Klg * (BinPrev.card + 1) ≤ Klg * (Bin.card + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    have hdist : (Klg + Kdet) * (Bin.card + 1) = Klg * (Bin.card + 1) + Kdet * (Bin.card + 1) :=
      Nat.add_mul ..
    omega

/-! ## Stage 2 of Case 1 (backward): `small + interMark + merge` (3 calls) -/

/-- Stage 2 of Case 1 (backward): runs the small recursive child `Hin` on `Bin` in the frame
scratch space, adds inter-layer edges from `Hin` (`[nLo, nHi)`) to `A \ Bin` via `pcAddInterMarked`,
and merges `savedH, savedT` back into `headArr, tailArr`. -/
wram_def pcCase1BwdStage2 (smallP interMarkP mergeP : ℕ)
    (ctx, state, ssBase, lenA, degA, framePtr, out4, savedH) {
  bIn := mem[out4 + 0]
  nIn := mem[out4 + 1]
  nLo := mem[state + 0]
  x := smallP(ctx, state, framePtr, bIn, nIn)
  nHi := mem[state + 0]
  oG := mem[ctx + 0]
  bG := mem[ctx + 1]
  wtG := mem[ctx + 2]
  tmpMark := mem[ctx + 15]
  piArr := mem[ctx + 19]
  nextArr := mem[ctx + 20]
  headArr := mem[ctx + 21]
  tailArr := mem[ctx + 22]
  repArr := mem[ctx + 23]
  edgeU := mem[ctx + 24]
  edgeV := mem[ctx + 25]
  edgeW := mem[ctx + 26]
  x := interMarkP(oG, bG, wtG, piArr, repArr, edgeU, edgeV, edgeW, state, ssBase, tmpMark, bIn, nIn, nLo, nHi)
  savedT := savedH + nIn
  x := mergeP(nextArr, headArr, tailArr, bIn, nIn, savedH, savedT)
  return 0
}

/-- Input for `pcCase1BwdStage2`. -/
structure Case1BwdS2In where
  recIn : PcRecIn
  u : ℕ
  b1 : ℕ
  s1 : Case1BwdS1Out recIn.G recIn.dEff recIn.lam
  preCost2 : ℕ

def pcCase1BwdStage2Spec (w K Kpre2 N : ℕ) : Spec Case1BwdS2In where
  pre := fun x args =>
    let r := x.recIn
    let io := iOut r.G r.A x.u (r.dEff : ℝ) (r.lam : ℝ)
    let ii := iIn r.G r.A x.u (r.dEff : ℝ) (r.lam : ℝ)
    let Bout := outBall r.G r.A x.u (r.dEff : ℝ) io
    let Bin := inBall r.G r.A x.u (r.dEff : ℝ) ii
    let BinPrev := inBall r.G r.A x.u (r.dEff : ℝ) (ii - 1)
    let BinBar := r.A \ BinPrev
    let bIn := r.tankPtr0 + 4
    let bInPrev := bIn + Bin.card
    let usedRI := 4 + 3 * Bin.card
    let savedH := r.tankPtr0 + usedRI + x.s1.out1.tankUsed
    let savedT := savedH + Bin.card
    let used1 := usedRI + x.s1.out1.tankUsed + 2 * Bin.card
    let headsDet := (List.range r.G.n).map fun v => if v ∈ x.s1.ballList then 0 else x.s1.out1.heads1.getD v 0
    let tailsDet := (List.range r.G.n).map fun v => if v ∈ x.s1.ballList then 0 else x.s1.out1.tails1.getD v 0
    let sHList := x.s1.ballList.map fun v => x.s1.out1.heads1.getD v 0
    let sTList := x.s1.ballList.map fun v => x.s1.out1.tails1.getD v 0
    let r1 : PcRecIn := {
      G := r.G, Grev := r.Grev, dEff := r.dEff, lam := r.lam,
      nCap := r.nCap, mCap := r.mCap, c := r.c, state := r.state,
      ssBase := r.ssBase, framePtr := r.framePtr,
      A := BinBar, pis0 := r.pis0, nexts0 := r.nexts0, heads0 := r.heads0,
      tails0 := r.tails0, reps0 := r.reps0, buckets0 := r.buckets0,
      edges0 := r.edges0, tankPtr0 := r.tankPtr0 + usedRI,
      tankRem0 := r.tankRem0 - usedRI, budget := x.b1 }
    ⌜args = [r.c.ctx, r.state, r.ssBase, r.A.card, r.G.degSum r.A, r.framePtr, r.tankPtr0, savedH] ∧
      PcRecPrePure w K r [r.c.ctx, r.state, r.ssBase, r.A.card, r.G.degSum r.A, r.framePtr] ∧
      r.A.card = N ∧ 2 ≤ r.A.card ∧ x.u ∈ r.A ∧
      ¬ r.G.degSum Bout ≤ r.G.degSum Bin ∧
      (r.G.degSum Bin : ℝ) < (1 - eps (r.lam : ℝ)) * (r.G.degSum r.A : ℝ) ∧
      x.s1.ballList.Nodup ∧ x.s1.ballList.toFinset = Bin ∧ x.s1.ballList.length = Bin.card ∧
      x.s1.prevList.Nodup ∧ x.s1.prevList.toFinset = BinPrev ∧ x.s1.prevList.length = BinPrev.card ∧
      PcRecPostPure K r1 [r.c.ctx, r.state, r.ssBase, BinBar.card, r.G.degSum BinBar, r.framePtr] 0 x.s1.out1 ∧
      used1 ≤ r.tankRem0 ∧
      x.preCost2 ≤ Kpre2 * (Nat.log 2 r.G.n + 1) * (2 * r.G.degSum Bin + 1)⌝ *
      pcReadOnly r.c r.G r.Grev r.dEff r.lam *
      pcScratch r.c r.G.n *
      pcArena r.c r.nCap r.mCap r.state (r.pis0 ++ x.s1.out1.newPis) x.s1.out1.nexts1 headsDet tailsDet
        x.s1.out1.reps1 (r.edges0 ++ x.s1.out1.newEdges) (r.tankPtr0 + used1) *
      sparseSet r.ssBase r.G.n r.A *
      Assn.list r.framePtr (List.replicate (r.A.card * (3 * r.G.n)) 0) *
      Assn.list r.tankPtr0 [bIn, Bin.card, bInPrev, BinPrev.card] *
      Assn.list bIn x.s1.ballList *
      Assn.list bInPrev x.s1.prevList *
      Assn.list savedH sHList *
      Assn.list savedT sTList *
      Assn.list (r.tankPtr0 + used1) (List.replicate (r.tankRem0 - used1) 0) *
      Assn.credits ((r.budget - x.preCost2 - pcRecCharge K r.G r.dEff r.lam x.s1.out1.chs BinBar : ℕ) : ℤ)
  post := fun x args ret =>
    ⨆ (out : PcRecOut x.recIn.G x.recIn.dEff x.recIn.lam),
      let r := x.recIn
      let Bin := inBall r.G r.A x.u (r.dEff : ℝ) (iIn r.G r.A x.u (r.dEff : ℝ) (r.lam : ℝ))
      let usedRI := 4 + 3 * Bin.card
      let savedH := r.tankPtr0 + usedRI + x.s1.out1.tankUsed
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

private theorem case1BwdStage2_credit_nat
    {K Kpre2 Ksm Kmrk Kmrg logN degB cardB nP1 rangeDeg sumDeg1 nI preCost2 : ℕ}
    (hK : Kpre2 + 2 * Ksm + 3 * Kmrk + 2 * Kmrg + 200 ≤ K)
    (hlogN : 1 ≤ logN)
    (hcardB : cardB ≤ degB + 1)
    (hnP1 : nP1 ≤ cardB + 4 * degB)
    (hrangeDeg : rangeDeg ≤ sumDeg1)
    (hpre : preCost2 ≤ Kpre2 * logN * (2 * degB + 1)) :
    preCost2 + Ksm * (cardB + 1) + Kmrk * (cardB + nP1 + rangeDeg + 1) +
      Kmrg * (cardB + 1) + 200 ≤ K * logN * (2 * degB + sumDeg1 + nI + 1) := by
  set S0 := 2 * degB + 1
  set SAll := 2 * degB + sumDeg1 + nI + 1
  have hSAll : 1 ≤ SAll := by omega
  have hS0_le : S0 ≤ SAll := by omega
  have hcSM : Ksm * (cardB + 1) ≤ 2 * Ksm * SAll := by
    have : cardB + 1 ≤ 2 * SAll := by omega
    calc Ksm * (cardB + 1) ≤ Ksm * (2 * SAll) := Nat.mul_le_mul_left _ this
      _ = 2 * Ksm * SAll := by ring
  have hcMRK : Kmrk * (cardB + nP1 + rangeDeg + 1) ≤ 3 * Kmrk * SAll := by
    have : cardB + nP1 + rangeDeg + 1 ≤ 3 * SAll := by omega
    calc Kmrk * (cardB + nP1 + rangeDeg + 1) ≤ Kmrk * (3 * SAll) := Nat.mul_le_mul_left _ this
      _ = 3 * Kmrk * SAll := by ring
  have hcMRG : Kmrg * (cardB + 1) ≤ 2 * Kmrg * SAll := by
    have : cardB + 1 ≤ 2 * SAll := by omega
    calc Kmrg * (cardB + 1) ≤ Kmrg * (2 * SAll) := Nat.mul_le_mul_left _ this
      _ = 2 * Kmrg * SAll := by ring
  have hmulK : (Kpre2 + 2 * Ksm + 3 * Kmrk + 2 * Kmrg + 200) * logN * SAll ≤ K * logN * SAll :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hK)
  have h200 : 200 ≤ 200 * logN * SAll := le_mul_log_S hlogN hSAll
  have hpre1 : preCost2 ≤ Kpre2 * logN * SAll :=
    le_trans hpre (Nat.mul_le_mul_left _ hS0_le)
  have hsm1 : Ksm * (cardB + 1) ≤ 2 * Ksm * logN * SAll := le_trans hcSM (mul_le_mul_log hlogN)
  have hmrk1 : Kmrk * (cardB + nP1 + rangeDeg + 1) ≤ 3 * Kmrk * logN * SAll :=
    le_trans hcMRK (mul_le_mul_log hlogN)
  have hmrg1 : Kmrg * (cardB + 1) ≤ 2 * Kmrg * logN * SAll := le_trans hcMRG (mul_le_mul_log hlogN)
  have hexp : (Kpre2 + 2 * Ksm + 3 * Kmrk + 2 * Kmrg + 200) * logN * SAll =
      Kpre2 * logN * SAll + 2 * Ksm * logN * SAll + 3 * Kmrk * logN * SAll +
      2 * Kmrg * logN * SAll + 200 * logN * SAll := by ring
  omega

private def stmtTailB : ℕ → Stmt → Stmt
  | 0, s => s
  | n + 1, .seq _ t => stmtTailB n t
  | _, s => s

private theorem se_of_le_b {w : ℕ} {p : Program} {names names' : List String}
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
  dijState sparseSet pcScratch growMeta pcArenaNoNHT1B in
private theorem pcCase1BwdStage2_tail2 {w K Kpre2 N : ℕ} {p : Program}
    {smallP interMarkP mergeP Kmrg : ℕ}
    (hmrg : Meets w p mergeP ((arenaMergeSpec w).withCost fun x _ =>
      Kmrg * (x.2.2.2.2.2.1.length + 1)))
    (r : PcRecIn) (u b1 preCost2 : ℕ)
    (s1 : Case1BwdS1Out r.G r.dEff r.lam) (out0 : PcRecOut r.G r.dEff r.lam)
    (chRoot : PathCoverChoices r.G (r.dEff : ℝ) (r.lam : ℝ))
    (hctxV : PcCtxValid w r.G r.Grev r.dEff r.lam r.nCap r.mCap r.c)
    (hAsub : r.A ⊆ Finset.range r.G.n)
    (hcard2 : 2 ≤ r.A.card)
    (huA : u ∈ r.A)
    (hpiv : chRoot.pivot r.A = u)
    (hbwd : ¬ r.G.degSum (outBall r.G r.A u (r.dEff : ℝ) (iOut r.G r.A u (r.dEff : ℝ) (r.lam : ℝ))) ≤
      r.G.degSum (inBall r.G r.A u (r.dEff : ℝ) (iIn r.G r.A u (r.dEff : ℝ) (r.lam : ℝ))))
    (hcase1 : (r.G.degSum (inBall r.G r.A u (r.dEff : ℝ) (iIn r.G r.A u (r.dEff : ℝ) (r.lam : ℝ))) : ℝ) <
      (1 - eps (r.lam : ℝ)) * (r.G.degSum r.A : ℝ))
    (hbuck_nil0 : ∀ v ∈ r.A, r.buckets0 v = [])
    (htank_lt : r.tankPtr0 + r.tankRem0 < 2 ^ w)
    (hboundAll : ∀ chs, r.pis0.length + (pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) chs [] r.A).graph.n ≤ r.nCap ∧
      r.edges0.length + (pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) chs [] r.A).graph.m ≤ r.mCap ∧
      pcTankCharge r.G r.dEff r.lam chs r.A ≤ r.tankRem0 ∧
      pcRecCharge K r.G r.dEff r.lam chs r.A ≤ r.budget)
    (hball_nd : s1.ballList.Nodup)
    (hball_set : s1.ballList.toFinset = inBall r.G r.A u (r.dEff : ℝ) (iIn r.G r.A u (r.dEff : ℝ) (r.lam : ℝ)))
    (hball_len : s1.ballList.length = (inBall r.G r.A u (r.dEff : ℝ) (iIn r.G r.A u (r.dEff : ℝ) (r.lam : ℝ))).card)
    (hused1_le : 4 + 3 * (inBall r.G r.A u (r.dEff : ℝ) (iIn r.G r.A u (r.dEff : ℝ) (r.lam : ℝ))).card +
      s1.out1.tankUsed + 2 * (inBall r.G r.A u (r.dEff : ℝ) (iIn r.G r.A u (r.dEff : ℝ) (r.lam : ℝ))).card ≤ r.tankRem0)
    (hout1_post : PcRecPostPure K {
        G := r.G, Grev := r.Grev, dEff := r.dEff, lam := r.lam,
        nCap := r.nCap, mCap := r.mCap, c := r.c, state := r.state,
        ssBase := r.ssBase, framePtr := r.framePtr,
        A := r.A \ inBall r.G r.A u (r.dEff : ℝ) (iIn r.G r.A u (r.dEff : ℝ) (r.lam : ℝ) - 1),
        pis0 := r.pis0, nexts0 := r.nexts0, heads0 := r.heads0,
        tails0 := r.tails0, reps0 := r.reps0, buckets0 := r.buckets0,
        edges0 := r.edges0,
        tankPtr0 := r.tankPtr0 + (4 + 3 * (inBall r.G r.A u (r.dEff : ℝ) (iIn r.G r.A u (r.dEff : ℝ) (r.lam : ℝ))).card),
        tankRem0 := r.tankRem0 - (4 + 3 * (inBall r.G r.A u (r.dEff : ℝ) (iIn r.G r.A u (r.dEff : ℝ) (r.lam : ℝ))).card),
        budget := b1 }
      [r.c.ctx, r.state, r.ssBase,
       (r.A \ inBall r.G r.A u (r.dEff : ℝ) (iIn r.G r.A u (r.dEff : ℝ) (r.lam : ℝ) - 1)).card,
       r.G.degSum (r.A \ inBall r.G r.A u (r.dEff : ℝ) (iIn r.G r.A u (r.dEff : ℝ) (r.lam : ℝ) - 1)),
       r.framePtr] 0 s1.out1)
    (b0 : ℕ)
    (hout0_post : PcRecPostPure K {
        G := r.G, Grev := r.Grev, dEff := r.dEff, lam := r.lam,
        nCap := r.nCap, mCap := r.mCap, c := r.c, state := r.state,
        ssBase := r.framePtr, framePtr := r.framePtr + 3 * r.G.n,
        A := inBall r.G r.A u (r.dEff : ℝ) (iIn r.G r.A u (r.dEff : ℝ) (r.lam : ℝ)),
        pis0 := r.pis0 ++ s1.out1.newPis, nexts0 := s1.out1.nexts1,
        heads0 := (List.range r.G.n).map fun v => if v ∈ s1.ballList then 0 else s1.out1.heads1.getD v 0,
        tails0 := (List.range r.G.n).map fun v => if v ∈ s1.ballList then 0 else s1.out1.tails1.getD v 0,
        reps0 := s1.out1.reps1,
        buckets0 := fun v => if v ∈ s1.ballList then [] else s1.out1.buckets1 v,
        edges0 := r.edges0 ++ s1.out1.newEdges,
        tankPtr0 := r.tankPtr0 + (4 + 3 * (inBall r.G r.A u (r.dEff : ℝ) (iIn r.G r.A u (r.dEff : ℝ) (r.lam : ℝ))).card + s1.out1.tankUsed + 2 * (inBall r.G r.A u (r.dEff : ℝ) (iIn r.G r.A u (r.dEff : ℝ) (r.lam : ℝ))).card),
        tankRem0 := r.tankRem0 - (4 + 3 * (inBall r.G r.A u (r.dEff : ℝ) (iIn r.G r.A u (r.dEff : ℝ) (r.lam : ℝ))).card + s1.out1.tankUsed + 2 * (inBall r.G r.A u (r.dEff : ℝ) (iIn r.G r.A u (r.dEff : ℝ) (r.lam : ℝ))).card),
        budget := b0 }
      [r.c.ctx, r.state, r.framePtr,
       (inBall r.G r.A u (r.dEff : ℝ) (iIn r.G r.A u (r.dEff : ℝ) (r.lam : ℝ))).card,
       r.G.degSum (inBall r.G r.A u (r.dEff : ℝ) (iIn r.G r.A u (r.dEff : ℝ) (r.lam : ℝ))),
       r.framePtr + 3 * r.G.n] 0 out0) :
    let ii := iIn r.G r.A u (r.dEff : ℝ) (r.lam : ℝ)
    let Bin := inBall r.G r.A u (r.dEff : ℝ) ii
    let BinPrev := inBall r.G r.A u (r.dEff : ℝ) (ii - 1)
    let usedRI := 4 + 3 * Bin.card
    let savedHPtr := r.tankPtr0 + usedRI + s1.out1.tankUsed
    let used1 := usedRI + s1.out1.tankUsed + 2 * Bin.card
    let usedAll := used1 + out0.tankUsed
    let pisAll := r.pis0 ++ s1.out1.newPis ++ out0.newPis
    let nLoVal := (r.pis0 ++ s1.out1.newPis).length
    let nHiVal := pisAll.length
    let eInter := interRangeEdges r.G pisAll out0.reps1 r.A Bin nLoVal (nHiVal - nLoVal)
    let newPisAll := s1.out1.newPis ++ out0.newPis
    let newEdgesAll := s1.out1.newEdges ++ out0.newEdges ++ eInter
    let sHList := s1.ballList.map fun v => s1.out1.heads1.getD v 0
    let sTList := s1.ballList.map fun v => s1.out1.tails1.getD v 0
    SE w p
      ["ctx", "state", "ssBase", "lenA", "degA", "framePtr", "out4", "savedH",
       "bIn", "nIn", "nLo", "x", "nHi", "oG", "bG", "wtG", "tmpMark", "piArr",
       "nextArr", "headArr", "tailArr", "repArr", "edgeU", "edgeV", "edgeW", "savedT"]
      [r.c.ctx, r.state, r.ssBase, r.A.card, r.G.degSum r.A, r.framePtr, r.tankPtr0, savedHPtr,
       r.tankPtr0 + 4, Bin.card, nLoVal, 0, nHiVal,
       r.c.oG, r.c.bG, r.c.wtG, r.c.tmpMark, r.c.piArr, r.c.nextArr, r.c.headArr,
       r.c.tailArr, r.c.repArr, r.c.edgeU, r.c.edgeV, r.c.edgeW, 0]
      (((r.budget - pcRecCharge K r.G r.dEff r.lam (combineChoices chRoot out0.chs s1.out1.chs) r.A : ℕ) : ℤ) +
        ((Kmrg * (s1.ballList.length + 1) : ℕ) : ℤ) + 30)
      ([pcReadOnly r.c r.G r.Grev r.dEff r.lam,
       pcScratch r.c r.G.n,
       pcArena r.c r.nCap r.mCap r.state (r.pis0 ++ newPisAll) out0.nexts1
         out0.heads1 out0.tails1 out0.reps1 (r.edges0 ++ newEdgesAll)
         (r.tankPtr0 + usedAll),
       sparseSet r.ssBase r.G.n r.A,
       Assn.list r.framePtr (List.replicate (r.A.card * (3 * r.G.n)) 0),
       Assn.list (r.tankPtr0 + usedAll) (List.replicate (r.tankRem0 - usedAll) 0),
       Assn.list r.tankPtr0 [r.tankPtr0 + 4, Bin.card, r.tankPtr0 + 4 + Bin.card, BinPrev.card],
       Assn.list (r.tankPtr0 + 4) s1.ballList,
       Assn.list (r.tankPtr0 + 4 + Bin.card) s1.prevList,
       Assn.list savedHPtr sHList,
       Assn.list (savedHPtr + Bin.card) sTList] ++ [Assn.gc])
      (stmtTailB 18 (pcCase1BwdStage2 smallP interMarkP mergeP))
      (fun o _ => (pcCase1BwdStage2Spec w K Kpre2 N).post ⟨r, u, b1, s1, preCost2⟩
        [r.c.ctx, r.state, r.ssBase, r.A.card, r.G.degSum r.A, r.framePtr, r.tankPtr0, savedHPtr] o.value) := by
  dsimp only [stmtTailB, pcCase1BwdStage2]
  have hGval : r.G.IsValid := hctxV.1
  have hGnn : r.G.IsNonneg := hctxV.2.1
  have hlam_pos : (0 : ℝ) < (r.lam : ℝ) := hctxV.lam_pos_real
  have hd_nn : (0 : ℝ) ≤ (r.dEff : ℝ) := Nat.cast_nonneg r.dEff
  have hw1 : 1 < 2 ^ w := hctxV.2.2.2.2.2.2.2.2.1
  set ii := iIn r.G r.A u (r.dEff : ℝ) (r.lam : ℝ)
  set Bin := inBall r.G r.A u (r.dEff : ℝ) ii
  set BinPrev := inBall r.G r.A u (r.dEff : ℝ) (ii - 1)
  set BinBar := r.A \ BinPrev
  have hBin_sub_A : Bin ⊆ r.A := inBall_subset_of_mem huA
  have hBinPrev_sub_Bin : BinPrev ⊆ Bin := inBall_mono hd_nn (Nat.sub_le ii 1)
  have hBinBar_sub_A : BinBar ⊆ r.A := Finset.sdiff_subset
  have hball_lt : ∀ v ∈ s1.ballList, v < r.G.n := fun v hv =>
    Finset.mem_range.1 (hAsub (hBin_sub_A (by rw [← hball_set]; exact List.mem_toFinset.2 hv)))
  set usedRI := 4 + 3 * Bin.card
  set out1 := s1.out1
  set savedHPtr := r.tankPtr0 + usedRI + out1.tankUsed
  set savedTPtr := savedHPtr + Bin.card
  set used1 := usedRI + out1.tankUsed + 2 * Bin.card
  set usedAll := used1 + out0.tankUsed
  set P2 := pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) out1.chs [] BinBar
  have hP2_inv := pathCoverAt_invariants hGval hGnn hd_nn hlam_pos out1.chs [] BinBar
    (Finset.Subset.trans hBinBar_sub_A hAsub)
  have hP2_v : P2.IsValid (r.G.induce BinBar) := hP2_inv.1
  have hP2_in : P2.ProjIn BinBar := hP2_inv.2.1
  have hout1_slice : ArenaSlice r.G BinBar r.pis0.length out1.newPis out1.newEdges
      r.buckets0 out1.buckets1 r.reps0 out1.reps1 P2 out1.σ := hout1_post.2.2.1
  have hout1_nlen : out1.nexts1.length = r.nCap := hout1_post.2.2.2.1
  have hout1_vb : ValidBuckets r.G.n out1.nexts1 out1.heads1 out1.tails1 out1.buckets1 := hout1_post.2.2.2.2.1
  have hout1_blt : ∀ u' < r.G.n, ∀ z ∈ out1.buckets1 u', z < (r.pis0 ++ out1.newPis).length := hout1_post.2.2.2.2.2.1
  set sHList := s1.ballList.map fun v => out1.heads1.getD v 0
  set sTList := s1.ballList.map fun v => out1.tails1.getD v 0
  let bucketsDet : ℕ → List ℕ := fun v => if v ∈ s1.ballList then [] else out1.buckets1 v
  have hdet_vb_ch := validBuckets_detach (xs := s1.ballList) hout1_vb
  have hBin_eq : inBall r.G r.A u (r.dEff : ℝ) (iIn r.G r.A u (r.dEff : ℝ) (r.lam : ℝ)) = Bin := rfl
  have hBinBar_eq : r.A \ inBall r.G r.A u (r.dEff : ℝ) (iIn r.G r.A u (r.dEff : ℝ) (r.lam : ℝ) - 1) = BinBar := rfl
  set P1 := pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) out0.chs [] Bin
  have hP1_inv := pathCoverAt_invariants hGval hGnn hd_nn hlam_pos out0.chs [] Bin
    (Finset.Subset.trans hBin_sub_A hAsub)
  have hP1_v : P1.IsValid (r.G.induce Bin) := hP1_inv.1
  have hP1_in : P1.ProjIn Bin := hP1_inv.2.1
  have hout0_slice : ArenaSlice r.G Bin (r.pis0 ++ out1.newPis).length out0.newPis out0.newEdges
      bucketsDet out0.buckets1 out1.reps1 out0.reps1 P1 out0.σ := hout0_post.2.2.1
  have hout0_slice' : ArenaSlice r.G Bin (r.pis0.length + P2.graph.n) out0.newPis out0.newEdges
      bucketsDet out0.buckets1 out1.reps1 out0.reps1 P1 out0.σ := by
    rwa [List.length_append, hout1_slice.1] at hout0_slice
  have hA_union : r.A = Bin ∪ BinBar := by
    ext v; simp only [Finset.mem_union, BinBar, Finset.mem_sdiff]
    constructor
    · intro hvA; by_cases hv : v ∈ BinPrev
      · exact Or.inl (hBinPrev_sub_Bin hv)
      · exact Or.inr ⟨hvA, hv⟩
    · rintro (h | ⟨h, _⟩); exact hBin_sub_A h; exact h
  have hallow_iff : ∀ v < r.G.n, (v ∈ r.A ∧ v ∉ Bin) ↔
      v ∈ r.A ∧ P1.rep v = none ∧ (P2.rep v).isSome := by
    intro v _
    have hr1 : (P1.rep v).isSome ↔ v ∈ Bin := hP1_inv.2.2 v
    have hr2 : (P2.rep v).isSome ↔ v ∈ BinBar := hP2_inv.2.2 v
    constructor
    · rintro ⟨hvA, hvB⟩
      refine ⟨hvA, ?_, hr2.2 (Finset.mem_sdiff.2 ⟨hvA, fun h => hvB (hBinPrev_sub_Bin h)⟩)⟩
      cases h : P1.rep v with
      | none => rfl
      | some _ => exact absurd (hr1.1 (by simp [h])) hvB
    · rintro ⟨hvA, hr1n, _⟩
      exact ⟨hvA, fun hvB => by have := hr1.2 hvB; simp [hr1n] at this⟩
  have hdet_eq : ∀ v, bucketsDet v = if v ∈ Bin then [] else out1.buckets1 v := by
    intro v; dsimp only [bucketsDet]
    by_cases hv : v ∈ Bin
    · have : v ∈ s1.ballList := by rw [← List.mem_toFinset, hball_set]; exact hv
      simp [hv, this]
    · have : v ∉ s1.ballList := fun h => hv (by rwa [← hball_set, List.mem_toFinset])
      simp [hv, this]
  have hbridge := layer2_swap_interRange_and_slice hGval hGnn hBin_sub_A hBinBar_sub_A hA_union
    hAsub hP1_v hP2_v hP1_in hP2_in hallow_iff rfl hbuck_nil0 hout1_slice hdet_eq hout0_slice' hball_set
  set chsAll := combineChoices chRoot out0.chs out1.chs
  have hcombAll := case1Bwd_combine_eqs (K := K) hd_nn hlam_pos hAsub hcard2 chRoot hpiv
    out0.chs out1.chs hbwd hcase1
  simp only [hBin_eq, hBinBar_eq] at hcombAll
  have hboundAct := hboundAll chsAll
  set pisAll := r.pis0 ++ out1.newPis ++ out0.newPis
  set nLoVal := (r.pis0 ++ out1.newPis).length
  set nHiVal := pisAll.length
  set eInter := interRangeEdges r.G pisAll out0.reps1 r.A Bin nLoVal (nHiVal - nLoVal)
  set newPisAll := out1.newPis ++ out0.newPis
  set newEdgesAll := out1.newEdges ++ out0.newEdges ++ eInter
  have hnLo_eq : nLoVal = r.pis0.length + P2.graph.n := by
    dsimp only [nLoVal]; rw [List.length_append, hout1_slice.1]
  have hnHi_sub : nHiVal - nLoVal = P1.graph.n := by
    dsimp only [nHiVal, nLoVal, pisAll]; rw [List.length_append, hout0_slice.1]; omega
  have heInter_eq : eInter =
      interRangeEdges r.G (r.pis0 ++ out1.newPis ++ out0.newPis) out0.reps1 r.A Bin
        (r.pis0.length + P2.graph.n) P1.graph.n := by
    dsimp only [eInter]; rw [hnHi_sub, hnLo_eq]
  have hpis_assoc : pisAll = r.pis0 ++ newPisAll := by simp [pisAll, newPisAll, List.append_assoc]
  sep_apply pcArena_eq_noNHT1B r.c r.nCap r.mCap r.state (r.pis0 ++ newPisAll) out0.nexts1
    out0.heads1 out0.tails1 out0.reps1 (r.edges0 ++ newEdgesAll) (r.tankPtr0 + usedAll)
  sep_step
  have hsavedT_v : savedT = savedTPtr := hsavedT
  subst hsavedT_v
  have hout0_vb : ValidBuckets r.G.n out0.nexts1 out0.heads1 out0.tails1 out0.buckets1 := hout0_post.2.2.2.2.1
  have hout0_nlen : out0.nexts1.length = r.nCap := hout0_post.2.2.2.1
  have hsH_len : sHList.length = s1.ballList.length := List.length_map ..
  have hsT_len : sTList.length = s1.ballList.length := List.length_map ..
  have hmerge_disj12 : ∀ u' < r.G.n, ∀ v ∈ s1.ballList, ∀ z ∈ out0.buckets1 u', z ∉ out1.buckets1 v := by
    intro u' hu' v hv z hz0 hz1
    have hz1_lt : z < nLoVal := hout1_blt v (hball_lt v hv) z hz1
    by_cases hu'B : u' ∈ Bin
    · obtain ⟨x0, _, _, hz0_eq⟩ := (hout0_slice'.2.2.2.2.1 u' hu'B).2 z |>.1 hz0
      rw [hnLo_eq] at hz1_lt; omega
    · rw [hout0_slice'.2.2.2.2.2.1 u' hu'B] at hz0
      dsimp only [bucketsDet] at hz0
      split_ifs at hz0 with hu'mem
      · simp at hz0
      · exact hout1_vb.2.2.2 u' hu' v (hball_lt v hv) (fun heq => hu'mem (heq ▸ hv)) z hz0 hz1
  have hmerge_disj22 : ∀ v₁ ∈ s1.ballList, ∀ v₂ ∈ s1.ballList, v₁ ≠ v₂ →
      ∀ z ∈ out1.buckets1 v₁, z ∉ out1.buckets1 v₂ := fun v₁ hv₁ v₂ hv₂ hne =>
    hout1_vb.2.2.2 v₁ (hball_lt v₁ hv₁) v₂ (hball_lt v₂ hv₂) hne
  have hmerge_chains : ∀ j < s1.ballList.length,
      Chain out0.nexts1 (sHList.getD j 0) (sTList.getD j 0)
        (out1.buckets1 (s1.ballList.getD j 0)) ∧
      (out1.buckets1 (s1.ballList.getD j 0)).Nodup := by
    intro j hj
    have hvj_lt : s1.ballList.getD j 0 < r.G.n := hball_lt _ (by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj)
    refine ⟨(hdet_vb_ch.2 j hj hvj_lt).mono (by rw [hout0_nlen, hout1_nlen]) ?_,
      (hout1_vb.2.2.1 _ hvj_lt).2⟩
    intro z hz
    exact hout0_post.2.2.2.2.2.2.1 z (hout1_blt _ hvj_lt z hz) fun w hw => by
      dsimp only [bucketsDet]
      have : w ∈ s1.ballList := by rw [← List.mem_toFinset, hball_set]; exact hw
      simp [this]
  sep_step from (r.G.n, r.nCap, out0.nexts1, out0.heads1, out0.tails1, s1.ballList,
    sHList, sTList, out0.buckets1, out1.buckets1)
  rename MergeRes => mres
  have hmres_len : mres.nexts.length = r.nCap := by assumption
  have hmres_vb : ValidBuckets r.G.n mres.nexts mres.heads mres.tails
      (fun v => if v ∈ s1.ballList then out0.buckets1 v ++ out1.buckets1 v else out0.buckets1 v) := by assumption
  have hmres_pres : ∀ z < r.nCap, (∀ v ∈ s1.ballList, z ∉ out0.buckets1 v) →
      mres.nexts.getD z 0 = out0.nexts1.getD z 0 := by assumption
  sep_apply (pcArena_eq_noNHT1B r.c r.nCap r.mCap r.state (r.pis0 ++ newPisAll) mres.nexts
    mres.heads mres.tails out0.reps1 (r.edges0 ++ newEdgesAll) (r.tankPtr0 + usedAll)).symm
  have hnexts_pres : ∀ z < r.pis0.length, (∀ v ∈ r.A, z ∉ r.buckets0 v) →
      mres.nexts.getD z 0 = r.nexts0.getD z 0 := by
    intro z hz hnot
    have hz_lt_cap : z < r.nCap := by have := hboundAct.1; omega
    have h1 := hout1_post.2.2.2.2.2.2.1 z hz fun v hv => hnot v (hBinBar_sub_A hv)
    have h2 := hout0_post.2.2.2.2.2.2.1 z (by rw [List.length_append]; omega) fun v hv => by
      dsimp only [bucketsDet]
      have : v ∈ s1.ballList := by rw [← List.mem_toFinset, hball_set]; exact hv
      simp [this]
    have h3 := hmres_pres z (by omega) fun v hv hmem => by
      obtain ⟨x, _, _, hzeq⟩ := (hout0_slice'.2.2.2.2.1 v (hball_set ▸ List.mem_toFinset.2 hv)).2 z |>.1 hmem
      omega
    rw [h3, h2, h1]
  have hbuck_lt_all : ∀ u' < r.G.n, ∀ z ∈ (fun v => if v ∈ s1.ballList then out0.buckets1 v ++ out1.buckets1 v else out0.buckets1 v) u',
      z < (r.pis0 ++ newPisAll).length := by
    intro u' hu' z hz; dsimp only at hz; split_ifs at hz with hu'mem
    · rcases List.mem_append.1 hz with h0 | h1
      · rw [← hpis_assoc]; exact hout0_post.2.2.2.2.2.1 u' hu' z h0
      · have hlt := hout1_blt u' hu' z h1; dsimp only [nLoVal] at hlt
        simp only [newPisAll, List.length_append] at hlt ⊢; omega
    · rw [← hpis_assoc]; exact hout0_post.2.2.2.2.2.1 u' hu' z hz
  have htank_all : usedAll ≤ pcTankCharge r.G r.dEff r.lam chsAll r.A := by
    have hBin_card_le : Bin.card ≤ r.G.degSum Bin + 1 := card_inBall_le_degSum_add_one hGval
    have ht1 : out1.tankUsed ≤ pcTankCharge r.G r.dEff r.lam out1.chs BinBar := hout1_post.2.2.2.2.2.2.2
    have ht0 : out0.tankUsed ≤ pcTankCharge r.G r.dEff r.lam out0.chs Bin := hout0_post.2.2.2.2.2.2.2
    rw [hcombAll.2.2.2.2.1]; dsimp only [usedAll, used1, usedRI]; omega
  set outAll : PcRecOut r.G r.dEff r.lam := {
    chs := chsAll, σ := swapBij P1.graph.n P2.graph.n out0.σ out1.σ,
    newPis := newPisAll, nexts1 := mres.nexts, heads1 := mres.heads,
    tails1 := mres.tails, reps1 := out0.reps1,
    buckets1 := fun v => if v ∈ s1.ballList then out0.buckets1 v ++ out1.buckets1 v else out0.buckets1 v,
    newEdges := newEdgesAll, tankUsed := usedAll
  }
  have hsliceAll : ArenaSlice r.G r.A r.pis0.length newPisAll newEdgesAll r.buckets0
      outAll.buckets1 r.reps0 out0.reps1 (layeredProj (r.G.induce r.A) [P1, P2])
      (swapBij P1.graph.n P2.graph.n out0.σ out1.σ) := by
    dsimp only [newPisAll, newEdgesAll, outAll]; rw [heInter_eq]; exact hbridge.2.2
  have hpostAll : PcRecPostPure K r
      [r.c.ctx, r.state, r.ssBase, r.A.card, r.G.degSum r.A, r.framePtr] 0 outAll :=
    ⟨rfl, rfl, by rw [hcombAll.1]; exact hsliceAll, hmres_len, hmres_vb, hbuck_lt_all, hnexts_pres, htank_all⟩
  refine SE.ret (EvalsTo.const (Nat.lt_trans Nat.zero_lt_one hw1)) rfl rfl ?_
  refine le_trans ?_ (Assn.mul_le_mul_of_le (Assn.le_iSup_of outAll le_rfl) le_rfl)
  dsimp only [argRegs, List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.getD_some, Expr.size, outAll, out1, chsAll]
  sep_entail

attribute [local irreducible] wadjNat offsets targets wTargetsNat outAdj
  dijState growMeta pcArenaBody1B pcScratchNoTM1B in
private theorem pcCase1BwdStage2_tail {w K Kpre2 N : ℕ} {p : Program}
    {smallP interMarkP mergeP Kmrk Kmrg : ℕ}
    (hmrk : Meets w p interMarkP ((pcAddInterMarkedSpec w).withCost fun x _ =>
      let G := x.1
      let pis := x.2.2.2.1
      let forbs := x.2.2.2.2.2.2.2.1
      let nLo := x.2.2.2.2.2.2.2.2.2.2.1
      let nHi := x.2.2.2.2.2.2.2.2.2.2.2
      Kmrk * (forbs.length + (nHi - nLo) + rangeOutDegSum G pis nLo (nHi - nLo) + 1)))
    (hmrg : Meets w p mergeP ((arenaMergeSpec w).withCost fun x _ =>
      Kmrg * (x.2.2.2.2.2.1.length + 1)))
    (r : PcRecIn) (u b1 preCost2 xVal : ℕ)
    (s1 : Case1BwdS1Out r.G r.dEff r.lam) (out0 : PcRecOut r.G r.dEff r.lam)
    (chRoot : PathCoverChoices r.G (r.dEff : ℝ) (r.lam : ℝ))
    (cTail : ℤ)
    (hctxV : PcCtxValid w r.G r.Grev r.dEff r.lam r.nCap r.mCap r.c)
    (hAsub : r.A ⊆ Finset.range r.G.n)
    (hcard2 : 2 ≤ r.A.card)
    (huA : u ∈ r.A)
    (hpiv : chRoot.pivot r.A = u)
    (hbwd : ¬ r.G.degSum (outBall r.G r.A u (r.dEff : ℝ) (iOut r.G r.A u (r.dEff : ℝ) (r.lam : ℝ))) ≤
      r.G.degSum (inBall r.G r.A u (r.dEff : ℝ) (iIn r.G r.A u (r.dEff : ℝ) (r.lam : ℝ))))
    (hcase1 : (r.G.degSum (inBall r.G r.A u (r.dEff : ℝ) (iIn r.G r.A u (r.dEff : ℝ) (r.lam : ℝ))) : ℝ) <
      (1 - eps (r.lam : ℝ)) * (r.G.degSum r.A : ℝ))
    (hbuck_nil0 : ∀ v ∈ r.A, r.buckets0 v = [])
    (htank_lt : r.tankPtr0 + r.tankRem0 < 2 ^ w)
    (hboundAll : ∀ chs, r.pis0.length + (pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) chs [] r.A).graph.n ≤ r.nCap ∧
      r.edges0.length + (pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) chs [] r.A).graph.m ≤ r.mCap ∧
      pcTankCharge r.G r.dEff r.lam chs r.A ≤ r.tankRem0 ∧
      pcRecCharge K r.G r.dEff r.lam chs r.A ≤ r.budget)
    (hball_nd : s1.ballList.Nodup)
    (hball_set : s1.ballList.toFinset = inBall r.G r.A u (r.dEff : ℝ) (iIn r.G r.A u (r.dEff : ℝ) (r.lam : ℝ)))
    (hball_len : s1.ballList.length = (inBall r.G r.A u (r.dEff : ℝ) (iIn r.G r.A u (r.dEff : ℝ) (r.lam : ℝ))).card)
    (hused1_le : 4 + 3 * (inBall r.G r.A u (r.dEff : ℝ) (iIn r.G r.A u (r.dEff : ℝ) (r.lam : ℝ))).card +
      s1.out1.tankUsed + 2 * (inBall r.G r.A u (r.dEff : ℝ) (iIn r.G r.A u (r.dEff : ℝ) (r.lam : ℝ))).card ≤ r.tankRem0)
    (hout1_post : PcRecPostPure K {
        G := r.G, Grev := r.Grev, dEff := r.dEff, lam := r.lam,
        nCap := r.nCap, mCap := r.mCap, c := r.c, state := r.state,
        ssBase := r.ssBase, framePtr := r.framePtr,
        A := r.A \ inBall r.G r.A u (r.dEff : ℝ) (iIn r.G r.A u (r.dEff : ℝ) (r.lam : ℝ) - 1),
        pis0 := r.pis0, nexts0 := r.nexts0, heads0 := r.heads0,
        tails0 := r.tails0, reps0 := r.reps0, buckets0 := r.buckets0,
        edges0 := r.edges0,
        tankPtr0 := r.tankPtr0 + (4 + 3 * (inBall r.G r.A u (r.dEff : ℝ) (iIn r.G r.A u (r.dEff : ℝ) (r.lam : ℝ))).card),
        tankRem0 := r.tankRem0 - (4 + 3 * (inBall r.G r.A u (r.dEff : ℝ) (iIn r.G r.A u (r.dEff : ℝ) (r.lam : ℝ))).card),
        budget := b1 }
      [r.c.ctx, r.state, r.ssBase,
       (r.A \ inBall r.G r.A u (r.dEff : ℝ) (iIn r.G r.A u (r.dEff : ℝ) (r.lam : ℝ) - 1)).card,
       r.G.degSum (r.A \ inBall r.G r.A u (r.dEff : ℝ) (iIn r.G r.A u (r.dEff : ℝ) (r.lam : ℝ) - 1)),
       r.framePtr] 0 s1.out1)
    (b0 : ℕ)
    (hout0_post : PcRecPostPure K {
        G := r.G, Grev := r.Grev, dEff := r.dEff, lam := r.lam,
        nCap := r.nCap, mCap := r.mCap, c := r.c, state := r.state,
        ssBase := r.framePtr, framePtr := r.framePtr + 3 * r.G.n,
        A := inBall r.G r.A u (r.dEff : ℝ) (iIn r.G r.A u (r.dEff : ℝ) (r.lam : ℝ)),
        pis0 := r.pis0 ++ s1.out1.newPis, nexts0 := s1.out1.nexts1,
        heads0 := (List.range r.G.n).map fun v => if v ∈ s1.ballList then 0 else s1.out1.heads1.getD v 0,
        tails0 := (List.range r.G.n).map fun v => if v ∈ s1.ballList then 0 else s1.out1.tails1.getD v 0,
        reps0 := s1.out1.reps1,
        buckets0 := fun v => if v ∈ s1.ballList then [] else s1.out1.buckets1 v,
        edges0 := r.edges0 ++ s1.out1.newEdges,
        tankPtr0 := r.tankPtr0 + (4 + 3 * (inBall r.G r.A u (r.dEff : ℝ) (iIn r.G r.A u (r.dEff : ℝ) (r.lam : ℝ))).card + s1.out1.tankUsed + 2 * (inBall r.G r.A u (r.dEff : ℝ) (iIn r.G r.A u (r.dEff : ℝ) (r.lam : ℝ))).card),
        tankRem0 := r.tankRem0 - (4 + 3 * (inBall r.G r.A u (r.dEff : ℝ) (iIn r.G r.A u (r.dEff : ℝ) (r.lam : ℝ))).card + s1.out1.tankUsed + 2 * (inBall r.G r.A u (r.dEff : ℝ) (iIn r.G r.A u (r.dEff : ℝ) (r.lam : ℝ))).card),
        budget := b0 }
      [r.c.ctx, r.state, r.framePtr,
       (inBall r.G r.A u (r.dEff : ℝ) (iIn r.G r.A u (r.dEff : ℝ) (r.lam : ℝ))).card,
       r.G.degSum (inBall r.G r.A u (r.dEff : ℝ) (iIn r.G r.A u (r.dEff : ℝ) (r.lam : ℝ))),
       r.framePtr + 3 * r.G.n] 0 out0)
    (hcTail : ((r.budget - pcRecCharge K r.G r.dEff r.lam (combineChoices chRoot out0.chs s1.out1.chs) r.A : ℕ) : ℤ) +
      ((Kmrk * (s1.ballList.length + ((r.pis0 ++ s1.out1.newPis ++ out0.newPis).length - (r.pis0 ++ s1.out1.newPis).length) +
        rangeOutDegSum r.G (r.pis0 ++ s1.out1.newPis ++ out0.newPis) (r.pis0 ++ s1.out1.newPis).length
          ((r.pis0 ++ s1.out1.newPis ++ out0.newPis).length - (r.pis0 ++ s1.out1.newPis).length) + 1) : ℕ) : ℤ) +
      ((Kmrg * (s1.ballList.length + 1) : ℕ) : ℤ) + 140 ≤ cTail) :
    let ii := iIn r.G r.A u (r.dEff : ℝ) (r.lam : ℝ)
    let Bin := inBall r.G r.A u (r.dEff : ℝ) ii
    let BinPrev := inBall r.G r.A u (r.dEff : ℝ) (ii - 1)
    let usedRI := 4 + 3 * Bin.card
    let savedHPtr := r.tankPtr0 + usedRI + s1.out1.tankUsed
    let used1 := usedRI + s1.out1.tankUsed + 2 * Bin.card
    let sHList := s1.ballList.map fun v => s1.out1.heads1.getD v 0
    let sTList := s1.ballList.map fun v => s1.out1.tails1.getD v 0
    SE w p
      ["ctx", "state", "ssBase", "lenA", "degA", "framePtr", "out4", "savedH",
       "bIn", "nIn", "nLo", "x", "nHi", "oG", "bG", "wtG", "tmpMark", "piArr",
       "nextArr", "headArr", "tailArr", "repArr", "edgeU", "edgeV", "edgeW", "savedT"]
      [r.c.ctx, r.state, r.ssBase, r.A.card, r.G.degSum r.A, r.framePtr, r.tankPtr0, savedHPtr,
       r.tankPtr0 + 4, Bin.card, (r.pis0 ++ s1.out1.newPis).length, xVal,
       0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
      cTail
      ([pcReadOnly r.c r.G r.Grev r.dEff r.lam,
       pcScratch r.c r.G.n,
       pcArena r.c r.nCap r.mCap r.state (r.pis0 ++ s1.out1.newPis ++ out0.newPis) out0.nexts1
         out0.heads1 out0.tails1 out0.reps1 (r.edges0 ++ s1.out1.newEdges ++ out0.newEdges)
         (r.tankPtr0 + used1 + out0.tankUsed),
       sparseSet r.ssBase r.G.n r.A,
       Assn.list r.framePtr (List.replicate (r.A.card * (3 * r.G.n)) 0),
       Assn.list (r.tankPtr0 + used1 + out0.tankUsed) (List.replicate (r.tankRem0 - used1 - out0.tankUsed) 0),
       Assn.list r.tankPtr0 [r.tankPtr0 + 4, Bin.card, r.tankPtr0 + 4 + Bin.card, BinPrev.card],
       Assn.list (r.tankPtr0 + 4) s1.ballList,
       Assn.list (r.tankPtr0 + 4 + Bin.card) s1.prevList,
       Assn.list savedHPtr sHList,
       Assn.list (savedHPtr + Bin.card) sTList] ++ [Assn.gc])
      (stmtTailB 4 (pcCase1BwdStage2 smallP interMarkP mergeP))
      (fun o _ => (pcCase1BwdStage2Spec w K Kpre2 N).post ⟨r, u, b1, s1, preCost2⟩
        [r.c.ctx, r.state, r.ssBase, r.A.card, r.G.degSum r.A, r.framePtr, r.tankPtr0, savedHPtr] o.value) := by
  dsimp only [stmtTailB, pcCase1BwdStage2]
  have hGval : r.G.IsValid := hctxV.1
  have hGnn : r.G.IsNonneg := hctxV.2.1
  have hlam_pos : (0 : ℝ) < (r.lam : ℝ) := hctxV.lam_pos_real
  have hd_nn : (0 : ℝ) ≤ (r.dEff : ℝ) := Nat.cast_nonneg r.dEff
  have hw1 : 1 < 2 ^ w := hctxV.2.2.2.2.2.2.2.2.1
  have hncap_lt : r.nCap < 2 ^ w := hctxV.2.2.2.2.2.2.1
  have hmcap_lt : r.mCap < 2 ^ w := hctxV.2.2.2.2.2.2.2.1
  set ii := iIn r.G r.A u (r.dEff : ℝ) (r.lam : ℝ)
  set Bin := inBall r.G r.A u (r.dEff : ℝ) ii
  set BinPrev := inBall r.G r.A u (r.dEff : ℝ) (ii - 1)
  set BinBar := r.A \ BinPrev
  have hBin_sub_A : Bin ⊆ r.A := inBall_subset_of_mem huA
  have hBinPrev_sub_Bin : BinPrev ⊆ Bin := inBall_mono hd_nn (Nat.sub_le ii 1)
  have hBinBar_sub_A : BinBar ⊆ r.A := Finset.sdiff_subset
  have hball_lt : ∀ v ∈ s1.ballList, v < r.G.n := fun v hv =>
    Finset.mem_range.1 (hAsub (hBin_sub_A (by rw [← hball_set]; exact List.mem_toFinset.2 hv)))
  set usedRI := 4 + 3 * Bin.card
  set out1 := s1.out1
  set savedHPtr := r.tankPtr0 + usedRI + out1.tankUsed
  set savedTPtr := savedHPtr + Bin.card
  set used1 := usedRI + out1.tankUsed + 2 * Bin.card
  set P2 := pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) out1.chs [] BinBar
  have hP2_inv := pathCoverAt_invariants hGval hGnn hd_nn hlam_pos out1.chs [] BinBar
    (Finset.Subset.trans hBinBar_sub_A hAsub)
  have hP2_v : P2.IsValid (r.G.induce BinBar) := hP2_inv.1
  have hP2_in : P2.ProjIn BinBar := hP2_inv.2.1
  have hout1_slice : ArenaSlice r.G BinBar r.pis0.length out1.newPis out1.newEdges
      r.buckets0 out1.buckets1 r.reps0 out1.reps1 P2 out1.σ := hout1_post.2.2.1
  have hout1_nlen : out1.nexts1.length = r.nCap := hout1_post.2.2.2.1
  have hout1_vb : ValidBuckets r.G.n out1.nexts1 out1.heads1 out1.tails1 out1.buckets1 := hout1_post.2.2.2.2.1
  have hout1_blt : ∀ u' < r.G.n, ∀ z ∈ out1.buckets1 u', z < (r.pis0 ++ out1.newPis).length := hout1_post.2.2.2.2.2.1
  set sHList := s1.ballList.map fun v => out1.heads1.getD v 0
  set sTList := s1.ballList.map fun v => out1.tails1.getD v 0
  let bucketsDet : ℕ → List ℕ := fun v => if v ∈ s1.ballList then [] else out1.buckets1 v
  have hdet_vb_ch := validBuckets_detach (xs := s1.ballList) hout1_vb
  have hBin_eq : inBall r.G r.A u (r.dEff : ℝ) (iIn r.G r.A u (r.dEff : ℝ) (r.lam : ℝ)) = Bin := rfl
  have hBinBar_eq : r.A \ inBall r.G r.A u (r.dEff : ℝ) (iIn r.G r.A u (r.dEff : ℝ) (r.lam : ℝ) - 1) = BinBar := rfl
  set P1 := pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) out0.chs [] Bin
  have hP1_inv := pathCoverAt_invariants hGval hGnn hd_nn hlam_pos out0.chs [] Bin
    (Finset.Subset.trans hBin_sub_A hAsub)
  have hP1_v : P1.IsValid (r.G.induce Bin) := hP1_inv.1
  have hP1_in : P1.ProjIn Bin := hP1_inv.2.1
  have hout0_slice : ArenaSlice r.G Bin (r.pis0 ++ out1.newPis).length out0.newPis out0.newEdges
      bucketsDet out0.buckets1 out1.reps1 out0.reps1 P1 out0.σ := hout0_post.2.2.1
  have hout0_slice' : ArenaSlice r.G Bin (r.pis0.length + P2.graph.n) out0.newPis out0.newEdges
      bucketsDet out0.buckets1 out1.reps1 out0.reps1 P1 out0.σ := by
    rwa [List.length_append, hout1_slice.1] at hout0_slice
  have hA_union : r.A = Bin ∪ BinBar := by
    ext v; simp only [Finset.mem_union, BinBar, Finset.mem_sdiff]
    constructor
    · intro hvA; by_cases hv : v ∈ BinPrev
      · exact Or.inl (hBinPrev_sub_Bin hv)
      · exact Or.inr ⟨hvA, hv⟩
    · rintro (h | ⟨h, _⟩); exact hBin_sub_A h; exact h
  have hallow_iff : ∀ v < r.G.n, (v ∈ r.A ∧ v ∉ Bin) ↔
      v ∈ r.A ∧ P1.rep v = none ∧ (P2.rep v).isSome := by
    intro v _
    have hr1 : (P1.rep v).isSome ↔ v ∈ Bin := hP1_inv.2.2 v
    have hr2 : (P2.rep v).isSome ↔ v ∈ BinBar := hP2_inv.2.2 v
    constructor
    · rintro ⟨hvA, hvB⟩
      refine ⟨hvA, ?_, hr2.2 (Finset.mem_sdiff.2 ⟨hvA, fun h => hvB (hBinPrev_sub_Bin h)⟩)⟩
      cases h : P1.rep v with
      | none => rfl
      | some _ => exact absurd (hr1.1 (by simp [h])) hvB
    · rintro ⟨hvA, hr1n, _⟩
      exact ⟨hvA, fun hvB => by have := hr1.2 hvB; simp [hr1n] at this⟩
  have hdet_eq : ∀ v, bucketsDet v = if v ∈ Bin then [] else out1.buckets1 v := by
    intro v; dsimp only [bucketsDet]
    by_cases hv : v ∈ Bin
    · have : v ∈ s1.ballList := by rw [← List.mem_toFinset, hball_set]; exact hv
      simp [hv, this]
    · have : v ∉ s1.ballList := fun h => hv (by rwa [← hball_set, List.mem_toFinset])
      simp [hv, this]
  have hbridge := layer2_swap_interRange_and_slice hGval hGnn hBin_sub_A hBinBar_sub_A hA_union
    hAsub hP1_v hP2_v hP1_in hP2_in hallow_iff rfl hbuck_nil0 hout1_slice hdet_eq hout0_slice' hball_set
  set chsAll := combineChoices chRoot out0.chs out1.chs
  have hcombAll := case1Bwd_combine_eqs (K := K) hd_nn hlam_pos hAsub hcard2 chRoot hpiv
    out0.chs out1.chs hbwd hcase1
  simp only [hBin_eq, hBinBar_eq] at hcombAll
  have hboundAct := hboundAll chsAll
  have hM_all : (layeredProj (r.G.induce r.A) [P1, P2]).graph.m =
      P1.graph.m + P2.graph.m + (layeredInterEdges (r.G.induce r.A) [P1, P2]).length := by
    simp [layeredProj, Graph.m, layeredIntraEdges, List.range_succ]; omega
  set pisAll := r.pis0 ++ out1.newPis ++ out0.newPis
  set nLoVal := (r.pis0 ++ out1.newPis).length
  set nHiVal := pisAll.length
  have hnLo_eq : nLoVal = r.pis0.length + P2.graph.n := by
    dsimp only [nLoVal]; rw [List.length_append, hout1_slice.1]
  have hnHi_sub : nHiVal - nLoVal = P1.graph.n := by
    dsimp only [nHiVal, nLoVal, pisAll]; rw [List.length_append, hout0_slice.1]; omega
  have hpis_range_lt : ∀ u', nLoVal ≤ u' → u' < nHiVal → pisAll.getD u' 0 < r.G.n := by
    intro u' hlo hhi
    have hk : u' - nLoVal < P1.graph.n := by omega
    obtain ⟨x, hx, hσx⟩ := hout0_slice.2.1.2.2 (u' - nLoVal) hk
    have hu'_eq : u' = nLoVal + out0.σ x := by omega
    rw [hu'_eq]
    have hidx : nLoVal + out0.σ x < pisAll.length := by omega
    rw [List.getD_eq_getElem _ _ hidx]
    simp only [pisAll]
    rw [List.getElem_append_right (by dsimp only [nLoVal]; omega)]
    have hidx_eq : nLoVal + out0.σ x - (r.pis0 ++ out1.newPis).length = out0.σ x := by
      dsimp only [nLoVal]; omega
    simp only [hidx_eq]
    have hσ0_len : out0.σ x < out0.newPis.length := hout0_slice.1.symm ▸ hout0_slice.2.1.1 x hx
    have h1 := hout0_slice.2.2.1 x hx
    rw [← List.getD_eq_getElem _ 0 hσ0_len, h1]
    exact Finset.mem_range.1 (hAsub (hBin_sub_A (hP1_in x hx)))
  set eInter := interRangeEdges r.G pisAll out0.reps1 r.A Bin nLoVal (nHiVal - nLoVal)
  have heInter_eq : eInter =
      interRangeEdges r.G (r.pis0 ++ out1.newPis ++ out0.newPis) out0.reps1 r.A Bin
        (r.pis0.length + P2.graph.n) P1.graph.n := by
    dsimp only [eInter]; rw [hnHi_sub, hnLo_eq]
  have hinter_len : eInter.length = (layeredInterEdges (r.G.induce r.A) [P1, P2]).length := by
    rw [heInter_eq]; exact hbridge.2.1
  have hmcap_inter : (r.edges0 ++ out1.newEdges ++ out0.newEdges).length + eInter.length ≤ r.mCap := by
    have hm := hboundAct.2.1; rw [hcombAll.1, hM_all] at hm
    have h1 := hout1_slice.edges_length
    have h2 := hout0_slice.edges_length
    simp only [List.length_append] at *
    omega
  -- Unpack only `pcReadOnly` and `state` before the 13 `nHi`/ctx reads
  sep_apply (show pcReadOnly r.c r.G r.Grev r.dEff r.lam =
    Assn.list r.c.ctx (r.c.toList r.G r.dEff r.lam) *
    wadjNat r.c.oG r.c.bG r.c.wtG r.G * wadjNat r.c.oRev r.c.bRev r.c.wtRev r.Grev from rfl)
  sep_apply pcArena_eq_body1B r.c r.nCap r.mCap r.state pisAll out0.nexts1
    out0.heads1 out0.tails1 out0.reps1 (r.edges0 ++ out1.newEdges ++ out0.newEdges)
    (r.tankPtr0 + used1 + out0.tankUsed)
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  have hnHi_v : nHi = nHiVal := by simpa using hnHi
  have hoG_v : oG = r.c.oG := by simpa [PcCtx.toList] using hoG
  have hbG_v : bG = r.c.bG := by simpa [PcCtx.toList] using hbG
  have hwtG_v : wtG = r.c.wtG := by simpa [PcCtx.toList] using hwtG
  have htmpMark_v : tmpMark = r.c.tmpMark := by simpa [PcCtx.toList] using htmpMark
  have hpiArr_v : piArr = r.c.piArr := by simpa [PcCtx.toList] using hpiArr
  have hnextArr_v : nextArr = r.c.nextArr := by simpa [PcCtx.toList] using hnextArr
  have hheadArr_v : headArr = r.c.headArr := by simpa [PcCtx.toList] using hheadArr
  have htailArr_v : tailArr = r.c.tailArr := by simpa [PcCtx.toList] using htailArr
  have hrepArr_v : repArr = r.c.repArr := by simpa [PcCtx.toList] using hrepArr
  have hedgeU_v : edgeU = r.c.edgeU := by simpa [PcCtx.toList] using hedgeU
  have hedgeV_v : edgeV = r.c.edgeV := by simpa [PcCtx.toList] using hedgeV
  have hedgeW_v : edgeW = r.c.edgeW := by simpa [PcCtx.toList] using hedgeW
  subst hnHi_v; subst hoG_v; subst hbG_v; subst hwtG_v; subst htmpMark_v; subst hpiArr_v
  subst hnextArr_v; subst hheadArr_v; subst htailArr_v; subst hrepArr_v
  subst hedgeU_v; subst hedgeV_v; subst hedgeW_v
  sep_apply pcScratch_eq_noTM1B r.c r.G.n
  sep_apply pcArenaBody1B_def r.c r.nCap r.mCap pisAll out0.nexts1
    out0.heads1 out0.tails1 out0.reps1 (r.edges0 ++ out1.newEdges ++ out0.newEdges)
  sep_apply (show sparseSet r.ssBase r.G.n r.A =
    ⨆ ssRaw : SparseSetRaw, ⌜IsSparseSet r.G.n r.A ssRaw⌝ *
      Assn.list r.ssBase ssRaw.mark * Assn.list (r.ssBase + r.G.n) ssRaw.elems *
      Assn.list (r.ssBase + 2 * r.G.n) ssRaw.pos from rfl)
  have hss_inv : IsSparseSet r.G.n r.A ssRaw := by assumption
  have hmAllow : ValidMarks r.G.n r.A ssRaw.mark := hss_inv.2.1
  have hpisAll_le : pisAll.length ≤ r.nCap := by
    have hn := hboundAct.1
    rw [hcombAll.1] at hn
    have hN : (layeredProj (r.G.induce r.A) [P1, P2]).graph.n = P1.graph.n + P2.graph.n := by
      simp [layeredProj, layeredN]
    rw [hN] at hn
    have h1 := hout1_slice.1; have h2 := hout0_slice.1
    have hlen : pisAll.length = r.pis0.length + out1.newPis.length + out0.newPis.length := by
      simp only [pisAll, List.length_append]
    omega
  have hlo_le_hi : nLoVal ≤ nHiVal := by
    have : nHiVal = nLoVal + out0.newPis.length := by simp only [nHiVal, nLoVal, pisAll, List.length_append]
    omega
  have hreps0_len : out0.reps1.length = r.G.n := hout0_slice.2.2.2.2.2.2.1
  have hmcap_inter' : (r.edges0 ++ out1.newEdges ++ out0.newEdges).length +
      (interRangeEdges r.G pisAll out0.reps1 r.A s1.ballList.toFinset nLoVal (nHiVal - nLoVal)).length ≤ r.mCap := by
    rw [hball_set]; exact hmcap_inter
  sep_step from (r.G, r.nCap, r.mCap, pisAll, out0.reps1, r.A, ssRaw.mark, s1.ballList,
    r.edges0 ++ out1.newEdges ++ out0.newEdges, r.tankPtr0 + used1 + out0.tankUsed, nLoVal, nHiVal)
  -- Repack and hand off `savedT + mergeP + return 0` to `pcCase1BwdStage2_tail2`
  sep_apply lists_le_sparseSet hss_inv
  sep_apply (show Assn.list r.c.ctx (r.c.toList r.G r.dEff r.lam) *
    wadjNat r.c.oG r.c.bG r.c.wtG r.G * wadjNat r.c.oRev r.c.bRev r.c.wtRev r.Grev =
    pcReadOnly r.c r.G r.Grev r.dEff r.lam from rfl)
  sep_apply (pcScratch_eq_noTM1B r.c r.G.n).symm
  set newPisAll := out1.newPis ++ out0.newPis
  set newEdgesAll := out1.newEdges ++ out0.newEdges ++ eInter
  set usedAll := used1 + out0.tankUsed
  have hpis_assoc : pisAll = r.pis0 ++ newPisAll := by simp [pisAll, newPisAll, List.append_assoc]
  have hedges_assoc : r.edges0 ++ out1.newEdges ++ out0.newEdges ++
      interRangeEdges r.G pisAll out0.reps1 r.A s1.ballList.toFinset nLoVal (nHiVal - nLoVal) =
      r.edges0 ++ newEdgesAll := by
    rw [hball_set]; simp [newEdgesAll, eInter, List.append_assoc]
  sep_apply (show Assn.list r.c.piArr (pisAll ++ List.replicate (r.nCap - pisAll.length) 0) *
    Assn.list r.c.nextArr out0.nexts1 * Assn.list r.c.headArr out0.heads1 *
    Assn.list r.c.tailArr out0.tails1 * Assn.list r.c.repArr out0.reps1 *
    Assn.list r.c.edgeU ((r.edges0 ++ out1.newEdges ++ out0.newEdges ++
      interRangeEdges r.G pisAll out0.reps1 r.A s1.ballList.toFinset nLoVal (nHiVal - nLoVal)).map (·.1) ++
      List.replicate (r.mCap - (r.edges0 ++ out1.newEdges ++ out0.newEdges ++
        interRangeEdges r.G pisAll out0.reps1 r.A s1.ballList.toFinset nLoVal (nHiVal - nLoVal)).length) 0) *
    Assn.list r.c.edgeV ((r.edges0 ++ out1.newEdges ++ out0.newEdges ++
      interRangeEdges r.G pisAll out0.reps1 r.A s1.ballList.toFinset nLoVal (nHiVal - nLoVal)).map (·.2.1) ++
      List.replicate (r.mCap - (r.edges0 ++ out1.newEdges ++ out0.newEdges ++
        interRangeEdges r.G pisAll out0.reps1 r.A s1.ballList.toFinset nLoVal (nHiVal - nLoVal)).length) 0) *
    Assn.list r.c.edgeW ((r.edges0 ++ out1.newEdges ++ out0.newEdges ++
      interRangeEdges r.G pisAll out0.reps1 r.A s1.ballList.toFinset nLoVal (nHiVal - nLoVal)).map (·.2.2) ++
      List.replicate (r.mCap - (r.edges0 ++ out1.newEdges ++ out0.newEdges ++
        interRangeEdges r.G pisAll out0.reps1 r.A s1.ballList.toFinset nLoVal (nHiVal - nLoVal)).length) 0) *
    Assn.list r.state [pisAll.length, (r.edges0 ++ out1.newEdges ++ out0.newEdges ++
      interRangeEdges r.G pisAll out0.reps1 r.A s1.ballList.toFinset nLoVal (nHiVal - nLoVal)).length,
      r.tankPtr0 + used1 + out0.tankUsed] =
    pcArena r.c r.nCap r.mCap r.state (r.pis0 ++ newPisAll) out0.nexts1 out0.heads1 out0.tails1
      out0.reps1 (r.edges0 ++ newEdgesAll) (r.tankPtr0 + usedAll) by
      rw [hedges_assoc, hpis_assoc,
        show r.tankPtr0 + used1 + out0.tankUsed = r.tankPtr0 + usedAll by omega]; rfl)
  sep_apply (show Assn.list (r.tankPtr0 + used1 + out0.tankUsed)
      (List.replicate (r.tankRem0 - used1 - out0.tankUsed) 0) =
    Assn.list (r.tankPtr0 + usedAll) (List.replicate (r.tankRem0 - usedAll) 0) by
      rw [show r.tankPtr0 + used1 + out0.tankUsed = r.tankPtr0 + usedAll by omega,
        show r.tankRem0 - used1 - out0.tankUsed = r.tankRem0 - usedAll by omega])
  refine se_of_le_b rfl
    (pcCase1BwdStage2_tail2 (Kpre2 := Kpre2) (N := N) (smallP := smallP) (interMarkP := interMarkP) hmrg
      r u b1 preCost2 s1 out0 chRoot hctxV hAsub hcard2 huA hpiv hbwd hcase1
      hbuck_nil0 htank_lt hboundAll hball_nd hball_set hball_len hused1_le hout1_post b0 hout0_post) ?_
  sep_entail
  · dsimp only [pisAll, nLoVal, nHiVal, chsAll, out1] at hcTail ⊢
    clear * - hcTail; omega

attribute [local irreducible] wadjNat offsets targets wTargetsNat outAdj
  dijState growMeta pcArenaBody1B pcScratchNoTM1B in
theorem pcCase1BwdStage2_meets {w K Kpre2 N : ℕ} {p : Program}
    {f smallP interMarkP mergeP Ksm Kmrk Kmrg : ℕ}
    (hp : p.procs[f]? = some (pcCase1BwdStage2 smallP interMarkP mergeP))
    (hsm : Meets w p smallP ((pcRunSmallChildSpec w K N).withCost fun x _ =>
      Ksm * (x.sList.length + 1)))
    (hmrk : Meets w p interMarkP ((pcAddInterMarkedSpec w).withCost fun x _ =>
      let G := x.1
      let pis := x.2.2.2.1
      let forbs := x.2.2.2.2.2.2.2.1
      let nLo := x.2.2.2.2.2.2.2.2.2.2.1
      let nHi := x.2.2.2.2.2.2.2.2.2.2.2
      Kmrk * (forbs.length + (nHi - nLo) + rangeOutDegSum G pis nLo (nHi - nLo) + 1)))
    (hmrg : Meets w p mergeP ((arenaMergeSpec w).withCost fun x _ =>
      Kmrg * (x.2.2.2.2.2.1.length + 1)))
    (hK : Kpre2 + 2 * Ksm + 3 * Kmrk + 2 * Kmrg + 200 ≤ K) :
    Meets w p f (pcCase1BwdStage2Spec w K Kpre2 N) := by
  sep_enter ⟨r, u, b1, s1, preCost2⟩
    with hpre hcardN hcard2 huA hbwd hcase1 hball_nd hball_set hball_len hprev_nd hprev_set hprev_len
      hout1_post hused1_le hpreCost2
  have hctxV := hpre.2.1
  have hAsub := hpre.2.2.1
  have hnext_len := hpre.2.2.2.1
  have hrep_len := hpre.2.2.2.2.1
  have hvb0 := hpre.2.2.2.2.2.1
  have hbuck_lt0 := hpre.2.2.2.2.2.2.1
  have hbuck_nil0 := hpre.2.2.2.2.2.2.2.1
  have hss_lt := hpre.2.2.2.2.2.2.2.2.1
  have hfp_lt := hpre.2.2.2.2.2.2.2.2.2.1
  have htank_lt := hpre.2.2.2.2.2.2.2.2.2.2.1
  have hboundAll := hpre.2.2.2.2.2.2.2.2.2.2.2
  have hGval : r.G.IsValid := hctxV.1
  have hGnn : r.G.IsNonneg := hctxV.2.1
  have hlam1 : 1 ≤ r.lam := by have := hctxV.lam_ge_10000; omega
  have hlam_pos : (0 : ℝ) < (r.lam : ℝ) := hctxV.lam_pos_real
  have hlam_ge : 10000 * (Real.logb 2 (r.G.n : ℝ)) ^ 4 ≤ (r.lam : ℝ) :=
    lam_ge_ten_thousand_log_pow4 hctxV.2.2.2.2.2.1
  have hd_nn : (0 : ℝ) ≤ (r.dEff : ℝ) := Nat.cast_nonneg r.dEff
  have hw1 : 1 < 2 ^ w := hctxV.2.2.2.2.2.2.2.2.1
  have hw6 : 6 < 2 ^ w := by have := hctxV.2.2.2.2.2.2.2.2.2.2.2.2.2.2; omega
  have hncap_lt : r.nCap < 2 ^ w := hctxV.2.2.2.2.2.2.1
  have hmcap_lt : r.mCap < 2 ^ w := hctxV.2.2.2.2.2.2.2.1
  set io := iOut r.G r.A u (r.dEff : ℝ) (r.lam : ℝ)
  set ii := iIn r.G r.A u (r.dEff : ℝ) (r.lam : ℝ)
  set Bout := outBall r.G r.A u (r.dEff : ℝ) io
  set Bin := inBall r.G r.A u (r.dEff : ℝ) ii
  set BinPrev := inBall r.G r.A u (r.dEff : ℝ) (ii - 1)
  set BinBar := r.A \ BinPrev
  have hu_lt : u < r.G.n := Finset.mem_range.1 (hAsub huA)
  have hBin_sub_A : Bin ⊆ r.A := inBall_subset_of_mem huA
  have hBinPrev_sub_Bin : BinPrev ⊆ Bin := inBall_mono hd_nn (Nat.sub_le ii 1)
  have hBinPrev_sub_A : BinPrev ⊆ r.A := Finset.Subset.trans hBinPrev_sub_Bin hBin_sub_A
  have hBinBar_sub_A : BinBar ⊆ r.A := Finset.sdiff_subset
  have hBin_lt : Bin.card < N := by rw [← hcardN]; exact card_inBall_lt_of_case1 hlam_pos huA hcase1
  have hBin_card_le : Bin.card ≤ r.G.degSum Bin + 1 := card_inBall_le_degSum_add_one hGval
  have hball_lt : ∀ v ∈ s1.ballList, v < r.G.n := fun v hv =>
    Finset.mem_range.1 (hAsub (hBin_sub_A (by rw [← hball_set]; exact List.mem_toFinset.2 hv)))
  set usedRI := 4 + 3 * Bin.card
  set out1 := s1.out1
  set savedHPtr := r.tankPtr0 + usedRI + out1.tankUsed
  set savedTPtr := savedHPtr + Bin.card
  set used1 := usedRI + out1.tankUsed + 2 * Bin.card
  set P2 := pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) out1.chs [] BinBar
  have hP2_inv := pathCoverAt_invariants hGval hGnn hd_nn hlam_pos out1.chs [] BinBar
    (Finset.Subset.trans hBinBar_sub_A hAsub)
  have hP2_v : P2.IsValid (r.G.induce BinBar) := hP2_inv.1
  have hP2_in : P2.ProjIn BinBar := hP2_inv.2.1
  have hout1_slice : ArenaSlice r.G BinBar r.pis0.length out1.newPis out1.newEdges
      r.buckets0 out1.buckets1 r.reps0 out1.reps1 P2 out1.σ := hout1_post.2.2.1
  have hout1_nlen : out1.nexts1.length = r.nCap := hout1_post.2.2.2.1
  have hout1_vb : ValidBuckets r.G.n out1.nexts1 out1.heads1 out1.tails1 out1.buckets1 := hout1_post.2.2.2.2.1
  have hout1_blt : ∀ u' < r.G.n, ∀ z ∈ out1.buckets1 u', z < (r.pis0 ++ out1.newPis).length := hout1_post.2.2.2.2.2.1
  set headsDet := (List.range r.G.n).map fun v => if v ∈ s1.ballList then 0 else out1.heads1.getD v 0
  set tailsDet := (List.range r.G.n).map fun v => if v ∈ s1.ballList then 0 else out1.tails1.getD v 0
  set sHList := s1.ballList.map fun v => out1.heads1.getD v 0
  set sTList := s1.ballList.map fun v => out1.tails1.getD v 0
  let bucketsDet : ℕ → List ℕ := fun v => if v ∈ s1.ballList then [] else out1.buckets1 v
  have hdet_vb_ch := validBuckets_detach (xs := s1.ballList) hout1_vb
  have hvbDet : ValidBuckets r.G.n out1.nexts1 headsDet tailsDet bucketsDet := hdet_vb_ch.1
  have hbuck_lt_det : ∀ u' < r.G.n, ∀ z ∈ bucketsDet u', z < (r.pis0 ++ out1.newPis).length := by
    intro u' hu' z hz; dsimp only [bucketsDet] at hz; split_ifs at hz
    · simp at hz
    · exact hout1_blt u' hu' z hz
  obtain ⟨chRoot, hpiv⟩ :
      ∃ ch : PathCoverChoices r.G (r.dEff : ℝ) (r.lam : ℝ), ch.pivot r.A = u :=
    ⟨mkRootChoice hGnn (r.dEff : ℝ) (r.lam : ℝ) r.A u huA,
     mkRootChoice_pivot hGnn (r.dEff : ℝ) (r.lam : ℝ) r.A u huA⟩
  have hBin_eq : inBall r.G r.A u (r.dEff : ℝ) (iIn r.G r.A u (r.dEff : ℝ) (r.lam : ℝ)) = Bin := rfl
  have hBinBar_eq : r.A \ inBall r.G r.A u (r.dEff : ℝ) (iIn r.G r.A u (r.dEff : ℝ) (r.lam : ℝ) - 1) = BinBar := rfl
  -- Read `bIn, nIn` from `out4` and `nLo := mem[state + 0]`
  sep_apply pcArena_eq_body1B r.c r.nCap r.mCap r.state (r.pis0 ++ out1.newPis) out1.nexts1 headsDet tailsDet
      out1.reps1 (r.edges0 ++ out1.newEdges) (r.tankPtr0 + used1)
  sep_step; sep_step; sep_step
  have hbIn_v : bIn = r.tankPtr0 + 4 := by simpa using hbIn
  have hnIn_v : nIn = Bin.card := by simpa using hnIn
  have hnLo_v : nLo = (r.pis0 ++ out1.newPis).length := by simpa using hnLo
  subst hbIn_v; subst hnIn_v; subst hnLo_v
  sep_apply (pcArena_eq_body1B r.c r.nCap r.mCap r.state (r.pis0 ++ out1.newPis) out1.nexts1 headsDet tailsDet
      out1.reps1 (r.edges0 ++ out1.newEdges) (r.tankPtr0 + used1)).symm
  -- Split frame for `smallP` on `Bin` (`Bin.card + 1 ≤ r.A.card`)
  have hfp_split : r.A.card * (3 * r.G.n) =
      (Bin.card + 1) * (3 * r.G.n) + (r.A.card - (Bin.card + 1)) * (3 * r.G.n) := by
    calc r.A.card * (3 * r.G.n) = ((Bin.card + 1) + (r.A.card - (Bin.card + 1))) * (3 * r.G.n) := by
            rw [Nat.add_sub_of_le (by omega)]
      _ = (Bin.card + 1) * (3 * r.G.n) + (r.A.card - (Bin.card + 1)) * (3 * r.G.n) := Nat.add_mul ..
  sep_apply (congrArg (fun k => Assn.list r.framePtr (List.replicate k 0)) hfp_split)
  sep_apply list_replicate_split r.framePtr ((Bin.card + 1) * (3 * r.G.n))
    ((r.A.card - (Bin.card + 1)) * (3 * r.G.n))
  -- Call 1: `pcRunSmallChild` on `Bin`
  set logN := Nat.log 2 r.G.n + 1
  have hlogN : 1 ≤ logN := Nat.succ_pos _
  set cSM := Ksm * (Bin.card + 1)
  set b0 := r.budget - (preCost2 + cSM + 80 + pcRecCharge K r.G r.dEff r.lam out1.chs BinBar)
  let r0 : PcRecIn := {
    G := r.G, Grev := r.Grev, dEff := r.dEff, lam := r.lam,
    nCap := r.nCap, mCap := r.mCap, c := r.c, state := r.state,
    ssBase := r.framePtr, framePtr := r.framePtr + 3 * r.G.n,
    A := Bin, pis0 := r.pis0 ++ out1.newPis, nexts0 := out1.nexts1,
    heads0 := headsDet, tails0 := tailsDet, reps0 := out1.reps1,
    buckets0 := bucketsDet, edges0 := r.edges0 ++ out1.newEdges,
    tankPtr0 := r.tankPtr0 + used1, tankRem0 := r.tankRem0 - used1, budget := b0 }
  have hr0_pre : PcRecPrePure w K r0 [r.c.ctx, r.state, r.framePtr, Bin.card, r.G.degSum Bin, r.framePtr + 3 * r.G.n] := by
    refine ⟨rfl, hctxV, Finset.Subset.trans hBin_sub_A hAsub, hout1_nlen, hout1_slice.2.2.2.2.2.2.1,
      hvbDet, hbuck_lt_det, ?_, ?_, ?_, ?_, ?_⟩
    · intro v hv; dsimp only [r0, bucketsDet]
      have : v ∈ s1.ballList := by rw [← List.mem_toFinset, hball_set]; exact hv
      simp [this]
    · dsimp only [r0]
      have : 1 * (3 * r.G.n) ≤ r.A.card * (3 * r.G.n) := Nat.mul_le_mul_right _ (by omega)
      omega
    · dsimp only [r0]
      have : (Bin.card + 1) * (3 * r.G.n) ≤ r.A.card * (3 * r.G.n) :=
        Nat.mul_le_mul_right _ (by omega)
      have hmul : (Bin.card + 1) * (3 * r.G.n) = 3 * r.G.n + Bin.card * (3 * r.G.n) := by ring
      omega
    · dsimp only [r0]; omega
    · intro chs0
      have hcomb := case1Bwd_combine_eqs (K := K) hd_nn hlam_pos hAsub hcard2 chRoot hpiv
        chs0 out1.chs hbwd hcase1
      simp only [hBin_eq, hBinBar_eq] at hcomb
      have hb := hboundAll (combineChoices chRoot chs0 out1.chs)
      have hN : (pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) (combineChoices chRoot chs0 out1.chs) [] r.A).graph.n =
          (pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) chs0 [] Bin).graph.n + P2.graph.n := by
        rw [hcomb.1]; dsimp only [P2]; simp [layeredProj, layeredN]
      have hM : P2.graph.m + (pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) chs0 [] Bin).graph.m ≤
          (pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) (combineChoices chRoot chs0 out1.chs) [] r.A).graph.m := by
        rw [hcomb.1]; dsimp only [P2]; simp [layeredProj, Graph.m, layeredIntraEdges, List.range_succ]; omega
      have hpis1 : (r.pis0 ++ out1.newPis).length = r.pis0.length + P2.graph.n := by
        rw [List.length_append, hout1_slice.1]
      have hedg1 : (r.edges0 ++ out1.newEdges).length = r.edges0.length + P2.graph.m := by
        rw [List.length_append, hout1_slice.edges_length]
      have hT := hb.2.2.1; rw [hcomb.2.2.2.2.1] at hT
      have ht1 : out1.tankUsed ≤ pcTankCharge r.G r.dEff r.lam out1.chs BinBar := hout1_post.2.2.2.2.2.2.2
      have hC := hb.2.2.2; rw [hcomb.2.2.2.2.2] at hC
      have hcost_le : preCost2 + cSM + 80 ≤
          K * logN * (2 * r.G.degSum Bin +
            (∑ v ∈ Finset.range (pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) chs0 [] Bin).graph.n,
              r.G.deg ((pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) chs0 [] Bin).proj v)) +
            (layeredInterEdges (r.G.induce r.A)
              [pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) chs0 [] Bin, P2]).length + 1) := by
        have htot := case1BwdStage2_credit_nat (Kmrk := Kmrk) (Kmrg := Kmrg)
          (nP1 := 0) (rangeDeg := 0)
          (sumDeg1 := ∑ v ∈ Finset.range (pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) chs0 [] Bin).graph.n,
            r.G.deg ((pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) chs0 [] Bin).proj v))
          (nI := (layeredInterEdges (r.G.induce r.A)
            [pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) chs0 [] Bin, P2]).length)
          hK hlogN hBin_card_le (by omega) (by omega) hpreCost2
        dsimp only [cSM]; omega
      dsimp only [r0]
      exact ⟨by omega, by omega, by dsimp only [used1, usedRI]; omega,
        by dsimp only [b0, logN, P2] at hcost_le ⊢; omega⟩
  let smIn : SmallChildIn := ⟨r0, r.framePtr, s1.ballList⟩
  have hsm_len : Bin.card = smIn.sList.length := hball_len.symm
  sep_step from smIn
  rename PcRecOut _ _ _ => out0
  have hout0_post : PcRecPostPure K r0
      [r.c.ctx, r.state, r.framePtr, Bin.card, r.G.degSum Bin, r.framePtr + 3 * r.G.n] 0 out0 := by assumption
  -- Reassemble frame
  sep_apply (list_replicate_split r.framePtr ((Bin.card + 1) * (3 * r.G.n))
    ((r.A.card - (Bin.card + 1)) * (3 * r.G.n))).symm
  sep_apply (congrArg (fun k => Assn.list r.framePtr (List.replicate k 0)) hfp_split.symm)
  -- Hand off ctx reads + `pcAddInterMarked` + `arenaMerge` + return to `pcCase1BwdStage2_tail`
  set P1 := pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) out0.chs [] Bin
  have hout0_slice : ArenaSlice r.G Bin (r.pis0 ++ out1.newPis).length out0.newPis out0.newEdges
      bucketsDet out0.buckets1 out1.reps1 out0.reps1 P1 out0.σ := hout0_post.2.2.1
  set chsAll := combineChoices chRoot out0.chs out1.chs
  have hcombAll := case1Bwd_combine_eqs (K := K) hd_nn hlam_pos hAsub hcard2 chRoot hpiv
    out0.chs out1.chs hbwd hcase1
  simp only [hBin_eq, hBinBar_eq] at hcombAll
  have hboundAct := hboundAll chsAll
  set pisAll := r.pis0 ++ out1.newPis ++ out0.newPis
  set nLoVal := (r.pis0 ++ out1.newPis).length
  set nHiVal := pisAll.length
  have hnHi_sub : nHiVal - nLoVal = P1.graph.n := by
    dsimp only [nHiVal, nLoVal, pisAll]; rw [List.length_append, hout0_slice.1]; omega
  let cTailVal : ℤ :=
    ((r.budget - pcRecCharge K r.G r.dEff r.lam (combineChoices chRoot out0.chs s1.out1.chs) r.A : ℕ) : ℤ) +
    ((Kmrk * (s1.ballList.length + ((r.pis0 ++ s1.out1.newPis ++ out0.newPis).length - (r.pis0 ++ s1.out1.newPis).length) +
      rangeOutDegSum r.G (r.pis0 ++ s1.out1.newPis ++ out0.newPis) (r.pis0 ++ s1.out1.newPis).length
        ((r.pis0 ++ s1.out1.newPis ++ out0.newPis).length - (r.pis0 ++ s1.out1.newPis).length) + 1) : ℕ) : ℤ) +
    ((Kmrg * (s1.ballList.length + 1) : ℕ) : ℤ) + 140
  refine se_of_le_b rfl
    (pcCase1BwdStage2_tail (Kpre2 := Kpre2) (N := N) (smallP := smallP) hmrk hmrg
      r u b1 preCost2 0 s1 out0 chRoot cTailVal hctxV hAsub hcard2 huA hpiv hbwd hcase1
      hbuck_nil0 htank_lt hboundAll hball_nd hball_set hball_len hused1_le hout1_post b0 hout0_post le_rfl) ?_
  dsimp only [smIn, r0, b0, cSM, out1, cTailVal]
  sep_entail
  · have hnP1_le : P1.graph.n ≤ Bin.card + 4 * r.G.degSum Bin :=
      pathCoverAt_n_le hGval hGnn hd_nn hlam_pos hlam_ge out0.chs [] (Finset.Subset.trans hBin_sub_A hAsub)
    have hpis_get1 : ∀ x < P1.graph.n, pisAll.getD (nLoVal + out0.σ x) 0 = P1.proj x := by
      intro x hx
      have hσ0_lt := hout0_slice.2.1.1 x hx
      have hlen_p : pisAll.length = nLoVal + out0.newPis.length := by
        simp only [pisAll, nLoVal, List.length_append]
      have hidx : nLoVal + out0.σ x < pisAll.length := by rw [hlen_p, hout0_slice.1]; omega
      rw [List.getD_eq_getElem _ _ hidx]
      simp only [pisAll]
      rw [List.getElem_append_right (by dsimp only [nLoVal]; omega)]
      have hidx_eq : nLoVal + out0.σ x - (r.pis0 ++ out1.newPis).length = out0.σ x := by
        dsimp only [nLoVal]; omega
      simp only [hidx_eq]
      have hσ0_len : out0.σ x < out0.newPis.length := hout0_slice.1.symm ▸ hσ0_lt
      have h1 := hout0_slice.2.2.1 x hx
      rw [← List.getD_eq_getElem _ 0 hσ0_len, h1]
    have hrangeDeg : rangeOutDegSum r.G pisAll nLoVal P1.graph.n ≤
        ∑ v ∈ Finset.range P1.graph.n, r.G.deg (P1.proj v) :=
      rangeOutDegSum_le_sum_deg hout0_slice.2.1 hpis_get1
    have hchg_b0 : pcRecCharge K r.G r.dEff r.lam out0.chs Bin ≤
        r.budget - (preCost2 + Ksm * (Bin.card + 1) + 80 + pcRecCharge K r.G r.dEff r.lam s1.out1.chs BinBar) :=
      (hr0_pre.2.2.2.2.2.2.2.2.2.2.2 out0.chs).2.2.2
    have hcomb_eq : pcRecCharge K r.G r.dEff r.lam (combineChoices chRoot out0.chs s1.out1.chs) r.A =
        K * logN * (2 * r.G.degSum Bin +
          (∑ v ∈ Finset.range P1.graph.n, r.G.deg (P1.proj v)) +
          (layeredInterEdges (r.G.induce r.A) [P1, P2]).length + 1) +
        pcRecCharge K r.G r.dEff r.lam out0.chs Bin +
        pcRecCharge K r.G r.dEff r.lam s1.out1.chs BinBar := hcombAll.2.2.2.2.2
    have hbud_eq : pcRecCharge K r.G r.dEff r.lam (combineChoices chRoot out0.chs s1.out1.chs) r.A ≤ r.budget :=
      hboundAct.2.2.2
    rw [hball_len, hnHi_sub]
    have htot := case1BwdStage2_credit_nat
      (nI := (layeredInterEdges (r.G.induce r.A) [P1, P2]).length)
      hK hlogN hBin_card_le hnP1_le hrangeDeg hpreCost2
    dsimp only [pisAll, nLoVal, out1] at htot
    clear * - htot hcomb_eq hbud_eq hchg_b0
    omega

/-! ## Top-level Case 1 (backward): 2-call composition -/

/-- Case 1 (backward) branch of `PathCover`: reads `out4 := mem[state + 2]`, runs Stage 1
(`readIn + large + detach`), then runs Stage 2 (`small + interMark + merge`). -/
wram_def pcCase1Bwd (stage1P stage2P : ℕ) (ctx, state, ssBase, lenA, degA, framePtr) {
  out4 := mem[state + 2]
  savedH := stage1P(ctx, state, ssBase, lenA, degA, framePtr)
  x := stage2P(ctx, state, ssBase, lenA, degA, framePtr, out4, savedH)
  return 0
}

/-- Logical input for `pcCase1Bwd`. -/
structure Case1BwdIn where
  recIn : PcRecIn
  u : ℕ
  gs1 : GrowSide
  gs2 : GrowSide
  preCost : ℕ

/-- Specification of `pcCase1Bwd`. -/
def pcCase1BwdSpec (w K Kpre N : ℕ) : Spec Case1BwdIn where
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
      x.gs2.done = true ∧
      ¬ r.G.degSum Bout ≤ r.G.degSum Bin ∧
      (r.G.degSum Bin : ℝ) < (1 - eps (r.lam : ℝ)) * (r.G.degSum r.A : ℝ) ∧
      x.gs1.core.accesses ≤ r.G.degSum Bin ∧
      x.gs2.core.accesses ≤ r.G.degSum Bin ∧
      x.preCost ≤ Kpre * (Nat.log 2 r.G.n + 1) * (r.G.degSum Bin + 1)⌝ *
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

theorem pcCase1Bwd_meets {w K Kpre N : ℕ} {p : Program}
    {f stage1P stage2P Kri Klg Kdet Kpre2 : ℕ}
    (hp : p.procs[f]? = some (pcCase1Bwd stage1P stage2P))
    (hs1 : Meets w p stage1P ((pcCase1BwdStage1Spec w K N).withCost fun x _ =>
      let r := x.recIn
      let Bin := inBall r.G r.A x.u (r.dEff : ℝ)
        (stopIn r.G r.A x.u r.dEff r.lam (r.lam + 9 * Nat.clog 2 r.G.n))
      Kri * (Bin.card + seenCard r.G.n x.gs1.core + seenCard r.G.n x.gs2.core + 1) +
        (Klg + Kdet) * (Bin.card + 1) + 150))
    (hs2 : Meets w p stage2P (pcCase1BwdStage2Spec w K Kpre2 N))
    (hKpre2 : Kpre + 4 * Kri + 2 * (Klg + Kdet) + 200 ≤ Kpre2)
    (hK : Kpre2 ≤ K) :
    Meets w p f (pcCase1BwdSpec w K Kpre N) := by
  sep_enter ⟨r, u, gs1, gs2, preCost⟩
    with hpre hcardN hcard2 huA hgs1 hgs2 hdone hbwd hcase1 hacc1 hacc2 hpreCost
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
  set Bin := inBall r.G r.A u (r.dEff : ℝ) ii
  set BinBar := r.A \ inBall r.G r.A u (r.dEff : ℝ) (ii - 1)
  have hu_lt : u < r.G.n := Finset.mem_range.1 (hAsub huA)
  have hBinBar_lt : BinBar.card < N := by rw [← hcardN]; exact card_sdiff_inBall_lt huA hu_lt hd_nn
  have hBin_card_le : Bin.card ≤ r.G.degSum Bin + 1 := card_inBall_le_degSum_add_one hGval
  have hseen1 : seenCard r.G.n gs1.core ≤ r.G.degSum Bin + 1 := by
    have h1 := hacc1; rw [hstopI] at h1; change gs1.core.accesses ≤ r.G.degSum Bin at h1
    exact le_trans (seenCard_le_accesses_add_one hgs1.dij) (by omega)
  have hseen2 : seenCard r.G.n gs2.core ≤ r.G.degSum Bin + 1 := by
    have h2 := hacc2; rw [hstopI] at h2; change gs2.core.accesses ≤ r.G.degSum Bin at h2
    exact le_trans (seenCard_le_accesses_add_one (G := r.G.reverse) hgs2.dij) (by omega)
  set S0 := 2 * r.G.degSum Bin + 1
  set logN := Nat.log 2 r.G.n + 1
  have hlogN : 1 ≤ logN := Nat.succ_pos _
  have hS0_pos : 1 ≤ S0 := by omega
  set cS1 := Kri * (Bin.card + seenCard r.G.n gs1.core + seenCard r.G.n gs2.core + 1) +
      (Klg + Kdet) * (Bin.card + 1) + 150
  set preCost2 := preCost + cS1 + 50
  have hpreCost2_le : preCost2 ≤ Kpre2 * logN * S0 := by
    have hpre_le : preCost ≤ Kpre * logN * S0 := by
      have := hpreCost; rw [hstopI] at this
      calc preCost ≤ Kpre * logN * (r.G.degSum Bin + 1) := this
        _ ≤ Kpre * logN * S0 := Nat.mul_le_mul_left _ (by omega)
    have hc1 : Kri * (Bin.card + seenCard r.G.n gs1.core + seenCard r.G.n gs2.core + 1) ≤ 4 * Kri * S0 := by
      have : Bin.card + seenCard r.G.n gs1.core + seenCard r.G.n gs2.core + 1 ≤ 4 * S0 := by omega
      calc _ ≤ Kri * (4 * S0) := Nat.mul_le_mul_left _ this
        _ = 4 * Kri * S0 := by ring
    have hc2 : (Klg + Kdet) * (Bin.card + 1) ≤ 2 * (Klg + Kdet) * S0 := by
      have : Bin.card + 1 ≤ 2 * S0 := by omega
      calc _ ≤ (Klg + Kdet) * (2 * S0) := Nat.mul_le_mul_left _ this
        _ = 2 * (Klg + Kdet) * S0 := by ring
    have hmulK : (Kpre + 4 * Kri + 2 * (Klg + Kdet) + 200) * logN * S0 ≤ Kpre2 * logN * S0 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hKpre2)
    have h200 : 200 ≤ 200 * logN * S0 := le_mul_log_S hlogN hS0_pos
    have hc1L : 4 * Kri * S0 ≤ 4 * Kri * logN * S0 := mul_le_mul_log hlogN
    have hc2L : 2 * (Klg + Kdet) * S0 ≤ 2 * (Klg + Kdet) * logN * S0 := mul_le_mul_log hlogN
    have hexp : (Kpre + 4 * Kri + 2 * (Klg + Kdet) + 200) * logN * S0 =
        Kpre * logN * S0 + 4 * Kri * logN * S0 + 2 * (Klg + Kdet) * logN * S0 + 200 * logN * S0 := by ring
    omega
  set b1 := r.budget - preCost2
  obtain ⟨chRoot, hpiv⟩ :
      ∃ ch : PathCoverChoices r.G (r.dEff : ℝ) (r.lam : ℝ), ch.pivot r.A = u :=
    ⟨mkRootChoice hGnn (r.dEff : ℝ) (r.lam : ℝ) r.A u huA,
     mkRootChoice_pivot hGnn (r.dEff : ℝ) (r.lam : ℝ) r.A u huA⟩
  let chsDummy : List ℕ → PathCoverChoices r.G (r.dEff : ℝ) (r.lam : ℝ) := fun _ => chRoot
  have hbwd_io : ¬ r.G.degSum Bout ≤ r.G.degSum Bin := by simpa [hstopO, hstopI] using hbwd
  have hcase1_io : (r.G.degSum Bin : ℝ) < (1 - eps (r.lam : ℝ)) * (r.G.degSum r.A : ℝ) := by
    simpa [hstopI] using hcase1
  have hBin_eq : inBall r.G r.A u (r.dEff : ℝ) (iIn r.G r.A u (r.dEff : ℝ) (r.lam : ℝ)) = Bin := rfl
  have hBinBar_eq : r.A \ inBall r.G r.A u (r.dEff : ℝ) (iIn r.G r.A u (r.dEff : ℝ) (r.lam : ℝ) - 1) = BinBar := rfl
  have hb1_all : ∀ chs1, pcRecCharge K r.G r.dEff r.lam chs1 BinBar ≤ b1 := by
    intro chs1
    have hcomb1 := case1Bwd_combine_eqs (K := K) hd_nn hlam_pos hAsub hcard2 chRoot hpiv
      chsDummy chs1 hbwd_io hcase1_io
    simp only [hBin_eq, hBinBar_eq] at hcomb1
    have hb := (hboundAll (combineChoices chRoot chsDummy chs1)).2.2.2
    rw [hcomb1.2.2.2.2.2] at hb
    have hmulK : Kpre2 * logN * S0 ≤ K * logN * S0 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hK)
    have hS0_le : K * logN * S0 ≤
        K * logN * (2 * r.G.degSum Bin +
          (∑ v ∈ Finset.range (pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) chsDummy [] Bin).graph.n,
            r.G.deg ((pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) chsDummy [] Bin).proj v)) +
          (layeredInterEdges (r.G.induce r.A)
            [pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) chsDummy [] Bin,
             pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) chs1 [] BinBar]).length + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    dsimp only [b1, logN] at *
    omega
  have hpreCost2_le_bud : preCost2 ≤ r.budget := by
    have hcombD := case1Bwd_combine_eqs (K := K) hd_nn hlam_pos hAsub hcard2 chRoot hpiv
      chsDummy chsDummy hbwd_io hcase1_io
    simp only [hBin_eq, hBinBar_eq] at hcombD
    have hb := (hboundAll (combineChoices chRoot chsDummy chsDummy)).2.2.2
    rw [hcombD.2.2.2.2.2] at hb
    have hmulK : Kpre2 * logN * S0 ≤ K * logN * S0 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hK)
    have hS0_le : K * logN * S0 ≤
        K * logN * (2 * r.G.degSum Bin +
          (∑ v ∈ Finset.range (pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) chsDummy [] Bin).graph.n,
            r.G.deg ((pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) chsDummy [] Bin).proj v)) +
          (layeredInterEdges (r.G.induce r.A)
            [pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) chsDummy [] Bin,
             pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) chsDummy [] BinBar]).length + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    dsimp only [logN] at *
    omega
  have hBinBar_lt' : (r.A \ inBall r.G r.A u (r.dEff : ℝ)
      (stopIn r.G r.A u r.dEff r.lam (r.lam + 9 * Nat.clog 2 r.G.n) - 1)).card < N := by
    rw [hstopI]; exact hBinBar_lt
  have hb1_all' : ∀ chs1, pcRecCharge K r.G r.dEff r.lam chs1
      (r.A \ inBall r.G r.A u (r.dEff : ℝ)
        (stopIn r.G r.A u r.dEff r.lam (r.lam + 9 * Nat.clog 2 r.G.n) - 1)) ≤ b1 :=
    fun chs1 => by rw [hstopI]; exact hb1_all chs1
  -- Read `out4 := mem[state + 2]`
  sep_apply (show pcArena r.c r.nCap r.mCap r.state r.pis0 r.nexts0 r.heads0 r.tails0 r.reps0
      r.edges0 r.tankPtr0 =
    Assn.list r.c.piArr (r.pis0 ++ List.replicate (r.nCap - r.pis0.length) 0) *
    Assn.list r.c.nextArr r.nexts0 * Assn.list r.c.headArr r.heads0 *
    Assn.list r.c.tailArr r.tails0 * Assn.list r.c.repArr r.reps0 *
    Assn.list r.c.edgeU (r.edges0.map (·.1) ++ List.replicate (r.mCap - r.edges0.length) 0) *
    Assn.list r.c.edgeV (r.edges0.map (·.2.1) ++ List.replicate (r.mCap - r.edges0.length) 0) *
    Assn.list r.c.edgeW (r.edges0.map (·.2.2) ++ List.replicate (r.mCap - r.edges0.length) 0) *
    Assn.list r.state [r.pis0.length, r.edges0.length, r.tankPtr0] from rfl)
  sep_step
  have hout4_v : out4 = r.tankPtr0 := by simpa using hout4
  subst hout4_v
  sep_apply (show Assn.list r.c.piArr (r.pis0 ++ List.replicate (r.nCap - r.pis0.length) 0) *
    Assn.list r.c.nextArr r.nexts0 * Assn.list r.c.headArr r.heads0 *
    Assn.list r.c.tailArr r.tails0 * Assn.list r.c.repArr r.reps0 *
    Assn.list r.c.edgeU (r.edges0.map (·.1) ++ List.replicate (r.mCap - r.edges0.length) 0) *
    Assn.list r.c.edgeV (r.edges0.map (·.2.1) ++ List.replicate (r.mCap - r.edges0.length) 0) *
    Assn.list r.c.edgeW (r.edges0.map (·.2.2) ++ List.replicate (r.mCap - r.edges0.length) 0) *
    Assn.list r.state [r.pis0.length, r.edges0.length, r.tankPtr0] =
    pcArena r.c r.nCap r.mCap r.state r.pis0 r.nexts0 r.heads0 r.tails0 r.reps0 r.edges0 r.tankPtr0 from rfl)
  let s1In : Case1BwdS1In := ⟨r, u, gs1, gs2, b1⟩
  sep_step from s1In
  rename Case1BwdS1Out _ _ _ => s1
  let s2In : Case1BwdS2In := ⟨r, u, b1, s1, preCost2⟩
  sep_step from s2In
  rename PcRecOut _ _ _ => outAll
  have houtAll_post : PcRecPostPure K r
      [r.c.ctx, r.state, r.ssBase, r.A.card, r.G.degSum r.A, r.framePtr] x outAll := by assumption
  have hx0 : x = 0 := houtAll_post.2.1
  have houtAll_post0 : PcRecPostPure K r
      [r.c.ctx, r.state, r.ssBase, r.A.card, r.G.degSum r.A, r.framePtr] 0 outAll := hx0 ▸ houtAll_post
  sep_step
  have hchg1 : pcRecCharge K r.G r.dEff r.lam s1.out1.chs BinBar ≤ b1 := hb1_all s1.out1.chs
  dsimp only [s1In, s2In]
  rw [hstopI, show inBall r.G r.A u (r.dEff : ℝ) ii = Bin from rfl]
  dsimp only [b1, preCost2, cS1] at hchg1 hpreCost2_le_bud ⊢
  omega

/-! ## Module -/

def case1BwdMod : Module String := ⟨[
  ("pcCase1BwdStage1", fun idx =>
    pcCase1BwdStage1 (idx "pcReadInSide") (idx "pcRunLargeChild") (idx "arenaDetach")),
  ("pcCase1BwdStage2", fun idx =>
    pcCase1BwdStage2 (idx "pcRunSmallChild") (idx "pcAddInterMarked") (idx "arenaMerge")),
  ("pcCase1Bwd", fun idx =>
    pcCase1Bwd (idx "pcCase1BwdStage1") (idx "pcCase1BwdStage2"))
]⟩

theorem case1BwdMod_noRand : case1BwdMod.NoRand := by
  unfold case1BwdMod
  wram_no_rand

end NegSSSP.PathCover
