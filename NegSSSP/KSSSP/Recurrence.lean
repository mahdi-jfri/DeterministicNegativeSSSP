module

public import NegSSSP.KSSSP.Size
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Full correctness (Lemma 5.6), restricted SSSP (Lemma 5.3), and the Section 5.3 recurrence

This file combines the correctness proofs of Section 5.2 (`Correctness.lean`, `DistBounds.lean`)
with the inductive size invariant of Section 5.3 (`Size.lean`) to prove:

* `lemma_5_6`: **Lemma 5.6** (Section 5.2), directly instantiated on `PathCoverTool` (verifying
  the Theorem 4.5 slack precondition across all recursion levels via `levelBudget`).
* `lemma_5_3_math`: **Lemma 5.3** (Section 5, mathematical part), showing that `restrictedSSSP`
  returns a shortest-path tree (`Graph.IsSPT`) for every valid restricted SSSP instance `(H, s)`.
* `kSSSP_time_bound`: solution of the recurrence along the actual recursion tree of `kSSSP`,
  giving `T(H, N) ≤ (540 · C) · |E(H)| · log₂(|V(H)| + 2)⁸`.
* `recurrence_O_m_log8` and `recurrence_nat_O_m_log8`: abstract solutions of the Section 5.3
  recurrence `T(m, k) ≤ T((1 + c / log N) · m, k / 2) + C · m · log⁷ N` yielding
  `T(m, N) = O(m · log⁸ N)`.

Departure from the paper: As documented in `Size.lean` and `corrections/paper.md`, entry 8, Section 5.3
writes the recursive edge count as `(1 + 1 / log n) · m`, whereas
`G^C` adds `|V(G')|` edges from `s'` and `|V(H_t)|` can exceed `N = |V(H_0)|`. The proof here
uses `(2 + 3ε) · m + 1` at level `0`, `(1 + 3ε) · m + 1` at levels `t ≥ 1` (since `inDeg(s') = 0`),
and `ε_t ≤ 1 / ⌈log₂(N + 2)⌉` from `λ = pc.lamOf N`, preserving `O(m · log⁸ N)`.
-/

@[expose] public section

namespace NegSSSP.KSSSP

open Graph

/-! ## Lemma 5.6 (for `PathCoverTool`, with inductive size budget) -/

/-- Recursive-level version of Lemma 5.6 for `PathCoverTool` under the inductive budget invariant
(`H.inDeg s = 0`, `2 ≤ H.n`, and `H.m + L ≤ levelBudget N M (kSSSPDepth lam k)`). -/
private theorem lemma_5_6_rec (pc : PathCoverTool) (scc : SCCTool) {N M : ℕ} (hM : M ≤ N * N) :
    ∀ k H s, H.IsValid → H.IsRestricted s → 2 ≤ H.n → H.inDeg s = 0 →
      kSSSPDepth (pc.lamOf N) k ≤ Nat.clog 2 (N + 2) →
      (H.m : ℝ) + (Nat.clog 2 (N + 2) : ℝ) ≤ levelBudget N M (kSSSPDepth (pc.lamOf N) k) →
      (∀ v p, H.IsShortestPath s v p → H.negCount p ≤ k) →
      ∀ u < H.n, kSSSP pc.run (pc.lamOf N) scc H s k u = H.dist s u := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro H s hH hR hn hin0 hdep hbud hneg u hu
    let lam := pc.lamOf N
    have hlam : 1 ≤ lam := pc.lamOf_pos N
    rw [kSSSP]
    split_ifs with hk
    · rfl
    · have hge : 2 * lam ≤ k := by
        change ¬ (k < 2 * lam ∨ lam = 0) at hk; omega
      let d_cov := k / (2 * lam)
      have hd_pos : 1 ≤ d_cov := Nat.div_pos hge (by omega)
      have hlam_d : lam * d_cov ≤ k / 2 := by
        have h1 : (2 * lam) * d_cov ≤ k := Nat.mul_div_le k (2 * lam)
        have h2 : 2 * (lam * d_cov) = (2 * lam) * d_cov := by ring
        omega
      have hk_part : k < (2 * lam) * (d_cov + 1) := by
        have h1 := Nat.lt_mul_div_succ k (show 0 < 2 * lam by omega)
        simpa [d_cov, Nat.mul_comm] using h1
      -- Verify Theorem 4.5 precondition from the size budget.
      have hlog : Real.logb 2 ((H.n : ℝ) + 2) ≤ 10 * (Nat.clog 2 (N + 2) : ℝ) :=
        logb_n_le_ten_mul_L hM hR hbud
      have ⟨hpre_lam, hpre_eps⟩ := pathCover_precond_of_log_le pc N hlog
      have hpos_n : H.posPart.n = H.n := rfl
      have hpos_m : H.posPart.m = H.m := by simp [Graph.posPart, Graph.m]
      have hG'₀_val : (pc.run H.posPart d_cov lam).G'.IsValid :=
        pc.valid H.posPart d_cov lam hH.posPart (isNonneg_posPart H) hd_pos
          (by rw [hpos_n]; exact hpre_lam)
      have hcov : H.posPart.IsRepPathCover (pc.run H.posPart d_cov lam).G'
          (pc.run H.posPart d_cov lam).π (pc.run H.posPart d_cov lam).rep (d_cov : ℝ) (lam : ℝ) :=
        pc.cover H.posPart d_cov lam hH.posPart (isNonneg_posPart H) hd_pos
          (by rw [hpos_n]; exact hpre_lam)
      have hedge := pc.edge_bound H.posPart d_cov lam hH.posPart (isNonneg_posPart H)
        hd_pos (by rw [hpos_n]; exact hpre_lam)
      have hdeg := pc.deg_bound H.posPart d_cov lam hH.posPart (isNonneg_posPart H)
        hd_pos (by rw [hpos_n]; exact hpre_lam)
      rw [hpos_n, hpos_m] at hedge hdeg
      have hdegH : ((∑ v ∈ Finset.range (pc.run H.posPart d_cov lam).G'.n,
            H.deg ((pc.run H.posPart d_cov lam).π v) : ℕ) : ℝ) ≤
          (1 + pc.c_pc * (Real.logb 2 ((H.n : ℝ) + 2)) ^ 2 / Real.sqrt (lam : ℝ)) * (2 * (H.m : ℝ)) := by
        simpa [deg_posPart] using hdeg
      let out := pc.run H.posPart d_cov lam
      let G' := restoreWeights H out.G' out.π
      let GC := sccGraph G' (scc.comp G')
      have ⟨hGC_val, hGC_R⟩ := lemma_5_7 hH hR hG'₀_val hcov scc
      have hGC_neg : ∀ v' p, GC.IsShortestPath G'.n v' p → GC.negCount p ≤ k / 2 :=
        fun _ _ hp => lemma_5_8 hH hR hG'₀_val hcov scc hlam_d hp
      have hdep_eq : kSSSPDepth lam k = 1 + kSSSPDepth lam (k / 2) := by
        rw [kSSSPDepth]; simp [show ¬ (k < 2 * lam ∨ lam = 0) by omega]
      have hdep_pos : 1 ≤ kSSSPDepth lam k := by omega
      have hdep_next : kSSSPDepth lam (k / 2) = kSSSPDepth lam k - 1 := by omega
      have hGC_bud : (GC.m : ℝ) + (Nat.clog 2 (N + 2) : ℝ) ≤
          levelBudget N M (kSSSPDepth lam (k / 2)) := by
        rw [hdep_next]
        exact levelBudget_step_rec hdep_pos hdep hH hR hn hin0 hbud (Nat.cast_nonneg d_cov)
          hpre_eps hG'₀_val hcov hedge hdegH scc
      have hGC_n2 : 2 ≤ GC.n := by
        have h1 : H.n ≤ out.G'.n := n_le_of_hasReps hcov.2.1
        change 2 ≤ out.G'.n + 1; omega
      have hGC_in0 : GC.inDeg G'.n = 0 := sccGraph_inDeg_src (restoreWeights_isValid hG'₀_val) _
      have hdep_le_next : kSSSPDepth (pc.lamOf N) (k / 2) ≤ Nat.clog 2 (N + 2) := by
        change kSSSPDepth lam (k / 2) ≤ Nat.clog 2 (N + 2)
        change kSSSPDepth lam k ≤ Nat.clog 2 (N + 2) at hdep
        omega
      -- By IH, the recursive call computes `GC.dist G'.n`, validating Lemma 5.4 via Lemma 5.9.
      have hrec : ∀ v' < G'.n, kSSSP pc.run lam scc GC G'.n (k / 2) v' = GC.dist G'.n v' :=
        fun v' hv' => ih (k / 2) (by omega) GC G'.n hGC_val hGC_R hGC_n2 hGC_in0
          hdep_le_next hGC_bud hGC_neg v' (by change v' < G'.n + 1; omega)
      have _hφ_eq := layeredPotential_congr (x := 2 * lam) hrec
      have _hDAG_valid := lemma_5_9 (x := 2 * lam) hH hR hG'₀_val hcov scc
      apply le_antisymm
      · exact lemma_5_11 hH hR hlam hG'₀_val hcov hk_part hneg _ hu
      · exact lemma_5_10 hH hG'₀_val hcov _

/-- **Lemma 5.6** (Section 5.2): `kSSSP(H, s, k)` with `λ = pc.lamOf H.n` correctly outputs
`dist_H(s, ·)` for every valid restricted SSSP instance `(H, s)` and `k ≤ H.n` such that every
shortest path from `s` in `H` uses at most `k` negative edges. -/
theorem lemma_5_6 (pc : PathCoverTool) (scc : SCCTool)
    {H : Graph} (hH : H.IsValid) {s : ℕ} (hR : H.IsRestricted s)
    {k : ℕ} (hk_le : k ≤ H.n)
    (hneg : ∀ v p, H.IsShortestPath s v p → H.negCount p ≤ k) :
    ∀ u < H.n, kSSSP pc.run (pc.lamOf H.n) scc H s k u = H.dist s u := by
  intro u hu
  let N := H.n
  let M := H.m
  let lam := pc.lamOf N
  have hlam : 1 ≤ lam := pc.lamOf_pos N
  have hM : M ≤ N * N := m_le_n_sq hH
  rw [kSSSP]
  split_ifs with hk
  · rfl
  · have hge : 2 * lam ≤ k := by
      change ¬ (k < 2 * lam ∨ lam = 0) at hk; omega
    have hn2 : 2 ≤ H.n := by omega
    let d_cov := k / (2 * lam)
    have hd_pos : 1 ≤ d_cov := Nat.div_pos hge (by omega)
    have hlam_d : lam * d_cov ≤ k / 2 := by
      have h1 : (2 * lam) * d_cov ≤ k := Nat.mul_div_le k (2 * lam)
      have h2 : 2 * (lam * d_cov) = (2 * lam) * d_cov := by ring
      omega
    have hk_part : k < (2 * lam) * (d_cov + 1) := by
      have h1 := Nat.lt_mul_div_succ k (show 0 < 2 * lam by omega)
      simpa [d_cov, Nat.mul_comm] using h1
    have hlog : Real.logb 2 ((H.n : ℝ) + 2) ≤ 10 * (Nat.clog 2 (N + 2) : ℝ) := by
      have h1 := logb_le_clog2 N
      have h2 : (0 : ℝ) ≤ (Nat.clog 2 (N + 2) : ℝ) := Nat.cast_nonneg _
      linarith
    have ⟨hpre_lam, hpre_eps⟩ := pathCover_precond_of_log_le pc N hlog
    have hpos_n : H.posPart.n = H.n := rfl
    have hpos_m : H.posPart.m = H.m := by simp [Graph.posPart, Graph.m]
    have hG'₀_val : (pc.run H.posPart d_cov lam).G'.IsValid :=
      pc.valid H.posPart d_cov lam hH.posPart (isNonneg_posPart H) hd_pos
        (by rw [hpos_n]; exact hpre_lam)
    have hcov : H.posPart.IsRepPathCover (pc.run H.posPart d_cov lam).G'
        (pc.run H.posPart d_cov lam).π (pc.run H.posPart d_cov lam).rep (d_cov : ℝ) (lam : ℝ) :=
      pc.cover H.posPart d_cov lam hH.posPart (isNonneg_posPart H) hd_pos
        (by rw [hpos_n]; exact hpre_lam)
    have hedge := pc.edge_bound H.posPart d_cov lam hH.posPart (isNonneg_posPart H)
      hd_pos (by rw [hpos_n]; exact hpre_lam)
    have hdeg := pc.deg_bound H.posPart d_cov lam hH.posPart (isNonneg_posPart H)
      hd_pos (by rw [hpos_n]; exact hpre_lam)
    rw [hpos_n, hpos_m] at hedge hdeg
    have hdegH : ((∑ v ∈ Finset.range (pc.run H.posPart d_cov lam).G'.n,
          H.deg ((pc.run H.posPart d_cov lam).π v) : ℕ) : ℝ) ≤
        (1 + pc.c_pc * (Real.logb 2 ((H.n : ℝ) + 2)) ^ 2 / Real.sqrt (lam : ℝ)) * (2 * (H.m : ℝ)) := by
      simpa [deg_posPart] using hdeg
    let out := pc.run H.posPart d_cov lam
    let G' := restoreWeights H out.G' out.π
    let GC := sccGraph G' (scc.comp G')
    have ⟨hGC_val, hGC_R⟩ := lemma_5_7 hH hR hG'₀_val hcov scc
    have hGC_neg : ∀ v' p, GC.IsShortestPath G'.n v' p → GC.negCount p ≤ k / 2 :=
      fun _ _ hp => lemma_5_8 hH hR hG'₀_val hcov scc hlam_d hp
    have hGC_bud : (GC.m : ℝ) + (Nat.clog 2 (N + 2) : ℝ) ≤
        levelBudget N M (kSSSPDepth lam (k / 2)) :=
      levelBudget_step_top hH hR hn2 (le_refl M) hpre_eps hcov.1.1 hcov.2.1 hedge hdegH _
    have hGC_n2 : 2 ≤ GC.n := by
      have h1 : H.n ≤ out.G'.n := n_le_of_hasReps hcov.2.1
      change 2 ≤ out.G'.n + 1; omega
    have hGC_in0 : GC.inDeg G'.n = 0 := sccGraph_inDeg_src (restoreWeights_isValid hG'₀_val) _
    have hGC_dep : kSSSPDepth lam (k / 2) ≤ Nat.clog 2 (N + 2) :=
      kSSSPDepth_le_clog2_of_le lam (by omega : k / 2 ≤ N)
    have hrec : ∀ v' < G'.n, kSSSP pc.run lam scc GC G'.n (k / 2) v' = GC.dist G'.n v' :=
      fun v' hv' => lemma_5_6_rec pc scc hM (k / 2) GC G'.n hGC_val hGC_R hGC_n2 hGC_in0
        hGC_dep hGC_bud hGC_neg v' (by change v' < G'.n + 1; omega)
    have _hφ_eq := layeredPotential_congr (x := 2 * lam) hrec
    have _hDAG_valid := lemma_5_9 (x := 2 * lam) hH hR hG'₀_val hcov scc
    apply le_antisymm
    · exact lemma_5_11 hH hR hlam hG'₀_val hcov hk_part hneg _ hu
    · exact lemma_5_10 hH hG'₀_val hcov _

/-! ## Lemma 5.3 (mathematical part): shortest-path tree for restricted SSSP -/

/-- **Lemma 5.3** (Section 5, mathematical correctness): for every valid restricted SSSP instance
`(H, s)`, `restrictedSSSP pc scc H s` returns a shortest-path tree of `H` from `s`
(`Graph.IsSPT`). -/
theorem lemma_5_3_math (pc : PathCoverTool) (scc : SCCTool)
    {H : Graph} (hH : H.IsValid) {s : ℕ} (hR : H.IsRestricted s) :
    H.IsSPT s (restrictedSSSP pc scc H s) := by
  have hneg : ∀ v p, H.IsShortestPath s v p → H.negCount p ≤ H.n :=
    fun _ _ hp => le_trans (hR.negCount_le_of_isShortestPath hp) (Nat.sub_le H.n 1)
  have hdist : ∀ v < H.n, kSSSPTop pc scc H s v = H.dist s v :=
    lemma_5_6 pc scc hH hR (le_refl H.n) hneg
  refine isSPT_sptParent_of_restricted hH hR ?_
  intro v hv
  obtain ⟨z, hz⟩ := hR.exists_int_dist hv
  rw [hdist v hv, hz, erealToInt_coe]

/-! ## Section 5.3: Solving the `kSSSP` recurrence -/

/-- Recursive-level cost bound along the recursion tree of `kSSSP`: when each level costs at most
`C · |E(H_t)| · log₂(N + 2)⁷`, the total cost starting at remaining depth `r = kSSSPDepth lam k`
is at most `(r + 1) · (135 · C · (M + L) · log₂(N + 2)⁷)`. -/
private theorem kSSSP_time_rec (pc : PathCoverTool) (scc : SCCTool)
    {N M : ℕ} (hM : M ≤ N * N) {C : ℝ} (hC : 0 ≤ C)
    (T : Graph → ℕ → ℝ)
    (hBase : ∀ H k, k < 2 * pc.lamOf N →
      T H k ≤ C * (H.m : ℝ) * (Real.logb 2 ((N : ℝ) + 2)) ^ 7)
    (hStep : ∀ H k, 2 * pc.lamOf N ≤ k →
      let out := pc.run H.posPart (k / (2 * pc.lamOf N)) (pc.lamOf N)
      let G' := restoreWeights H out.G' out.π
      let GC := sccGraph G' (scc.comp G')
      T H k ≤ T GC (k / 2) + C * (H.m : ℝ) * (Real.logb 2 ((N : ℝ) + 2)) ^ 7) :
    ∀ k H s, H.IsValid → H.IsRestricted s → 2 ≤ H.n → H.inDeg s = 0 →
      kSSSPDepth (pc.lamOf N) k ≤ Nat.clog 2 (N + 2) →
      (H.m : ℝ) + (Nat.clog 2 (N + 2) : ℝ) ≤ levelBudget N M (kSSSPDepth (pc.lamOf N) k) →
      T H k ≤ ((kSSSPDepth (pc.lamOf N) k : ℝ) + 1) *
        (135 * C * ((M : ℝ) + (Nat.clog 2 (N + 2) : ℝ)) * (Real.logb 2 ((N : ℝ) + 2)) ^ 7) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro H s hH hR hn hin0 hdep hbud
    let lam := pc.lamOf N
    have hlam : 1 ≤ lam := pc.lamOf_pos N
    set L : ℕ := Nat.clog 2 (N + 2)
    have hlogN_nn : (0 : ℝ) ≤ Real.logb 2 ((N : ℝ) + 2) :=
      le_trans (by norm_num) (logb_add_two_ge_one N)
    have hHm_le : (H.m : ℝ) ≤ 135 * ((M : ℝ) + (L : ℝ)) := by
      have h1 := le_trans hbud (levelBudget_le N M (kSSSPDepth lam k))
      have hL_nn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
      linarith
    have hlevel_cost : C * (H.m : ℝ) * (Real.logb 2 ((N : ℝ) + 2)) ^ 7 ≤
        135 * C * ((M : ℝ) + (L : ℝ)) * (Real.logb 2 ((N : ℝ) + 2)) ^ 7 := by
      have hpow : (0 : ℝ) ≤ (Real.logb 2 ((N : ℝ) + 2)) ^ 7 := pow_nonneg hlogN_nn 7
      have h1 : C * (H.m : ℝ) ≤ 135 * C * ((M : ℝ) + (L : ℝ)) := by nlinarith
      exact mul_le_mul_of_nonneg_right h1 hpow
    by_cases hk : k < 2 * lam
    · have hdep0 : kSSSPDepth lam k = 0 := by rw [kSSSPDepth]; simp [hk]
      rw [hdep0, Nat.cast_zero, zero_add, one_mul]
      exact le_trans (hBase H k hk) hlevel_cost
    · have hge : 2 * lam ≤ k := by omega
      let d_cov := k / (2 * lam)
      have hd_pos : 1 ≤ d_cov := Nat.div_pos hge (by omega)
      have hlog : Real.logb 2 ((H.n : ℝ) + 2) ≤ 10 * (L : ℝ) :=
        logb_n_le_ten_mul_L hM hR hbud
      have ⟨hpre_lam, hpre_eps⟩ := pathCover_precond_of_log_le pc N hlog
      have hpos_n : H.posPart.n = H.n := rfl
      have hpos_m : H.posPart.m = H.m := by simp [Graph.posPart, Graph.m]
      have hG'₀_val := pc.valid H.posPart d_cov lam hH.posPart (isNonneg_posPart H) hd_pos
        (by rw [hpos_n]; exact hpre_lam)
      have hcov := pc.cover H.posPart d_cov lam hH.posPart (isNonneg_posPart H) hd_pos
        (by rw [hpos_n]; exact hpre_lam)
      have hedge := pc.edge_bound H.posPart d_cov lam hH.posPart (isNonneg_posPart H)
        hd_pos (by rw [hpos_n]; exact hpre_lam)
      have hdeg := pc.deg_bound H.posPart d_cov lam hH.posPart (isNonneg_posPart H)
        hd_pos (by rw [hpos_n]; exact hpre_lam)
      rw [hpos_n, hpos_m] at hedge hdeg
      have hdegH : ((∑ v ∈ Finset.range (pc.run H.posPart d_cov lam).G'.n,
            H.deg ((pc.run H.posPart d_cov lam).π v) : ℕ) : ℝ) ≤
          (1 + pc.c_pc * (Real.logb 2 ((H.n : ℝ) + 2)) ^ 2 / Real.sqrt (lam : ℝ)) * (2 * (H.m : ℝ)) := by
        simpa [deg_posPart] using hdeg
      let out := pc.run H.posPart d_cov lam
      let G' := restoreWeights H out.G' out.π
      let GC := sccGraph G' (scc.comp G')
      have ⟨hGC_val, hGC_R⟩ := lemma_5_7 hH hR hG'₀_val hcov scc
      have hdep_eq : kSSSPDepth lam k = 1 + kSSSPDepth lam (k / 2) := by
        rw [kSSSPDepth]; simp [hk, show lam ≠ 0 by omega]
      have hdep_pos : 1 ≤ kSSSPDepth lam k := by omega
      have hdep_next : kSSSPDepth lam (k / 2) = kSSSPDepth lam k - 1 := by omega
      have hGC_bud : (GC.m : ℝ) + (L : ℝ) ≤ levelBudget N M (kSSSPDepth lam (k / 2)) := by
        rw [hdep_next]
        exact levelBudget_step_rec hdep_pos hdep hH hR hn hin0 hbud (Nat.cast_nonneg d_cov)
          hpre_eps hG'₀_val hcov hedge hdegH scc
      have hGC_n2 : 2 ≤ GC.n := by
        have h1 : H.n ≤ out.G'.n := n_le_of_hasReps hcov.2.1; change 2 ≤ out.G'.n + 1; omega
      have hGC_in0 : GC.inDeg G'.n = 0 := sccGraph_inDeg_src (restoreWeights_isValid hG'₀_val) _
      have hdep_le_next : kSSSPDepth (pc.lamOf N) (k / 2) ≤ L := by
        change kSSSPDepth lam (k / 2) ≤ L
        change kSSSPDepth lam k ≤ L at hdep
        omega
      have hih := ih (k / 2) (by omega) GC G'.n hGC_val hGC_R hGC_n2 hGC_in0 hdep_le_next hGC_bud
      have hstep : T H k ≤ T GC (k / 2) + C * (H.m : ℝ) * (Real.logb 2 ((N : ℝ) + 2)) ^ 7 :=
        hStep H k hge
      have hdep_r : (kSSSPDepth (pc.lamOf N) k : ℝ) = (kSSSPDepth (pc.lamOf N) (k / 2) : ℝ) + 1 := by
        change (kSSSPDepth lam k : ℝ) = (kSSSPDepth lam (k / 2) : ℝ) + 1
        rw [hdep_eq]; push_cast; ring
      calc T H k ≤ T GC (k / 2) + C * (H.m : ℝ) * (Real.logb 2 ((N : ℝ) + 2)) ^ 7 := hstep
        _ ≤ ((kSSSPDepth (pc.lamOf N) (k / 2) : ℝ) + 1) *
              (135 * C * ((M : ℝ) + (L : ℝ)) * (Real.logb 2 ((N : ℝ) + 2)) ^ 7) +
            135 * C * ((M : ℝ) + (L : ℝ)) * (Real.logb 2 ((N : ℝ) + 2)) ^ 7 :=
            add_le_add hih hlevel_cost
        _ = ((kSSSPDepth (pc.lamOf N) k : ℝ) + 1) *
              (135 * C * ((M : ℝ) + (L : ℝ)) * (Real.logb 2 ((N : ℝ) + 2)) ^ 7) := by
            rw [hdep_r]; ring

/-- **Section 5.3 (time complexity of `kSSSP`)**: any cost function `T(H, k)` satisfying the
base case `T(H, k) ≤ C · |E(H)| · log₂(N + 2)⁷` for `k < 2 λ(N)` and the recursive inequality
`T(H, k) ≤ T(G^C, k / 2) + C · |E(H)| · log₂(N + 2)⁷` satisfies
`T(H, N) ≤ (540 · C) · |E(H)| · log₂(N + 2)⁸` for every valid restricted instance `(H, s)` with
`N = H.n`. -/
theorem kSSSP_time_bound (pc : PathCoverTool) (scc : SCCTool)
    {H : Graph} (hH : H.IsValid) {s : ℕ} (hR : H.IsRestricted s)
    {C : ℝ} (hC : 0 ≤ C)
    (T : Graph → ℕ → ℝ)
    (hBase : ∀ H' k, k < 2 * pc.lamOf H.n →
      T H' k ≤ C * (H'.m : ℝ) * (Real.logb 2 ((H.n : ℝ) + 2)) ^ 7)
    (hStep : ∀ H' k, 2 * pc.lamOf H.n ≤ k →
      let out := pc.run H'.posPart (k / (2 * pc.lamOf H.n)) (pc.lamOf H.n)
      let G' := restoreWeights H' out.G' out.π
      let GC := sccGraph G' (scc.comp G')
      T H' k ≤ T GC (k / 2) + C * (H'.m : ℝ) * (Real.logb 2 ((H.n : ℝ) + 2)) ^ 7) :
    T H H.n ≤ (540 * C) * (H.m : ℝ) * (Real.logb 2 ((H.n : ℝ) + 2)) ^ 8 := by
  let N := H.n
  let M := H.m
  let lam := pc.lamOf N
  set L : ℕ := Nat.clog 2 (N + 2)
  have hlam : 1 ≤ lam := pc.lamOf_pos N
  have hlogN_ge1 : (1 : ℝ) ≤ Real.logb 2 ((N : ℝ) + 2) := logb_add_two_ge_one N
  have hpow7_nn : (0 : ℝ) ≤ (Real.logb 2 ((N : ℝ) + 2)) ^ 7 := by positivity
  by_cases hN : N < 2 * lam
  · have hb := hBase H N hN
    have hpow78 : (Real.logb 2 ((N : ℝ) + 2)) ^ 7 ≤ (Real.logb 2 ((N : ℝ) + 2)) ^ 8 :=
      pow_le_pow_right₀ hlogN_ge1 (by omega)
    have hCM_nn : 0 ≤ C * (M : ℝ) := mul_nonneg hC (Nat.cast_nonneg M)
    have h1 : C * (M : ℝ) * (Real.logb 2 ((N : ℝ) + 2)) ^ 7 ≤
        C * (M : ℝ) * (Real.logb 2 ((N : ℝ) + 2)) ^ 8 :=
      mul_le_mul_of_nonneg_left hpow78 hCM_nn
    have h2 : C * (M : ℝ) * (Real.logb 2 ((N : ℝ) + 2)) ^ 8 ≤
        540 * C * (M : ℝ) * (Real.logb 2 ((N : ℝ) + 2)) ^ 8 := by
      have : 0 ≤ C * (M : ℝ) * (Real.logb 2 ((N : ℝ) + 2)) ^ 8 := by positivity
      linarith
    exact le_trans hb (le_trans h1 h2)
  · have hge : 2 * lam ≤ N := by omega
    have hn2 : 2 ≤ H.n := by omega
    -- Since `N ≥ 2 * lam ≥ 20000 * L^6 ≥ L + 1` and `H` is restricted, `L ≤ M`, so `M + L ≤ 2 * M`!
    have hL_le_M : L ≤ M := by
      have hlam_ge : 10000 * L ≤ lam := by
        have h1 := pc.lamConst_ge
        have hL1 := clog2_add_two_pos N
        have h2 : L ≤ L ^ 6 := by
          calc L = L ^ 1 := (pow_one L).symm
            _ ≤ L ^ 6 := Nat.pow_le_pow_right hL1 (by omega)
        unfold lam PathCoverTool.lamOf
        nlinarith
      have hnm := isRestricted_n_le_m_add_one hR
      omega
    let d_cov := N / (2 * lam)
    have hd_pos : 1 ≤ d_cov := Nat.div_pos hge (by omega)
    have hlog : Real.logb 2 ((H.n : ℝ) + 2) ≤ 10 * (L : ℝ) := by
      have h1 := logb_le_clog2 N
      have h2 : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
      linarith
    have ⟨hpre_lam, hpre_eps⟩ := pathCover_precond_of_log_le pc N hlog
    have hpos_n : H.posPart.n = H.n := rfl
    have hpos_m : H.posPart.m = H.m := by simp [Graph.posPart, Graph.m]
    have hG'₀_val := pc.valid H.posPart d_cov lam hH.posPart (isNonneg_posPart H) hd_pos
      (by rw [hpos_n]; exact hpre_lam)
    have hcov := pc.cover H.posPart d_cov lam hH.posPart (isNonneg_posPart H) hd_pos
      (by rw [hpos_n]; exact hpre_lam)
    have hedge := pc.edge_bound H.posPart d_cov lam hH.posPart (isNonneg_posPart H)
      hd_pos (by rw [hpos_n]; exact hpre_lam)
    have hdeg := pc.deg_bound H.posPart d_cov lam hH.posPart (isNonneg_posPart H)
      hd_pos (by rw [hpos_n]; exact hpre_lam)
    rw [hpos_n, hpos_m] at hedge hdeg
    have hdegH : ((∑ v ∈ Finset.range (pc.run H.posPart d_cov lam).G'.n,
          H.deg ((pc.run H.posPart d_cov lam).π v) : ℕ) : ℝ) ≤
        (1 + pc.c_pc * (Real.logb 2 ((H.n : ℝ) + 2)) ^ 2 / Real.sqrt (lam : ℝ)) * (2 * (H.m : ℝ)) := by
      simpa [deg_posPart] using hdeg
    let out := pc.run H.posPart d_cov lam
    let G' := restoreWeights H out.G' out.π
    let GC := sccGraph G' (scc.comp G')
    have ⟨hGC_val, hGC_R⟩ := lemma_5_7 hH hR hG'₀_val hcov scc
    have hGC_bud : (GC.m : ℝ) + (L : ℝ) ≤ levelBudget N M (kSSSPDepth lam (N / 2)) :=
      levelBudget_step_top hH hR hn2 (le_refl M) hpre_eps hcov.1.1 hcov.2.1 hedge hdegH _
    have hGC_n2 : 2 ≤ GC.n := by
      have h1 : H.n ≤ out.G'.n := n_le_of_hasReps hcov.2.1; change 2 ≤ out.G'.n + 1; omega
    have hGC_in0 : GC.inDeg G'.n = 0 := sccGraph_inDeg_src (restoreWeights_isValid hG'₀_val) _
    have hGC_dep : kSSSPDepth lam (N / 2) ≤ L :=
      kSSSPDepth_le_clog2_of_le lam (by omega : N / 2 ≤ N)
    have hrec := kSSSP_time_rec pc scc (m_le_n_sq hH) hC T hBase hStep
      (N / 2) GC G'.n hGC_val hGC_R hGC_n2 hGC_in0 hGC_dep hGC_bud
    have hstep : T H N ≤ T GC (N / 2) + C * (M : ℝ) * (Real.logb 2 ((N : ℝ) + 2)) ^ 7 :=
      hStep H N hge
    have hdep_eq : kSSSPDepth lam N = 1 + kSSSPDepth lam (N / 2) := by
      rw [kSSSPDepth]; simp [hN, show lam ≠ 0 by omega]
    have hdep_lt : kSSSPDepth lam N < L := kSSSPDepth_lt_clog2 lam N
    have hdep_next_le : (kSSSPDepth lam (N / 2) : ℝ) + 2 ≤ (L : ℝ) := by
      have : kSSSPDepth lam (N / 2) + 2 ≤ L := by omega
      exact_mod_cast this
    have hL_le_log : (L : ℝ) ≤ 2 * Real.logb 2 ((N : ℝ) + 2) := clog2_le_two_mul_logb N
    have hML : (M : ℝ) + (L : ℝ) ≤ 2 * (M : ℝ) := by
      have : (L : ℝ) ≤ (M : ℝ) := by exact_mod_cast hL_le_M
      linarith
    have hunit_nn : 0 ≤ 135 * C * ((M : ℝ) + (L : ℝ)) * (Real.logb 2 ((N : ℝ) + 2)) ^ 7 := by
      positivity
    have htop_le : C * (M : ℝ) * (Real.logb 2 ((N : ℝ) + 2)) ^ 7 ≤
        135 * C * ((M : ℝ) + (L : ℝ)) * (Real.logb 2 ((N : ℝ) + 2)) ^ 7 := by
      have h1 : C * (M : ℝ) ≤ 135 * C * ((M : ℝ) + (L : ℝ)) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) M, Nat.cast_nonneg (α := ℝ) L]
      exact mul_le_mul_of_nonneg_right h1 hpow7_nn
    calc T H N ≤ T GC (N / 2) + C * (M : ℝ) * (Real.logb 2 ((N : ℝ) + 2)) ^ 7 := hstep
      _ ≤ ((kSSSPDepth lam (N / 2) : ℝ) + 2) *
            (135 * C * ((M : ℝ) + (L : ℝ)) * (Real.logb 2 ((N : ℝ) + 2)) ^ 7) := by linarith
      _ ≤ (L : ℝ) * (135 * C * ((M : ℝ) + (L : ℝ)) * (Real.logb 2 ((N : ℝ) + 2)) ^ 7) :=
          mul_le_mul_of_nonneg_right hdep_next_le hunit_nn
      _ ≤ (2 * Real.logb 2 ((N : ℝ) + 2)) *
            (135 * C * (2 * (M : ℝ)) * (Real.logb 2 ((N : ℝ) + 2)) ^ 7) := by
          refine mul_le_mul hL_le_log ?_ hunit_nn (by positivity)
          have h1 : 135 * C * ((M : ℝ) + (L : ℝ)) ≤ 135 * C * (2 * (M : ℝ)) := by nlinarith
          exact mul_le_mul_of_nonneg_right h1 hpow7_nn
      _ = (540 * C) * (M : ℝ) * (Real.logb 2 ((N : ℝ) + 2)) ^ 8 := by ring

/-! ## Abstract recurrence of Section 5.3 -/

/-- **Section 5.3 abstract recurrence (real edge count)**: if `T(m, k)` satisfies
`T(m, k) ≤ T(m_next, k / 2) + C · m · log₂(N + 2)⁷` with `0 ≤ m_next ≤ (1 + c / log₂(N + 2)) · m`
for `k ≥ 2 λ` and `T(m, k) ≤ C · m · log₂(N + 2)⁷` for `k < 2 λ`, then for every `m ≥ 0` and
`k ≤ N`, `T(m, k) ≤ (2 · exp(c) · C) · m · log₂(N + 2)⁸`. -/
theorem recurrence_O_m_log8 {N lam : ℕ} (hlam : 1 ≤ lam)
    {c C : ℝ} (hc : 0 ≤ c) (hC : 0 ≤ C)
    (T : ℝ → ℕ → ℝ) (m_next : ℝ → ℕ → ℝ)
    (hnext_nn : ∀ m k, 0 ≤ m → 0 ≤ m_next m k)
    (hnext_le : ∀ m k, 0 ≤ m →
      m_next m k ≤ (1 + c / Real.logb 2 ((N : ℝ) + 2)) * m)
    (hBase : ∀ m k, 0 ≤ m → k < 2 * lam →
      T m k ≤ C * m * (Real.logb 2 ((N : ℝ) + 2)) ^ 7)
    (hStep : ∀ m k, 0 ≤ m → 2 * lam ≤ k →
      T m k ≤ T (m_next m k) (k / 2) + C * m * (Real.logb 2 ((N : ℝ) + 2)) ^ 7) :
    ∀ k ≤ N, ∀ m : ℝ, 0 ≤ m →
      T m k ≤ (2 * Real.exp c * C) * m * (Real.logb 2 ((N : ℝ) + 2)) ^ 8 := by
  let logN := Real.logb 2 ((N : ℝ) + 2)
  have hlogN_ge1 : (1 : ℝ) ≤ logN := logb_add_two_ge_one N
  have hlogN_pos : (0 : ℝ) < logN := by linarith
  let α := 1 + c / logN
  have hα_ge1 : (1 : ℝ) ≤ α := by
    have : 0 ≤ c / logN := div_nonneg hc (le_of_lt hlogN_pos)
    linarith
  -- Prove by strong induction on `k`: `T m k ≤ (kSSSPDepth lam k + 1) * α ^ (kSSSPDepth lam k) * C * m * logN ^ 7`.
  have hmain : ∀ k, ∀ m : ℝ, 0 ≤ m →
      T m k ≤ ((kSSSPDepth lam k : ℝ) + 1) * α ^ kSSSPDepth lam k * (C * m * logN ^ 7) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro m hm
      by_cases hk : k < 2 * lam
      · have hd0 : kSSSPDepth lam k = 0 := by rw [kSSSPDepth]; simp [hk]
        rw [hd0, Nat.cast_zero, zero_add, pow_zero, mul_one, one_mul]
        exact hBase m k hm hk
      · have hge : 2 * lam ≤ k := by omega
        have hd_eq : kSSSPDepth lam k = 1 + kSSSPDepth lam (k / 2) := by
          rw [kSSSPDepth]; simp [hk, show lam ≠ 0 by omega]
        set d' := kSSSPDepth lam (k / 2)
        have hih := ih (k / 2) (by omega) (m_next m k) (hnext_nn m k hm)
        have hstep := hStep m k hm hge
        have hmn := hnext_le m k hm
        have hpow_ge1 : (1 : ℝ) ≤ α ^ (1 + d') := one_le_pow₀ hα_ge1
        have hcoeff_nn : (0 : ℝ) ≤ ((d' : ℝ) + 1) * α ^ d' * (C * logN ^ 7) := by positivity
        have h1 : ((d' : ℝ) + 1) * α ^ d' * (C * m_next m k * logN ^ 7) ≤
            ((d' : ℝ) + 1) * α ^ (1 + d') * (C * m * logN ^ 7) := by
          calc ((d' : ℝ) + 1) * α ^ d' * (C * m_next m k * logN ^ 7)
              = ((d' : ℝ) + 1) * α ^ d' * (C * logN ^ 7) * m_next m k := by ring
            _ ≤ ((d' : ℝ) + 1) * α ^ d' * (C * logN ^ 7) * (α * m) :=
                mul_le_mul_of_nonneg_left hmn hcoeff_nn
            _ = ((d' : ℝ) + 1) * (α * α ^ d') * (C * m * logN ^ 7) := by ring
            _ = ((d' : ℝ) + 1) * α ^ (1 + d') * (C * m * logN ^ 7) := by
                rw [Nat.add_comm 1 d', pow_succ' α d']
        have h2 : C * m * logN ^ 7 ≤ α ^ (1 + d') * (C * m * logN ^ 7) := by
          have hnn : 0 ≤ C * m * logN ^ 7 := by positivity
          nlinarith
        rw [hd_eq]
        push_cast
        linarith
  -- Bound `(d + 1) ≤ 2 * logN` and `α ^ d ≤ Real.exp c` for `k ≤ N`!
  intro k hkN m hm
  have h1 := hmain k m hm
  set d := kSSSPDepth lam k
  have hd_lt : d < Nat.clog 2 (N + 2) :=
    lt_of_lt_of_le (kSSSPDepth_lt_clog2 lam k) (Nat.clog_mono_right 2 (by omega))
  have hd_le_log : (d : ℝ) ≤ logN := by
    have h2pow : (2 : ℝ) ^ d ≤ (N : ℝ) + 2 := by
      have hnat : 2 ^ d ≤ max 1 k := two_pow_kSSSPDepth_le lam k
      have : 2 ^ d ≤ N + 2 := by omega
      exact_mod_cast this
    calc (d : ℝ) = Real.logb 2 ((2 : ℝ) ^ d) := by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
      _ ≤ Real.logb 2 ((N : ℝ) + 2) := Real.logb_le_logb_of_le (by norm_num) (by positivity) h2pow
  have hd1_le : (d : ℝ) + 1 ≤ 2 * logN := by linarith
  have hα_pow : α ^ d ≤ Real.exp c := by
    have h_add : α ≤ Real.exp (c / logN) := by
      dsimp only [α]; linarith [Real.add_one_le_exp (c / logN)]
    calc α ^ d ≤ (Real.exp (c / logN)) ^ d := pow_le_pow_left₀ (by positivity) h_add d
      _ = Real.exp ((d : ℝ) * (c / logN)) := (Real.exp_nat_mul _ d).symm
      _ ≤ Real.exp c := by
          apply Real.exp_le_exp.2
          have hmul : (d : ℝ) * (c / logN) = c * ((d : ℝ) / logN) := by ring
          rw [hmul]
          have hdiv : (d : ℝ) / logN ≤ 1 := (div_le_one hlogN_pos).2 hd_le_log
          nlinarith
  have hprod : ((d : ℝ) + 1) * α ^ d ≤ 2 * Real.exp c * logN := by
    have h1 := mul_le_mul hd1_le hα_pow (by positivity) (by positivity)
    linarith
  have hbase_nn : 0 ≤ C * m * logN ^ 7 := by positivity
  calc T m k ≤ ((d : ℝ) + 1) * α ^ d * (C * m * logN ^ 7) := h1
    _ ≤ (2 * Real.exp c * logN) * (C * m * logN ^ 7) :=
        mul_le_mul_of_nonneg_right hprod hbase_nn
    _ = (2 * Real.exp c * C) * m * logN ^ 8 := by ring

/-- **Section 5.3 abstract recurrence (natural edge count)**: `ℕ → ℕ → ℝ` specialization of
`recurrence_O_m_log8`. -/
theorem recurrence_nat_O_m_log8 {N lam : ℕ} (hlam : 1 ≤ lam)
    {c C : ℝ} (hc : 0 ≤ c) (hC : 0 ≤ C)
    (T : ℕ → ℕ → ℝ) (m_next : ℕ → ℕ → ℕ)
    (hnext_le : ∀ m k, (m_next m k : ℝ) ≤ (1 + c / Real.logb 2 ((N : ℝ) + 2)) * (m : ℝ))
    (hBase : ∀ m k, k < 2 * lam →
      T m k ≤ C * (m : ℝ) * (Real.logb 2 ((N : ℝ) + 2)) ^ 7)
    (hStep : ∀ m k, 2 * lam ≤ k →
      T m k ≤ T (m_next m k) (k / 2) + C * (m : ℝ) * (Real.logb 2 ((N : ℝ) + 2)) ^ 7) :
    ∀ k ≤ N, ∀ m : ℕ,
      T m k ≤ (2 * Real.exp c * C) * (m : ℝ) * (Real.logb 2 ((N : ℝ) + 2)) ^ 8 := by
  let logN := Real.logb 2 ((N : ℝ) + 2)
  have hlogN_ge1 : (1 : ℝ) ≤ logN := logb_add_two_ge_one N
  have hlogN_pos : (0 : ℝ) < logN := by linarith
  let α := 1 + c / logN
  have hα_ge1 : (1 : ℝ) ≤ α := by
    have : 0 ≤ c / logN := div_nonneg hc (le_of_lt hlogN_pos)
    linarith
  have hmain : ∀ k m,
      T m k ≤ ((kSSSPDepth lam k : ℝ) + 1) * α ^ kSSSPDepth lam k * (C * (m : ℝ) * logN ^ 7) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro m
      by_cases hk : k < 2 * lam
      · have hd0 : kSSSPDepth lam k = 0 := by rw [kSSSPDepth]; simp [hk]
        rw [hd0, Nat.cast_zero, zero_add, pow_zero, mul_one, one_mul]
        exact hBase m k hk
      · have hge : 2 * lam ≤ k := by omega
        have hd_eq : kSSSPDepth lam k = 1 + kSSSPDepth lam (k / 2) := by
          rw [kSSSPDepth]; simp [hk, show lam ≠ 0 by omega]
        set d' := kSSSPDepth lam (k / 2)
        have hih := ih (k / 2) (by omega) (m_next m k)
        have hstep := hStep m k hge
        have hmn := hnext_le m k
        have hpow_ge1 : (1 : ℝ) ≤ α ^ (1 + d') := one_le_pow₀ hα_ge1
        have hcoeff_nn : (0 : ℝ) ≤ ((d' : ℝ) + 1) * α ^ d' * (C * logN ^ 7) := by positivity
        have h1 : ((d' : ℝ) + 1) * α ^ d' * (C * (m_next m k : ℝ) * logN ^ 7) ≤
            ((d' : ℝ) + 1) * α ^ (1 + d') * (C * (m : ℝ) * logN ^ 7) := by
          calc ((d' : ℝ) + 1) * α ^ d' * (C * (m_next m k : ℝ) * logN ^ 7)
              = ((d' : ℝ) + 1) * α ^ d' * (C * logN ^ 7) * (m_next m k : ℝ) := by ring
            _ ≤ ((d' : ℝ) + 1) * α ^ d' * (C * logN ^ 7) * (α * (m : ℝ)) :=
                mul_le_mul_of_nonneg_left hmn hcoeff_nn
            _ = ((d' : ℝ) + 1) * (α * α ^ d') * (C * (m : ℝ) * logN ^ 7) := by ring
            _ = ((d' : ℝ) + 1) * α ^ (1 + d') * (C * (m : ℝ) * logN ^ 7) := by
                rw [Nat.add_comm 1 d', pow_succ' α d']
        have h2 : C * (m : ℝ) * logN ^ 7 ≤ α ^ (1 + d') * (C * (m : ℝ) * logN ^ 7) := by
          have hnn : 0 ≤ C * (m : ℝ) * logN ^ 7 := by positivity
          nlinarith
        rw [hd_eq]
        push_cast
        linarith
  intro k hkN m
  have h1 := hmain k m
  set d := kSSSPDepth lam k
  have hd_le_log : (d : ℝ) ≤ logN := by
    have h2pow : (2 : ℝ) ^ d ≤ (N : ℝ) + 2 := by
      have hnat : 2 ^ d ≤ max 1 k := two_pow_kSSSPDepth_le lam k
      have : 2 ^ d ≤ N + 2 := by omega
      exact_mod_cast this
    calc (d : ℝ) = Real.logb 2 ((2 : ℝ) ^ d) := by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
      _ ≤ Real.logb 2 ((N : ℝ) + 2) := Real.logb_le_logb_of_le (by norm_num) (by positivity) h2pow
  have hd1_le : (d : ℝ) + 1 ≤ 2 * logN := by linarith
  have hα_pow : α ^ d ≤ Real.exp c := by
    have h_add : α ≤ Real.exp (c / logN) := by
      dsimp only [α]; linarith [Real.add_one_le_exp (c / logN)]
    calc α ^ d ≤ (Real.exp (c / logN)) ^ d := pow_le_pow_left₀ (by positivity) h_add d
      _ = Real.exp ((d : ℝ) * (c / logN)) := (Real.exp_nat_mul _ d).symm
      _ ≤ Real.exp c := by
          apply Real.exp_le_exp.2
          have hmul : (d : ℝ) * (c / logN) = c * ((d : ℝ) / logN) := by ring
          rw [hmul]
          have hdiv : (d : ℝ) / logN ≤ 1 := (div_le_one hlogN_pos).2 hd_le_log
          nlinarith
  have hprod : ((d : ℝ) + 1) * α ^ d ≤ 2 * Real.exp c * logN := by
    have h1 := mul_le_mul hd1_le hα_pow (by positivity) (by positivity)
    linarith
  have hbase_nn : 0 ≤ C * (m : ℝ) * logN ^ 7 := by positivity
  calc T m k ≤ ((d : ℝ) + 1) * α ^ d * (C * (m : ℝ) * logN ^ 7) := h1
    _ ≤ (2 * Real.exp c * logN) * (C * (m : ℝ) * logN ^ 7) :=
        mul_le_mul_of_nonneg_right hprod hbase_nn
    _ = (2 * Real.exp c * C) * (m : ℝ) * logN ^ 8 := by ring

end NegSSSP.KSSSP
