module

public import NegSSSP.PathCover.Size.Lemma410
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Refined out-degree edge bound for Theorem 4.5

This file bridges Lemma 4.9 and Lemma 4.10 to prove the `(1 + 100 log² n / √λ) · m` edge bound of
Theorem 4.5 without the spurious factor of `2` from `∑_{v ∈ V} deg_G(v) = 2 m` (see
`corrections/paper.md`, entry 5).

Departure from the paper: the paper combines Lemma 4.9 (`|E(G')| ≤ ∑ deg_{G[A]}(π(v))`) with
Lemma 4.10 (`∑ deg_G(π(v)) ≤ (1 + …) deg_G(A)`), which gives `(1 + …) · 2m` edges at `A = V`
rather than `(1 + …) · m`. Here we instead charge edges to `outDeg_{G[A]}` plus a small excess
term `excessBound lam (deg_G(A)) = 3 (log₂(deg_G(A)) + 1) ε deg_G(A)` that accounts for the
edges of `H^mid` entering `V(H^mid) \ B^in` (which appear both inside `H^mid` and as inter-layer
edges when `H^mid`'s representatives are restricted to `M = B^out ∩ B^in`), and then relate
`∑ outDeg_G(π(v)) - m` to `∑ deg_G(π(v)) - 2m` using the fact that every vertex of `V` has a
representative in `G'`.

Main results:
* `pathCover_m_le_sum_outDeg_add`:
  `|E(G')| ≤ ∑_{v ∈ V(G')} outDeg_{G[A]}(π(v)) + excessBound lam (deg_G(A))`.
* `sum_outDeg_add_degSum_le`: if every `u ∈ A` has a representative in `P`, then
  `(∑_{v ∈ V(P)} outDeg_G(π(v))) + deg_G(A) ≤ (∑_{v ∈ V(P)} deg_G(π(v))) + ∑_{u ∈ A} outDeg_G(u)`.
-/

namespace NegSSSP.PathCover

open NegSSSP.Graph

/-! ## Excess term `excessBound` -/

@[expose] public section

/-- Excess edge-count allowance `3 (log₂ D + 1) ε D` (and `0` for `D = 0`), absorbing the edges
of `H^mid` directed into `V(H^mid) \ B^in` across the recursion. -/
noncomputable def excessBound (lam : ℝ) (D : ℕ) : ℝ :=
  if D = 0 then 0 else 3 * (Real.logb 2 (D : ℝ) + 1) * eps lam * (D : ℝ)

end

public section

/-- `excessBound lam D ≥ 0` whenever `0 < lam`. -/
theorem excessBound_nonneg {lam : ℝ} (hlam : 0 < lam) (D : ℕ) : 0 ≤ excessBound lam D := by
  unfold excessBound
  split_ifs with h0
  · exact le_rfl
  · have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
    have hlog : 0 ≤ Real.logb 2 (D : ℝ) := Real.logb_nonneg (by norm_num) hD1
    have heps : 0 < eps lam := eps_pos hlam
    positivity

/-- `excessBound lam` is monotone in `D` whenever `0 < lam`. -/
theorem excessBound_mono {lam : ℝ} (hlam : 0 < lam) {D₁ D₂ : ℕ} (h : D₁ ≤ D₂) :
    excessBound lam D₁ ≤ excessBound lam D₂ := by
  by_cases h1 : D₁ = 0
  · subst h1; simpa [excessBound] using excessBound_nonneg hlam D₂
  · have h2 : D₂ ≠ 0 := by omega
    simp only [excessBound, h1, h2, ↓reduceIte]
    have hD1_pos : (0 : ℝ) < (D₁ : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h1
    have hD1_ge1 : (1 : ℝ) ≤ (D₁ : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h1
    have hleR : (D₁ : ℝ) ≤ (D₂ : ℝ) := by exact_mod_cast h
    have hlog_le : Real.logb 2 (D₁ : ℝ) ≤ Real.logb 2 (D₂ : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) hD1_pos hleR
    have hlog1 : 0 ≤ Real.logb 2 (D₁ : ℝ) := Real.logb_nonneg (by norm_num) hD1_ge1
    have heps : 0 < eps lam := eps_pos hlam
    have h1 : 3 * (Real.logb 2 (D₁ : ℝ) + 1) * eps lam ≤ 3 * (Real.logb 2 (D₂ : ℝ) + 1) * eps lam := by
      nlinarith
    exact mul_le_mul h1 hleR (Nat.cast_nonneg _) (by nlinarith)

/-- Case 1 recurrence step for `excessBound`. -/
private theorem excessBound_case1_step {n DA DB DBbar DPrev : ℕ} {lam : ℝ} (hn : 2 ≤ n)
    (hlam : 10000 * (Real.logb 2 (n : ℝ)) ^ 4 ≤ lam) (hDA1 : 1 ≤ DA) (hDAmax : DA ≤ 2 * n ^ 2)
    (hDB_lt : (DB : ℝ) < (1 - eps lam) * (DA : ℝ))
    (hDB_spec : (DB : ℝ) ≤ (1 + eps' n lam) * (DPrev : ℝ))
    (hsum : DBbar + DPrev = DA) :
    excessBound lam DB + excessBound lam DBbar ≤ excessBound lam DA := by
  have hlam_pos : 0 < lam := lt_of_lt_of_le (by norm_num) (ten_thousand_le_lam hn hlam)
  have heps_pos : 0 < eps lam := eps_pos hlam_pos
  have heps_le : eps lam ≤ 1 / 100 := eps_le_one_div_hundred hn hlam
  have heps'_nn : 0 ≤ eps' n lam := eps'_nonneg n hlam_pos
  have hDA_ne : DA ≠ 0 := by omega
  have hDA_pos : (0 : ℝ) < (DA : ℝ) := by exact_mod_cast hDA1
  have hlogDA_nn : 0 ≤ Real.logb 2 (DA : ℝ) := Real.logb_nonneg (by norm_num) (by exact_mod_cast hDA1)
  have hBbar_le : excessBound lam DBbar ≤ 3 * (Real.logb 2 (DA : ℝ) + 1) * eps lam * (DBbar : ℝ) := by
    by_cases h0 : DBbar = 0
    · subst h0; simp [excessBound]
    · simp only [excessBound, h0, ↓reduceIte]
      have hpos : (0 : ℝ) < (DBbar : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
      have hle : (DBbar : ℝ) ≤ (DA : ℝ) := by exact_mod_cast (by omega : DBbar ≤ DA)
      have hlog_le : Real.logb 2 (DBbar : ℝ) ≤ Real.logb 2 (DA : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num) hpos hle
      have h1 : 3 * (Real.logb 2 (DBbar : ℝ) + 1) * eps lam ≤
          3 * (Real.logb 2 (DA : ℝ) + 1) * eps lam := by nlinarith
      exact mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
  have hB_le : excessBound lam DB ≤ 3 * (Real.logb 2 (DA : ℝ) + 1) * eps lam * (DPrev : ℝ) := by
    by_cases h0 : DB = 0
    · subst h0
      simp only [excessBound, ↓reduceIte]
      positivity
    · simp only [excessBound, h0, ↓reduceIte]
      have hDB_pos : (0 : ℝ) < (DB : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
      have h1e_pos : 0 < 1 - eps lam := by linarith
      have hlogDB_le : Real.logb 2 (DB : ℝ) ≤ Real.logb 2 (DA : ℝ) + Real.logb 2 (1 - eps lam) := by
        rw [← Real.logb_mul (ne_of_gt hDA_pos) (ne_of_gt h1e_pos)]
        have hcomm : (DA : ℝ) * (1 - eps lam) = (1 - eps lam) * (DA : ℝ) := mul_comm _ _
        rw [hcomm]
        exact Real.logb_le_logb_of_le (by norm_num) hDB_pos (le_of_lt hDB_lt)
      have hlog1_ge : -(1 : ℝ) ≤ Real.logb 2 (1 - eps lam) := by
        have hhalf : (2 : ℝ)⁻¹ ≤ 1 - eps lam := by linarith
        have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) hhalf
        rwa [Real.logb_inv, Real.logb_self_eq_one (by norm_num)] at this
      have hlog1_le : Real.logb 2 (1 - eps lam) ≤ -(144 / 100 : ℝ) * eps lam :=
        logb_one_sub_le heps_pos (by linarith)
      have heps'_prod : eps' n lam * (Real.logb 2 (DA : ℝ) + 1) ≤ (81 / 200 : ℝ) * eps lam :=
        eps'_mul_logb_add_one_le hn hlam hDA1 hDAmax
      have hfac_drop : (Real.logb 2 (DA : ℝ) + 1 + Real.logb 2 (1 - eps lam)) * (1 + eps' n lam) ≤
          Real.logb 2 (DA : ℝ) + 1 := by
        have h1 : (Real.logb 2 (DA : ℝ) + 1 + Real.logb 2 (1 - eps lam)) * (1 + eps' n lam) =
            (Real.logb 2 (DA : ℝ) + 1) + eps' n lam * (Real.logb 2 (DA : ℝ) + 1) +
            Real.logb 2 (1 - eps lam) * (1 + eps' n lam) := by ring
        rw [h1]
        have h2 : Real.logb 2 (1 - eps lam) * (1 + eps' n lam) ≤ -(144 / 100 : ℝ) * eps lam := by
          nlinarith
        linarith
      have hfac_nn : 0 ≤ 3 * (Real.logb 2 (DA : ℝ) + 1 + Real.logb 2 (1 - eps lam)) * eps lam := by
        nlinarith
      have h1 : 3 * (Real.logb 2 (DB : ℝ) + 1) * eps lam * (DB : ℝ) ≤
          3 * (Real.logb 2 (DA : ℝ) + 1 + Real.logb 2 (1 - eps lam)) * eps lam * (DB : ℝ) := by
        have hDB_nn : (0 : ℝ) ≤ (DB : ℝ) := Nat.cast_nonneg _
        have h1' : 3 * (Real.logb 2 (DB : ℝ) + 1) * eps lam ≤
            3 * (Real.logb 2 (DA : ℝ) + 1 + Real.logb 2 (1 - eps lam)) * eps lam := by nlinarith
        exact mul_le_mul_of_nonneg_right h1' hDB_nn
      have h2 : 3 * (Real.logb 2 (DA : ℝ) + 1 + Real.logb 2 (1 - eps lam)) * eps lam * (DB : ℝ) ≤
          3 * (Real.logb 2 (DA : ℝ) + 1 + Real.logb 2 (1 - eps lam)) * eps lam *
            ((1 + eps' n lam) * (DPrev : ℝ)) :=
        mul_le_mul_of_nonneg_left hDB_spec hfac_nn
      have h3 : 3 * (Real.logb 2 (DA : ℝ) + 1 + Real.logb 2 (1 - eps lam)) * eps lam *
            ((1 + eps' n lam) * (DPrev : ℝ)) =
          3 * ((Real.logb 2 (DA : ℝ) + 1 + Real.logb 2 (1 - eps lam)) * (1 + eps' n lam)) *
            eps lam * (DPrev : ℝ) := by ring
      have h4 : 3 * ((Real.logb 2 (DA : ℝ) + 1 + Real.logb 2 (1 - eps lam)) * (1 + eps' n lam)) *
            eps lam * (DPrev : ℝ) ≤
          3 * (Real.logb 2 (DA : ℝ) + 1) * eps lam * (DPrev : ℝ) := by
        have hP : 0 ≤ eps lam * (DPrev : ℝ) := mul_nonneg (le_of_lt heps_pos) (Nat.cast_nonneg _)
        nlinarith
      linarith
  have hsumR : (DBbar : ℝ) + (DPrev : ℝ) = (DA : ℝ) := by exact_mod_cast hsum
  simp only [excessBound, hDA_ne, ↓reduceIte]
  calc excessBound lam DB + excessBound lam DBbar
      ≤ 3 * (Real.logb 2 (DA : ℝ) + 1) * eps lam * (DPrev : ℝ) +
        3 * (Real.logb 2 (DA : ℝ) + 1) * eps lam * (DBbar : ℝ) := add_le_add hB_le hBbar_le
    _ = 3 * (Real.logb 2 (DA : ℝ) + 1) * eps lam * ((DBbar : ℝ) + (DPrev : ℝ)) := by ring
    _ = 3 * (Real.logb 2 (DA : ℝ) + 1) * eps lam * (DA : ℝ) := by rw [hsumR]

/-- Case 2 recurrence step for `excessBound`. -/
private theorem excessBound_case2_step {n DA D₁ D₂ DW : ℕ} {lam : ℝ} (hn : 2 ≤ n)
    (hlam : 10000 * (Real.logb 2 (n : ℝ)) ^ 4 ≤ lam) (hDA1 : 1 ≤ DA)
    (hD₁ : (D₁ : ℝ) ≤ 2 * eps lam * (DA : ℝ)) (hD₂ : (D₂ : ℝ) ≤ 2 * eps lam * (DA : ℝ))
    (hDW : (DW : ℝ) ≤ 2 * eps lam * (DA : ℝ)) :
    excessBound lam D₁ + excessBound lam D₂ + (DW : ℝ) ≤ excessBound lam DA := by
  have hlam_pos : 0 < lam := lt_of_lt_of_le (by norm_num) (ten_thousand_le_lam hn hlam)
  have heps_pos : 0 < eps lam := eps_pos hlam_pos
  have heps_le : eps lam ≤ 1 / 100 := eps_le_one_div_hundred hn hlam
  have hDA_ne : DA ≠ 0 := by omega
  have hlogDA_nn : 0 ≤ Real.logb 2 (DA : ℝ) := Real.logb_nonneg (by norm_num) (by exact_mod_cast hDA1)
  have hbound : ∀ (D : ℕ), (D : ℝ) ≤ 2 * eps lam * (DA : ℝ) →
      excessBound lam D ≤ 6 * (Real.logb 2 (DA : ℝ) + 1) * (eps lam) ^ 2 * (DA : ℝ) := by
    intro D hD
    by_cases h0 : D = 0
    · subst h0
      simp only [excessBound, ↓reduceIte]
      positivity
    · simp only [excessBound, h0, ↓reduceIte]
      have hpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
      have hle : (D : ℝ) ≤ (DA : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) DA]
      have hlog_le : Real.logb 2 (D : ℝ) ≤ Real.logb 2 (DA : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num) hpos hle
      have h1 : 3 * (Real.logb 2 (D : ℝ) + 1) * eps lam * (D : ℝ) ≤
          3 * (Real.logb 2 (DA : ℝ) + 1) * eps lam * (D : ℝ) := by
        have h1' : 3 * (Real.logb 2 (D : ℝ) + 1) * eps lam ≤
            3 * (Real.logb 2 (DA : ℝ) + 1) * eps lam := by nlinarith
        exact mul_le_mul_of_nonneg_right h1' (Nat.cast_nonneg _)
      have h2 : 3 * (Real.logb 2 (DA : ℝ) + 1) * eps lam * (D : ℝ) ≤
          3 * (Real.logb 2 (DA : ℝ) + 1) * eps lam * (2 * eps lam * (DA : ℝ)) :=
        mul_le_mul_of_nonneg_left hD (by positivity)
      linarith
  have hb1 := hbound D₁ hD₁
  have hb2 := hbound D₂ hD₂
  have hW : (DW : ℝ) ≤ 2 * (Real.logb 2 (DA : ℝ) + 1) * eps lam * (DA : ℝ) := by
    have h1 : eps lam * (DA : ℝ) ≤ (Real.logb 2 (DA : ℝ) + 1) * eps lam * (DA : ℝ) := by
      have : 0 ≤ eps lam * (DA : ℝ) := mul_nonneg (le_of_lt heps_pos) (Nat.cast_nonneg _)
      nlinarith
    linarith
  conv_rhs => simp only [excessBound, hDA_ne, ↓reduceIte]
  have h12 : 12 * (Real.logb 2 (DA : ℝ) + 1) * (eps lam) ^ 2 * (DA : ℝ) ≤
      1 * (Real.logb 2 (DA : ℝ) + 1) * eps lam * (DA : ℝ) := by
    have h12e : 12 * eps lam ≤ 1 := by linarith
    have hpos : 0 ≤ (Real.logb 2 (DA : ℝ) + 1) * eps lam * (DA : ℝ) := by positivity
    nlinarith
  linarith

/-! ## Layered out-degree helpers -/

private theorem layeredProj_two_m_le_sum_outDeg {G : Graph} {A S₁ : Finset ℕ} (hS₁A : S₁ ⊆ A)
    {P₁ P₂ : RepProj} (hP₁v : P₁.IsValid (G.induce A)) (hP₂v : P₂.IsValid (G.induce A))
    (hP₁proj : P₁.ProjIn S₁) (hP₁rep : ∀ v ∈ S₁, (P₁.rep v).isSome) {E₁ E₂ : ℝ}
    (hP₁m : (P₁.graph.m : ℝ) ≤
      ((∑ v ∈ Finset.range P₁.graph.n, (G.induce S₁).outDeg (P₁.proj v) : ℕ) : ℝ) + E₁)
    (hP₂m : (P₂.graph.m : ℝ) ≤
      ((∑ v ∈ Finset.range P₂.graph.n, (G.induce A).outDeg (P₂.proj v) : ℕ) : ℝ) + E₂) :
    ((layeredProj (G.induce A) [P₁, P₂]).graph.m : ℝ) ≤
      ((∑ v ∈ Finset.range (layeredProj (G.induce A) [P₁, P₂]).graph.n,
          (G.induce A).outDeg ((layeredProj (G.induce A) [P₁, P₂]).proj v) : ℕ) : ℝ) +
      (E₁ + E₂) := by
  have hPs : ∀ P ∈ [P₁, P₂], P.IsValid (G.induce A) := by
    intro P hP
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl <;> assumption
  have h0_le : ((∑ u' ∈ Finset.range P₁.graph.n, (G.induce S₁).outDeg (P₁.proj u') : ℕ) : ℝ) +
      (layerInterCount (G.induce A) [P₁, P₂] 0 : ℝ) ≤
      ((∑ u' ∈ Finset.range P₁.graph.n, (G.induce A).outDeg (P₁.proj u') : ℕ) : ℝ) := by
    exact_mod_cast layerInterCount_add_outDeg_le hS₁A (Finset.Subset.refl _) hPs (i := 0)
      (by simp) hP₁proj (fun v hv => ⟨0, by simp, le_rfl, hP₁rep v hv⟩)
  have h1_zero : layerInterCount (G.induce A) [P₁, P₂] 1 = 0 :=
    layerInterCount_last hPs rfl
  rw [layeredProj_m_eq, layeredInterEdges_length_eq_sum, layeredProj_sum_proj]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd,
    Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, h1_zero, Nat.cast_add]
  linarith

private theorem layeredProj_mid_two_m_le_sum_outDeg {G : Graph}
    {A Vmid M W : Finset ℕ} (hVA : Vmid ⊆ A) {P₂ : RepProj}
    (hP₂v : P₂.IsValid (G.induce A)) (hP₂rep : ∀ v, (P₂.rep v).isSome → v ∈ W) {E₂ : ℝ}
    (hP₂m : (P₂.graph.m : ℝ) ≤
      ((∑ v ∈ Finset.range P₂.graph.n, (G.induce A).outDeg (P₂.proj v) : ℕ) : ℝ) + E₂)
    (hHmidV : (compactInduce G Vmid M).IsValid (G.induce A)) :
    let Hmid := compactInduce G Vmid M
    ((layeredProj (G.induce A) [Hmid, P₂]).graph.m : ℝ) ≤
      ((∑ v ∈ Finset.range (layeredProj (G.induce A) [Hmid, P₂]).graph.n,
          (G.induce A).outDeg ((layeredProj (G.induce A) [Hmid, P₂]).proj v) : ℕ) : ℝ) +
      ((G.degSum W : ℝ) + E₂) := by
  intro Hmid
  have hPs : ∀ P ∈ [Hmid, P₂], P.IsValid (G.induce A) := by
    intro P hP
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl
    · exact hHmidV
    · exact hP₂v
  have h0_le : (Hmid.graph.m : ℝ) + (layerInterCount (G.induce A) [Hmid, P₂] 0 : ℝ) ≤
      ((∑ u' ∈ Finset.range Hmid.graph.n, (G.induce A).outDeg (Hmid.proj u') : ℕ) : ℝ) +
      (G.degSum W : ℝ) := by
    have hnat := midLayer_edges_le_outDeg_add (G := G) (A := A) (Vmid := Vmid) (M := M) (W := W)
      hVA (Ps := [Hmid, P₂]) (i := 0) (by simp) rfl fun u' _ e _ _ hsome => by
        cases hrep : layeredRep [Hmid, P₂] e.2.1 with
        | none => simp [hrep] at hsome
        | some y =>
          rw [hrep] at hsome
          dsimp only at hsome
          split_ifs at hsome with hle
          · obtain ⟨j, hj, x, hxj, -, rfl⟩ := layeredRep_eq_some_iff.1 hrep
            have hj1 : j = 1 := by
              by_contra hne
              have hj0 : j = 0 := by simp at hj; omega
              subst hj0
              have hx : x < Hmid.graph.n := (hHmidV.2.2 e.2.1 x hxj).1
              simp only [layerOffset_zero, zero_add, List.getElem_cons_zero] at hle
              omega
            subst hj1
            simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hxj
            exact hP₂rep e.2.1 (by simp [hxj])
          · simp at hsome
    exact_mod_cast hnat
  have h1_zero : layerInterCount (G.induce A) [Hmid, P₂] 1 = 0 :=
    layerInterCount_last hPs rfl
  rw [layeredProj_m_eq, layeredInterEdges_length_eq_sum, layeredProj_sum_proj]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd,
    Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, h1_zero, Nat.cast_add]
  linarith

private theorem layeredProj_three_m_le_sum_outDeg {G : Graph}
    {A S₁ Vmid M W : Finset ℕ} (hS₁A : S₁ ⊆ A) (hVA : Vmid ⊆ A)
    {P₁ P₃ : RepProj} (hP₁v : P₁.IsValid (G.induce A)) (hP₃v : P₃.IsValid (G.induce A))
    (hP₁proj : P₁.ProjIn S₁) (hP₁rep : ∀ v ∈ S₁, (P₁.rep v).isSome)
    (hP₃rep : ∀ v, (P₃.rep v).isSome → v ∈ W) {E₁ E₃ : ℝ}
    (hP₁m : (P₁.graph.m : ℝ) ≤
      ((∑ v ∈ Finset.range P₁.graph.n, (G.induce S₁).outDeg (P₁.proj v) : ℕ) : ℝ) + E₁)
    (hP₃m : (P₃.graph.m : ℝ) ≤
      ((∑ v ∈ Finset.range P₃.graph.n, (G.induce A).outDeg (P₃.proj v) : ℕ) : ℝ) + E₃)
    (hHmidV : (compactInduce G Vmid M).IsValid (G.induce A)) :
    let Hmid := compactInduce G Vmid M
    ((layeredProj (G.induce A) [P₁, Hmid, P₃]).graph.m : ℝ) ≤
      ((∑ v ∈ Finset.range (layeredProj (G.induce A) [P₁, Hmid, P₃]).graph.n,
          (G.induce A).outDeg ((layeredProj (G.induce A) [P₁, Hmid, P₃]).proj v) : ℕ) : ℝ) +
      (E₁ + E₃ + (G.degSum W : ℝ)) := by
  intro Hmid
  have hPs : ∀ P ∈ [P₁, Hmid, P₃], P.IsValid (G.induce A) := by
    intro P hP
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl
    · exact hP₁v
    · exact hHmidV
    · exact hP₃v
  have h0_le : ((∑ u' ∈ Finset.range P₁.graph.n, (G.induce S₁).outDeg (P₁.proj u') : ℕ) : ℝ) +
      (layerInterCount (G.induce A) [P₁, Hmid, P₃] 0 : ℝ) ≤
      ((∑ u' ∈ Finset.range P₁.graph.n, (G.induce A).outDeg (P₁.proj u') : ℕ) : ℝ) := by
    exact_mod_cast layerInterCount_add_outDeg_le hS₁A (Finset.Subset.refl _) hPs (i := 0)
      (by simp) hP₁proj (fun v hv => ⟨0, by simp, le_rfl, hP₁rep v hv⟩)
  have h1_le : (Hmid.graph.m : ℝ) + (layerInterCount (G.induce A) [P₁, Hmid, P₃] 1 : ℝ) ≤
      ((∑ u' ∈ Finset.range Hmid.graph.n, (G.induce A).outDeg (Hmid.proj u') : ℕ) : ℝ) +
      (G.degSum W : ℝ) := by
    have hnat := midLayer_edges_le_outDeg_add (G := G) (A := A) (Vmid := Vmid) (M := M) (W := W)
      hVA (Ps := [P₁, Hmid, P₃]) (i := 1) (by simp) rfl fun u' _ e _ _ hsome => by
        cases hrep : layeredRep [P₁, Hmid, P₃] e.2.1 with
        | none => simp [hrep] at hsome
        | some y =>
          rw [hrep] at hsome
          dsimp only at hsome
          split_ifs at hsome with hle
          · obtain ⟨j, hj, x, hxj, -, rfl⟩ := layeredRep_eq_some_iff.1 hrep
            have hj2 : j = 2 := by
              by_contra hne
              have hj01 : j = 0 ∨ j = 1 := by simp at hj; omega
              rcases hj01 with rfl | rfl
              · have hx := hP₁v.2.2 e.2.1 x hxj
                simp only [layerOffset_zero, zero_add, layerOffset_cons_succ, List.getElem_cons_zero,
                  List.getElem_cons_succ] at hle
                omega
              · have hx : x < Hmid.graph.n := (hHmidV.2.2 e.2.1 x hxj).1
                simp only [layerOffset_cons_succ, layerOffset_zero, add_zero, List.getElem_cons_succ,
                  List.getElem_cons_zero] at hle
                omega
            subst hj2
            simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hxj
            exact hP₃rep e.2.1 (by simp [hxj])
          · simp at hsome
    exact_mod_cast hnat
  have h2_zero : layerInterCount (G.induce A) [P₁, Hmid, P₃] 2 = 0 :=
    layerInterCount_last hPs rfl
  rw [layeredProj_m_eq, layeredInterEdges_length_eq_sum, layeredProj_sum_proj]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd,
    Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, h2_zero, Nat.cast_add]
  linarith

/-! ## Main out-degree edge bound and multiplicity bridge -/

/-- **Refined Lemma 4.9 (out-degree + excess, per-call choices).**
For `G' = pathCoverAt G d lam chs pos A`,
`|E(G')| ≤ ∑_{v ∈ V(G')} outDeg_{G[A]}(π(v)) + excessBound lam (deg_G(A))`. -/
theorem pathCoverAt_m_le_sum_outDeg_add {G : Graph} (hG : G.IsValid) (hnn : G.IsNonneg) {d lam : ℝ}
    (hd : 0 ≤ d) (hlam_pos : 0 < lam)
    (hlam : 10000 * (Real.logb 2 (G.n : ℝ)) ^ 4 ≤ lam)
    (chs : List ℕ → PathCoverChoices G d lam) :
    ∀ (pos : List ℕ) (A : Finset ℕ), A ⊆ Finset.range G.n →
      ((pathCoverAt G d lam chs pos A).graph.m : ℝ) ≤
        ((∑ v ∈ Finset.range (pathCoverAt G d lam chs pos A).graph.n,
            (G.induce A).outDeg ((pathCoverAt G d lam chs pos A).proj v) : ℕ) : ℝ) +
          excessBound lam (G.degSum A) := by
  intro pos A
  induction hcard : A.card using Nat.strong_induction_on generalizing pos A with
  | ind n ih =>
    intro hA
    by_cases hdeg0 : G.degSum A = 0
    · rw [pathCoverAt_m_eq_zero_of_degSum_eq_zero hG hnn hd hlam_pos chs pos hA hdeg0, hdeg0]
      simp only [Nat.cast_zero, excessBound, ↓reduceIte, add_zero]
      exact Nat.cast_nonneg _
    · have hDA1 : 1 ≤ G.degSum A := Nat.pos_of_ne_zero hdeg0
      by_cases hle1 : A.card ≤ 1
      · have h01 : A.card = 0 ∨ A.card = 1 := by omega
        rcases h01 with h0 | h1
        · have hAe : A = ∅ := Finset.card_eq_zero.1 h0
          subst hAe; simp [Graph.degSum] at hdeg0
        · rw [pathCoverAt_card_one G d lam chs pos h1, compactInduce_m_eq_sum_outDeg,
            compactInduce_sum_proj]
          linarith [excessBound_nonneg hlam_pos (G.degSum A)]
      · have hge2 : 2 ≤ A.card := by omega
        have hn : 2 ≤ G.n := by
          have h1 : A.card ≤ (Finset.range G.n).card := Finset.card_le_card hA
          rw [Finset.card_range] at h1; omega
        have hDAmax : G.degSum A ≤ 2 * G.n ^ 2 :=
          le_trans (hG.degSum_le_two_mul_m hA) (Nat.mul_le_mul_left 2 (m_le_n_sq hG))
        have hAne : A.Nonempty := Finset.card_pos.1 (by omega)
        set ch := chs pos
        set u := ch.pivot A
        have hu : u ∈ A := ch.pivot_mem A hAne
        have hu_lt : u < G.n := Finset.mem_range.1 (hA hu)
        set io := iOut G A u d lam
        set ii := iIn G A u d lam
        set Bout := outBall G A u d io
        set BoutBar := A \ outBall G A u d (io - 1)
        set Bin := inBall G A u d ii
        set BinBar := A \ inBall G A u d (ii - 1)
        have hBoutA : Bout ⊆ A := outBall_subset_of_mem hu
        have hBoutBarA : BoutBar ⊆ A := Finset.sdiff_subset
        have hBinA : Bin ⊆ A := inBall_subset_of_mem hu
        have hBinBarA : BinBar ⊆ A := Finset.sdiff_subset
        have heps'_nn : 0 ≤ eps' G.n lam := eps'_nonneg G.n hlam_pos
        by_cases hfwd : G.degSum Bout ≤ G.degSum Bin
        · by_cases hcase1 : (G.degSum Bout : ℝ) < (1 - eps lam) * (G.degSum A : ℝ)
          · rw [pathCoverAt_case1_fwd chs pos hd hlam_pos hA hge2 hfwd hcase1]
            have hinvBar := pathCoverAt_invariants hG hnn hd hlam_pos chs (pos ++ [0]) BoutBar
              (Finset.Subset.trans hBoutBarA hA)
            have hinvOut := pathCoverAt_invariants hG hnn hd hlam_pos chs (pos ++ [1]) Bout
              (Finset.Subset.trans hBoutA hA)
            have ih_bar := ih BoutBar.card (hcard ▸ card_sdiff_outBall_lt hu hu_lt hd)
              (pos ++ [0]) BoutBar rfl (Finset.Subset.trans hBoutBarA hA)
            have ih_out := ih Bout.card (hcard ▸ card_outBall_lt_of_case1 hlam_pos hu hcase1)
              (pos ++ [1]) Bout rfl (Finset.Subset.trans hBoutA hA)
            have hout_mono : ((∑ v ∈ Finset.range (pathCoverAt G d lam chs (pos ++ [1]) Bout).graph.n,
                (G.induce Bout).outDeg ((pathCoverAt G d lam chs (pos ++ [1]) Bout).proj v) : ℕ) : ℝ) ≤
                ((∑ v ∈ Finset.range (pathCoverAt G d lam chs (pos ++ [1]) Bout).graph.n,
                (G.induce A).outDeg ((pathCoverAt G d lam chs (pos ++ [1]) Bout).proj v) : ℕ) : ℝ) := by
              exact_mod_cast Finset.sum_le_sum fun _ _ => outDeg_induce_mono G hBoutA _
            have hlay := layeredProj_two_m_le_sum_outDeg hBoutBarA
              (RepProj.isValid_induce_mono hinvBar.1 hBoutBarA)
              (RepProj.isValid_induce_mono hinvOut.1 hBoutA)
              hinvBar.2.1 (fun v hv => (hinvBar.2.2 v).2 hv) ih_bar (by linarith)
            have hex := excessBound_case1_step hn hlam hDA1 hDAmax hcase1
              (iOut_spec hnn A u hd heps'_nn) (degSum_sdiff_add G (outBall_subset_of_mem hu))
            linarith
          · rw [pathCoverAt_case2_fwd chs pos hd hA hge2 hfwd hcase1]
            have hTildeA : BoutBar ∩ Bin ⊆ A := Finset.Subset.trans Finset.inter_subset_left hBoutBarA
            have hVmidA : midVertices (ch.parOut A) (ch.parIn A) u Bout Bin ⊆ A :=
              midVertices_subset hG hnn hu hu_lt hd (ch.parOut_spt A hAne hA) (ch.parIn_spt A hAne hA)
            have hinvTilde := pathCoverAt_invariants hG hnn hd hlam_pos chs (pos ++ [0]) (BoutBar ∩ Bin)
              (Finset.Subset.trans hTildeA hA)
            have hinvBar := pathCoverAt_invariants hG hnn hd hlam_pos chs (pos ++ [1]) BinBar
              (Finset.Subset.trans hBinBarA hA)
            have ih_tilde := ih (BoutBar ∩ Bin).card (hcard ▸ card_sdiff_outBall_inter_lt hu hu_lt hd)
              (pos ++ [0]) (BoutBar ∩ Bin) rfl (Finset.Subset.trans hTildeA hA)
            have ih_bar := ih BinBar.card (hcard ▸ card_sdiff_inBall_lt hu hu_lt hd)
              (pos ++ [1]) BinBar rfl (Finset.Subset.trans hBinBarA hA)
            have hbar_mono : ((∑ v ∈ Finset.range (pathCoverAt G d lam chs (pos ++ [1]) BinBar).graph.n,
                (G.induce BinBar).outDeg ((pathCoverAt G d lam chs (pos ++ [1]) BinBar).proj v) : ℕ) : ℝ) ≤
                ((∑ v ∈ Finset.range (pathCoverAt G d lam chs (pos ++ [1]) BinBar).graph.n,
                (G.induce A).outDeg ((pathCoverAt G d lam chs (pos ++ [1]) BinBar).proj v) : ℕ) : ℝ) := by
              exact_mod_cast Finset.sum_le_sum fun _ _ => outDeg_induce_mono G hBinBarA _
            have hlay := layeredProj_three_m_le_sum_outDeg (M := Bout ∩ Bin) hTildeA hVmidA
              (RepProj.isValid_induce_mono hinvTilde.1 hTildeA)
              (RepProj.isValid_induce_mono hinvBar.1 hBinBarA)
              hinvTilde.2.1 (fun v hv => (hinvTilde.2.2 v).2 hv) (fun v hv => (hinvBar.2.2 v).1 hv)
              ih_tilde (by linarith)
              (compactInduce_valid hG (repSet := Bout ∩ Bin) hVmidA (Finset.Subset.trans hVmidA hA))
            have hBout_ge : (1 - eps lam) * (G.degSum A : ℝ) ≤ (G.degSum Bout : ℝ) := by linarith
            have hBin_ge : (1 - eps lam) * (G.degSum A : ℝ) ≤ (G.degSum Bin : ℝ) :=
              le_trans hBout_ge (by exact_mod_cast hfwd)
            have ⟨hBBout, hBBin⟩ := lemma_4_11 hG hnn hn hd hlam hu hBout_ge hBin_ge
            have hTilde_le : (G.degSum (BoutBar ∩ Bin) : ℝ) ≤ 2 * eps lam * (G.degSum A : ℝ) :=
              le_trans (by exact_mod_cast degSum_mono G Finset.inter_subset_left) hBBout
            have hex := excessBound_case2_step hn hlam hDA1 hTilde_le hBBin hBBin
            exact le_trans hlay (add_le_add le_rfl hex)
        · by_cases hcase1 : (G.degSum Bin : ℝ) < (1 - eps lam) * (G.degSum A : ℝ)
          · rw [pathCoverAt_case1_bwd chs pos hd hlam_pos hA hge2 hfwd hcase1]
            have hinvIn := pathCoverAt_invariants hG hnn hd hlam_pos chs (pos ++ [0]) Bin
              (Finset.Subset.trans hBinA hA)
            have hinvBar := pathCoverAt_invariants hG hnn hd hlam_pos chs (pos ++ [1]) BinBar
              (Finset.Subset.trans hBinBarA hA)
            have ih_in := ih Bin.card (hcard ▸ card_inBall_lt_of_case1 hlam_pos hu hcase1)
              (pos ++ [0]) Bin rfl (Finset.Subset.trans hBinA hA)
            have ih_bar := ih BinBar.card (hcard ▸ card_sdiff_inBall_lt hu hu_lt hd)
              (pos ++ [1]) BinBar rfl (Finset.Subset.trans hBinBarA hA)
            have hbar_mono : ((∑ v ∈ Finset.range (pathCoverAt G d lam chs (pos ++ [1]) BinBar).graph.n,
                (G.induce BinBar).outDeg ((pathCoverAt G d lam chs (pos ++ [1]) BinBar).proj v) : ℕ) : ℝ) ≤
                ((∑ v ∈ Finset.range (pathCoverAt G d lam chs (pos ++ [1]) BinBar).graph.n,
                (G.induce A).outDeg ((pathCoverAt G d lam chs (pos ++ [1]) BinBar).proj v) : ℕ) : ℝ) := by
              exact_mod_cast Finset.sum_le_sum fun _ _ => outDeg_induce_mono G hBinBarA _
            have hlay := layeredProj_two_m_le_sum_outDeg hBinA
              (RepProj.isValid_induce_mono hinvIn.1 hBinA)
              (RepProj.isValid_induce_mono hinvBar.1 hBinBarA)
              hinvIn.2.1 (fun v hv => (hinvIn.2.2 v).2 hv) ih_in (by linarith)
            have hex := excessBound_case1_step hn hlam hDA1 hDAmax hcase1
              (iIn_spec hG hnn A u hd heps'_nn) (degSum_sdiff_add G (inBall_subset_of_mem hu))
            linarith
          · rw [pathCoverAt_case2_bwd chs pos hd hA hge2 hfwd hcase1]
            have hTildeA : Bout ∩ BinBar ⊆ A := Finset.Subset.trans Finset.inter_subset_left hBoutA
            have hVmidA : midVertices (ch.parOut A) (ch.parIn A) u Bout Bin ⊆ A :=
              midVertices_subset hG hnn hu hu_lt hd (ch.parOut_spt A hAne hA) (ch.parIn_spt A hAne hA)
            have hinvBar := pathCoverAt_invariants hG hnn hd hlam_pos chs (pos ++ [0]) BoutBar
              (Finset.Subset.trans hBoutBarA hA)
            have hinvTilde := pathCoverAt_invariants hG hnn hd hlam_pos chs (pos ++ [1]) (Bout ∩ BinBar)
              (Finset.Subset.trans hTildeA hA)
            have ih_bar := ih BoutBar.card (hcard ▸ card_sdiff_outBall_lt hu hu_lt hd)
              (pos ++ [0]) BoutBar rfl (Finset.Subset.trans hBoutBarA hA)
            have ih_tilde := ih (Bout ∩ BinBar).card (hcard ▸ card_inter_sdiff_inBall_lt hu hu_lt hd)
              (pos ++ [1]) (Bout ∩ BinBar) rfl (Finset.Subset.trans hTildeA hA)
            have htilde_mono : ((∑ v ∈ Finset.range (pathCoverAt G d lam chs (pos ++ [1]) (Bout ∩ BinBar)).graph.n,
                (G.induce (Bout ∩ BinBar)).outDeg ((pathCoverAt G d lam chs (pos ++ [1]) (Bout ∩ BinBar)).proj v) : ℕ) : ℝ) ≤
                ((∑ v ∈ Finset.range (pathCoverAt G d lam chs (pos ++ [1]) (Bout ∩ BinBar)).graph.n,
                (G.induce A).outDeg ((pathCoverAt G d lam chs (pos ++ [1]) (Bout ∩ BinBar)).proj v) : ℕ) : ℝ) := by
              exact_mod_cast Finset.sum_le_sum fun _ _ => outDeg_induce_mono G hTildeA _
            have hHmidV : (midGraph G (ch.parOut A) (ch.parIn A) u Bout Bin).IsValid (G.induce A) :=
              compactInduce_valid hG hVmidA (Finset.Subset.trans hVmidA hA)
            have hInnerV : (layeredProj (G.induce A)
                [midGraph G (ch.parOut A) (ch.parIn A) u Bout Bin,
                 pathCoverAt G d lam chs (pos ++ [1]) (Bout ∩ BinBar)]).IsValid (G.induce A) := by
              refine layeredProj_valid (hG.induce A) fun P hP => ?_
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
              rcases hP with rfl | rfl
              · exact hHmidV
              · exact RepProj.isValid_induce_mono hinvTilde.1 hTildeA
            have hInnerM := layeredProj_mid_two_m_le_sum_outDeg (G := G) (A := A)
              (M := Bout ∩ Bin) (W := BinBar) hVmidA
              (RepProj.isValid_induce_mono hinvTilde.1 hTildeA)
              (fun v hv => Finset.inter_subset_right ((hinvTilde.2.2 v).1 hv))
              (by linarith) hHmidV
            have hOuterM := layeredProj_two_m_le_sum_outDeg hBoutBarA
              (RepProj.isValid_induce_mono hinvBar.1 hBoutBarA) hInnerV
              hinvBar.2.1 (fun v hv => (hinvBar.2.2 v).2 hv) ih_bar hInnerM
            have hBin_ge : (1 - eps lam) * (G.degSum A : ℝ) ≤ (G.degSum Bin : ℝ) := by linarith
            have hBout_ge : (1 - eps lam) * (G.degSum A : ℝ) ≤ (G.degSum Bout : ℝ) :=
              le_trans hBin_ge (by exact_mod_cast (by omega : G.degSum Bin ≤ G.degSum Bout))
            have ⟨hBBout, hBBin⟩ := lemma_4_11 hG hnn hn hd hlam hu hBout_ge hBin_ge
            have hTilde_le : (G.degSum (Bout ∩ BinBar) : ℝ) ≤ 2 * eps lam * (G.degSum A : ℝ) :=
              le_trans (by exact_mod_cast degSum_mono G Finset.inter_subset_right) hBBin
            have hex := excessBound_case2_step hn hlam hDA1 hBBout hTilde_le hBBin
            linarith

/-- **Refined Lemma 4.9 (out-degree + excess).**
Constant-choice special case of `pathCoverAt_m_le_sum_outDeg_add`. -/
theorem pathCover_m_le_sum_outDeg_add {G : Graph} (hG : G.IsValid) (hnn : G.IsNonneg) {d lam : ℝ}
    (hd : 0 ≤ d) (hlam_pos : 0 < lam)
    (hlam : 10000 * (Real.logb 2 (G.n : ℝ)) ^ 4 ≤ lam) (ch : PathCoverChoices G d lam) :
    ∀ A : Finset ℕ, A ⊆ Finset.range G.n →
      ((pathCover G d lam ch A).graph.m : ℝ) ≤
        ((∑ v ∈ Finset.range (pathCover G d lam ch A).graph.n,
            (G.induce A).outDeg ((pathCover G d lam ch A).proj v) : ℕ) : ℝ) +
          excessBound lam (G.degSum A) :=
  fun A hA => pathCoverAt_m_le_sum_outDeg_add hG hnn hd hlam_pos hlam (fun _ => ch) [] A hA

/-- **Multiplicity bridge**: if every vertex `u ∈ A` has a representative in a valid projection
`P`, then the excess out-degree sum over `A` is bounded by the excess total-degree sum over `A`. -/
theorem sum_outDeg_add_degSum_le {G : Graph} {P : RepProj} {A : Finset ℕ}
    (hP : P.IsValid G) (hrep : ∀ u ∈ A, (P.rep u).isSome) :
    (∑ v ∈ Finset.range P.graph.n, G.outDeg (P.proj v)) + G.degSum A ≤
      (∑ v ∈ Finset.range P.graph.n, G.deg (P.proj v)) + ∑ u ∈ A, G.outDeg u := by
  have hrep_spec : ∀ u ∈ A, P.repFun u < P.graph.n ∧ P.proj (P.repFun u) = u :=
    RepProj.hasReps_of_isValid hP hrep
  set R := A.image P.repFun
  have hRsub : R ⊆ Finset.range P.graph.n := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hx
    exact Finset.mem_range.2 (hrep_spec u hu).1
  have hinj : Set.InjOn P.repFun (A : Set ℕ) := by
    intro u hu v hv heq
    rw [← (hrep_spec u hu).2, ← (hrep_spec v hv).2, heq]
  have hRout : ∑ x ∈ R, G.outDeg (P.proj x) = ∑ u ∈ A, G.outDeg u := by
    rw [Finset.sum_image hinj]
    exact Finset.sum_congr rfl fun u hu => by rw [(hrep_spec u hu).2]
  have hRdeg : ∑ x ∈ R, G.deg (P.proj x) = G.degSum A := by
    rw [Finset.sum_image hinj]
    exact Finset.sum_congr rfl fun u hu => by rw [(hrep_spec u hu).2]
  have hsplit_out := Finset.sum_sdiff (f := fun x => G.outDeg (P.proj x)) hRsub
  have hsplit_deg := Finset.sum_sdiff (f := fun x => G.deg (P.proj x)) hRsub
  have hrest : ∑ x ∈ Finset.range P.graph.n \ R, G.outDeg (P.proj x) ≤
      ∑ x ∈ Finset.range P.graph.n \ R, G.deg (P.proj x) :=
    Finset.sum_le_sum fun x _ => Nat.le_add_right _ _
  omega

end

end NegSSSP.PathCover
