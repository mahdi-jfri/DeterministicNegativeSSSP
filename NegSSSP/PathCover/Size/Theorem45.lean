module

public import NegSSSP.PathCover.Correct
public import NegSSSP.PathCover.Size.OutDeg
public import NegSSSP.PathCover.Size.Work
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Theorem 4.5: Full correctness, size, and work bounds for `PathCover`

This file combines Section 4.3 correctness (`theorem_4_5_correct_at` in
`NegSSSP/PathCover/Correct.lean`) with the Section 4.4 size and work bounds
(`lemma_4_10_sharp_at`, `pathCoverAt_m_le_sum_outDeg_add`, `sum_outDeg_add_degSum_le`,
`lemma_4_10_work_at`) to prove **Theorem 4.5** (`thm:pathcover`, Section 4.1 of
arXiv:2511.08551v1), achieving the paper's constant `100` in the edge bound and in the
corrected `2m` degree-sum bound.

Departure from the paper:
1. **Degree-sum "moreover" bound** (`corrections/paper.md`, entry 2):
   Since `deg_G(v) = outDeg_G(v) + inDeg_G(v)` satisfies `∑_{v ∈ V} deg_G(v) = 2 m`, the paper's
   "moreover" bound `∑_{v ∈ V(G')} deg_G(π(v)) ≤ (1 + 100 log² n / √λ) · m` is false as stated
   (already on a single edge `0 → 1` with `n = 2`, `m = 1`, `λ = 40000`, where the left side is at
   least `2` and the right side is `1.5`). Replacing `m` by `2m` gives a true bound with constant
   `27 ≤ 100`:
   `∑_{v ∈ V(G')} deg_G(π(v)) ≤ (1 + 27 log₂²(n + 2) / √λ) · 2m ≤ (1 + 100 log₂²(n + 2) / √λ) · 2m`.
2. **Edge-bound derivation** (`corrections/paper.md`, entry 5):
   Combining Lemma 4.9 directly with Lemma 4.10's stated factor `9` yields
   `(1 + 81 log₂(2m) log₂ n / √λ) · 2m` edges rather than `(1 + 100 log² n / √λ) · m`. Using the
   sharper factor-`1` Lemma 4.10 (`lemma_4_10_sharp_at`), out-degree charging
   (`pathCoverAt_m_le_sum_outDeg_add`), and the multiplicity bridge (`sum_outDeg_add_degSum_le`)
   proves the paper's stated constant `100` (in fact `78 ≤ 100`) under `λ ≥ 10000 log₂⁴(n + 2)`:
   `|E(G')| ≤ (1 + 78 log₂²(n + 2) / √λ) · m ≤ (1 + 100 log₂²(n + 2) / √λ) · m`.
3. **Work count and running-time `log n` factor** (`corrections/paper.md`, entries 6
   and 1): the incremental work count `pathCoverWork` satisfies
   `pathCoverWork ≤ 78 √λ · m log₂(n + 2)` edge accesses; a binary-heap implementation pays
   `O(log n)` per heap step on top of this count, giving `O(√λ · m log² n)` time (one `log n`
   factor above the `O(√λ · m log n)` stated in Theorem 4.5, matching lines 386 and 416 of the
   paper's own proof of Lemma 4.10).

Main results:
* `theorem_4_5_size_sharp_at` / `theorem_4_5_size_sharp`: sharp edge bound (`78`), degree-sum
  bound (`27` times `2m`), and work count bound (`78 √λ · m log₂(n + 2)`).
* `theorem_4_5_size_at` / `theorem_4_5_size`: size and work bounds with the paper's constant `100`.
* `theorem_4_5_at` / `theorem_4_5`: full Theorem 4.5 with the paper's constant `100` in both
  `|E(G')| ≤ (1 + 100 log₂²(n + 2) / √λ) · m` and
  `∑_{v ∈ V(G')} deg_G(π(v)) ≤ (1 + 100 log₂²(n + 2) / √λ) · 2m`.
-/

namespace NegSSSP.PathCover

open NegSSSP.Graph

public section

/-- `10000 * (log₂(n + 2))^4 ≤ lam` implies `10000 ≤ lam` and `10000 * (log₂ n)^4 ≤ lam`. -/
theorem slack_n_of_add_two (n : ℕ) {lam : ℝ}
    (hlam : 10000 * (Real.logb 2 ((n : ℝ) + 2)) ^ 4 ≤ lam) :
    (10000 : ℝ) ≤ lam ∧ 10000 * (Real.logb 2 (n : ℝ)) ^ 4 ≤ lam := by
  have hlog2_ge1 : (1 : ℝ) ≤ Real.logb 2 ((n : ℝ) + 2) := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have h10000 : (10000 : ℝ) ≤ lam := by
    have hpow : (1 : ℝ) ≤ (Real.logb 2 ((n : ℝ) + 2)) ^ 4 := one_le_pow₀ hlog2_ge1
    linarith
  refine ⟨h10000, ?_⟩
  by_cases hn0 : n = 0
  · subst hn0; simp; linarith
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
    have hlog_nn : 0 ≤ Real.logb 2 (n : ℝ) := Real.logb_nonneg (by norm_num) hn_ge1
    have hlog_le : Real.logb 2 (n : ℝ) ≤ Real.logb 2 ((n : ℝ) + 2) :=
      Real.logb_le_logb_of_le (by norm_num) hn_pos (by linarith)
    have hpow_le : (Real.logb 2 (n : ℝ)) ^ 4 ≤ (Real.logb 2 ((n : ℝ) + 2)) ^ 4 :=
      pow_le_pow_left₀ hlog_nn hlog_le 4
    linarith

/-- **Theorem 4.5 (sharp size and work bounds, per-call choices).**
For every valid nonnegative graph `G`, `0 ≤ d`, `lam ≥ 10000 · (log₂(G.n + 2))^4`, any choice
family `chs : List ℕ → PathCoverChoices G d lam`, and any position `pos : List ℕ`, letting
`P = pathCoverAt G d lam chs pos (Finset.range G.n)`:
1. `|E(P)| ≤ (1 + 78 · log₂²(G.n + 2) / √lam) · G.m`,
2. `∑_{v ∈ V(P)} deg_G(π(v)) ≤ (1 + 27 · log₂²(G.n + 2) / √lam) · (2 · G.m)`,
3. `pathCoverWorkAt G d lam chs pos (Finset.range G.n) ≤ 78 · √lam · G.m · log₂(G.n + 2)`. -/
theorem theorem_4_5_size_sharp_at {G : Graph} (hG : G.IsValid) (hnn : G.IsNonneg) {d lam : ℝ}
    (hd : 0 ≤ d) (hlam : 10000 * (Real.logb 2 ((G.n : ℝ) + 2)) ^ 4 ≤ lam)
    (chs : List ℕ → PathCoverChoices G d lam) (pos : List ℕ) :
    let P := pathCoverAt G d lam chs pos (Finset.range G.n)
    (P.graph.m : ℝ) ≤
        (1 + 78 * (Real.logb 2 ((G.n : ℝ) + 2)) ^ 2 / Real.sqrt lam) * (G.m : ℝ) ∧
      ((∑ v ∈ Finset.range P.graph.n, G.deg (P.proj v) : ℕ) : ℝ) ≤
        (1 + 27 * (Real.logb 2 ((G.n : ℝ) + 2)) ^ 2 / Real.sqrt lam) * (2 * (G.m : ℝ)) ∧
      (pathCoverWorkAt G d lam chs pos (Finset.range G.n) : ℝ) ≤
        78 * Real.sqrt lam * (G.m : ℝ) * Real.logb 2 ((G.n : ℝ) + 2) := by
  intro P
  have ⟨h10000, hlam_n⟩ := slack_n_of_add_two G.n hlam
  have hlam_pos : 0 < lam := by linarith
  have hlam1 : 1 ≤ lam := by linarith
  have hsqrt_pos : 0 < Real.sqrt lam := Real.sqrt_pos.2 hlam_pos
  have hlog2_ge1 : (1 : ℝ) ≤ Real.logb 2 ((G.n : ℝ) + 2) := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) G.n])
  have hdegV : G.degSum (Finset.range G.n) = 2 * G.m := hG.degSum_range
  -- Part 3: work count bound.
  have hwork : (pathCoverWorkAt G d lam chs pos (Finset.range G.n) : ℝ) ≤
      78 * Real.sqrt lam * (G.m : ℝ) * Real.logb 2 ((G.n : ℝ) + 2) := by
    have hw := lemma_4_10_work_at hG hnn hd hlam1 hlam_n chs pos (Finset.Subset.refl _)
    rw [hdegV] at hw
    have h2m_le : (2 * (G.m : ℝ) + 2) ≤ ((G.n : ℝ) + 2) ^ 3 := by
      have hm_le : (G.m : ℝ) ≤ (G.n : ℝ) ^ 2 := by exact_mod_cast m_le_n_sq hG
      have hn_nn : (0 : ℝ) ≤ (G.n : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hlog_le : Real.logb 2 (2 * (G.m : ℝ) + 2) ≤ 3 * Real.logb 2 ((G.n : ℝ) + 2) := by
      have hpos : (0 : ℝ) < 2 * (G.m : ℝ) + 2 := by positivity
      have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos h2m_le
      rw [Real.logb_pow] at h1
      simpa using h1
    have heps_div : ∀ x : ℝ, x / eps lam = x * Real.sqrt lam := by
      intro x; unfold eps; field_simp [ne_of_gt hsqrt_pos]
    rw [heps_div] at hw
    push_cast at hw
    have hm_nn : (0 : ℝ) ≤ (G.m : ℝ) := Nat.cast_nonneg _
    have hstep : 13 * Real.logb 2 (2 * (G.m : ℝ) + 2) * (2 * (G.m : ℝ)) * Real.sqrt lam ≤
        13 * (3 * Real.logb 2 ((G.n : ℝ) + 2)) * (2 * (G.m : ℝ)) * Real.sqrt lam := by
      have h1 : 13 * Real.logb 2 (2 * (G.m : ℝ) + 2) ≤
          13 * (3 * Real.logb 2 ((G.n : ℝ) + 2)) := by linarith
      have h2 : 0 ≤ (2 * (G.m : ℝ)) * Real.sqrt lam := by positivity
      have h3 := mul_le_mul_of_nonneg_right h1 h2
      linarith
    linarith
  -- Parts 1 and 2: split on `G.m = 0` and `G.n < 2` vs `1 ≤ G.m` and `2 ≤ G.n`.
  by_cases hm0 : G.m = 0
  · have hdeg0 : G.degSum (Finset.range G.n) = 0 := by omega
    have hPm0 := pathCoverAt_m_eq_zero_of_degSum_eq_zero hG hnn hd hlam_pos chs pos
      (Finset.Subset.refl _) hdeg0
    have hPdeg0 := pathCoverAt_sum_deg_eq_zero_of_degSum_eq_zero hG hnn hd hlam_pos chs pos
      (Finset.Subset.refl _) hdeg0
    exact ⟨by simp [P, hPm0, hm0], by simp [P, hPdeg0, hm0], hwork⟩
  · have hm1 : 1 ≤ G.m := Nat.pos_of_ne_zero hm0
    by_cases hn2 : 2 ≤ G.n
    · have hlogn_le : Real.logb 2 (G.n : ℝ) ≤ Real.logb 2 ((G.n : ℝ) + 2) :=
        Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast (by omega : 0 < G.n)) (by linarith)
      have hDmax : 2 * G.m ≤ 2 * G.n ^ 2 := Nat.mul_le_mul_left 2 (m_le_n_sq hG)
      have hlog2m := logb_le_three_logb hn2 (by omega : 1 ≤ 2 * G.m) hDmax
      have h10 := lemma_4_10_sharp_at hG hnn hd hlam_pos hlam_n chs pos (Finset.range G.n)
        (Finset.Subset.refl _)
      rw [hdegV] at h10
      have hratio_bd : Real.logb 2 ((2 * G.m : ℕ) : ℝ) * (eps' G.n lam / eps lam) ≤
          27 * (Real.logb 2 ((G.n : ℝ) + 2)) ^ 2 / Real.sqrt lam := by
        rw [eps'_div_eps G.n hlam_pos]
        have hprod := clog_mul_logb_le_three_add_two hn2 (by omega : 1 ≤ 2 * G.m) hDmax
        have hrew : Real.logb 2 ((2 * G.m : ℕ) : ℝ) *
              (9 * (Nat.clog 2 G.n : ℝ) / Real.sqrt lam) =
            9 * ((Nat.clog 2 G.n : ℝ) * Real.logb 2 ((2 * G.m : ℕ) : ℝ)) / Real.sqrt lam := by
          ring
        rw [hrew]
        refine div_le_div_of_nonneg_right ?_ (le_of_lt hsqrt_pos)
        linarith
      -- Part 2: degree-sum bound.
      have hdeg_bd : ((∑ v ∈ Finset.range P.graph.n, G.deg (P.proj v) : ℕ) : ℝ) ≤
          (1 + 27 * (Real.logb 2 ((G.n : ℝ) + 2)) ^ 2 / Real.sqrt lam) * (2 * (G.m : ℝ)) := by
        have h2m_nn : (0 : ℝ) ≤ ((2 * G.m : ℕ) : ℝ) := Nat.cast_nonneg _
        have hstep := mul_le_mul_of_nonneg_right (by linarith : 1 + Real.logb 2 ((2 * G.m : ℕ) : ℝ) *
          (eps' G.n lam / eps lam) ≤ 1 + 27 * (Real.logb 2 ((G.n : ℝ) + 2)) ^ 2 / Real.sqrt lam) h2m_nn
        have hcast : ((2 * G.m : ℕ) : ℝ) = 2 * (G.m : ℝ) := by push_cast; ring
        rw [hcast] at hstep h10
        exact le_trans h10 hstep
      -- Part 1: edge bound via `pathCoverAt_m_le_sum_outDeg_add` + `sum_outDeg_add_degSum_le`.
      have hedge_bd : (P.graph.m : ℝ) ≤
          (1 + 78 * (Real.logb 2 ((G.n : ℝ) + 2)) ^ 2 / Real.sqrt lam) * (G.m : ℝ) := by
        have hout := pathCoverAt_m_le_sum_outDeg_add hG hnn hd hlam_pos hlam_n chs pos
          (Finset.range G.n) (Finset.Subset.refl _)
        have hind_le : ((∑ v ∈ Finset.range P.graph.n, (G.induce (Finset.range G.n)).outDeg (P.proj v) : ℕ) : ℝ) ≤
            ((∑ v ∈ Finset.range P.graph.n, G.outDeg (P.proj v) : ℕ) : ℝ) := by
          exact_mod_cast Finset.sum_le_sum fun _ _ => outDeg_induce_le G (Finset.range G.n) _
        have hinv := pathCoverAt_invariants hG hnn hd hlam_pos chs pos (Finset.range G.n)
          (Finset.Subset.refl _)
        have hbridge : ((∑ v ∈ Finset.range P.graph.n, G.outDeg (P.proj v) : ℕ) : ℝ) +
            (2 * (G.m : ℝ)) ≤
            ((∑ v ∈ Finset.range P.graph.n, G.deg (P.proj v) : ℕ) : ℝ) + (G.m : ℝ) := by
          have hb := sum_outDeg_add_degSum_le (RepProj.isValid_of_induce hinv.1)
            (fun u hu => (hinv.2.2 u).2 hu)
          rw [hG.degSum_range, hG.sum_outDeg_eq_m] at hb
          exact_mod_cast hb
        have hex_bd : excessBound lam (G.degSum (Finset.range G.n)) ≤
            24 * (Real.logb 2 ((G.n : ℝ) + 2)) ^ 2 / Real.sqrt lam * (G.m : ℝ) := by
          rw [hdegV]
          have h2m_ne : 2 * G.m ≠ 0 := by omega
          simp only [excessBound, h2m_ne, ↓reduceIte]
          unfold eps
          have hlog_sq : Real.logb 2 ((2 * G.m : ℕ) : ℝ) + 1 ≤ 4 * (Real.logb 2 ((G.n : ℝ) + 2)) ^ 2 := by
            have h1 : Real.logb 2 ((2 * G.m : ℕ) : ℝ) + 1 ≤ 4 * Real.logb 2 ((G.n : ℝ) + 2) := by
              linarith [hlog2m.2]
            have h2 : Real.logb 2 ((G.n : ℝ) + 2) ≤ (Real.logb 2 ((G.n : ℝ) + 2)) ^ 2 := by
              nlinarith
            linarith
          have hrew1 : 3 * (Real.logb 2 ((2 * G.m : ℕ) : ℝ) + 1) * (1 / Real.sqrt lam) * ((2 * G.m : ℕ) : ℝ) =
              6 * (Real.logb 2 ((2 * G.m : ℕ) : ℝ) + 1) / Real.sqrt lam * (G.m : ℝ) := by
            push_cast; ring
          rw [hrew1]
          have hfrac : 6 * (Real.logb 2 ((2 * G.m : ℕ) : ℝ) + 1) / Real.sqrt lam ≤
              24 * (Real.logb 2 ((G.n : ℝ) + 2)) ^ 2 / Real.sqrt lam :=
            div_le_div_of_nonneg_right (by linarith) (le_of_lt hsqrt_pos)
          exact mul_le_mul_of_nonneg_right hfrac (Nat.cast_nonneg _)
        change (P.graph.m : ℝ) ≤
            ((∑ v ∈ Finset.range P.graph.n, (G.induce (Finset.range G.n)).outDeg (P.proj v) : ℕ) : ℝ) +
            excessBound lam (G.degSum (Finset.range G.n)) at hout
        have hrew : (1 + 27 * (Real.logb 2 ((G.n : ℝ) + 2)) ^ 2 / Real.sqrt lam) * (2 * (G.m : ℝ)) -
            (G.m : ℝ) + 24 * (Real.logb 2 ((G.n : ℝ) + 2)) ^ 2 / Real.sqrt lam * (G.m : ℝ) =
            (1 + 78 * (Real.logb 2 ((G.n : ℝ) + 2)) ^ 2 / Real.sqrt lam) * (G.m : ℝ) := by ring
        linarith
      exact ⟨hedge_bd, hdeg_bd, hwork⟩
    · -- `G.n ≤ 1`: base case `|Finset.range G.n| ≤ 1`, zero blowup.
      have hcard : (Finset.range G.n).card ≤ 1 := by rw [Finset.card_range]; omega
      have h01 : G.n = 0 ∨ G.n = 1 := by omega
      rcases h01 with hn0 | hn1
      · have hm_le := m_le_n_sq hG; rw [hn0] at hm_le; omega
      · have hcard1 : (Finset.range G.n).card = 1 := by rw [Finset.card_range, hn1]
        have hP_eq : P = compactInduce G (Finset.range G.n) (Finset.range G.n) :=
          pathCoverAt_card_one G d lam chs pos hcard1
        have hPm : P.graph.m = G.m := by
          rw [hP_eq, compactInduce_m_eq_sum_outDeg, induce_range_eq hG, hG.sum_outDeg_eq_m]
        have hPdeg : ∑ v ∈ Finset.range P.graph.n, G.deg (P.proj v) = 2 * G.m := by
          rw [hP_eq, compactInduce_sum_proj]
          exact hG.sum_deg_eq_two_mul_m
        have h78_nn : 0 ≤ 78 * (Real.logb 2 ((G.n : ℝ) + 2)) ^ 2 / Real.sqrt lam := by positivity
        have h27_nn : 0 ≤ 27 * (Real.logb 2 ((G.n : ℝ) + 2)) ^ 2 / Real.sqrt lam := by positivity
        have hm_nn : (0 : ℝ) ≤ (G.m : ℝ) := Nat.cast_nonneg _
        refine ⟨?_, ?_, hwork⟩
        · rw [hPm]; nlinarith
        · rw [hPdeg]; push_cast; nlinarith

/-- **Theorem 4.5 (sharp size and work bounds).** Constant-choice special case of
`theorem_4_5_size_sharp_at`. -/
theorem theorem_4_5_size_sharp {G : Graph} (hG : G.IsValid) (hnn : G.IsNonneg) {d lam : ℝ}
    (hd : 0 ≤ d) (hlam : 10000 * (Real.logb 2 ((G.n : ℝ) + 2)) ^ 4 ≤ lam)
    (ch : PathCoverChoices G d lam) :
    let P := pathCover G d lam ch (Finset.range G.n)
    (P.graph.m : ℝ) ≤
        (1 + 78 * (Real.logb 2 ((G.n : ℝ) + 2)) ^ 2 / Real.sqrt lam) * (G.m : ℝ) ∧
      ((∑ v ∈ Finset.range P.graph.n, G.deg (P.proj v) : ℕ) : ℝ) ≤
        (1 + 27 * (Real.logb 2 ((G.n : ℝ) + 2)) ^ 2 / Real.sqrt lam) * (2 * (G.m : ℝ)) ∧
      (pathCoverWork G d lam ch (Finset.range G.n) : ℝ) ≤
        78 * Real.sqrt lam * (G.m : ℝ) * Real.logb 2 ((G.n : ℝ) + 2) :=
  theorem_4_5_size_sharp_at hG hnn hd hlam (fun _ => ch) []

/-- Helper weakening a `(1 + c₁ * log₂²(n + 2) / √lam) * M` bound to `c₂ ≥ c₁`. -/
private theorem weaken_pc_bound {n : ℕ} {lam c₁ c₂ M x : ℝ} (hlam : 0 < lam) (hc : c₁ ≤ c₂)
    (hM : 0 ≤ M)
    (hx : x ≤ (1 + c₁ * (Real.logb 2 ((n : ℝ) + 2)) ^ 2 / Real.sqrt lam) * M) :
    x ≤ (1 + c₂ * (Real.logb 2 ((n : ℝ) + 2)) ^ 2 / Real.sqrt lam) * M := by
  have hsqrt_pos : 0 < Real.sqrt lam := Real.sqrt_pos.2 hlam
  have hterm_nn : 0 ≤ (Real.logb 2 ((n : ℝ) + 2)) ^ 2 / Real.sqrt lam := by positivity
  have hdiff : (c₂ - c₁) * ((Real.logb 2 ((n : ℝ) + 2)) ^ 2 / Real.sqrt lam) * M ≥ 0 :=
    mul_nonneg (mul_nonneg (by linarith) hterm_nn) hM
  have hrew : (1 + c₂ * (Real.logb 2 ((n : ℝ) + 2)) ^ 2 / Real.sqrt lam) * M -
      (1 + c₁ * (Real.logb 2 ((n : ℝ) + 2)) ^ 2 / Real.sqrt lam) * M =
      (c₂ - c₁) * ((Real.logb 2 ((n : ℝ) + 2)) ^ 2 / Real.sqrt lam) * M := by ring
  linarith

/-- **Theorem 4.5 (size and work bounds, per-call choices, paper constant `100`).**
Corollary of `theorem_4_5_size_sharp_at`. -/
theorem theorem_4_5_size_at {G : Graph} (hG : G.IsValid) (hnn : G.IsNonneg) {d lam : ℝ}
    (hd : 0 ≤ d) (hlam : 10000 * (Real.logb 2 ((G.n : ℝ) + 2)) ^ 4 ≤ lam)
    (chs : List ℕ → PathCoverChoices G d lam) (pos : List ℕ) :
    let P := pathCoverAt G d lam chs pos (Finset.range G.n)
    (P.graph.m : ℝ) ≤
        (1 + 100 * (Real.logb 2 ((G.n : ℝ) + 2)) ^ 2 / Real.sqrt lam) * (G.m : ℝ) ∧
      ((∑ v ∈ Finset.range P.graph.n, G.deg (P.proj v) : ℕ) : ℝ) ≤
        (1 + 100 * (Real.logb 2 ((G.n : ℝ) + 2)) ^ 2 / Real.sqrt lam) * (2 * (G.m : ℝ)) ∧
      (pathCoverWorkAt G d lam chs pos (Finset.range G.n) : ℝ) ≤
        78 * Real.sqrt lam * (G.m : ℝ) * Real.logb 2 ((G.n : ℝ) + 2) := by
  have ⟨h10000, _⟩ := slack_n_of_add_two G.n hlam
  have hlam_pos : 0 < lam := by linarith
  have ⟨hedge, hdeg, hwork⟩ := theorem_4_5_size_sharp_at hG hnn hd hlam chs pos
  exact ⟨weaken_pc_bound hlam_pos (by norm_num) (Nat.cast_nonneg _) hedge,
    weaken_pc_bound hlam_pos (by norm_num) (by positivity) hdeg,
    hwork⟩

/-- **Theorem 4.5 (size and work bounds, paper constant `100`).** Constant-choice special case of
`theorem_4_5_size_at`. -/
theorem theorem_4_5_size {G : Graph} (hG : G.IsValid) (hnn : G.IsNonneg) {d lam : ℝ}
    (hd : 0 ≤ d) (hlam : 10000 * (Real.logb 2 ((G.n : ℝ) + 2)) ^ 4 ≤ lam)
    (ch : PathCoverChoices G d lam) :
    let P := pathCover G d lam ch (Finset.range G.n)
    (P.graph.m : ℝ) ≤
        (1 + 100 * (Real.logb 2 ((G.n : ℝ) + 2)) ^ 2 / Real.sqrt lam) * (G.m : ℝ) ∧
      ((∑ v ∈ Finset.range P.graph.n, G.deg (P.proj v) : ℕ) : ℝ) ≤
        (1 + 100 * (Real.logb 2 ((G.n : ℝ) + 2)) ^ 2 / Real.sqrt lam) * (2 * (G.m : ℝ)) ∧
      (pathCoverWork G d lam ch (Finset.range G.n) : ℝ) ≤
        78 * Real.sqrt lam * (G.m : ℝ) * Real.logb 2 ((G.n : ℝ) + 2) :=
  theorem_4_5_size_at hG hnn hd hlam (fun _ => ch) []

/-- **Theorem 4.5** (`thm:pathcover`, Section 4.1, per-call choices, paper constant `100`).
Given a valid nonnegative graph `G`, `0 ≤ d`, `lam ≥ 10000 · log₂⁴(G.n + 2)`, any choice family
`chs : List ℕ → PathCoverChoices G d lam`, and any position `pos : List ℕ`,
`P = pathCoverAt G d lam chs pos (Finset.range G.n)` satisfies:
1. `P.graph.IsValid` (valid graph),
2. `G.IsRepPathCover P.graph P.proj P.repFun d lam`,
3. `|E(P)| ≤ (1 + 100 · log₂²(G.n + 2) / √lam) · G.m`,
4. `∑_{v ∈ V(P)} deg_G(π(v)) ≤ (1 + 100 · log₂²(G.n + 2) / √lam) · (2 · G.m)`,
5. `pathCoverWorkAt G d lam chs pos (Finset.range G.n) ≤ 78 · √lam · G.m · log₂(G.n + 2)`. -/
theorem theorem_4_5_at {G : Graph} (hG : G.IsValid) (hnn : G.IsNonneg) {d lam : ℝ}
    (hd : 0 ≤ d) (hlam : 10000 * (Real.logb 2 ((G.n : ℝ) + 2)) ^ 4 ≤ lam)
    (chs : List ℕ → PathCoverChoices G d lam) (pos : List ℕ) :
    let P := pathCoverAt G d lam chs pos (Finset.range G.n)
    P.graph.IsValid ∧
      G.IsRepPathCover P.graph P.proj P.repFun d lam ∧
      (P.graph.m : ℝ) ≤
        (1 + 100 * (Real.logb 2 ((G.n : ℝ) + 2)) ^ 2 / Real.sqrt lam) * (G.m : ℝ) ∧
      ((∑ v ∈ Finset.range P.graph.n, G.deg (P.proj v) : ℕ) : ℝ) ≤
        (1 + 100 * (Real.logb 2 ((G.n : ℝ) + 2)) ^ 2 / Real.sqrt lam) * (2 * (G.m : ℝ)) ∧
      (pathCoverWorkAt G d lam chs pos (Finset.range G.n) : ℝ) ≤
        78 * Real.sqrt lam * (G.m : ℝ) * Real.logb 2 ((G.n : ℝ) + 2) := by
  intro P
  have ⟨_, hlam_n⟩ := slack_n_of_add_two G.n hlam
  have ⟨hval, hcov⟩ := theorem_4_5_correct_at hG hnn hd hlam_n chs pos
  have ⟨hedge, hdeg, hwork⟩ := theorem_4_5_size_at hG hnn hd hlam chs pos
  exact ⟨hval, hcov, hedge, hdeg, hwork⟩

/-- **Theorem 4.5** (`thm:pathcover`, Section 4.1, paper constant `100`).
Constant-choice special case of `theorem_4_5_at`. -/
theorem theorem_4_5 {G : Graph} (hG : G.IsValid) (hnn : G.IsNonneg) {d lam : ℝ}
    (hd : 0 ≤ d) (hlam : 10000 * (Real.logb 2 ((G.n : ℝ) + 2)) ^ 4 ≤ lam)
    (ch : PathCoverChoices G d lam) :
    let P := pathCover G d lam ch (Finset.range G.n)
    P.graph.IsValid ∧
      G.IsRepPathCover P.graph P.proj P.repFun d lam ∧
      (P.graph.m : ℝ) ≤
        (1 + 100 * (Real.logb 2 ((G.n : ℝ) + 2)) ^ 2 / Real.sqrt lam) * (G.m : ℝ) ∧
      ((∑ v ∈ Finset.range P.graph.n, G.deg (P.proj v) : ℕ) : ℝ) ≤
        (1 + 100 * (Real.logb 2 ((G.n : ℝ) + 2)) ^ 2 / Real.sqrt lam) * (2 * (G.m : ℝ)) ∧
      (pathCoverWork G d lam ch (Finset.range G.n) : ℝ) ≤
        78 * Real.sqrt lam * (G.m : ℝ) * Real.logb 2 ((G.n : ℝ) + 2) :=
  theorem_4_5_at hG hnn hd hlam (fun _ => ch) []

end

end NegSSSP.PathCover
