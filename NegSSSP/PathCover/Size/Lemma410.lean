module

public import NegSSSP.PathCover.Size.Invariants
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Lemmas 4.11 and 4.10 (size part): Bounding `∑_{v ∈ V(G')} deg_G(π(v))`

This file proves the size bounds of Section 4.4 of arXiv:2511.08551v1:

* Analytic bounds on `ε = 1 / √λ`, `ε' = 9 ⌈log₂ n⌉ / λ`, and `log₂(1 - ε)` under
  `2 ≤ n` and `10000 · (log₂ n)^4 ≤ λ`.
* **Lemma 4.11** (`lem:largemid`, `lemma_4_11`): in Case 2 (both forward and backward),
  `deg_G(B̄^out) ≤ 2 ε deg_G(A)` and `deg_G(B̄^in) ≤ 2 ε deg_G(A)`.
* **Lemma 4.10** (`lem:degsize`, size part):
  - `lemma_4_10_sharp_at` / `lemma_4_10_sharp`: sharper form with factor `1` instead of `9`,
    `∑_{v ∈ V(G')} deg_G(π(v)) ≤ (1 + log₂(deg_G(A)) · ε' / ε) · deg_G(A)`, proved by the
    paper's exact induction (with `K = 1 + log₂(deg_G(A)) · ε' / ε ≤ 263 / 200 = 1.315`, closing
    Case 1 via `log₂(1 - ε) ≤ -1.44 ε` since `1.315 < 1.44`, and Case 2 via
    `log₂(deg_G(A)) · ε' / ε ≥ 9 ε` since `4 · 1.315 = 5.26 ≤ 9`).
  - `lemma_4_10_at` / `lemma_4_10`: the paper's stated bound with factor `9`,
    `∑_{v ∈ V(G')} deg_G(π(v)) ≤ (1 + 9 log₂(deg_G(A)) · ε' / ε) · deg_G(A)`, deduced as an
    immediate corollary.
  (Note: the paper's proof writes the intermediate bound `1 + 9 ε' (log(1 - ε) + log(deg_G(A))) / ε ≤ 2`
  and `deg_G(A) + 9 ε deg_G(A)` in Case 2; with factor `1`, the intermediate factor is at most
  `1.315 ≤ 2` and `4 · 1.315 ε = 5.26 ε ≤ 9 ε`, so both intermediate bounds actually hold for the
  sharper factor-`1` induction, and the stated inequality of Lemma 4.10 holds verbatim. See
  `corrections/paper.md`, entry 5.) -/

namespace NegSSSP.PathCover

open NegSSSP.Graph

public section

/-! ## Analytic parameter bounds under `2 ≤ n` and `10000 (log₂ n)^4 ≤ λ` -/

/-- For `2 ≤ n`, `1 ≤ log₂ n`. -/
theorem one_le_logb_two_of_two_le {n : ℕ} (hn : 2 ≤ n) : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
  rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hn)

/-- Under `2 ≤ n` and `10000 (log₂ n)^4 ≤ lam`, we have `10000 ≤ lam`. -/
theorem ten_thousand_le_lam {n : ℕ} {lam : ℝ} (hn : 2 ≤ n)
    (hlam : 10000 * (Real.logb 2 (n : ℝ)) ^ 4 ≤ lam) : (10000 : ℝ) ≤ lam := by
  have h1 : (1 : ℝ) ≤ (Real.logb 2 (n : ℝ)) ^ 4 := one_le_pow₀ (one_le_logb_two_of_two_le hn)
  linarith

/-- Under `2 ≤ n` and `10000 (log₂ n)^4 ≤ lam`, `100 (log₂ n)^2 ≤ √lam`. -/
theorem hundred_log_sq_le_sqrt_lam {n : ℕ} {lam : ℝ} (hn : 2 ≤ n)
    (hlam : 10000 * (Real.logb 2 (n : ℝ)) ^ 4 ≤ lam) :
    100 * (Real.logb 2 (n : ℝ)) ^ 2 ≤ Real.sqrt lam := by
  have hlog : (0 : ℝ) ≤ Real.logb 2 (n : ℝ) := le_trans (by norm_num) (one_le_logb_two_of_two_le hn)
  have hsq : (100 * (Real.logb 2 (n : ℝ)) ^ 2) ^ 2 ≤ lam := by
    calc (100 * (Real.logb 2 (n : ℝ)) ^ 2) ^ 2
        = 10000 * (Real.logb 2 (n : ℝ)) ^ 4 := by ring
      _ ≤ lam := hlam
  rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 100 * (Real.logb 2 (n : ℝ)) ^ 2)]
  exact Real.sqrt_le_sqrt hsq

/-- `0 < eps lam` whenever `0 < lam`. -/
theorem eps_pos {lam : ℝ} (hlam : 0 < lam) : 0 < eps lam := by
  unfold eps; positivity

/-- Under `2 ≤ n` and `10000 (log₂ n)^4 ≤ lam`, `eps lam ≤ 1 / 100`. -/
theorem eps_le_one_div_hundred {n : ℕ} {lam : ℝ} (hn : 2 ≤ n)
    (hlam : 10000 * (Real.logb 2 (n : ℝ)) ^ 4 ≤ lam) : eps lam ≤ 1 / 100 := by
  have h100 : (100 : ℝ) ≤ Real.sqrt lam := by
    have h1 := hundred_log_sq_le_sqrt_lam hn hlam
    have h2 : (1 : ℝ) ≤ (Real.logb 2 (n : ℝ)) ^ 2 := one_le_pow₀ (one_le_logb_two_of_two_le hn)
    nlinarith
  unfold eps
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  linarith

/-- `0 ≤ eps' n lam` whenever `0 < lam` (for all `n : ℕ`). -/
theorem eps'_nonneg (n : ℕ) {lam : ℝ} (hlam : 0 < lam) : 0 ≤ eps' n lam := by
  unfold eps'
  positivity

/-- Under `2 ≤ n` and `10000 (log₂ n)^4 ≤ lam`, `eps' n lam ≤ eps lam`. -/
theorem eps'_le_eps {n : ℕ} {lam : ℝ} (hn : 2 ≤ n)
    (hlam : 10000 * (Real.logb 2 (n : ℝ)) ^ 4 ≤ lam) : eps' n lam ≤ eps lam := by
  have hlam_pos : 0 < lam := lt_of_lt_of_le (by norm_num) (ten_thousand_le_lam hn hlam)
  have hsqrt_pos : 0 < Real.sqrt lam := Real.sqrt_pos.2 hlam_pos
  have hlog : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := one_le_logb_two_of_two_le hn
  have hclog : (Nat.clog 2 n : ℝ) ≤ Real.logb 2 (n : ℝ) + 1 := clog_le_logb_add_one hn
  have h100 := hundred_log_sq_le_sqrt_lam hn hlam
  unfold eps' eps
  rw [div_le_div_iff₀ hlam_pos hsqrt_pos]
  have hmul : Real.sqrt lam * Real.sqrt lam = lam := Real.mul_self_sqrt (le_of_lt hlam_pos)
  have h9 : 9 * (Nat.clog 2 n : ℝ) ≤ Real.sqrt lam := by
    have : Real.logb 2 (n : ℝ) ≤ (Real.logb 2 (n : ℝ)) ^ 2 := by nlinarith
    linarith
  nlinarith

/-- `eps' n lam / eps lam = 9 * ⌈log₂ n⌉ / √lam` whenever `0 < lam`. -/
theorem eps'_div_eps (n : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    eps' n lam / eps lam = 9 * (Nat.clog 2 n : ℝ) / Real.sqrt lam := by
  unfold eps' eps
  have hsqrt : Real.sqrt lam ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hlam)
  have hlam_ne : lam ≠ 0 := ne_of_gt hlam
  have hsq : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt (le_of_lt hlam)
  field_simp [hsqrt, hlam_ne]
  rw [hsq]

/-- For `0 < x < 1`, `log₂ (1 - x) ≤ -(144 / 100) * x`. -/
theorem logb_one_sub_le {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Real.logb 2 (1 - x) ≤ -(144 / 100 : ℝ) * x := by
  have h1x : 0 < 1 - x := by linarith
  have hln : Real.log (1 - x) ≤ -x := by
    have := Real.log_le_sub_one_of_pos h1x
    linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt : Real.log 2 < 694 / 1000 := lt_trans Real.log_two_lt_d9 (by norm_num)
  rw [Real.logb, div_le_iff₀ hlog2_pos]
  have hprod : -(144 / 100 : ℝ) * x * Real.log 2 ≥ -(144 / 100 : ℝ) * x * (694 / 1000) := by
    nlinarith
  linarith

/-- Rational lower bound on `log₂ k` from an integer power inequality `2 ^ p ≤ k ^ q`. -/
private theorem div_le_logb_two_of_pow_le {p q k : ℕ} (hq : 0 < q)
    (hpow : 2 ^ p ≤ k ^ q) : (p : ℝ) / (q : ℝ) ≤ Real.logb 2 (k : ℝ) := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  rw [div_le_iff₀ hqR]
  have h1 : Real.logb 2 ((2 : ℝ) ^ p) ≤ Real.logb 2 ((k : ℝ) ^ q) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast hpow)
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, mul_comm] at h1
  exact h1

/-- Upper bound `log₂ D ≤ 2 log₂ n + 1` for `1 ≤ D ≤ 2 n²`. -/
private theorem logb_le_two_logb_add_one {n D : ℕ} (hn : 1 ≤ n) (hD1 : 1 ≤ D)
    (hD2 : D ≤ 2 * n ^ 2) : Real.logb 2 (D : ℝ) ≤ 2 * Real.logb 2 (n : ℝ) + 1 := by
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hDle : (D : ℝ) ≤ 2 * (n : ℝ) ^ 2 := by exact_mod_cast hD2
  have hle1 : Real.logb 2 (D : ℝ) ≤ Real.logb 2 (2 * (n : ℝ) ^ 2) :=
    Real.logb_le_logb_of_le (by norm_num) hDpos hDle
  have hlog2n2 : Real.logb 2 (2 * (n : ℝ) ^ 2) = 2 * Real.logb 2 (n : ℝ) + 1 := by
    rw [Real.logb_mul (by norm_num) (ne_of_gt (pow_pos hn_pos 2)),
      Real.logb_self_eq_one (by norm_num), Real.logb_pow]
    push_cast; ring
  linarith

/-- For `2 ≤ n` and `1 ≤ D ≤ 2 n²`, `log₂ D ≤ 3 log₂ n` and `log₂ D + 1 ≤ 4 log₂ n`. -/
theorem logb_le_three_logb {n D : ℕ} (hn : 2 ≤ n) (hD1 : 1 ≤ D) (hD2 : D ≤ 2 * n ^ 2) :
    Real.logb 2 (D : ℝ) ≤ 3 * Real.logb 2 (n : ℝ) ∧
      Real.logb 2 (D : ℝ) + 1 ≤ 4 * Real.logb 2 (n : ℝ) := by
  have hlog_ge : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := one_le_logb_two_of_two_le hn
  have hle1 := logb_le_two_logb_add_one (by omega) hD1 hD2
  exact ⟨by linarith, by linarith⟩

/-- For `2 ≤ n` and `1 ≤ D ≤ 2 n²`, `⌈log₂ n⌉ * log₂ D ≤ (7 / 2) * (log₂ n)^2`. -/
theorem clog_mul_logb_le_seven_halves {n D : ℕ} (hn : 2 ≤ n) (hD1 : 1 ≤ D)
    (hD2 : D ≤ 2 * n ^ 2) :
    (Nat.clog 2 n : ℝ) * Real.logb 2 (D : ℝ) ≤ (7 / 2 : ℝ) * (Real.logb 2 (n : ℝ)) ^ 2 := by
  have hDbd := logb_le_two_logb_add_one (by omega) hD1 hD2
  have hstep : (Nat.clog 2 n : ℝ) * Real.logb 2 (D : ℝ) ≤
      (Nat.clog 2 n : ℝ) * (2 * Real.logb 2 (n : ℝ) + 1) :=
    mul_le_mul_of_nonneg_left hDbd (Nat.cast_nonneg _)
  suffices hmain : (Nat.clog 2 n : ℝ) * (2 * Real.logb 2 (n : ℝ) + 1) ≤
      (7 / 2 : ℝ) * (Real.logb 2 (n : ℝ)) ^ 2 from le_trans hstep hmain
  set x := Real.logb 2 (n : ℝ)
  have hx1 : (1 : ℝ) ≤ x := one_le_logb_two_of_two_le hn
  have hcases : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ 6 ≤ n := by omega
  rcases hcases with rfl | rfl | rfl | rfl | hn6
  · have hc : (Nat.clog 2 2 : ℝ) ≤ 1 := by
      exact_mod_cast (Nat.clog_le_iff_le_pow (by norm_num)).2 (by norm_num : 2 ≤ 2 ^ 1)
    nlinarith [sq_nonneg (x - 1)]
  · have hc : (Nat.clog 2 3 : ℝ) ≤ 2 := by
      exact_mod_cast (Nat.clog_le_iff_le_pow (by norm_num)).2 (by norm_num : 3 ≤ 2 ^ 2)
    have hxl : (11 / 7 : ℝ) ≤ x := by
      simpa [x] using div_le_logb_two_of_pow_le (p := 11) (q := 7) (k := 3)
        (by norm_num) (by norm_num)
    nlinarith [sq_nonneg (x - 11 / 7)]
  · have hc : (Nat.clog 2 4 : ℝ) ≤ 2 := by
      exact_mod_cast (Nat.clog_le_iff_le_pow (by norm_num)).2 (by norm_num : 4 ≤ 2 ^ 2)
    have hxl : (2 : ℝ) ≤ x := by
      simpa [x] using div_le_logb_two_of_pow_le (p := 2) (q := 1) (k := 4)
        (by norm_num) (by norm_num)
    nlinarith [sq_nonneg (x - 2)]
  · have hc : (Nat.clog 2 5 : ℝ) ≤ 3 := by
      exact_mod_cast (Nat.clog_le_iff_le_pow (by norm_num)).2 (by norm_num : 5 ≤ 2 ^ 3)
    have hxl : (9 / 4 : ℝ) ≤ x := by
      simpa [x] using div_le_logb_two_of_pow_le (p := 9) (q := 4) (k := 5)
        (by norm_num) (by norm_num)
    nlinarith [sq_nonneg (x - 9 / 4)]
  · have hc : (Nat.clog 2 n : ℝ) ≤ x + 1 := clog_le_logb_add_one hn
    have hxl : (5 / 2 : ℝ) ≤ x := by
      have hpow : 2 ^ 5 ≤ n ^ 2 := by nlinarith
      simpa [x] using div_le_logb_two_of_pow_le (p := 5) (q := 2) (k := n)
        (by norm_num) hpow
    nlinarith [sq_nonneg (x - 5 / 2)]

/-- For `2 ≤ n` and `1 ≤ D ≤ 2 n²`, `⌈log₂ n⌉ * (log₂ D + 1) ≤ (9 / 2) * (log₂ n)^2`. -/
theorem clog_mul_logb_add_one_le_nine_halves {n D : ℕ} (hn : 2 ≤ n) (hD1 : 1 ≤ D)
    (hD2 : D ≤ 2 * n ^ 2) :
    (Nat.clog 2 n : ℝ) * (Real.logb 2 (D : ℝ) + 1) ≤ (9 / 2 : ℝ) * (Real.logb 2 (n : ℝ)) ^ 2 := by
  have hDbd := logb_le_two_logb_add_one (by omega) hD1 hD2
  have hstep : (Nat.clog 2 n : ℝ) * (Real.logb 2 (D : ℝ) + 1) ≤
      (Nat.clog 2 n : ℝ) * (2 * Real.logb 2 (n : ℝ) + 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  suffices hmain : (Nat.clog 2 n : ℝ) * (2 * Real.logb 2 (n : ℝ) + 2) ≤
      (9 / 2 : ℝ) * (Real.logb 2 (n : ℝ)) ^ 2 from le_trans hstep hmain
  set x := Real.logb 2 (n : ℝ)
  have hx1 : (1 : ℝ) ≤ x := one_le_logb_two_of_two_le hn
  have hcases : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ 6 ≤ n := by omega
  rcases hcases with rfl | rfl | rfl | rfl | hn6
  · have hc : (Nat.clog 2 2 : ℝ) ≤ 1 := by
      exact_mod_cast (Nat.clog_le_iff_le_pow (by norm_num)).2 (by norm_num : 2 ≤ 2 ^ 1)
    nlinarith [sq_nonneg (x - 1)]
  · have hc : (Nat.clog 2 3 : ℝ) ≤ 2 := by
      exact_mod_cast (Nat.clog_le_iff_le_pow (by norm_num)).2 (by norm_num : 3 ≤ 2 ^ 2)
    have hxl : (11 / 7 : ℝ) ≤ x := by
      simpa [x] using div_le_logb_two_of_pow_le (p := 11) (q := 7) (k := 3)
        (by norm_num) (by norm_num)
    nlinarith [sq_nonneg (x - 11 / 7)]
  · have hc : (Nat.clog 2 4 : ℝ) ≤ 2 := by
      exact_mod_cast (Nat.clog_le_iff_le_pow (by norm_num)).2 (by norm_num : 4 ≤ 2 ^ 2)
    have hxl : (2 : ℝ) ≤ x := by
      simpa [x] using div_le_logb_two_of_pow_le (p := 2) (q := 1) (k := 4)
        (by norm_num) (by norm_num)
    nlinarith [sq_nonneg (x - 2)]
  · have hc : (Nat.clog 2 5 : ℝ) ≤ 3 := by
      exact_mod_cast (Nat.clog_le_iff_le_pow (by norm_num)).2 (by norm_num : 5 ≤ 2 ^ 3)
    have hxl : (9 / 4 : ℝ) ≤ x := by
      simpa [x] using div_le_logb_two_of_pow_le (p := 9) (q := 4) (k := 5)
        (by norm_num) (by norm_num)
    nlinarith [sq_nonneg (x - 9 / 4)]
  · have hc : (Nat.clog 2 n : ℝ) ≤ x + 1 := clog_le_logb_add_one hn
    have hxl : (5 / 2 : ℝ) ≤ x := by
      have hpow : 2 ^ 5 ≤ n ^ 2 := by nlinarith
      simpa [x] using div_le_logb_two_of_pow_le (p := 5) (q := 2) (k := n)
        (by norm_num) hpow
    nlinarith [sq_nonneg (x - 5 / 2)]

/-- For `2 ≤ n` and `1 ≤ D ≤ 2 n²`, `⌈log₂ n⌉ * log₂ D ≤ 3 * (log₂ (n + 2))^2`. -/
theorem clog_mul_logb_le_three_add_two {n D : ℕ} (hn : 2 ≤ n) (hD1 : 1 ≤ D)
    (hD2 : D ≤ 2 * n ^ 2) :
    (Nat.clog 2 n : ℝ) * Real.logb 2 (D : ℝ) ≤ 3 * (Real.logb 2 ((n : ℝ) + 2)) ^ 2 := by
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD1
  have hlogD_le : ∀ k : ℕ, D ≤ 2 ^ k → Real.logb 2 (D : ℝ) ≤ (k : ℝ) := by
    intro k hk
    have h1 : Real.logb 2 (D : ℝ) ≤ Real.logb 2 ((2 : ℝ) ^ k) :=
      Real.logb_le_logb_of_le (by norm_num) hDpos (by exact_mod_cast hk)
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h1
  have hy_cast : Real.logb 2 ((n : ℝ) + 2) = Real.logb 2 (((n + 2 : ℕ) : ℝ)) := by push_cast; rfl
  set y := Real.logb 2 ((n : ℝ) + 2)
  have hcases : n = 2 ∨ (3 ≤ n ∧ n ≤ 4) ∨ (5 ≤ n ∧ n ≤ 8) ∨ n = 9 ∨
      (10 ≤ n ∧ n ≤ 15) ∨ 16 ≤ n := by omega
  rcases hcases with rfl | ⟨h3, h4⟩ | ⟨h5, h8⟩ | rfl | ⟨h10, h15⟩ | hn16
  · have hc : (Nat.clog 2 2 : ℝ) ≤ 1 := by
      exact_mod_cast (Nat.clog_le_iff_le_pow (by norm_num)).2 (by norm_num : 2 ≤ 2 ^ 1)
    have hD : Real.logb 2 (D : ℝ) ≤ 3 := by simpa using hlogD_le 3 (by omega)
    have hyl : (2 : ℝ) ≤ y := by
      rw [hy_cast]
      simpa using div_le_logb_two_of_pow_le (p := 2) (q := 1) (k := 4)
        (by norm_num) (by norm_num)
    have hDnn : 0 ≤ Real.logb 2 (D : ℝ) := Real.logb_nonneg (by norm_num) (by exact_mod_cast hD1)
    nlinarith
  · have hc : (Nat.clog 2 n : ℝ) ≤ 2 := by
      exact_mod_cast (Nat.clog_le_iff_le_pow (by norm_num)).2 (by omega : n ≤ 2 ^ 2)
    have hD : Real.logb 2 (D : ℝ) ≤ 5 := by
      have : D ≤ 2 ^ 5 := by nlinarith
      simpa using hlogD_le 5 this
    have hyl : (2 : ℝ) ≤ y := by
      rw [hy_cast]
      simpa using div_le_logb_two_of_pow_le (p := 2) (q := 1) (k := n + 2)
        (by norm_num) (by rw [pow_one]; omega)
    have hDnn : 0 ≤ Real.logb 2 (D : ℝ) := Real.logb_nonneg (by norm_num) (by exact_mod_cast hD1)
    nlinarith
  · have hc : (Nat.clog 2 n : ℝ) ≤ 3 := by
      exact_mod_cast (Nat.clog_le_iff_le_pow (by norm_num)).2 (by omega : n ≤ 2 ^ 3)
    have hD : Real.logb 2 (D : ℝ) ≤ 7 := by
      have : D ≤ 2 ^ 7 := by nlinarith
      simpa using hlogD_le 7 this
    have hyl : (11 / 4 : ℝ) ≤ y := by
      rw [hy_cast]
      have hpow : 2 ^ 11 ≤ (n + 2) ^ 4 := by
        have h7 : 7 ≤ n + 2 := by omega
        calc 2 ^ 11 = 2048 := by norm_num
          _ ≤ 7 ^ 4 := by norm_num
          _ ≤ (n + 2) ^ 4 := Nat.pow_le_pow_left h7 4
      simpa using div_le_logb_two_of_pow_le (p := 11) (q := 4) (k := n + 2)
        (by norm_num) hpow
    have hDnn : 0 ≤ Real.logb 2 (D : ℝ) := Real.logb_nonneg (by norm_num) (by exact_mod_cast hD1)
    nlinarith
  · have hc : (Nat.clog 2 9 : ℝ) ≤ 4 := by
      exact_mod_cast (Nat.clog_le_iff_le_pow (by norm_num)).2 (by norm_num : 9 ≤ 2 ^ 4)
    have hD : Real.logb 2 (D : ℝ) ≤ 8 := by simpa using hlogD_le 8 (by omega)
    have hyl : (10 / 3 : ℝ) ≤ y := by
      rw [hy_cast]
      simpa using div_le_logb_two_of_pow_le (p := 10) (q := 3) (k := 11)
        (by norm_num) (by norm_num)
    have hDnn : 0 ≤ Real.logb 2 (D : ℝ) := Real.logb_nonneg (by norm_num) (by exact_mod_cast hD1)
    nlinarith
  · have hc : (Nat.clog 2 n : ℝ) ≤ 4 := by
      exact_mod_cast (Nat.clog_le_iff_le_pow (by norm_num)).2 (by omega : n ≤ 2 ^ 4)
    have hD : Real.logb 2 (D : ℝ) ≤ 9 := by
      have : D ≤ 2 ^ 9 := by nlinarith
      simpa using hlogD_le 9 this
    have hyl : (7 / 2 : ℝ) ≤ y := by
      rw [hy_cast]
      have hpow : 2 ^ 7 ≤ (n + 2) ^ 2 := by nlinarith
      simpa using div_le_logb_two_of_pow_le (p := 7) (q := 2) (k := n + 2)
        (by norm_num) hpow
    have hDnn : 0 ≤ Real.logb 2 (D : ℝ) := Real.logb_nonneg (by norm_num) (by exact_mod_cast hD1)
    nlinarith
  · set x := Real.logb 2 (n : ℝ)
    have hxl : (4 : ℝ) ≤ x := by
      simpa [x] using div_le_logb_two_of_pow_le (p := 4) (q := 1) (k := n)
        (by norm_num) (by rw [pow_one]; omega)
    have hxy : x ≤ y := Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
    have hc : (Nat.clog 2 n : ℝ) ≤ x + 1 := clog_le_logb_add_one hn
    have hDbd : Real.logb 2 (D : ℝ) ≤ 2 * x + 1 := logb_le_two_logb_add_one (by omega) hD1 hD2
    have hDnn : 0 ≤ Real.logb 2 (D : ℝ) := Real.logb_nonneg (by norm_num) (by exact_mod_cast hD1)
    have h1 : (Nat.clog 2 n : ℝ) * Real.logb 2 (D : ℝ) ≤ (x + 1) * (2 * x + 1) :=
      mul_le_mul hc hDbd hDnn (by linarith)
    nlinarith

/-- Under `2 ≤ n`, `10000 (log₂ n)^4 ≤ lam`, and `1 ≤ D ≤ 2 n²`,
`eps' n lam * (log₂ D + 1) ≤ (81 / 200) * eps lam`. -/
theorem eps'_mul_logb_add_one_le {n D : ℕ} {lam : ℝ} (hn : 2 ≤ n)
    (hlam : 10000 * (Real.logb 2 (n : ℝ)) ^ 4 ≤ lam) (hD1 : 1 ≤ D) (hD2 : D ≤ 2 * n ^ 2) :
    eps' n lam * (Real.logb 2 (D : ℝ) + 1) ≤ (81 / 200 : ℝ) * eps lam := by
  have hlam_pos : 0 < lam := lt_of_lt_of_le (by norm_num) (ten_thousand_le_lam hn hlam)
  have hsqrt_pos : 0 < Real.sqrt lam := Real.sqrt_pos.2 hlam_pos
  have h100 := hundred_log_sq_le_sqrt_lam hn hlam
  have hprod := clog_mul_logb_add_one_le_nine_halves hn hD1 hD2
  unfold eps' eps
  have hsq : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt (le_of_lt hlam_pos)
  have hrew : 9 * (Nat.clog 2 n : ℝ) / lam * (Real.logb 2 (D : ℝ) + 1) =
      (9 * ((Nat.clog 2 n : ℝ) * (Real.logb 2 (D : ℝ) + 1)) / Real.sqrt lam) *
        (1 / Real.sqrt lam) := by
    field_simp [ne_of_gt hsqrt_pos, ne_of_gt hlam_pos]
    rw [hsq]
    ring
  rw [hrew]
  have hfrac : 9 * ((Nat.clog 2 n : ℝ) * (Real.logb 2 (D : ℝ) + 1)) / Real.sqrt lam ≤
      81 / 200 := by
    rw [div_le_iff₀ hsqrt_pos]; linarith
  exact mul_le_mul_of_nonneg_right hfrac (by positivity)

/-- Under `2 ≤ n`, `10000 (log₂ n)^4 ≤ lam`, and `1 ≤ D ≤ 2 n²`,
`log₂ D * (eps' n lam / eps lam) ≤ 63 / 200`. -/
theorem logb_ratio_le {n D : ℕ} {lam : ℝ} (hn : 2 ≤ n)
    (hlam : 10000 * (Real.logb 2 (n : ℝ)) ^ 4 ≤ lam) (hD1 : 1 ≤ D) (hD2 : D ≤ 2 * n ^ 2) :
    Real.logb 2 (D : ℝ) * (eps' n lam / eps lam) ≤ 63 / 200 := by
  have hlam_pos : 0 < lam := lt_of_lt_of_le (by norm_num) (ten_thousand_le_lam hn hlam)
  have hsqrt_pos : 0 < Real.sqrt lam := Real.sqrt_pos.2 hlam_pos
  have h100 := hundred_log_sq_le_sqrt_lam hn hlam
  have hprod := clog_mul_logb_le_seven_halves hn hD1 hD2
  rw [eps'_div_eps n hlam_pos]
  have hrew : Real.logb 2 (D : ℝ) * (9 * (Nat.clog 2 n : ℝ) / Real.sqrt lam) =
      9 * ((Nat.clog 2 n : ℝ) * Real.logb 2 (D : ℝ)) / Real.sqrt lam := by ring
  rw [hrew, div_le_iff₀ hsqrt_pos]
  linarith

/-- Under `2 ≤ n`, `10000 (log₂ n)^4 ≤ lam`, and `1 ≤ D ≤ 2 n²`,
`9 * log₂ D * (eps' n lam / eps lam) ≤ 567 / 200`. -/
theorem nine_logb_ratio_le {n D : ℕ} {lam : ℝ} (hn : 2 ≤ n)
    (hlam : 10000 * (Real.logb 2 (n : ℝ)) ^ 4 ≤ lam) (hD1 : 1 ≤ D) (hD2 : D ≤ 2 * n ^ 2) :
    9 * Real.logb 2 (D : ℝ) * (eps' n lam / eps lam) ≤ 567 / 200 := by
  have h := logb_ratio_le hn hlam hD1 hD2
  linarith

/-- Core Case 1 arithmetic inequality of the sharper Lemma 4.10 (factor `1`). -/
private theorem case1_deg_factor_le {n D : ℕ} {lam : ℝ} (hn : 2 ≤ n)
    (hlam : 10000 * (Real.logb 2 (n : ℝ)) ^ 4 ≤ lam) (hD2 : 2 ≤ D) (hDmax : D ≤ 2 * n ^ 2) :
    (1 + (Real.logb 2 (D : ℝ) + Real.logb 2 (1 - eps lam)) * (eps' n lam / eps lam)) *
        (1 + eps' n lam) ≤
      1 + Real.logb 2 (D : ℝ) * (eps' n lam / eps lam) := by
  have hlam_pos : 0 < lam := lt_of_lt_of_le (by norm_num) (ten_thousand_le_lam hn hlam)
  have heps_pos : 0 < eps lam := eps_pos hlam_pos
  have heps_le : eps lam ≤ 1 / 100 := eps_le_one_div_hundred hn hlam
  have heps'_nn : 0 ≤ eps' n lam := eps'_nonneg n hlam_pos
  have hK : 1 + Real.logb 2 (D : ℝ) * (eps' n lam / eps lam) ≤ 263 / 200 := by
    have := logb_ratio_le hn hlam (by omega) hDmax
    linarith
  have hlog1 : Real.logb 2 (1 - eps lam) ≤ -(144 / 100 : ℝ) * eps lam :=
    logb_one_sub_le heps_pos (by linarith)
  have hdrop : Real.logb 2 (1 - eps lam) * (eps' n lam / eps lam) ≤
      -(144 / 100 : ℝ) * eps' n lam := by
    have hrew : (-(144 / 100 : ℝ) * eps lam) * (eps' n lam / eps lam) =
        -(144 / 100 : ℝ) * eps' n lam := by
      field_simp [ne_of_gt heps_pos]
    rw [← hrew]
    have hratio_nn : 0 ≤ eps' n lam / eps lam := div_nonneg heps'_nn (le_of_lt heps_pos)
    exact mul_le_mul_of_nonneg_right hlog1 hratio_nn
  set K := 1 + Real.logb 2 (D : ℝ) * (eps' n lam / eps lam)
  set Δ := Real.logb 2 (1 - eps lam) * (eps' n lam / eps lam)
  have hrew_lhs : (1 + (Real.logb 2 (D : ℝ) + Real.logb 2 (1 - eps lam)) *
      (eps' n lam / eps lam)) * (1 + eps' n lam) = (K + Δ) * (1 + eps' n lam) := by
    simp only [K, Δ]; ring
  rw [hrew_lhs]
  have h1 : (K + Δ) * (1 + eps' n lam) = K + K * eps' n lam + Δ * (1 + eps' n lam) := by ring
  rw [h1]
  have h2 : K * eps' n lam ≤ (263 / 200 : ℝ) * eps' n lam :=
    mul_le_mul_of_nonneg_right hK heps'_nn
  have h3 : Δ * (1 + eps' n lam) ≤ -(144 / 100 : ℝ) * eps' n lam * (1 + eps' n lam) :=
    mul_le_mul_of_nonneg_right hdrop (by linarith)
  have h4 : -(144 / 100 : ℝ) * eps' n lam * (1 + eps' n lam) ≤ -(144 / 100 : ℝ) * eps' n lam := by
    nlinarith
  linarith

/-- Core Case 2 arithmetic inequality of the sharper Lemma 4.10 (factor `1`). -/
private theorem case2_deg_factor_le {n D : ℕ} {lam : ℝ} (hn : 2 ≤ n)
    (hlam : 10000 * (Real.logb 2 (n : ℝ)) ^ 4 ≤ lam) (hD2 : 2 ≤ D) (hDmax : D ≤ 2 * n ^ 2) :
    (1 + Real.logb 2 (D : ℝ) * (eps' n lam / eps lam)) * (4 * eps lam) ≤
      Real.logb 2 (D : ℝ) * (eps' n lam / eps lam) := by
  have hlam_pos : 0 < lam := lt_of_lt_of_le (by norm_num) (ten_thousand_le_lam hn hlam)
  have heps_pos : 0 < eps lam := eps_pos hlam_pos
  have hlogn : (1 : ℝ) ≤ (Nat.clog 2 n : ℝ) :=
    le_trans (one_le_logb_two_of_two_le hn) (logb_le_clog (by omega))
  have hlogD : (1 : ℝ) ≤ Real.logb 2 (D : ℝ) := one_le_logb_two_of_two_le hD2
  have hK : 1 + Real.logb 2 (D : ℝ) * (eps' n lam / eps lam) ≤ 263 / 200 := by
    have := logb_ratio_le hn hlam (by omega) hDmax
    linarith
  have hlhs : (1 + Real.logb 2 (D : ℝ) * (eps' n lam / eps lam)) * (4 * eps lam) ≤
      (263 / 50 : ℝ) * eps lam := by
    have := mul_le_mul_of_nonneg_right hK (by linarith : (0 : ℝ) ≤ 4 * eps lam)
    linarith
  have hrhs : (9 : ℝ) * eps lam ≤ Real.logb 2 (D : ℝ) * (eps' n lam / eps lam) := by
    rw [eps'_div_eps n hlam_pos]
    unfold eps
    have h1 : Real.logb 2 (D : ℝ) * (9 * (Nat.clog 2 n : ℝ) / Real.sqrt lam) =
        9 * Real.logb 2 (D : ℝ) * (Nat.clog 2 n : ℝ) * (1 / Real.sqrt lam) := by ring
    rw [h1]
    have hprod : (9 : ℝ) ≤ 9 * Real.logb 2 (D : ℝ) * (Nat.clog 2 n : ℝ) := by nlinarith
    exact mul_le_mul_of_nonneg_right hprod (by positivity)
  linarith

/-! ## Lemma 4.11 (`lem:largemid`) -/

/-- **Lemma 4.11** (`lem:largemid`, Section 4.4).
In Case 2 of `PathCover`, when both `deg_G(B^out) ≥ (1 - ε) deg_G(A)` and
`deg_G(B^in) ≥ (1 - ε) deg_G(A)`, we have `deg_G(B̄^out) ≤ 2 ε deg_G(A)` and
`deg_G(B̄^in) ≤ 2 ε deg_G(A)`. -/
theorem lemma_4_11 {G : Graph} (hG : G.IsValid) (hnn : G.IsNonneg) (hn : 2 ≤ G.n)
    {A : Finset ℕ} {u : ℕ} {d lam : ℝ} (hd : 0 ≤ d)
    (hlam : 10000 * (Real.logb 2 (G.n : ℝ)) ^ 4 ≤ lam) (hu : u ∈ A)
    (hBout_ge : (1 - eps lam) * (G.degSum A : ℝ) ≤
      (G.degSum (outBall G A u d (iOut G A u d lam)) : ℝ))
    (hBin_ge : (1 - eps lam) * (G.degSum A : ℝ) ≤
      (G.degSum (inBall G A u d (iIn G A u d lam)) : ℝ)) :
    (G.degSum (A \ outBall G A u d (iOut G A u d lam - 1)) : ℝ) ≤
        2 * eps lam * (G.degSum A : ℝ) ∧
      (G.degSum (A \ inBall G A u d (iIn G A u d lam - 1)) : ℝ) ≤
        2 * eps lam * (G.degSum A : ℝ) := by
  have hlam_pos : 0 < lam := lt_of_lt_of_le (by norm_num) (ten_thousand_le_lam hn hlam)
  have heps'_nn : 0 ≤ eps' G.n lam := eps'_nonneg G.n hlam_pos
  have heps'_le : eps' G.n lam ≤ eps lam := eps'_le_eps hn hlam
  constructor
  · have hspec := iOut_spec hnn A u hd heps'_nn
    have hsub : outBall G A u d (iOut G A u d lam - 1) ⊆ A := outBall_subset_of_mem hu
    have hsum : (G.degSum (A \ outBall G A u d (iOut G A u d lam - 1)) : ℝ) +
        (G.degSum (outBall G A u d (iOut G A u d lam - 1)) : ℝ) = (G.degSum A : ℝ) := by
      exact_mod_cast degSum_sdiff_add G hsub
    have hleA : (G.degSum (outBall G A u d (iOut G A u d lam - 1)) : ℝ) ≤ (G.degSum A : ℝ) := by
      exact_mod_cast degSum_mono G hsub
    nlinarith
  · have hspec := iIn_spec hG hnn A u hd heps'_nn
    have hsub : inBall G A u d (iIn G A u d lam - 1) ⊆ A := inBall_subset_of_mem hu
    have hsum : (G.degSum (A \ inBall G A u d (iIn G A u d lam - 1)) : ℝ) +
        (G.degSum (inBall G A u d (iIn G A u d lam - 1)) : ℝ) = (G.degSum A : ℝ) := by
      exact_mod_cast degSum_sdiff_add G hsub
    have hleA : (G.degSum (inBall G A u d (iIn G A u d lam - 1)) : ℝ) ≤ (G.degSum A : ℝ) := by
      exact_mod_cast degSum_mono G hsub
    nlinarith

/-! ## Lemma 4.10 (`lem:degsize`, size part) -/

/-- Shared Case 1 step for `lemma_4_10_sharp_at` (both forward and backward). -/
private theorem lemma_4_10_case1_step {n DA DB DBbar DPrev : ℕ} {lam S₁ S₂ : ℝ} (hn : 2 ≤ n)
    (hlam : 10000 * (Real.logb 2 (n : ℝ)) ^ 4 ≤ lam) (hDA2 : 2 ≤ DA) (hDAmax : DA ≤ 2 * n ^ 2)
    (hDB_lt : (DB : ℝ) < (1 - eps lam) * (DA : ℝ))
    (hDB_spec : (DB : ℝ) ≤ (1 + eps' n lam) * (DPrev : ℝ))
    (hsum : DBbar + DPrev = DA)
    (hS₁ : S₁ ≤ (1 + Real.logb 2 (DB : ℝ) * (eps' n lam / eps lam)) * (DB : ℝ))
    (hS₂ : S₂ ≤ (1 + Real.logb 2 (DBbar : ℝ) * (eps' n lam / eps lam)) * (DBbar : ℝ)) :
    S₁ + S₂ ≤ (1 + Real.logb 2 (DA : ℝ) * (eps' n lam / eps lam)) * (DA : ℝ) := by
  have hlam_pos : 0 < lam := lt_of_lt_of_le (by norm_num) (ten_thousand_le_lam hn hlam)
  have heps_pos : 0 < eps lam := eps_pos hlam_pos
  have heps_le : eps lam ≤ 1 / 100 := eps_le_one_div_hundred hn hlam
  have heps'_nn : 0 ≤ eps' n lam := eps'_nonneg n hlam_pos
  have hratio_nn : 0 ≤ eps' n lam / eps lam := div_nonneg heps'_nn (le_of_lt heps_pos)
  have hDA_pos : (0 : ℝ) < (DA : ℝ) := by exact_mod_cast (by omega : 0 < DA)
  have hlogDA_ge : (1 : ℝ) ≤ Real.logb 2 (DA : ℝ) := one_le_logb_two_of_two_le hDA2
  have hS₂' : S₂ ≤ (1 + Real.logb 2 (DA : ℝ) * (eps' n lam / eps lam)) * (DBbar : ℝ) := by
    by_cases h0 : DBbar = 0
    · subst h0; simpa using hS₂
    · have hpos : (0 : ℝ) < (DBbar : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
      have hle : (DBbar : ℝ) ≤ (DA : ℝ) := by exact_mod_cast (by omega : DBbar ≤ DA)
      have hlog_le : Real.logb 2 (DBbar : ℝ) ≤ Real.logb 2 (DA : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num) hpos hle
      have hfac : 1 + Real.logb 2 (DBbar : ℝ) * (eps' n lam / eps lam) ≤
          1 + Real.logb 2 (DA : ℝ) * (eps' n lam / eps lam) := by nlinarith
      exact le_trans hS₂ (mul_le_mul_of_nonneg_right hfac (Nat.cast_nonneg _))
  have hS₁' : S₁ ≤ (1 + Real.logb 2 (DA : ℝ) * (eps' n lam / eps lam)) * (DPrev : ℝ) := by
    by_cases h0 : DB = 0
    · subst h0
      have h1 : S₁ ≤ 0 := by simpa using hS₁
      have h2 : 0 ≤ (1 + Real.logb 2 (DA : ℝ) * (eps' n lam / eps lam)) * (DPrev : ℝ) :=
        mul_nonneg (by nlinarith) (Nat.cast_nonneg _)
      linarith
    · have hDB_pos : (0 : ℝ) < (DB : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
      have h1e_pos : 0 < 1 - eps lam := by linarith
      have hlogDB_le : Real.logb 2 (DB : ℝ) ≤ Real.logb 2 (DA : ℝ) + Real.logb 2 (1 - eps lam) := by
        rw [← Real.logb_mul (ne_of_gt hDA_pos) (ne_of_gt h1e_pos)]
        have hcomm : (DA : ℝ) * (1 - eps lam) = (1 - eps lam) * (DA : ℝ) := mul_comm _ _
        rw [hcomm]
        exact Real.logb_le_logb_of_le (by norm_num) hDB_pos (le_of_lt hDB_lt)
      have hfac_nn : 0 ≤ 1 + (Real.logb 2 (DA : ℝ) + Real.logb 2 (1 - eps lam)) *
          (eps' n lam / eps lam) := by
        have hlog1_ge : -(1 : ℝ) ≤ Real.logb 2 (1 - eps lam) := by
          have hhalf : (2 : ℝ)⁻¹ ≤ 1 - eps lam := by linarith
          have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) hhalf
          rwa [Real.logb_inv, Real.logb_self_eq_one (by norm_num)] at this
        nlinarith
      have hstep1 : S₁ ≤ (1 + (Real.logb 2 (DA : ℝ) + Real.logb 2 (1 - eps lam)) *
          (eps' n lam / eps lam)) * (DB : ℝ) :=
        le_trans hS₁ (mul_le_mul_of_nonneg_right (by nlinarith) (Nat.cast_nonneg _))
      have hstep2 : (1 + (Real.logb 2 (DA : ℝ) + Real.logb 2 (1 - eps lam)) *
          (eps' n lam / eps lam)) * (DB : ℝ) ≤
          (1 + (Real.logb 2 (DA : ℝ) + Real.logb 2 (1 - eps lam)) *
            (eps' n lam / eps lam)) * ((1 + eps' n lam) * (DPrev : ℝ)) :=
        mul_le_mul_of_nonneg_left hDB_spec hfac_nn
      have hstep3 := mul_le_mul_of_nonneg_right (case1_deg_factor_le hn hlam hDA2 hDAmax)
        (Nat.cast_nonneg (α := ℝ) DPrev)
      linarith
  have hsumR : (DBbar : ℝ) + (DPrev : ℝ) = (DA : ℝ) := by exact_mod_cast hsum
  calc S₁ + S₂
      ≤ (1 + Real.logb 2 (DA : ℝ) * (eps' n lam / eps lam)) * (DPrev : ℝ) +
        (1 + Real.logb 2 (DA : ℝ) * (eps' n lam / eps lam)) * (DBbar : ℝ) :=
        add_le_add hS₁' hS₂'
    _ = (1 + Real.logb 2 (DA : ℝ) * (eps' n lam / eps lam)) * ((DBbar : ℝ) + (DPrev : ℝ)) := by
        ring
    _ = (1 + Real.logb 2 (DA : ℝ) * (eps' n lam / eps lam)) * (DA : ℝ) := by rw [hsumR]

/-- Shared Case 2 step for `lemma_4_10_sharp_at` (both forward and backward). -/
private theorem lemma_4_10_case2_step {n DA D₁ D₂ Dmid : ℕ} {lam S₁ S₂ : ℝ} (hn : 2 ≤ n)
    (hlam : 10000 * (Real.logb 2 (n : ℝ)) ^ 4 ≤ lam) (hDA2 : 2 ≤ DA) (hDAmax : DA ≤ 2 * n ^ 2)
    (hD₁ : (D₁ : ℝ) ≤ 2 * eps lam * (DA : ℝ)) (hD₂ : (D₂ : ℝ) ≤ 2 * eps lam * (DA : ℝ))
    (hDmid : Dmid ≤ DA)
    (hS₁ : S₁ ≤ (1 + Real.logb 2 (D₁ : ℝ) * (eps' n lam / eps lam)) * (D₁ : ℝ))
    (hS₂ : S₂ ≤ (1 + Real.logb 2 (D₂ : ℝ) * (eps' n lam / eps lam)) * (D₂ : ℝ)) :
    S₁ + (Dmid : ℝ) + S₂ ≤
      (1 + Real.logb 2 (DA : ℝ) * (eps' n lam / eps lam)) * (DA : ℝ) := by
  have hlam_pos : 0 < lam := lt_of_lt_of_le (by norm_num) (ten_thousand_le_lam hn hlam)
  have heps_pos : 0 < eps lam := eps_pos hlam_pos
  have heps_le : eps lam ≤ 1 / 100 := eps_le_one_div_hundred hn hlam
  have heps'_nn : 0 ≤ eps' n lam := eps'_nonneg n hlam_pos
  have hratio_nn : 0 ≤ eps' n lam / eps lam := div_nonneg heps'_nn (le_of_lt heps_pos)
  have hlogDA_ge : (1 : ℝ) ≤ Real.logb 2 (DA : ℝ) := one_le_logb_two_of_two_le hDA2
  have hfac_nn : 0 ≤ 1 + Real.logb 2 (DA : ℝ) * (eps' n lam / eps lam) := by nlinarith
  have hbound : ∀ (D : ℕ) (S : ℝ), (D : ℝ) ≤ 2 * eps lam * (DA : ℝ) →
      S ≤ (1 + Real.logb 2 (D : ℝ) * (eps' n lam / eps lam)) * (D : ℝ) →
      S ≤ (1 + Real.logb 2 (DA : ℝ) * (eps' n lam / eps lam)) * (2 * eps lam * (DA : ℝ)) := by
    intro D S hD hS
    by_cases h0 : D = 0
    · subst h0
      have h1 : S ≤ 0 := by simpa using hS
      have h2 : 0 ≤ (1 + Real.logb 2 (DA : ℝ) * (eps' n lam / eps lam)) *
          (2 * eps lam * (DA : ℝ)) :=
        mul_nonneg hfac_nn (by positivity)
      linarith
    · have hpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
      have hle : (D : ℝ) ≤ (DA : ℝ) := by nlinarith
      have hlog_le : Real.logb 2 (D : ℝ) ≤ Real.logb 2 (DA : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num) hpos hle
      have hstep1 : S ≤ (1 + Real.logb 2 (DA : ℝ) * (eps' n lam / eps lam)) * (D : ℝ) :=
        le_trans hS (mul_le_mul_of_nonneg_right (by nlinarith) (Nat.cast_nonneg _))
      exact le_trans hstep1 (mul_le_mul_of_nonneg_left hD hfac_nn)
  have hb1 := hbound D₁ S₁ hD₁ hS₁
  have hb2 := hbound D₂ S₂ hD₂ hS₂
  have hmid : (Dmid : ℝ) ≤ (DA : ℝ) := by exact_mod_cast hDmid
  have hc2 := mul_le_mul_of_nonneg_right (case2_deg_factor_le hn hlam hDA2 hDAmax)
    (Nat.cast_nonneg (α := ℝ) DA)
  linarith

/-- **Sharper Lemma 4.10** (`lem:degsize`, size part with factor `1`, Section 4.4, per-call choices).
If `G' = pathCoverAt G d lam chs pos A`, then
`∑_{v ∈ V(G')} deg_G(π(v)) ≤ (1 + log₂(deg_G(A)) · ε' / ε) · deg_G(A)`. -/
theorem lemma_4_10_sharp_at {G : Graph} (hG : G.IsValid) (hnn : G.IsNonneg) {d lam : ℝ}
    (hd : 0 ≤ d) (hlam_pos : 0 < lam)
    (hlam : 10000 * (Real.logb 2 (G.n : ℝ)) ^ 4 ≤ lam)
    (chs : List ℕ → PathCoverChoices G d lam) :
    ∀ (pos : List ℕ) (A : Finset ℕ), A ⊆ Finset.range G.n →
      ((∑ v ∈ Finset.range (pathCoverAt G d lam chs pos A).graph.n,
          G.deg ((pathCoverAt G d lam chs pos A).proj v) : ℕ) : ℝ) ≤
        (1 + Real.logb 2 (G.degSum A : ℝ) * (eps' G.n lam / eps lam)) * (G.degSum A : ℝ) := by
  intro pos A
  induction hcard : A.card using Nat.strong_induction_on generalizing pos A with
  | ind m ih =>
    intro hA
    by_cases hdeg1 : G.degSum A ≤ 1
    · have heq := pathCoverAt_sum_deg_eq_of_degSum_le_one hG hd hlam_pos chs pos A hA hdeg1
      rw [heq]
      have h01 : G.degSum A = 0 ∨ G.degSum A = 1 := by omega
      rcases h01 with h0 | h1
      · simp [h0]
      · simp [h1]
    · have hDA2 : 2 ≤ G.degSum A := by omega
      have hcard_ge2 : 2 ≤ A.card ∨ A.card ≤ 1 := by omega
      rcases hcard_ge2 with hge2 | hle1
      · have hn : 2 ≤ G.n := by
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
          · rw [pathCoverAt_case1_fwd chs pos hd hlam_pos hA hge2 hfwd hcase1, layeredProj_sum_proj]
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
              Nat.cast_add]
            have ih_bar := ih BoutBar.card (hcard ▸ card_sdiff_outBall_lt hu hu_lt hd)
              (pos ++ [0]) BoutBar rfl (Finset.Subset.trans hBoutBarA hA)
            have ih_out := ih Bout.card (hcard ▸ card_outBall_lt_of_case1 hlam_pos hu hcase1)
              (pos ++ [1]) Bout rfl (Finset.Subset.trans hBoutA hA)
            have hstep := lemma_4_10_case1_step hn hlam hDA2 hDAmax hcase1
              (iOut_spec hnn A u hd heps'_nn) (degSum_sdiff_add G (outBall_subset_of_mem hu))
              ih_out ih_bar
            linarith
          · rw [pathCoverAt_case2_fwd chs pos hd hA hge2 hfwd hcase1, layeredProj_sum_proj]
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
              Nat.cast_add]
            have hTildeA : BoutBar ∩ Bin ⊆ A := Finset.Subset.trans Finset.inter_subset_left hBoutBarA
            have ih_tilde := ih (BoutBar ∩ Bin).card (hcard ▸ card_sdiff_outBall_inter_lt hu hu_lt hd)
              (pos ++ [0]) (BoutBar ∩ Bin) rfl (Finset.Subset.trans hTildeA hA)
            have ih_bar := ih BinBar.card (hcard ▸ card_sdiff_inBall_lt hu hu_lt hd)
              (pos ++ [1]) BinBar rfl (Finset.Subset.trans hBinBarA hA)
            have hBout_ge : (1 - eps lam) * (G.degSum A : ℝ) ≤ (G.degSum Bout : ℝ) := by linarith
            have hBin_ge : (1 - eps lam) * (G.degSum A : ℝ) ≤ (G.degSum Bin : ℝ) :=
              le_trans hBout_ge (by exact_mod_cast hfwd)
            have ⟨hBBout, hBBin⟩ := lemma_4_11 hG hnn hn hd hlam hu hBout_ge hBin_ge
            have hTilde_le : (G.degSum (BoutBar ∩ Bin) : ℝ) ≤ 2 * eps lam * (G.degSum A : ℝ) :=
              le_trans (by exact_mod_cast degSum_mono G Finset.inter_subset_left) hBBout
            have hVmidA : midVertices (ch.parOut A) (ch.parIn A) u Bout Bin ⊆ A :=
              midVertices_subset hG hnn hu hu_lt hd (ch.parOut_spt A hAne hA) (ch.parIn_spt A hAne hA)
            have hMidSum : ∑ v ∈ Finset.range (midGraph G (ch.parOut A) (ch.parIn A) u Bout Bin).graph.n,
                G.deg ((midGraph G (ch.parOut A) (ch.parIn A) u Bout Bin).proj v) =
                G.degSum (midVertices (ch.parOut A) (ch.parIn A) u Bout Bin) := by
              rw [midGraph, compactInduce_sum_proj]; rfl
            rw [hMidSum]
            have hstep := lemma_4_10_case2_step hn hlam hDA2 hDAmax hTilde_le hBBin
              (degSum_mono G hVmidA) ih_tilde ih_bar
            linarith
        · by_cases hcase1 : (G.degSum Bin : ℝ) < (1 - eps lam) * (G.degSum A : ℝ)
          · rw [pathCoverAt_case1_bwd chs pos hd hlam_pos hA hge2 hfwd hcase1, layeredProj_sum_proj]
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
              Nat.cast_add]
            have ih_in := ih Bin.card (hcard ▸ card_inBall_lt_of_case1 hlam_pos hu hcase1)
              (pos ++ [0]) Bin rfl (Finset.Subset.trans hBinA hA)
            have ih_bar := ih BinBar.card (hcard ▸ card_sdiff_inBall_lt hu hu_lt hd)
              (pos ++ [1]) BinBar rfl (Finset.Subset.trans hBinBarA hA)
            exact lemma_4_10_case1_step hn hlam hDA2 hDAmax hcase1
              (iIn_spec hG hnn A u hd heps'_nn) (degSum_sdiff_add G (inBall_subset_of_mem hu))
              ih_in ih_bar
          · rw [pathCoverAt_case2_bwd chs pos hd hA hge2 hfwd hcase1, layeredProj_sum_proj]
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
              layeredProj_sum_proj, Nat.cast_add]
            have hTildeA : Bout ∩ BinBar ⊆ A := Finset.Subset.trans Finset.inter_subset_left hBoutA
            have ih_bar := ih BoutBar.card (hcard ▸ card_sdiff_outBall_lt hu hu_lt hd)
              (pos ++ [0]) BoutBar rfl (Finset.Subset.trans hBoutBarA hA)
            have ih_tilde := ih (Bout ∩ BinBar).card (hcard ▸ card_inter_sdiff_inBall_lt hu hu_lt hd)
              (pos ++ [1]) (Bout ∩ BinBar) rfl (Finset.Subset.trans hTildeA hA)
            have hBin_ge : (1 - eps lam) * (G.degSum A : ℝ) ≤ (G.degSum Bin : ℝ) := by linarith
            have hBout_ge : (1 - eps lam) * (G.degSum A : ℝ) ≤ (G.degSum Bout : ℝ) :=
              le_trans hBin_ge (by exact_mod_cast (by omega : G.degSum Bin ≤ G.degSum Bout))
            have ⟨hBBout, hBBin⟩ := lemma_4_11 hG hnn hn hd hlam hu hBout_ge hBin_ge
            have hTilde_le : (G.degSum (Bout ∩ BinBar) : ℝ) ≤ 2 * eps lam * (G.degSum A : ℝ) :=
              le_trans (by exact_mod_cast degSum_mono G Finset.inter_subset_right) hBBin
            have hVmidA : midVertices (ch.parOut A) (ch.parIn A) u Bout Bin ⊆ A :=
              midVertices_subset hG hnn hu hu_lt hd (ch.parOut_spt A hAne hA) (ch.parIn_spt A hAne hA)
            have hMidSum : ∑ v ∈ Finset.range (midGraph G (ch.parOut A) (ch.parIn A) u Bout Bin).graph.n,
                G.deg ((midGraph G (ch.parOut A) (ch.parIn A) u Bout Bin).proj v) =
                G.degSum (midVertices (ch.parOut A) (ch.parIn A) u Bout Bin) := by
              rw [midGraph, compactInduce_sum_proj]; rfl
            rw [hMidSum]
            have hstep := lemma_4_10_case2_step hn hlam hDA2 hDAmax hBBout hTilde_le
              (degSum_mono G hVmidA) ih_bar ih_tilde
            linarith
      · -- Base case `A.card ≤ 1` with `deg_G(A) ≥ 2`.
        have h01 : A.card = 0 ∨ A.card = 1 := by omega
        rcases h01 with h0 | h1
        · have hAe : A = ∅ := Finset.card_eq_zero.1 h0
          subst hAe; simp [Graph.degSum] at hDA2
        · rw [pathCoverAt_card_one G d lam chs pos h1, compactInduce_sum_proj]
          change (G.degSum A : ℝ) ≤
            (1 + Real.logb 2 (G.degSum A : ℝ) * (eps' G.n lam / eps lam)) * (G.degSum A : ℝ)
          have hlog_nn : 0 ≤ Real.logb 2 (G.degSum A : ℝ) :=
            Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ G.degSum A))
          have hratio_nn : 0 ≤ eps' G.n lam / eps lam :=
            div_nonneg (eps'_nonneg G.n hlam_pos) (le_of_lt (eps_pos hlam_pos))
          have hterm : 0 ≤ Real.logb 2 (G.degSum A : ℝ) * (eps' G.n lam / eps lam) := by
            positivity
          nlinarith [Nat.cast_nonneg (α := ℝ) (G.degSum A)]

/-- **Sharper Lemma 4.10** (`lem:degsize`, size part with factor `1`, Section 4.4).
Constant-choice special case of `lemma_4_10_sharp_at`. -/
theorem lemma_4_10_sharp {G : Graph} (hG : G.IsValid) (hnn : G.IsNonneg) {d lam : ℝ}
    (hd : 0 ≤ d) (hlam_pos : 0 < lam)
    (hlam : 10000 * (Real.logb 2 (G.n : ℝ)) ^ 4 ≤ lam) (ch : PathCoverChoices G d lam) :
    ∀ A : Finset ℕ, A ⊆ Finset.range G.n →
      ((∑ v ∈ Finset.range (pathCover G d lam ch A).graph.n,
          G.deg ((pathCover G d lam ch A).proj v) : ℕ) : ℝ) ≤
        (1 + Real.logb 2 (G.degSum A : ℝ) * (eps' G.n lam / eps lam)) * (G.degSum A : ℝ) :=
  fun A hA => lemma_4_10_sharp_at hG hnn hd hlam_pos hlam (fun _ => ch) [] A hA

/-- **Lemma 4.10** (`lem:degsize`, size part, Section 4.4, per-call choices).
If `G' = pathCoverAt G d lam chs pos A`, then
`∑_{v ∈ V(G')} deg_G(π(v)) ≤ (1 + 9 log₂(deg_G(A)) · ε' / ε) · deg_G(A)`.
Immediate corollary of `lemma_4_10_sharp_at`. -/
theorem lemma_4_10_at {G : Graph} (hG : G.IsValid) (hnn : G.IsNonneg) {d lam : ℝ}
    (hd : 0 ≤ d) (hlam_pos : 0 < lam)
    (hlam : 10000 * (Real.logb 2 (G.n : ℝ)) ^ 4 ≤ lam)
    (chs : List ℕ → PathCoverChoices G d lam) :
    ∀ (pos : List ℕ) (A : Finset ℕ), A ⊆ Finset.range G.n →
      ((∑ v ∈ Finset.range (pathCoverAt G d lam chs pos A).graph.n,
          G.deg ((pathCoverAt G d lam chs pos A).proj v) : ℕ) : ℝ) ≤
        (1 + 9 * Real.logb 2 (G.degSum A : ℝ) * (eps' G.n lam / eps lam)) * (G.degSum A : ℝ) := by
  intro pos A hA
  have hsharp := lemma_4_10_sharp_at hG hnn hd hlam_pos hlam chs pos A hA
  by_cases h0 : G.degSum A = 0
  · simpa [h0] using hsharp
  · have hlog_nn : 0 ≤ Real.logb 2 (G.degSum A : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast Nat.pos_of_ne_zero h0)
    have hratio_nn : 0 ≤ eps' G.n lam / eps lam :=
      div_nonneg (eps'_nonneg G.n hlam_pos) (le_of_lt (eps_pos hlam_pos))
    have hterm_nn : 0 ≤ Real.logb 2 (G.degSum A : ℝ) * (eps' G.n lam / eps lam) :=
      mul_nonneg hlog_nn hratio_nn
    have hstep : (1 + Real.logb 2 (G.degSum A : ℝ) * (eps' G.n lam / eps lam)) * (G.degSum A : ℝ) ≤
        (1 + 9 * Real.logb 2 (G.degSum A : ℝ) * (eps' G.n lam / eps lam)) * (G.degSum A : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    exact le_trans hsharp hstep

/-- **Lemma 4.10** (`lem:degsize`, size part, Section 4.4).
Constant-choice special case of `lemma_4_10_at`. -/
theorem lemma_4_10 {G : Graph} (hG : G.IsValid) (hnn : G.IsNonneg) {d lam : ℝ}
    (hd : 0 ≤ d) (hlam_pos : 0 < lam)
    (hlam : 10000 * (Real.logb 2 (G.n : ℝ)) ^ 4 ≤ lam) (ch : PathCoverChoices G d lam) :
    ∀ A : Finset ℕ, A ⊆ Finset.range G.n →
      ((∑ v ∈ Finset.range (pathCover G d lam ch A).graph.n,
          G.deg ((pathCover G d lam ch A).proj v) : ℕ) : ℝ) ≤
        (1 + 9 * Real.logb 2 (G.degSum A : ℝ) * (eps' G.n lam / eps lam)) * (G.degSum A : ℝ) :=
  fun A hA => lemma_4_10_at hG hnn hd hlam_pos hlam (fun _ => ch) [] A hA

/-- Convenient constant-factor corollary of Lemma 4.10 (per-call choices):
`∑_{v ∈ V(G')} deg_G(π(v)) ≤ 4 · deg_G(A)`. -/
theorem lemma_4_10_le_four_at {G : Graph} (hG : G.IsValid) (hnn : G.IsNonneg) {d lam : ℝ}
    (hd : 0 ≤ d) (hlam_pos : 0 < lam)
    (hlam : 10000 * (Real.logb 2 (G.n : ℝ)) ^ 4 ≤ lam)
    (chs : List ℕ → PathCoverChoices G d lam) (pos : List ℕ)
    {A : Finset ℕ} (hA : A ⊆ Finset.range G.n) :
    ((∑ v ∈ Finset.range (pathCoverAt G d lam chs pos A).graph.n,
        G.deg ((pathCoverAt G d lam chs pos A).proj v) : ℕ) : ℝ) ≤ 4 * (G.degSum A : ℝ) := by
  by_cases hdeg0 : G.degSum A = 0
  · rw [pathCoverAt_sum_deg_eq_zero_of_degSum_eq_zero hG hnn hd hlam_pos chs pos hA hdeg0, hdeg0]
    simp
  · by_cases hn2 : 2 ≤ G.n
    · have h1 := lemma_4_10_at hG hnn hd hlam_pos hlam chs pos A hA
      have hDmax : G.degSum A ≤ 2 * G.n ^ 2 :=
        le_trans (hG.degSum_le_two_mul_m hA) (Nat.mul_le_mul_left 2 (m_le_n_sq hG))
      have h2 := nine_logb_ratio_le hn2 hlam (Nat.pos_of_ne_zero hdeg0) hDmax
      have hnnA : (0 : ℝ) ≤ (G.degSum A : ℝ) := Nat.cast_nonneg _
      nlinarith
    · have hcard : A.card ≤ 1 := by
        have h1 : A.card ≤ (Finset.range G.n).card := Finset.card_le_card hA
        rw [Finset.card_range] at h1; omega
      have h01 : A.card = 0 ∨ A.card = 1 := by omega
      rcases h01 with h0 | h1
      · have hAe : A = ∅ := Finset.card_eq_zero.1 h0
        subst hAe; simp [Graph.degSum] at hdeg0
      · rw [pathCoverAt_card_one G d lam chs pos h1, compactInduce_sum_proj]
        change (G.degSum A : ℝ) ≤ 4 * (G.degSum A : ℝ)
        linarith [Nat.cast_nonneg (α := ℝ) (G.degSum A)]

/-- Convenient constant-factor corollary of Lemma 4.10:
`∑_{v ∈ V(G')} deg_G(π(v)) ≤ 4 · deg_G(A)`. -/
theorem lemma_4_10_le_four {G : Graph} (hG : G.IsValid) (hnn : G.IsNonneg) {d lam : ℝ}
    (hd : 0 ≤ d) (hlam_pos : 0 < lam)
    (hlam : 10000 * (Real.logb 2 (G.n : ℝ)) ^ 4 ≤ lam) (ch : PathCoverChoices G d lam)
    {A : Finset ℕ} (hA : A ⊆ Finset.range G.n) :
    ((∑ v ∈ Finset.range (pathCover G d lam ch A).graph.n,
        G.deg ((pathCover G d lam ch A).proj v) : ℕ) : ℝ) ≤ 4 * (G.degSum A : ℝ) :=
  lemma_4_10_le_four_at hG hnn hd hlam_pos hlam (fun _ => ch) [] hA

end

end NegSSSP.PathCover
