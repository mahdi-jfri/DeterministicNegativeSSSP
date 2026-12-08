module

public import WordRAM.Sep.Tactic
public import WordRAM.Sep.CostSpec
public import WordRAM.Syntax
public import WordRAM.Module
public import NegSSSP.Dijkstra.GrowAbstract
public import NegSSSP.PathCover.Growing
public import NegSSSP.Wram.GraphLayout
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Exact integer tests and radius clamping for `PathCover`

This file bridges the real-valued conditions in the `PathCover` model (`NegSSSP/PathCover/Growing.lean`)
to exact integer word-RAM arithmetic:

* `stopOut_eq_iOut`, `stopIn_eq_iIn`: with `a = lam` and `b = lam + 9 * Nat.clog 2 G.n`, the
  integer stopping indices `stopOut` and `stopIn` of `NegSSSP/Dijkstra/GrowAbstract.lean` coincide
  with the model's `iOut` and `iIn` (where `eps' G.n lam = 9 * Nat.clog 2 G.n / lam`).
* `outBall_clamp_d`, `inBall_clamp_d`, `iOut_clamp_d`, `iIn_clamp_d`: clamping `d ≥ 1` to
  `dEff = min d (G.n * G.maxWeight + 1)` leaves every ball and stopping index unchanged, ensuring
  `G.n * G.maxWeight + 2 * dEff + 2 < 2 ^ w` regardless of how large the caller's `d` is.
* `case1Test`: decides `deg_G(B) < (1 - 1 / √λ) · deg_G(A)` exactly in `O(1)` integer operations
  via `degB < degA ∧ (degA * degA) / ((degA - degB) * (degA - degB)) < lam`, avoiding any
  overflow from multiplying by `lam`.
* `maxArr`: computes the maximum of an `m`-word array in `O(m + 1)` steps (used at the top level
  to read `G.maxWeight` from `wTargetsNat G` and clamp `d`).

All procedures are collected in `intTestsMod : Module String` with `intTestsMod_meetsO`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std NegSSSP.Graph NegSSSP.Dijkstra NegSSSP.Wram

namespace NegSSSP.PathCover

/-! ## Equivalence of integer stopping indices `stopOut`/`stopIn` with `iOut`/`iIn` -/

/-- Exact integer equivalence for the ball-growing stopping condition:
`lam * x ≤ (lam + 9 * ⌈log₂ n⌉) * y ↔ (x : ℝ) ≤ (1 + eps' n lam) * (y : ℝ)`. -/
theorem stopCond_nat_iff_real {n lam x y : ℕ} (hlam : 1 ≤ lam) :
    lam * x ≤ (lam + 9 * Nat.clog 2 n) * y ↔
      (x : ℝ) ≤ (1 + eps' n (lam : ℝ)) * (y : ℝ) := by
  have hlamR : (0 : ℝ) < (lam : ℝ) := by exact_mod_cast (by omega : 0 < lam)
  have hne : (lam : ℝ) ≠ 0 := ne_of_gt hlamR
  have hrew : (1 + eps' n (lam : ℝ)) * (y : ℝ) =
      (((lam + 9 * Nat.clog 2 n) * y : ℕ) : ℝ) / (lam : ℝ) := by
    unfold eps'
    push_cast
    field_simp [hne]
  rw [hrew, le_div_iff₀ hlamR, mul_comm (x : ℝ) (lam : ℝ)]
  exact_mod_cast Iff.rfl

/-- `stopOut` with `a = lam`, `b = lam + 9 * Nat.clog 2 G.n` equals `iOut`. -/
theorem stopOut_eq_iOut {G : Graph} {A : Finset ℕ} {u d lam : ℕ} (hlam : 1 ≤ lam) :
    stopOut G A u d lam (lam + 9 * Nat.clog 2 G.n) = iOut G A u (d : ℝ) (lam : ℝ) := by
  have hiff : ∀ i,
      (1 ≤ i ∧ lam * G.degSum (outBall G A u (d : ℝ) i) ≤
        (lam + 9 * Nat.clog 2 G.n) * G.degSum (outBall G A u (d : ℝ) (i - 1))) ↔
      (1 ≤ i ∧ (G.degSum (outBall G A u (d : ℝ) i) : ℝ) ≤
        (1 + eps' G.n (lam : ℝ)) * (G.degSum (outBall G A u (d : ℝ) (i - 1)) : ℝ)) :=
    fun i => and_congr_right fun _ => stopCond_nat_iff_real hlam
  unfold stopOut iOut
  split_ifs with h1 h2 h2
  · exact Nat.find_congr' (hiff _)
  · exfalso; obtain ⟨i, hi⟩ := h1; exact h2 ⟨i, (hiff i).mp hi⟩
  · exfalso; obtain ⟨i, hi⟩ := h2; exact h1 ⟨i, (hiff i).mpr hi⟩
  · rfl

/-- `stopIn` with `a = lam`, `b = lam + 9 * Nat.clog 2 G.n` equals `iIn`. -/
theorem stopIn_eq_iIn {G : Graph} {A : Finset ℕ} {u d lam : ℕ} (hlam : 1 ≤ lam) :
    stopIn G A u d lam (lam + 9 * Nat.clog 2 G.n) = iIn G A u (d : ℝ) (lam : ℝ) := by
  have hiff : ∀ i,
      (1 ≤ i ∧ lam * G.degSum (inBall G A u (d : ℝ) i) ≤
        (lam + 9 * Nat.clog 2 G.n) * G.degSum (inBall G A u (d : ℝ) (i - 1))) ↔
      (1 ≤ i ∧ (G.degSum (inBall G A u (d : ℝ) i) : ℝ) ≤
        (1 + eps' G.n (lam : ℝ)) * (G.degSum (inBall G A u (d : ℝ) (i - 1)) : ℝ)) :=
    fun i => and_congr_right fun _ => stopCond_nat_iff_real hlam
  unfold stopIn iIn
  split_ifs with h1 h2 h2
  · exact Nat.find_congr' (hiff _)
  · exfalso; obtain ⟨i, hi⟩ := h1; exact h2 ⟨i, (hiff i).mp hi⟩
  · exfalso; obtain ⟨i, hi⟩ := h2; exact h1 ⟨i, (hiff i).mpr hi⟩
  · rfl

/-! ## Clamping the radius `d` to `min d (G.n * G.maxWeight + 1)` -/

/-- Effective clamped radius `min d (G.n * G.maxWeight + 1)`. -/
def clampD (G : Graph) (d : ℕ) : ℕ := min d (G.n * G.maxWeight + 1)

private theorem dist_induce_le_diam {G : Graph} (hn : G.IsNonneg) (A : Finset ℕ) {u v : ℕ}
    (hreach : (G.induce A).Reaches u v) :
    (G.induce A).dist u v ≤ ((((G.n - 1) * G.maxWeight : ℕ) : ℝ) : EReal) := by
  obtain ⟨p, hp⟩ := hreach
  obtain ⟨q, hq, hnd, -, -⟩ :
      ∃ q, (G.induce A).IsPathFromTo u v q ∧ q.Nodup ∧
        (G.induce A).weight q ≤ (G.induce A).weight p ∧ ∀ x ∈ q, x ∈ p := by
    rcases Graph.exists_simple_or_negCycle hp with hsimp | ⟨c, hc, _⟩
    · exact hsimp
    · exact absurd hc (Graph.no_negCycle_of_isNonneg (isNonneg_induce hn A) c)
  have hwt : (G.induce A).weight q ≤ ((G.n - 1 : ℕ) : ℤ) * ((G.induce A).maxWeight : ℤ) :=
    Graph.weight_le_of_simple_path hq.1 hnd
  have hmw : (G.induce A).maxWeight ≤ G.maxWeight := Graph.maxWeight_induce_le G A
  have hle_int : (G.induce A).weight q ≤ (((G.n - 1) * G.maxWeight : ℕ) : ℤ) := by
    have h1 : ((G.n - 1 : ℕ) : ℤ) * ((G.induce A).maxWeight : ℤ) ≤
        ((G.n - 1 : ℕ) : ℤ) * (G.maxWeight : ℤ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hmw) (Int.natCast_nonneg _)
    have h2 : (((G.n - 1) * G.maxWeight : ℕ) : ℤ) =
        ((G.n - 1 : ℕ) : ℤ) * (G.maxWeight : ℤ) := by push_cast; rfl
    omega
  exact le_trans (Graph.dist_le_weight hq) (by exact_mod_cast hle_int)

/-- Clamping `d` to `clampD G d` does not change `outBall G A u d i`. -/
theorem outBall_clampD {G : Graph} (hn : G.IsNonneg) (A : Finset ℕ) (u d i : ℕ) :
    outBall G A u (clampD G d : ℝ) i = outBall G A u (d : ℝ) i := by
  by_cases hle : d ≤ G.n * G.maxWeight + 1
  · simp [clampD, Nat.min_eq_left hle]
  · have hclamp : clampD G d = G.n * G.maxWeight + 1 := Nat.min_eq_right (by omega)
    rw [hclamp]
    cases i with
    | zero => simp [outBall]
    | succ k =>
      ext v
      simp only [outBall, Graph.mem_ballOut_iff]
      constructor
      · rintro ⟨hv, hdist⟩
        refine ⟨hv, le_trans hdist (EReal.coe_le_coe_iff.2 ?_)⟩
        have hd_le : ((G.n * G.maxWeight + 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : G.n * G.maxWeight + 1 ≤ d)
        exact mul_le_mul_of_nonneg_left hd_le (Nat.cast_nonneg _)
      · rintro ⟨hv, hdist⟩
        have hreach : (G.induce A).Reaches u v :=
          Graph.dist_lt_top_iff.1 (lt_of_le_of_lt hdist (EReal.coe_lt_top _))
        refine ⟨hv, le_trans (dist_induce_le_diam hn A hreach) (EReal.coe_le_coe_iff.2 ?_)⟩
        have h1 : (G.n - 1) * G.maxWeight ≤ (k + 1) * (G.n * G.maxWeight + 1) := by
          have hsub : (G.n - 1) * G.maxWeight ≤ G.n * G.maxWeight :=
            Nat.mul_le_mul_right _ (Nat.sub_le _ _)
          have hpos : 1 ≤ k + 1 := Nat.succ_pos k
          have hm := Nat.mul_le_mul_right (G.n * G.maxWeight + 1) hpos
          omega
        exact_mod_cast h1

/-- Clamping `d` to `clampD G d` does not change `inBall G A u d i`. -/
theorem inBall_clampD {G : Graph} (hv : G.IsValid) (hn : G.IsNonneg) (A : Finset ℕ) (u d i : ℕ) :
    inBall G A u (clampD G d : ℝ) i = inBall G A u (d : ℝ) i := by
  rw [← outBall_reverse hv, ← outBall_reverse hv]
  have hmw_rev : G.reverse.maxWeight = G.maxWeight := by
    unfold Graph.maxWeight Graph.reverse
    rw [List.map_map]
    rfl
  have hc : clampD G d = clampD G.reverse d := by
    unfold clampD
    rw [hmw_rev]
    rfl
  rw [hc]
  exact outBall_clampD (Graph.isNonneg_reverse hn) A u d i

/-- Clamping `d` to `clampD G d` does not change `iOut`. -/
theorem iOut_clampD {G : Graph} (hn : G.IsNonneg) (A : Finset ℕ) (u d : ℕ) (lam : ℝ) :
    iOut G A u (clampD G d : ℝ) lam = iOut G A u (d : ℝ) lam := by
  have heq : ∀ i, outBall G A u (clampD G d : ℝ) i = outBall G A u (d : ℝ) i :=
    outBall_clampD hn A u d
  have hiff : ∀ i,
      (1 ≤ i ∧ (G.degSum (outBall G A u (clampD G d : ℝ) i) : ℝ) ≤
        (1 + eps' G.n lam) * (G.degSum (outBall G A u (clampD G d : ℝ) (i - 1)) : ℝ)) ↔
      (1 ≤ i ∧ (G.degSum (outBall G A u (d : ℝ) i) : ℝ) ≤
        (1 + eps' G.n lam) * (G.degSum (outBall G A u (d : ℝ) (i - 1)) : ℝ)) := fun i => by
    rw [heq i, heq (i - 1)]
  unfold iOut
  split_ifs with h1 h2 h2
  · exact Nat.find_congr' (hiff _)
  · exfalso; obtain ⟨i, hi⟩ := h1; exact h2 ⟨i, (hiff i).mp hi⟩
  · exfalso; obtain ⟨i, hi⟩ := h2; exact h1 ⟨i, (hiff i).mpr hi⟩
  · rfl

/-- Clamping `d` to `clampD G d` does not change `iIn`. -/
theorem iIn_clampD {G : Graph} (hv : G.IsValid) (hn : G.IsNonneg) (A : Finset ℕ) (u d : ℕ) (lam : ℝ) :
    iIn G A u (clampD G d : ℝ) lam = iIn G A u (d : ℝ) lam := by
  have heq : ∀ i, inBall G A u (clampD G d : ℝ) i = inBall G A u (d : ℝ) i :=
    inBall_clampD hv hn A u d
  have hiff : ∀ i,
      (1 ≤ i ∧ (G.degSum (inBall G A u (clampD G d : ℝ) i) : ℝ) ≤
        (1 + eps' G.n lam) * (G.degSum (inBall G A u (clampD G d : ℝ) (i - 1)) : ℝ)) ↔
      (1 ≤ i ∧ (G.degSum (inBall G A u (d : ℝ) i) : ℝ) ≤
        (1 + eps' G.n lam) * (G.degSum (inBall G A u (d : ℝ) (i - 1)) : ℝ)) := fun i => by
    rw [heq i, heq (i - 1)]
  unfold iIn
  split_ifs with h1 h2 h2
  · exact Nat.find_congr' (hiff _)
  · exfalso; obtain ⟨i, hi⟩ := h1; exact h2 ⟨i, (hiff i).mp hi⟩
  · exfalso; obtain ⟨i, hi⟩ := h2; exact h1 ⟨i, (hiff i).mpr hi⟩
  · rfl

/-! ## Exact integer Case 1 test (`case1Test`) -/

/-- Exact integer characterization of the Case 1 threshold `x < (1 - 1 / √lam) * y`:
for `x y lam : ℕ` with `1 ≤ lam`,
`(x < y ∧ (y * y) / ((y - x) * (y - x)) < lam) ↔ (x : ℝ) < (1 - eps (lam : ℝ)) * (y : ℝ)`. -/
theorem case1Test_iff {x y lam : ℕ} (hlam : 1 ≤ lam) :
    (x < y ∧ (y * y) / ((y - x) * (y - x)) < lam) ↔
      (x : ℝ) < (1 - eps (lam : ℝ)) * (y : ℝ) := by
  have hlamR : (0 : ℝ) < (lam : ℝ) := by exact_mod_cast (by omega : 0 < lam)
  have hsqrt_pos : (0 : ℝ) < Real.sqrt (lam : ℝ) := Real.sqrt_pos.2 hlamR
  have heps_pos : (0 : ℝ) < eps (lam : ℝ) := by unfold eps; exact div_pos one_pos hsqrt_pos
  constructor
  · rintro ⟨hxy, hdiv⟩
    have hdiff_pos : 0 < (y - x) * (y - x) := Nat.mul_pos (by omega) (by omega)
    have hlt_nat : y * y < lam * ((y - x) * (y - x)) :=
      (Nat.div_lt_iff_lt_mul hdiff_pos).1 hdiv
    have hltR : ((y : ℝ)) ^ 2 < ((y - x : ℕ) : ℝ) ^ 2 * (lam : ℝ) := by
      have hcast : ((y * y : ℕ) : ℝ) < ((lam * ((y - x) * (y - x)) : ℕ) : ℝ) := by
        exact_mod_cast hlt_nat
      push_cast at hcast
      nlinarith
    have hsubR : ((y - x : ℕ) : ℝ) = (y : ℝ) - (x : ℝ) := by
      rw [Nat.cast_sub (le_of_lt hxy)]
    rw [hsubR] at hltR
    have hsq_rhs : ((y : ℝ) - (x : ℝ)) ^ 2 * (lam : ℝ) = (((y : ℝ) - (x : ℝ)) * Real.sqrt (lam : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (le_of_lt hlamR)]
    rw [hsq_rhs] at hltR
    have hxyR : (x : ℝ) < (y : ℝ) := by exact_mod_cast hxy
    have hdiff_nn : 0 ≤ ((y : ℝ) - (x : ℝ)) * Real.sqrt (lam : ℝ) :=
      mul_nonneg (by linarith) (le_of_lt hsqrt_pos)
    have hlt_lin : (y : ℝ) < ((y : ℝ) - (x : ℝ)) * Real.sqrt (lam : ℝ) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) y]
    have hdiv_lt : (y : ℝ) / Real.sqrt (lam : ℝ) < (y : ℝ) - (x : ℝ) :=
      (div_lt_iff₀ hsqrt_pos).2 hlt_lin
    unfold eps
    have : (1 - 1 / Real.sqrt (lam : ℝ)) * (y : ℝ) = (y : ℝ) - (y : ℝ) / Real.sqrt (lam : ℝ) := by
      ring
    linarith
  · intro hreal
    have hy_nn : (0 : ℝ) ≤ (y : ℝ) := Nat.cast_nonneg _
    have hxyR : (x : ℝ) < (y : ℝ) := by nlinarith
    have hxy : x < y := by exact_mod_cast hxyR
    refine ⟨hxy, ?_⟩
    have hdiff_pos : 0 < (y - x) * (y - x) := Nat.mul_pos (by omega) (by omega)
    rw [Nat.div_lt_iff_lt_mul hdiff_pos]
    unfold eps at hreal
    have hdiv_lt : (y : ℝ) / Real.sqrt (lam : ℝ) < (y : ℝ) - (x : ℝ) := by
      have : (1 - 1 / Real.sqrt (lam : ℝ)) * (y : ℝ) = (y : ℝ) - (y : ℝ) / Real.sqrt (lam : ℝ) := by
        ring
      linarith
    have hlt_lin : (y : ℝ) < ((y : ℝ) - (x : ℝ)) * Real.sqrt (lam : ℝ) :=
      (div_lt_iff₀ hsqrt_pos).1 hdiv_lt
    have hsq : (y : ℝ) ^ 2 < (((y : ℝ) - (x : ℝ)) * Real.sqrt (lam : ℝ)) ^ 2 := by
      nlinarith
    rw [mul_pow, Real.sq_sqrt (le_of_lt hlamR)] at hsq
    have hsubR : ((y - x : ℕ) : ℝ) = (y : ℝ) - (x : ℝ) := by
      rw [Nat.cast_sub (le_of_lt hxy)]
    have hcast : ((y * y : ℕ) : ℝ) < ((lam * ((y - x) * (y - x)) : ℕ) : ℝ) := by
      push_cast
      rw [hsubR]
      nlinarith
    exact_mod_cast hcast

/-- Exact `O(1)` word-RAM procedure deciding `degB < (1 - 1 / √lam) * degA`.
Returns `1` iff the condition holds, `0` otherwise. Never overflows when `degA * degA < 2 ^ w`. -/
wram_def case1Test (degB, degA, lam) {
  ans := 0
  if degB < degA {
    diff := degA - degB
    num := degA * degA
    den := diff * diff
    q := num / den
    if q < lam {
      ans := 1
    }
  }
  return ans
}

def case1TestSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ) where
  pre := fun (degB, degA, lam) args =>
    ⌜args = [degB, degA, lam] ∧ 1 ≤ lam ∧ lam < 2 ^ w ∧
      degB < 2 ^ w ∧ degA < 2 ^ w ∧ degA * degA < 2 ^ w ∧ 1 < 2 ^ w⌝
  post := fun (degB, degA, lam) args r =>
    ⌜args = [degB, degA, lam] ∧ (r = 0 ∨ r = 1) ∧
      (r = 1 ↔ (degB : ℝ) < (1 - eps (lam : ℝ)) * (degA : ℝ))⌝

theorem case1Test_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some case1Test) :
    Meets w p f ((case1TestSpec w).withCost fun _ _ => 60) := by
  sep_enter ⟨degB, degA, lam⟩ with hlam hlamw hBw hAw hsq hw1
  sep_step
  sep_step
  · have hdiff_le : degA - degB ≤ degA := Nat.sub_le _ _
    have hden_le : (degA - degB) * (degA - degB) ≤ degA * degA :=
      Nat.mul_le_mul hdiff_le hdiff_le
    have hden_lt : (degA - degB) * (degA - degB) < 2 ^ w := by wr_omega
    have hq_le : degA * degA / ((degA - degB) * (degA - degB)) ≤ degA * degA :=
      Nat.div_le_self _ _
    have hq_lt : degA * degA / ((degA - degB) * (degA - degB)) < 2 ^ w := by wr_omega
    sep_run
    · subst hq; subst hden
      exact ⟨fun _ => (case1Test_iff hlam).1 ⟨hcond, hcond_1⟩, fun _ => rfl⟩
    · subst hq; subst hden
      constructor
      · intro h; omega
      · intro h
        have h2 := (case1Test_iff hlam).2 h
        wr_omega
  · sep_run
    constructor
    · intro h; omega
    · intro h
      have h2 := (case1Test_iff hlam).2 h
      wr_omega

theorem case1Test_meetsO {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some case1Test) :
    MeetsO w p f (case1TestSpec w) fun _ _ => 1 :=
  MeetsO.of_meets (case1Test_meets hp) (by wram_dominated)

/-! ## Maximum element of an array (`maxArr`) -/

/-- Compute `xs.foldr max 0` over an array `a` of length `m` in `O(m + 1)` time. -/
wram_def maxArr (a, m) {
  mx := 0
  for i in 0 .. m {
    v := mem[a + i]
    if mx < v {
      mx := v
    }
  }
  return mx
}

private theorem foldr_max_take_succ {xs : List ℕ} {i : ℕ} (hi : i < xs.length) :
    (xs.take (i + 1)).foldr max 0 = max ((xs.take i).foldr max 0) xs[i] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.foldr_append]
  simp only [List.foldr_cons, List.foldr_nil]
  have hmax0 : max xs[i] 0 = xs[i] := Nat.max_eq_left (Nat.zero_le _)
  rw [hmax0]
  have haux : ∀ (l : List ℕ) (b : ℕ), l.foldr max b = max (l.foldr max 0) b := by
    intro l b
    induction l with
    | nil => simp
    | cons x rest ih =>
      simp only [List.foldr_cons, ih, max_assoc]
  exact haux (xs.take i) xs[i]

def maxArrSpec : Spec (List ℕ) where
  pre := fun xs args => ⨆ a : ℕ,
    ⌜args = [a, xs.length]⌝ * Assn.list a xs
  post := fun xs args r => ⨆ a : ℕ,
    ⌜args = [a, xs.length] ∧ r = xs.foldr max 0⌝ * Assn.list a xs

theorem maxArr_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some maxArr) :
    Meets w p f (maxArrSpec.withCost fun xs _ => 35 * xs.length + 25) := by
  sep_enter xs
  sep_step
  sep_for (fun i (v : ℕ) =>
    ⟨[a, xs.length, (xs.take i).foldr max 0, i, v], i ≤ xs.length,
     25 * (xs.length - i) + 5, [Assn.list a xs]⟩) with v
  · sep_run
    · rw [foldr_max_take_succ hhi, max_eq_right (le_of_lt hcond)]
    · rw [foldr_max_take_succ hhi, max_eq_left (by wr_omega)]
  · sep_run

theorem maxArr_meetsO {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some maxArr) :
    MeetsO w p f maxArrSpec fun xs _ => xs.length + 1 :=
  MeetsO.of_meets (maxArr_meets hw hp) (by wram_dominated)

/-- For a valid nonnegative graph `G`, `(wTargetsNat G).foldr max 0 = G.maxWeight`. -/
theorem foldr_max_wTargetsNat_eq_maxWeight {G : Graph} (hv : G.IsValid) (hn : G.IsNonneg) :
    (wTargetsNat G).foldr max 0 = G.maxWeight := by
  have hperm := csrEdges_perm hv.1
  have hwtNat : wTargetsNat G = (csrEdges G).map fun e => e.2.2.toNat := by
    simp only [csrEdges, wTargetsNat, outWts, List.map_flatMap]
    apply List.flatMap_congr; intro u _
    rw [List.map_map, List.map_map]; rfl
  have htoNat : ∀ e ∈ G.edges, e.2.2.toNat = e.2.2.natAbs := fun e he => by
    have h0 := hn e he
    omega
  have hmap_eq : (G.edges.map fun e => e.2.2.toNat) = (G.edges.map fun e => e.2.2.natAbs) :=
    List.map_congr_left htoNat
  have hperm_map : (wTargetsNat G).Perm (G.edges.map fun e => e.2.2.natAbs) := by
    rw [hwtNat, ← hmap_eq]
    exact hperm.map _
  have hfold_perm : ∀ {l₁ l₂ : List ℕ}, l₁.Perm l₂ → l₁.foldr max 0 = l₂.foldr max 0 := by
    intro l₁ l₂ hp
    induction hp with
    | nil => rfl
    | cons x _ ih => simp only [List.foldr_cons, ih]
    | swap x y l => simp only [List.foldr_cons]; omega
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
  exact hfold_perm hperm_map

/-! ## Module -/

/-- Module bundling `case1Test` and `maxArr`. -/
def intTestsMod : Module String := ⟨[
  ("case1Test", fun _ => case1Test),
  ("maxArr", fun _ => maxArr)
]⟩

theorem intTestsMod_noRand : intTestsMod.NoRand := by
  unfold intTestsMod
  wram_no_rand

theorem intTestsMod_meetsO {w : ℕ} {p : Program} {idx : String → ℕ} (hw : 1 < 2 ^ w)
    (hp : intTestsMod.Placed p idx) :
    MeetsO w p (idx "case1Test") (case1TestSpec w) (fun _ _ => 1) ∧
    MeetsO w p (idx "maxArr") maxArrSpec (fun xs _ => xs.length + 1) := by
  have hc := hp.get (n := "case1Test") (b := fun _ => case1Test) (by simp [intTestsMod])
  have hm := hp.get (n := "maxArr") (b := fun _ => maxArr) (by simp [intTestsMod])
  exact ⟨case1Test_meetsO hc, maxArr_meetsO hw hm⟩

end NegSSSP.PathCover
