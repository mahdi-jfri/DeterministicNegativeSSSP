module

public import WordRAM.Sep.Tactic
public import WordRAM.Sep.CostSpec
public import WordRAM.Std.Array
public import WordRAM.Syntax
public import WordRAM.Module
public import NegSSSP.Spec.Programs
public import NegSSSP.Reduction.Threshold
public import NegSSSP.Reduction.Prog.Scaling

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import NegSSSP.Graph.Path

/-!
# Deterministic threshold search on WordRAM (`NegSSSP.Reduction.slowThreshold`)

This file implements deterministic `slowThreshold` ([BCF23, `alg:slow-threshold`,
`lem:slow-threshold`], with 1-call `checkedScaleProg` in place of `TestScale` and exact
`scalingPotentialProg` in place of `DetectNegCycle`) on WordRAM:

1. `baseThresholdProg`: given `G` with weights `≥ -B` (`B ≤ 48`), scans `t = B - 1, …, 0` calling
   `scalingPotentialProg` on `shiftWeights G t`, stopping at the first `t` with a negative cycle
   and returning `t + 1` (or `0` if none).
2. `thresholdStepProg`: one recursive step of `slowThresholdLoop` (when `48 < curB`), setting
   `M = (curB + 1) / 2`, `R = curB - M`, `Ws = R / 3 + 1`, shifting `G_cur` by `M` into `nextWtM`,
   running `checkedScaleProg` on `(GM, Ws)`, and if `ok = 1`, adjusting `G_cur` into `nextWtAdj`.
3. `slowThresholdLoopProg`: iterative `while` loop calling `thresholdStepProg` at most `fuel` times
   until `curB ≤ 48`, then finishing with `baseThresholdProg`.
4. `slowThresholdProg`: computes `B := minNegWeight G` and `fuel := 9 * (Nat.log 2 B + 1)`, then
   calls `slowThresholdLoopProg` to write `Mstar` with `IsThreshold G Mstar ∧ Mstar ≤ minNegWeight G`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std NegSSSP NegSSSP.Graph NegSSSP.Wram NegSSSP.Spec

namespace NegSSSP.Reduction

/-! ## Word-size, space, and cost bounds -/

/-- Word-size precondition for `slowThresholdLoopProg` and `slowThresholdProg` on `(G, B)`. -/
def ThresholdFits (G : Graph) (B w : ℕ) : Prop :=
  let U := G.maxWeight + (12 * G.n + 1) * B
  2 * ((G.n + 1) ^ 2 + 28 * (G.n + 1) ^ 2 * (U + 48) + 6) < 2 ^ w ∧
  (G.n + 3) ^ (2 * restrictedSSSPFit) < 2 ^ w ∧
  G.m + G.n < 2 ^ w

/-- Heap cells per iteration of `baseThresholdProg`. -/
def baseIterSpace (S E n m : ℕ) : ℕ :=
  m + n + 1 + scalingPotSpace S E n m 48

/-- Heap cells used by `baseThresholdProg`. -/
def baseThresholdSpace (S E n m B : ℕ) : ℕ :=
  B * baseIterSpace S E n m

/-- Time per iteration of `baseThresholdProg`. -/
def baseIterCost (C_rs n m : ℕ) : ℕ :=
  scalingPotCost C_rs n m 48 + 100 * m + 180

/-- Time bound of `baseThresholdProg`. -/
def baseThresholdCost (C_rs n m B : ℕ) : ℕ :=
  B * baseIterCost C_rs n m + 80

/-- Heap cells per iteration of `slowThresholdLoopProg`. -/
def thresholdIterSpace (S E n m : ℕ) : ℕ :=
  2 * m + 1 + n + csStepSpace S E n m

/-- Heap cells used by `slowThresholdLoopProg`. -/
def thresholdLoopSpace (S E n m fuel : ℕ) : ℕ :=
  m + fuel * thresholdIterSpace S E n m + baseThresholdSpace S E n m 48

/-- Time per step of `thresholdStepProg`. -/
def thresholdStepCost (C_rs n m : ℕ) : ℕ :=
  csStepCost C_rs n m + 230 * m + 80 * n + 160

/-- Time per iteration of `slowThresholdLoopProg`. -/
def thresholdIterCost (C_rs n m : ℕ) : ℕ :=
  thresholdStepCost C_rs n m + 120

/-- Time bound of `slowThresholdLoopProg`. -/
def thresholdLoopCost (C_rs n m fuel : ℕ) : ℕ :=
  fuel * thresholdIterCost C_rs n m + baseThresholdCost C_rs n m 48 +
    25 * m + 100

/-- Heap cells used by `slowThresholdProg`. -/
def slowThresholdSpace (S E n m Wneg : ℕ) : ℕ :=
  thresholdLoopSpace S E n m (thresholdIterCount Wneg)

/-- Time bound of `slowThresholdProg`. -/
def slowThresholdCost (C_rs n m Wneg : ℕ) : ℕ :=
  thresholdLoopCost C_rs n m (thresholdIterCount Wneg) +
    60 * m + 20 * Nat.size Wneg + 200

/-! ## Pure arithmetic helper lemmas -/

private theorem free_split_of_le_th (a k r : ℕ) (hk : k ≤ r) :
    Assn.free a r = Assn.free a k * Assn.free (a + k) (r - k) := by
  unfold Assn.free
  have heq : r = k + (r - k) := by omega
  conv_lhs => rw [heq]
  exact list_replicate_split a k (r - k)

private theorem scalingPotSpace_mono {S E n m a b : ℕ} (h : a ≤ b) :
    scalingPotSpace S E n m a ≤ scalingPotSpace S E n m b := by
  unfold scalingPotSpace scalingLoopSpace scalingIterCount
  have hlog : Nat.log 2 (4 * n * a) ≤ Nat.log 2 (4 * n * b) :=
    Nat.log_mono_right (Nat.mul_le_mul_left (4 * n) h)
  have hmul : (2 * (Nat.log 2 (4 * n * a) + 1)) * scalingIterSpace S E n m ≤
      (2 * (Nat.log 2 (4 * n * b) + 1)) * scalingIterSpace S E n m :=
    Nat.mul_le_mul_right _ (by omega)
  omega

private theorem nat_size_mono {a b : ℕ} (h : a ≤ b) : a.size ≤ b.size := by
  rw [Nat.size_le]
  exact lt_of_le_of_lt h (Nat.lt_size_self b)

private theorem scalingPotCost_mono {C_rs n m a b : ℕ} (h : a ≤ b) :
    scalingPotCost C_rs n m a ≤ scalingPotCost C_rs n m b := by
  unfold scalingPotCost scalingLoopCost scalingIterCount
  have hle : 4 * n * a ≤ 4 * n * b := Nat.mul_le_mul_left (4 * n) h
  have hlog : Nat.log 2 (4 * n * a) ≤ Nat.log 2 (4 * n * b) := Nat.log_mono_right hle
  have hsize : Nat.size (4 * n * a) ≤ Nat.size (4 * n * b) := nat_size_mono hle
  have hmul : (2 * (Nat.log 2 (4 * n * a) + 1)) * scalingIterCost C_rs n m ≤
      (2 * (Nat.log 2 (4 * n * b) + 1)) * scalingIterCost C_rs n m :=
    Nat.mul_le_mul_right _ (by omega)
  omega

private theorem cs_cost_le_csStepCost_th {C_rs : ℕ}
    {G : Graph} (hG : G.IsValid) {W : ℕ} (hW : 0 < W)
    (hlow : ∀ e ∈ G.edges, -(3 * (W : ℤ)) < e.2.2) :
    let H_trim := trimHeavyEdges (buildScaleGraph G W)
    C_rs * restrictedSSSPCost H_trim +
      600 * G.m + 1450 * G.n + 2000 ≤ csStepCost C_rs G.n G.m := by
  have hc1 := restrictedSSSPCost_scaleCall_le hG hW hlow
  unfold csStepCost
  have hmul1 : C_rs * restrictedSSSPCost (trimHeavyEdges (buildScaleGraph G W)) ≤
      C_rs * rsCallCostBound G.n G.m := Nat.mul_le_mul_left C_rs hc1
  omega

private theorem thresholdFits_scalingPotFits {G : Graph} {B t w : ℕ}
    (ht : t ≤ 48) (hfits : ThresholdFits G B w) :
    ScalingPotFits (shiftWeights G (t : ℤ)) w := by
  obtain ⟨hf1, hf2, hmn⟩ := hfits
  have hmw : (shiftWeights G (t : ℤ)).maxWeight ≤ G.maxWeight + 48 := by
    have := shiftWeights_maxWeight_le G (t : ℤ)
    have ht_abs : (t : ℤ).natAbs = t := Int.natAbs_natCast t
    omega
  have hU_ge : G.maxWeight ≤ G.maxWeight + (12 * G.n + 1) * B := Nat.le_add_right _ _
  have hpoly :
      4 * G.n * (shiftWeights G (t : ℤ)).maxWeight +
        24 * (G.n + 1) ^ 2 * (shiftWeights G (t : ℤ)).maxWeight ≤
      28 * (G.n + 1) ^ 2 * (G.maxWeight + (12 * G.n + 1) * B + 48) := by
    set W := (shiftWeights G (t : ℤ)).maxWeight
    set U := G.maxWeight + (12 * G.n + 1) * B
    have hWle : W ≤ U + 48 := by omega
    have h1 : 4 * G.n * W ≤ 4 * (G.n + 1) ^ 2 * (U + 48) := by
      have : G.n ≤ (G.n + 1) ^ 2 := by nlinarith
      nlinarith
    have h2 : 24 * (G.n + 1) ^ 2 * W ≤ 24 * (G.n + 1) ^ 2 * (U + 48) := by nlinarith
    have hsum : 4 * (G.n + 1) ^ 2 * (U + 48) + 24 * (G.n + 1) ^ 2 * (U + 48) =
        28 * (G.n + 1) ^ 2 * (U + 48) := by ring
    omega
  refine ⟨?_, ?_, ?_⟩
  · change 2 * ((G.n + 1) ^ 2 + 4 * G.n * (shiftWeights G (t : ℤ)).maxWeight +
      24 * (G.n + 1) ^ 2 * (shiftWeights G (t : ℤ)).maxWeight + 6) < 2 ^ w
    omega
  · exact hf2
  · rw [shiftWeights_m]; exact hmn

private theorem thresholdFits_shift_encInt_lt {G : Graph} {B M w : ℕ}
    (hM : M ≤ max B 48) (hfits : ThresholdFits G B w) :
    ∀ z ∈ (List.range G.n).flatMap (outWts G), encInt (z + (M : ℤ)) < 2 ^ w := by
  intro z hz
  have hz_abs : z.natAbs ≤ G.maxWeight := by
    simp only [List.mem_flatMap, List.mem_range, outWts, List.mem_map] at hz
    rcases hz with ⟨u, _, ⟨v, w'⟩, hmem, rfl⟩
    have hmemE : (u, v, w') ∈ G.edges := by
      simp only [outEdges, List.mem_map, List.mem_filter] at hmem
      rcases hmem with ⟨⟨a, b, c⟩, ⟨he, hf⟩, heq⟩
      have ha : a = u := by simpa using hf
      subst ha
      cases heq; exact he
    have := abs_le_maxWeight hmemE
    dsimp only at this
    omega
  have h1 : (z + (M : ℤ)).natAbs ≤ G.maxWeight + M := by omega
  have h2 : G.maxWeight + M ≤ G.maxWeight + (12 * G.n + 1) * B + 48 := by
    have : B ≤ (12 * G.n + 1) * B := Nat.le_mul_of_pos_left B (Nat.succ_pos _)
    omega
  have h3 : G.maxWeight + (12 * G.n + 1) * B + 48 ≤
      28 * (G.n + 1) ^ 2 * (G.maxWeight + (12 * G.n + 1) * B + 48) :=
    Nat.le_mul_of_pos_left _ (by positivity)
  have hf1 := hfits.1
  exact encInt_lt_of_natAbs_lt (by omega)

private theorem thresholdFits_checkedScaleFits {G : Graph} {B w : ℕ}
    (hB : 48 < B) (hfits : ThresholdFits G B w) :
    let M := (B + 1) / 2
    let R := B - M
    let Ws := R / 3 + 1
    CheckedScaleFits (shiftWeights G (M : ℤ)) Ws w := by
  intro M R Ws
  obtain ⟨hf1, hf2, hmn⟩ := hfits
  have hMWs : M + Ws ≤ B := by omega
  have hWs_le : Ws ≤ B := by omega
  have hGM_mw : (shiftWeights G (M : ℤ)).maxWeight ≤ G.maxWeight + M := by
    have := shiftWeights_maxWeight_le G (M : ℤ)
    simpa using this
  have hsum : (shiftWeights G (M : ℤ)).maxWeight + (G.n + 1) * Ws ≤
      G.maxWeight + (12 * G.n + 1) * B := by
    have : M + (G.n + 1) * Ws ≤ (12 * G.n + 1) * B := by nlinarith
    omega
  have hpoly : G.maxWeight + (12 * G.n + 1) * B ≤
      28 * (G.n + 1) ^ 2 * (G.maxWeight + (12 * G.n + 1) * B + 48) := by
    have h1 : G.maxWeight + (12 * G.n + 1) * B ≤ G.maxWeight + (12 * G.n + 1) * B + 48 := by omega
    exact le_trans h1 (Nat.le_mul_of_pos_left _ (by positivity))
  refine ⟨?_, ?_, ?_⟩
  · change 2 * ((G.n + 1) ^ 2 + (shiftWeights G (M : ℤ)).maxWeight + (G.n + 1) * Ws + 6) < 2 ^ w
    omega
  · exact hf2
  · rw [shiftWeights_m]; exact hmn

private theorem thresholdFits_adjustFits {G : Graph} {B w : ℕ} {φ : ℕ → ℤ}
    (hG : EdgesValid G) (hB : 48 < B)
    (hφ : ∀ v < G.n, -((G.n * ((B - (B + 1) / 2) / 3 + 1) : ℕ) : ℤ) ≤ φ v ∧ φ v ≤ 0)
    (hfits : ThresholdFits G B w) :
    AdjustFits w G φ := by
  set Ws := (B - (B + 1) / 2) / 3 + 1
  have hWs_le : Ws ≤ B := by omega
  have hf1 := hfits.1
  have hU_poly : G.maxWeight + (12 * G.n + 1) * B ≤
      28 * (G.n + 1) ^ 2 * (G.maxWeight + (12 * G.n + 1) * B + 48) := by
    have h1 : G.maxWeight + (12 * G.n + 1) * B ≤ G.maxWeight + (12 * G.n + 1) * B + 48 := by omega
    exact le_trans h1 (Nat.le_mul_of_pos_left _ (by positivity))
  have hnWs : G.n * Ws ≤ (12 * G.n + 1) * B := by nlinarith
  intro e he
  have hu := hφ e.1 (hG e he).1
  have hv := hφ e.2.1 (hG e he).2
  have hew := abs_le_maxWeight he
  exact ⟨encInt_lt_of_natAbs_lt (by omega), encInt_lt_of_natAbs_lt (by omega)⟩

private theorem thresholdFits_mono {G₁ G₂ : Graph} {B₁ B₂ w : ℕ}
    (hn : G₁.n = G₂.n) (hm : G₁.m = G₂.m)
    (hU : G₁.maxWeight + (12 * G₁.n + 1) * B₁ ≤ G₂.maxWeight + (12 * G₂.n + 1) * B₂)
    (hfits : ThresholdFits G₂ B₂ w) :
    ThresholdFits G₁ B₁ w := by
  obtain ⟨hf1, hf2, hmn⟩ := hfits
  refine ⟨?_, ?_, ?_⟩
  · rw [hn] at hU ⊢
    have hmul : 28 * (G₂.n + 1) ^ 2 * (G₁.maxWeight + (12 * G₂.n + 1) * B₁ + 48) ≤
        28 * (G₂.n + 1) ^ 2 * (G₂.maxWeight + (12 * G₂.n + 1) * B₂ + 48) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  · rw [hn]; exact hf2
  · rw [hn, hm]; exact hmn

private theorem thresholdFits_enc_M_lt {G : Graph} {B M w : ℕ}
    (hM : M ≤ max B 48) (hfits : ThresholdFits G B w) :
    2 * M < 2 ^ w := by
  have h1 : M ≤ G.maxWeight + (12 * G.n + 1) * B + 48 := by
    have : B ≤ (12 * G.n + 1) * B := Nat.le_mul_of_pos_left B (Nat.succ_pos _)
    omega
  have h2 : G.maxWeight + (12 * G.n + 1) * B + 48 ≤
      28 * (G.n + 1) ^ 2 * (G.maxWeight + (12 * G.n + 1) * B + 48) :=
    Nat.le_mul_of_pos_left _ (by positivity)
  have hf1 := hfits.1
  omega

private theorem threshold_step_arith_ok {G : Graph} {B fuel : ℕ} {φ : ℕ → ℤ}
    (hG : G.IsValid) (hB : 48 < B)
    (hpow : 11 ^ (fuel + 1) * B < 12 ^ (fuel + 1))
    (hφ : ∀ v < G.n, -((G.n * ((B - (B + 1) / 2) / 3 + 1) : ℕ) : ℤ) ≤ φ v ∧ φ v ≤ 0) :
    let M := (B + 1) / 2
    let R := B - M
    let B' := M + 2 * (R / 3) + 1
    B' < B ∧ 11 ^ fuel * B' < 12 ^ fuel ∧
    (G.adjust φ).maxWeight + (12 * G.n + 1) * B' ≤ G.maxWeight + (12 * G.n + 1) * B := by
  intro M R B'
  have hB'_lt : B' < B := by dsimp [B', R, M]; omega
  have hshrink : 12 * B' ≤ 11 * B := by dsimp [B', R, M]; omega
  have hpow' : 11 ^ fuel * B' < 12 ^ fuel := by
    have h1 : 12 * (11 ^ fuel * B') ≤ 11 ^ (fuel + 1) * B := by
      calc 12 * (11 ^ fuel * B') = 11 ^ fuel * (12 * B') := by ring
        _ ≤ 11 ^ fuel * (11 * B) := Nat.mul_le_mul_left _ hshrink
        _ = 11 ^ (fuel + 1) * B := by rw [pow_succ]; ring
    have h2 : 12 ^ (fuel + 1) = 12 * 12 ^ fuel := by rw [pow_succ]; ring
    omega
  have hG'_max : (G.adjust φ).maxWeight ≤ G.maxWeight + G.n * (R / 3 + 1) :=
    adjust_maxWeight_le_of_nonpos hG hφ
  have htel : (R / 3 + 1) + 12 * B' ≤ 12 * B := by dsimp [B', R, M]; omega
  have hmul : G.n * (R / 3 + 1) + 12 * G.n * B' ≤ 12 * G.n * B := by
    have := Nat.mul_le_mul_left G.n htel; linarith
  have hU : (G.adjust φ).maxWeight + (12 * G.n + 1) * B' ≤ G.maxWeight + (12 * G.n + 1) * B := by
    have hL : (12 * G.n + 1) * B' = 12 * G.n * B' + B' := by ring
    have hR : (12 * G.n + 1) * B = 12 * G.n * B + B := by ring
    omega
  exact ⟨hB'_lt, hpow', hU⟩

private theorem threshold_step_arith_fail {G : Graph} {B fuel : ℕ}
    (hB : 48 < B) (hpow : 11 ^ (fuel + 1) * B < 12 ^ (fuel + 1)) :
    let M := (B + 1) / 2
    let R := B - M
    R < B ∧ 11 ^ fuel * R < 12 ^ fuel ∧
    (shiftWeights G (M : ℤ)).maxWeight + (12 * G.n + 1) * R ≤
      G.maxWeight + (12 * G.n + 1) * B := by
  intro M R
  have hR_lt : R < B := by dsimp [R, M]; omega
  have hshrink : 12 * R ≤ 11 * B := by dsimp [R, M]; omega
  have hpow' : 11 ^ fuel * R < 12 ^ fuel := by
    have h1 : 12 * (11 ^ fuel * R) ≤ 11 ^ (fuel + 1) * B := by
      calc 12 * (11 ^ fuel * R) = 11 ^ fuel * (12 * R) := by ring
        _ ≤ 11 ^ fuel * (11 * B) := Nat.mul_le_mul_left _ hshrink
        _ = 11 ^ (fuel + 1) * B := by rw [pow_succ]; ring
    have h2 : 12 ^ (fuel + 1) = 12 * 12 ^ fuel := by rw [pow_succ]; ring
    omega
  have hGM_max : (shiftWeights G (M : ℤ)).maxWeight ≤ G.maxWeight + M := by
    have := shiftWeights_maxWeight_le G (M : ℤ)
    simpa using this
  have hU : (shiftWeights G (M : ℤ)).maxWeight + (12 * G.n + 1) * R ≤
      G.maxWeight + (12 * G.n + 1) * B := by
    have hMR : M + R = B := by dsimp [R, M]; omega
    have hmul : 12 * G.n * R ≤ 12 * G.n * B := Nat.mul_le_mul_left (12 * G.n) (by omega)
    have hL : (12 * G.n + 1) * R = 12 * G.n * R + R := by ring
    have hR : (12 * G.n + 1) * B = 12 * G.n * B + B := by ring
    omega
  exact ⟨hR_lt, hpow', hU⟩

private theorem go_bits_eq0 (a b : ℕ) :
    (if 0 < a then 1 else 0) * (if b = 0 then 1 else 0) = 0 ∨
    (if 0 < a then 1 else 0) * (if b = 0 then 1 else 0) = 1 := by
  split_ifs <;> simp

private theorem go_iff_eq0 (a b : ℕ) :
    (if 0 < a then 1 else 0) * (if b = 0 then 1 else 0) = 1 ↔ (0 < a ∧ b = 0) := by
  split_ifs <;> simp_all

private theorem go_bits_gt48 (a b : ℕ) :
    (if 0 < a then 1 else 0) * (if 48 < b then 1 else 0) = 0 ∨
    (if 0 < a then 1 else 0) * (if 48 < b then 1 else 0) = 1 := by
  split_ifs <;> simp

private theorem go_iff_gt48 (a b : ℕ) :
    (if 0 < a then 1 else 0) * (if 48 < b then 1 else 0) = 1 ↔ (0 < a ∧ 48 < b) := by
  split_ifs <;> simp_all

/-! ## Procedure 1: `baseThresholdProg` -/

/-- Base case of `slowThreshold`: given `G` with weights `≥ -B` (`B ≤ 48`), scans `t = B - 1, …, 0`
calling `scalingPotentialProg` on `shiftWeights G t`, writes `IsThreshold G res` to `resOut`,
and returns the new heap pointer. -/
wram_def baseThresholdProg (addP potP : ℕ) (o, b, wt, n, m, B, resOut, h) {
  curT := B
  done := 0
  res := 0
  go := (0 < curT) * (done == 0)
  while go {
    t := curT - 1
    wtT := h
    phiBuf := h + m
    okCell := h + m + n
    h := h + m + n + 1
    x := addP(wt, wtT, m, 2 * t)
    h := potP(o, b, wtT, n, m, phiBuf, okCell, h)
    ok := mem[okCell]
    if ok == 0 {
      res := curT
      done := 1
    }
    curT := t
    go := (0 < curT) * (done == 0)
  }
  mem[resOut] := res
  return h
}

/-- Loop invariant for `baseThresholdProg`. -/
structure BaseThresholdInv (G : Graph) (B S E h₀ w : ℕ)
    (curT done res go h : ℕ) : Prop where
  hdone : done = 0 ∨ done = 1
  hgo : go = 0 ∨ go = 1
  ht_le : curT ≤ B
  hres_le : res ≤ B
  hdone0_res : done = 0 → res = 0
  hdone0 : done = 0 → ¬ HasNegCycle (shiftWeights G (curT : ℤ))
  hdone1 : done = 1 → IsThreshold G res
  hgo_iff : go = 1 ↔ (0 < curT ∧ done = 0)
  hh_le : h + curT * baseIterSpace S E G.n G.m ≤ h₀ + baseThresholdSpace S E G.n G.m B
  hh_lt : h < 2 ^ w

def baseThresholdSpec (w S E : ℕ) : Spec (Graph × ℕ) where
  pre := fun (G, B) args => ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (resOut : ℕ) (oldRes : ℕ) (h : ℕ),
    ⌜args = [o, b, wt, G.n, G.m, B, resOut, h] ∧
      G.IsValid ∧ B ≤ 48 ∧ (∀ e ∈ G.edges, -(B : ℤ) ≤ e.2.2) ∧
      ThresholdFits G B w ∧
      h + baseThresholdSpace S E G.n G.m B < 2 ^ w⌝ *
      wadj o b wt G * (resOut ↦ oldRes) * Assn.free h (2 ^ w - h)
  post := fun (G, B) args hEnd => ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (resOut : ℕ) (h : ℕ) (Mstar : ℕ),
    ⌜args = [o, b, wt, G.n, G.m, B, resOut, h] ∧
      hEnd ≤ h + baseThresholdSpace S E G.n G.m B ∧
      IsThreshold G Mstar ∧ Mstar ≤ B⌝ *
      wadj o b wt G * (resOut ↦ Mstar) * Assn.gc * Assn.free hEnd (2 ^ w - hEnd)

theorem baseThreshold_meets {w : ℕ} {p : Program} {f addP potP : ℕ}
    {C_rs S E : ℕ}
    (hp : p.procs[f]? = some (baseThresholdProg addP potP))
    (hadd : Meets w p addP ((arrAddConstZSpec w).withCost fun x _ => 75 * x.1.length + 20))
    (hpot : Meets w p potP ((scalingPotentialSpec w S E).withCost fun G _ =>
      scalingPotCost C_rs G.n G.m (minNegWeight G))) :
    Meets w p f ((baseThresholdSpec w S E).withCost fun x _ =>
      baseThresholdCost C_rs x.1.n x.1.m x.2) := by
  sep_enter ⟨G, B⟩ with hG hBle hlow hfits hmem
  have hw2 : 2 < 2 ^ w := by have := hfits.1; omega
  have hB_no : ¬ HasNegCycle (shiftWeights G (B : ℤ)) := by
    refine noNegCycle_of_isNonneg fun e he => ?_
    rcases List.mem_map.mp he with ⟨e', he', rfl⟩
    have := hlow e' he'; dsimp only; omega
  have hgo0_lt : (if 0 < B then 1 else 0) * (if (0 : ℕ) = 0 then 1 else 0) < 2 ^ w := by
    split_ifs <;> omega
  have hwadj_G : wadj o b wt G =
      Assn.list o (offsets G.n (outAdj G)) * Assn.list b (targets G.n (outAdj G)) *
        Assn.list wt (wTargets G) := rfl
  sep_step; sep_step; sep_step; sep_step
  sep_apply (show (resOut ↦ oldRes) ≤ (resOut ↦ oldRes) * Assn.gc from Assn.le_mul_gc _)
  sep_while
    (fun (t : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
      let hCur := t.1
      let curT := t.2.1
      let done := t.2.2.1
      let res := t.2.2.2.1
      let go := t.2.2.2.2.1
      let tv := t.2.2.2.2.2.1
      let wtT := t.2.2.2.2.2.2.1
      let phiBuf := t.2.2.2.2.2.2.2.1
      let okCell := t.2.2.2.2.2.2.2.2.1
      let xv := t.2.2.2.2.2.2.2.2.2.1
      let okv := t.2.2.2.2.2.2.2.2.2.2
      (⟨[o, b, wt, G.n, G.m, B, resOut, hCur, curT, done, res, go, tv, wtT, phiBuf, okCell,
          xv, okv],
        BaseThresholdInv G B S E h w curT done res go hCur,
        (curT * baseIterCost C_rs G.n G.m + 40 : ℕ),
        [wadj o b wt G,
         (resOut ↦ oldRes),
         Assn.gc,
         Assn.free hCur (2 ^ w - hCur)]⟩ : SInv))
    (fun t => t.2.1)
    from (h, B, 0, 0, (if 0 < B then 1 else 0) * (if (0 : ℕ) = 0 then 1 else 0),
      0, 0, 0, 0, 0, 0)
    with ⟨hCur, curT, done, res, go, tv, wtT, phiBuf, okCell, xv, okv⟩
  · -- while body: go = 1 → 0 < curT ∧ done = 0
    have hgo1 : go = 1 := by
      rcases hinv.hgo with h0 | h1
      · omega
      · exact h1
    obtain ⟨ht_pos, hdone0⟩ := hinv.hgo_iff.mp hgo1
    have ht_pred : curT = (curT - 1) + 1 := by omega
    set t := curT - 1
    have ht_le48 : t ≤ 48 := by have := hinv.ht_le; omega
    have hiter_sp : hCur + baseIterSpace S E G.n G.m < 2 ^ w := by
      have h1 : 1 * baseIterSpace S E G.n G.m ≤ curT * baseIterSpace S E G.n G.m :=
        Nat.mul_le_mul_right _ ht_pos
      have := hinv.hh_le; omega
    have hmn1_lt : hCur + G.m + G.n + 1 < 2 ^ w := by unfold baseIterSpace at hiter_sp; omega
    sep_apply free_split_of_le_th hCur (G.m + G.n + 1) (2 ^ w - hCur) (by omega)
    have hsp_buf : Assn.free hCur (G.m + G.n + 1) =
        Assn.list hCur (List.replicate G.m 0) *
        Assn.list (hCur + G.m) (List.replicate G.n 0) *
        ((hCur + G.m + G.n) ↦ 0) := by
      unfold Assn.free
      rw [show G.m + G.n + 1 = G.m + (G.n + 1) by omega,
        list_replicate_split hCur G.m (G.n + 1),
        list_replicate_split (hCur + G.m) G.n 1]
      simp [Assn.list, mul_assoc]
    sep_apply hsp_buf
    have hfree_pot :
        Assn.free (hCur + (G.m + G.n + 1)) (2 ^ w - hCur - (G.m + G.n + 1)) =
          Assn.free (hCur + G.m + G.n + 1) (2 ^ w - (hCur + G.m + G.n + 1)) := by
      congr 1 <;> omega
    sep_apply hfree_pot
    have h2t_lt : 2 * t < 2 ^ w := thresholdFits_enc_M_lt (by omega) hfits
    have h2t_enc : 2 * t = encInt (t : ℤ) := (encInt_ofNat t).symm
    set zs := (List.range G.n).flatMap (outWts G)
    have hzs_len : zs.length = G.m := by
      have := length_wTargets_eq hG.1
      simpa [wTargets, zs] using this
    have hzs_fit : ∀ z ∈ zs, encInt (z + (t : ℤ)) < 2 ^ w :=
      thresholdFits_shift_encInt_lt (by omega) hfits
    have hwt_eq : wTargets G = zs.map encInt := rfl
    sep_apply hwadj_G
    rw [hwt_eq]
    sep_step; sep_step; sep_step; sep_step; sep_step
    have h2t_rw : 2 * (curT - 1) = encInt (t : ℤ) := h2t_enc
    sep_step from (zs, (t : ℤ))
    set Gt := shiftWeights G (t : ℤ)
    have hGt_val : Gt.IsValid := shiftWeights_isValid hG (t : ℤ)
    have hGt_n : Gt.n = G.n := rfl
    have hGt_m : Gt.m = G.m := shiftWeights_m G (t : ℤ)
    have hGt_neg : minNegWeight Gt ≤ 48 := by
      refine minNegWeight_le fun e he => ?_
      rcases List.mem_map.mp he with ⟨e', he', rfl⟩
      have := hlow e' he'; dsimp only; omega
    have hGt_fits : ScalingPotFits Gt w := thresholdFits_scalingPotFits ht_le48 hfits
    have hGt_sp_le : scalingPotSpace S E Gt.n Gt.m (minNegWeight Gt) ≤
        scalingPotSpace S E G.n G.m 48 := by
      rw [hGt_n, hGt_m]; exact scalingPotSpace_mono hGt_neg
    have hGt_cost_le : scalingPotCost C_rs Gt.n Gt.m (minNegWeight Gt) ≤
        scalingPotCost C_rs G.n G.m 48 := by
      rw [hGt_n, hGt_m]; exact scalingPotCost_mono hGt_neg
    have hGt_sp : hCur + G.m + G.n + 1 + scalingPotSpace S E Gt.n Gt.m (minNegWeight Gt) < 2 ^ w := by
      unfold baseIterSpace at hiter_sp; omega
    have hwadj_Gt :
        Assn.list o (offsets G.n (outAdj G)) * Assn.list b (targets G.n (outAdj G)) *
          Assn.list hCur (zs.map fun z => encInt (z + (t : ℤ))) = wadj o b hCur Gt := by
      unfold wadj; rw [hGt_n, outAdj_shiftWeights, wTargets_shiftWeights]; rfl
    sep_apply hwadj_Gt
    sep_step from Gt
    sep_apply hwadj_Gt.symm
    rw [← hwt_eq]
    sep_apply hwadj_G.symm
    sep_step
    have hhh_next :
        h_2 + t * baseIterSpace S E G.n G.m ≤ h + baseThresholdSpace S E G.n G.m B := by
      have h1 : curT * baseIterSpace S E G.n G.m =
          t * baseIterSpace S E G.n G.m + baseIterSpace S E G.n G.m := by
        conv_lhs => rw [ht_pred]; rw [Nat.succ_mul]
      have h2 := hinv.hh_le
      rw [h1] at h2
      unfold baseIterSpace at h2 ⊢
      omega
    have hcost_z : (curT : ℤ) * (baseIterCost C_rs G.n G.m : ℤ) =
        ((curT - 1 : ℕ) : ℤ) * (baseIterCost C_rs G.n G.m : ℤ) +
        ((scalingPotCost C_rs G.n G.m 48 : ℤ) + 100 * G.m + 180) := by
      have h1 : curT * baseIterCost C_rs G.n G.m =
          (curT - 1) * baseIterCost C_rs G.n G.m +
          (scalingPotCost C_rs G.n G.m 48 + 100 * G.m + 180) := by
        conv_lhs => rw [ht_pred]; rw [Nat.succ_mul]
        unfold baseIterCost; rfl
      have h2 := congrArg (Nat.cast (R := ℤ)) h1
      push_cast at h2; exact h2
    have hgo_ok0_lt : (if 0 < t then 1 else 0) * (if (1 : ℕ) = 0 then 1 else 0) < 2 ^ w := by
      split_ifs <;> omega
    have hgo_ok1_lt : (if 0 < t then 1 else 0) * (if done = 0 then 1 else 0) < 2 ^ w := by
      split_ifs <;> omega
    sep_step
    · -- ok == 0: HasNegCycle Gt → IsThreshold G curT
      have hneg_Gt : HasNegCycle Gt := (‹ok = 0 → HasNegCycle Gt›) hcond_1
      have hth_cur : IsThreshold G curT := by
        refine ⟨hinv.hdone0 hdone0, fun M hM => ?_⟩
        exact hasNegCycle_shiftWeights_anti hG (by omega) hneg_Gt
      sep_run
      · refine ⟨Or.inr rfl, go_bits_eq0 t 1, by have := hinv.ht_le; omega, hinv.ht_le,
          fun h0 => by omega, fun h0 => by omega, fun _ => hth_cur, go_iff_eq0 t 1,
          hhh_next, by omega⟩
    · -- ok == 1: ¬ HasNegCycle Gt
      have hok1 : ok = 1 := by
        rcases (‹ok = 0 ∨ ok = 1›) with h0 | h1
        · exact absurd h0 hcond_1
        · exact h1
      obtain ⟨Φ, _, hΦ_ge3, _, _⟩ := (‹ok = 1 → _›) hok1
      have hno_Gt : ¬ HasNegCycle Gt := scalingPotential_noNegCycle_of_ge3 hGt_val hΦ_ge3
      sep_run
      · refine ⟨Or.inl hdone0, go_bits_eq0 t done, by have := hinv.ht_le; omega, hinv.hres_le,
          hinv.hdone0_res, fun _ => hno_Gt, fun h1 => by omega, go_iff_eq0 t done,
          hhh_next, by omega⟩
  · -- while exit: go = 0
    have hnot_go : ¬ (0 < curT ∧ done = 0) := fun h1 => by
      have := hinv.hgo_iff.mpr h1; omega
    have hth_res : IsThreshold G res := by
      rcases hinv.hdone with hd0 | hd1
      · have ht0 : curT = 0 := by omega
        have hres0 : res = 0 := hinv.hdone0_res hd0
        have hno0 : ¬ HasNegCycle (shiftWeights G (0 : ℤ)) := by
          simpa [ht0] using hinv.hdone0 hd0
        rw [hres0]
        exact ⟨hno0, fun M hM => by omega⟩
      · exact hinv.hdone1 hd1
    sep_step
    sep_run
    · have := hinv.hh_le; omega
    · exact hinv.hres_le
  · -- initial credits
    unfold baseThresholdCost; push_cast; wr_omega
  · -- initial invariant
    refine ⟨Or.inl rfl, go_bits_eq0 B 0, le_rfl, Nat.zero_le B, fun _ => rfl, fun _ => hB_no,
      fun h1 => by omega, go_iff_eq0 B 0, by unfold baseThresholdSpace; omega, by omega⟩

/-! ## Procedure 2: `thresholdStepProg` -/

/-- One step of `slowThresholdLoop`: given `G` with weights `≥ -curB` (`48 < curB`), sets
`M = (curB + 1) / 2`, `R = curB - M`, `Ws = R / 3 + 1`, writes `shiftWeights G M` into `nextWtM`,
runs `checkedScaleProg` on `(GM, Ws)`, and if `ok = 1`, writes `G.adjust φ` into `nextWtAdj`. -/
wram_def thresholdStepProg (addP csP adjP : ℕ)
    (o, b, n, m, curWt, curB, nextWtM, nextWtAdj, okOut, h) {
  M := (curB + 1) / 2
  R := curB - M
  Ws := R / 3 + 1
  stepPhi := h
  h := h + n
  x := addP(curWt, nextWtM, m, 2 * M)
  h := csP(o, b, nextWtM, n, m, Ws, stepPhi, okOut, h)
  ok := mem[okOut]
  if ok == 1 {
    x := adjP(o, b, curWt, stepPhi, nextWtAdj, n)
  }
  return h
}

def thresholdStepSpec (w S E : ℕ) : Spec (Graph × ℕ) where
  pre := fun (G, curB) args => ⨆ (o : ℕ) (b : ℕ) (curWt : ℕ) (nextWtM : ℕ) (nextWtAdj : ℕ)
      (okOut : ℕ) (oldOk : ℕ) (h : ℕ),
    ⌜args = [o, b, G.n, G.m, curWt, curB, nextWtM, nextWtAdj, okOut, h] ∧
      G.IsValid ∧ 48 < curB ∧ (∀ e ∈ G.edges, -(curB : ℤ) ≤ e.2.2) ∧
      ThresholdFits G curB w ∧
      h + G.n + csStepSpace S E G.n G.m < 2 ^ w⌝ *
      wadj o b curWt G * Assn.list nextWtM (List.replicate G.m 0) *
      Assn.list nextWtAdj (List.replicate G.m 0) * (okOut ↦ oldOk) * Assn.free h (2 ^ w - h)
  post := fun (G, curB) args hEnd => ⨆ (o : ℕ) (b : ℕ) (curWt : ℕ) (nextWtM : ℕ) (nextWtAdj : ℕ)
      (okOut : ℕ) (h : ℕ) (ok : ℕ) (wtAdjOut : List ℕ),
    let M := (curB + 1) / 2
    let R := curB - M
    let Ws := R / 3 + 1
    let GM := shiftWeights G (M : ℤ)
    ⌜args = [o, b, G.n, G.m, curWt, curB, nextWtM, nextWtAdj, okOut, h] ∧
      (ok = 0 ∨ ok = 1) ∧ h ≤ hEnd ∧ hEnd ≤ h + G.n + csStepSpace S E G.n G.m ∧
      (ok = 1 → ∃ φ : ℕ → ℤ,
        wtAdjOut = wTargets (G.adjust φ) ∧
        (∀ e ∈ (G.adjust φ).edges, -((M + 2 * (R / 3) + 1 : ℕ) : ℤ) ≤ e.2.2) ∧
        (∀ v < G.n, -((G.n * Ws : ℕ) : ℤ) ≤ φ v ∧ φ v ≤ 0)) ∧
      (ok = 0 → HasNegCycle GM)⌝ *
      wadj o b curWt G * Assn.list nextWtM (wTargets GM) *
      Assn.list nextWtAdj wtAdjOut * (okOut ↦ ok) * Assn.gc * Assn.free hEnd (2 ^ w - hEnd)

theorem thresholdStep_meets {w : ℕ} {p : Program} {f addP csP adjP : ℕ}
    {space : ℕ → ℕ → ℕ} {C_rs S E : ℕ}
    (hsp : PolySpaceBounded space S E)
    (hp : p.procs[f]? = some (thresholdStepProg addP csP adjP))
    (hadd : Meets w p addP ((arrAddConstZSpec w).withCost fun x _ => 75 * x.1.length + 20))
    (hcs : Meets w p csP ((checkedScaleSpec w space).withCost fun x _ =>
      let H_trim := trimHeavyEdges (buildScaleGraph x.1 x.2)
      C_rs * restrictedSSSPCost H_trim +
        600 * x.1.m + 1450 * x.1.n + 2000))
    (hadj : Meets w p adjP ((graphAdjustSpec w).withCost fun x _ => 135 * x.1.m + 60 * x.1.n + 30)) :
    Meets w p f ((thresholdStepSpec w S E).withCost fun x _ =>
      thresholdStepCost C_rs x.1.n x.1.m) := by
  sep_enter ⟨G, curB⟩ with hG hB_gt hlow hfits hmem
  set M := (curB + 1) / 2
  set R := curB - M
  set Ws := R / 3 + 1
  set GM := shiftWeights G (M : ℤ)
  have hGM_val : GM.IsValid := shiftWeights_isValid hG (M : ℤ)
  have hGM_n : GM.n = G.n := rfl
  have hGM_m : GM.m = G.m := shiftWeights_m G (M : ℤ)
  have hWs_pos : 0 < Ws := by omega
  have hGM_low3 : ∀ e ∈ GM.edges, -(3 * (Ws : ℤ)) < e.2.2 := by
    intro e he
    rcases List.mem_map.mp he with ⟨e', he', rfl⟩
    have := hlow e' he'; dsimp only; omega
  have hcs_fits : CheckedScaleFits GM Ws w := thresholdFits_checkedScaleFits hB_gt hfits
  have hcs_sp :
      h + G.n + checkedScaleSpace space GM.n GM.m
        (trimHeavyEdges (buildScaleGraph GM Ws)).m < 2 ^ w := by
    have := checkedScaleSpace_le_csStepSpace hsp hGM_val hWs_pos hGM_low3
    rw [hGM_n, hGM_m] at this ⊢; omega
  have hcs_cost_le :
      C_rs * restrictedSSSPCost (trimHeavyEdges (buildScaleGraph GM Ws)) +
        600 * GM.m + 1450 * GM.n + 2000 ≤ csStepCost C_rs G.n G.m := by
    have h1 := cs_cost_le_csStepCost_th (C_rs := C_rs) hGM_val hWs_pos hGM_low3
    rwa [← hGM_n, ← hGM_m]
  have h2M_lt : 2 * M < 2 ^ w := thresholdFits_enc_M_lt (by omega) hfits
  have h2M_enc : 2 * M = encInt (M : ℤ) := (encInt_ofNat M).symm
  have hB1_lt : curB + 1 < 2 ^ w := by
    have := thresholdFits_enc_M_lt (G := G) (B := curB) (M := curB) (by omega) hfits; omega
  have hw2 : 2 < 2 ^ w := by have := hfits.1; omega
  have hw3 : 3 < 2 ^ w := by have := hfits.1; omega
  set zs := (List.range G.n).flatMap (outWts G)
  have hzs_len : zs.length = G.m := by
    have := length_wTargets_eq hG.1
    simpa [wTargets, zs] using this
  have hzs_fit : ∀ z ∈ zs, encInt (z + (M : ℤ)) < 2 ^ w :=
    thresholdFits_shift_encInt_lt (by omega) hfits
  have hwadj_G : wadj o b curWt G =
      Assn.list o (offsets G.n (outAdj G)) * Assn.list b (targets G.n (outAdj G)) *
        Assn.list curWt (zs.map encInt) := rfl
  sep_apply free_split_of_le_th h G.n (2 ^ w - h) (by omega)
  sep_apply (show Assn.free h G.n = Assn.list h (List.replicate G.n 0) from rfl)
  have hfree1 : Assn.free (h + G.n) (2 ^ w - h - G.n) = Assn.free (h + G.n) (2 ^ w - (h + G.n)) := by
    congr 1; omega
  sep_apply hfree1
  sep_apply hwadj_G
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step from (zs, (M : ℤ))
  have hwadj_GM :
      Assn.list o (offsets G.n (outAdj G)) * Assn.list b (targets G.n (outAdj G)) *
        Assn.list nextWtM (zs.map fun z => encInt (z + (M : ℤ))) = wadj o b nextWtM GM := by
    unfold wadj; rw [hGM_n, outAdj_shiftWeights, wTargets_shiftWeights]; rfl
  sep_apply hwadj_GM
  sep_step from (GM, Ws)
  have hcs_end_le : h_2 ≤ h + G.n + csStepSpace S E G.n G.m := by
    have := checkedScaleSpace_le_csStepSpace hsp hGM_val hWs_pos hGM_low3
    rw [hGM_n, hGM_m] at this
    rw [hh_2, hh_1, hGM_n, hGM_m]; omega
  sep_apply hwadj_GM.symm
  sep_apply hwadj_G.symm
  sep_step
  sep_step
  · -- ok == 1: adjust G by φ
    obtain ⟨φ, hφ_enc, hφ_edges, hφ_bnd⟩ := (‹ok = 1 → _›) hcond
    have hφ_bnd' : ∀ v < G.n, -((G.n * Ws : ℕ) : ℤ) ≤ φ v ∧ φ v ≤ 0 := by
      simpa [hGM_n] using hφ_bnd
    have hadj_fits : AdjustFits w G φ := thresholdFits_adjustFits hG.1 hB_gt hφ_bnd' hfits
    have hlow_adj : ∀ e ∈ (G.adjust φ).edges, -((M + 2 * (R / 3) + 1 : ℕ) : ℤ) ≤ e.2.2 := by
      intro e he
      rcases List.mem_map.mp he with ⟨⟨u, v, wt'⟩, hmemE, rfl⟩
      dsimp only
      have hmem' : (u, v, wt' + (M : ℤ) + φ u - φ v) ∈ (GM.adjust φ).edges := by
        rw [Graph.adjust, List.mem_map]
        exact ⟨(u, v, wt' + (M : ℤ)), List.mem_map.mpr ⟨(u, v, wt'), hmemE, rfl⟩, rfl⟩
      have hwt := hφ_edges _ hmem'
      dsimp only at hwt
      omega
    have hG_ev : EdgesValid G := hG.1
    have hφ_enc' : phiWords = encPhi G.n φ := by rw [hφ_enc, hGM_n]
    rw [hφ_enc']
    sep_step from (G, φ)
    sep_run
    · rw [← wTargets_shiftWeights G (M : ℤ)]
    · unfold thresholdStepCost; push_cast; wr_omega
    · exact fun _ => ⟨φ, rfl, hlow_adj, hφ_bnd'⟩
  · -- ok == 0: HasNegCycle GM
    have hok0 : ok = 0 := by
      rcases (‹ok = 0 ∨ ok = 1›) with h0 | h1
      · exact h0
      · exact absurd h1 hcond
    have hneg_GM : HasNegCycle GM := (‹ok = 0 → HasNegCycle GM›) hok0
    sep_run
    · rw [← wTargets_shiftWeights G (M : ℤ)]
    · unfold thresholdStepCost; push_cast; wr_omega

/-! ## Procedure 3: `slowThresholdLoopProg` -/

/-- Iterative deterministic threshold search loop: maintains `(curWt, curB, curM, curFuel)` until
`curB ≤ 48`, then finishes with `baseThresholdProg` and writes `curM + t` to `resOut`. -/
wram_def slowThresholdLoopProg (copyP stepP baseP : ℕ)
    (o, b, wt, n, m, B, fuel, resOut, h) {
  curWt := h
  h := h + m
  x := copyP(wt, curWt, m)
  curB := B
  curM := 0
  curFuel := fuel
  go := (0 < curFuel) * (48 < curB)
  while go {
    wM := h
    okC := h + 2 * m
    h := stepP(o, b, n, m, curWt, curB, wM, wM + m, okC, h + 2 * m + 1)
    x := mem[okC]
    curFuel := curFuel - 1
    if x == 1 {
      curWt := wM + m
      curB := (curB + 1) / 2 + 2 * ((curB - (curB + 1) / 2) / 3) + 1
      go := (0 < curFuel) * (48 < curB)
    } else {
      curWt := wM
      curM := curM + (curB + 1) / 2
      curB := curB - (curB + 1) / 2
      go := (0 < curFuel) * (48 < curB)
    }
  }
  h := baseP(o, b, curWt, n, m, curB, resOut, h)
  x := mem[resOut]
  mem[resOut] := curM + x
  return h
}

/-- Loop invariant for `slowThresholdLoopProg`. -/
structure ThresholdLoopInv (G₀ : Graph) (B₀ fuel₀ S E h₀ w : ℕ)
    (curWt curB curM curFuel go h : ℕ) (G_cur : Graph) : Prop where
  hval : G_cur.IsValid
  hn : G_cur.n = G₀.n
  hm : G_cur.m = G₀.m
  hout : outAdj G_cur = outAdj G₀
  hgo : go = 0 ∨ go = 1
  hfuel_le : curFuel ≤ fuel₀
  hB_sum : curM + curB ≤ B₀
  hpow : 11 ^ curFuel * curB < 12 ^ curFuel
  hlow : ∀ e ∈ G_cur.edges, -(curB : ℤ) ≤ e.2.2
  hU : G_cur.maxWeight + (12 * G₀.n + 1) * curB ≤ G₀.maxWeight + (12 * G₀.n + 1) * B₀
  hrel : ∀ M' : ℕ, IsThreshold G_cur M' → IsThreshold G₀ (curM + M')
  hgo_iff : go = 1 ↔ (0 < curFuel ∧ 48 < curB)
  hh_le : h + curFuel * thresholdIterSpace S E G₀.n G₀.m + baseThresholdSpace S E G₀.n G₀.m 48 ≤
    h₀ + thresholdLoopSpace S E G₀.n G₀.m fuel₀
  hh_lt : h < 2 ^ w

def slowThresholdLoopSpec (w S E : ℕ) : Spec (Graph × ℕ × ℕ) where
  pre := fun (G, B, fuel) args => ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (resOut : ℕ) (oldRes : ℕ) (h : ℕ),
    ⌜args = [o, b, wt, G.n, G.m, B, fuel, resOut, h] ∧
      G.IsValid ∧ (∀ e ∈ G.edges, -(B : ℤ) ≤ e.2.2) ∧
      11 ^ fuel * B < 12 ^ fuel ∧
      ThresholdFits G B w ∧
      h + thresholdLoopSpace S E G.n G.m fuel < 2 ^ w⌝ *
      wadj o b wt G * (resOut ↦ oldRes) * Assn.free h (2 ^ w - h)
  post := fun (G, B, fuel) args hEnd => ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (resOut : ℕ) (h : ℕ) (Mstar : ℕ),
    ⌜args = [o, b, wt, G.n, G.m, B, fuel, resOut, h] ∧
      hEnd ≤ h + thresholdLoopSpace S E G.n G.m fuel ∧
      IsThreshold G Mstar ∧ Mstar ≤ B⌝ *
      wadj o b wt G * (resOut ↦ Mstar) * Assn.gc * Assn.free hEnd (2 ^ w - hEnd)

theorem slowThresholdLoop_meets {w : ℕ} {p : Program} {f copyP stepP baseP : ℕ}
    {C_rs S E : ℕ}
    (hp : p.procs[f]? = some (slowThresholdLoopProg copyP stepP baseP))
    (hcopy : Meets w p copyP ((copySpec w).withCost fun x _ => 17 * x.1.length + 10))
    (hstep : Meets w p stepP ((thresholdStepSpec w S E).withCost fun x _ =>
      thresholdStepCost C_rs x.1.n x.1.m))
    (hbase : Meets w p baseP ((baseThresholdSpec w S E).withCost fun x _ =>
      baseThresholdCost C_rs x.1.n x.1.m x.2)) :
    Meets w p f ((slowThresholdLoopSpec w S E).withCost fun x _ =>
      thresholdLoopCost C_rs x.1.n x.1.m x.2.2) := by
  sep_enter ⟨G₀, B₀, fuel₀⟩ with hG₀ hlow₀ hpow₀ hfits hmem
  have hw48 : 48 < 2 ^ w := by
    have := hfits.1
    have h1 : 48 ≤ G₀.maxWeight + (12 * G₀.n + 1) * B₀ + 48 := by omega
    have h2 : G₀.maxWeight + (12 * G₀.n + 1) * B₀ + 48 ≤
        28 * (G₀.n + 1) ^ 2 * (G₀.maxWeight + (12 * G₀.n + 1) * B₀ + 48) :=
      Nat.le_mul_of_pos_left _ (by positivity)
    omega
  have hB0_lt : B₀ < 2 ^ w := by
    have := thresholdFits_enc_M_lt (G := G₀) (B := B₀) (M := B₀) (by omega) hfits; omega
  have hmem_raw : h + G₀.m + fuel₀ * thresholdIterSpace S E G₀.n G₀.m +
      baseThresholdSpace S E G₀.n G₀.m 48 < 2 ^ w := by
    unfold thresholdLoopSpace at hmem; omega
  have hwadj₀ : wadj o b wt G₀ =
      Assn.list o (offsets G₀.n (outAdj G₀)) * Assn.list b (targets G₀.n (outAdj G₀)) *
        Assn.list wt (wTargets G₀) := rfl
  sep_apply hwadj₀
  sep_apply free_split_of_le_th h G₀.m (2 ^ w - h) (by omega)
  sep_apply (show Assn.free h G₀.m = Assn.list h (List.replicate G₀.m 0) from rfl)
  have hfree0 : Assn.free (h + G₀.m) (2 ^ w - h - G₀.m) = Assn.free (h + G₀.m) (2 ^ w - (h + G₀.m)) := by
    congr 1; omega
  sep_apply hfree0
  have hwt_len : (wTargets G₀).length = G₀.m := length_wTargets_eq hG₀.1
  have hgo0_lt : (if 0 < fuel₀ then 1 else 0) * (if 48 < B₀ then 1 else 0) < 2 ^ w := by
    split_ifs <;> omega
  sep_step; sep_step
  sep_step from (wTargets G₀, List.replicate G₀.m 0)
  sep_step; sep_step; sep_step; sep_step
  sep_apply (show (resOut ↦ oldRes) ≤ (resOut ↦ oldRes) * Assn.gc from Assn.le_mul_gc _)
  sep_while
    (fun (t : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × Graph) =>
      let hCur := t.1
      let curWt := t.2.1
      let xv := t.2.2.1
      let curB := t.2.2.2.1
      let curM := t.2.2.2.2.1
      let curFuel := t.2.2.2.2.2.1
      let go := t.2.2.2.2.2.2.1
      let wMv := t.2.2.2.2.2.2.2.1
      let okCv := t.2.2.2.2.2.2.2.2.1
      let G_cur := t.2.2.2.2.2.2.2.2.2
      (⟨[o, b, wt, G₀.n, G₀.m, B₀, fuel₀, resOut, hCur, curWt, xv, curB, curM, curFuel, go,
          wMv, okCv],
        ThresholdLoopInv G₀ B₀ fuel₀ S E h w curWt curB curM curFuel go hCur G_cur,
        (curFuel * thresholdIterCost C_rs G₀.n G₀.m +
          baseThresholdCost C_rs G₀.n G₀.m 48 + 40 : ℕ),
        [Assn.list o (offsets G₀.n (outAdj G₀)),
         Assn.list b (targets G₀.n (outAdj G₀)),
         Assn.list wt (wTargets G₀),
         (resOut ↦ oldRes),
         Assn.list curWt (wTargets G_cur),
         Assn.gc,
         Assn.free hCur (2 ^ w - hCur)]⟩ : SInv))
    (fun t => t.2.2.2.2.2.1)
    from (h + G₀.m, h, 0, B₀, 0, fuel₀,
      (if 0 < fuel₀ then 1 else 0) * (if 48 < B₀ then 1 else 0), 0, 0, G₀)
    with ⟨hCur, curWt, xv, curB, curM, curFuel, go, wMv, okCv, G_cur⟩
  · -- while body: go = 1 → 0 < curFuel ∧ 48 < curB
    have hgo1 : go = 1 := by
      rcases hinv.hgo with h0 | h1
      · omega
      · exact h1
    obtain ⟨hfuel_pos, hB_gt⟩ := hinv.hgo_iff.mp hgo1
    have hfuel_pred : curFuel = (curFuel - 1) + 1 := by omega
    have hGc_n := hinv.hn
    have hGc_m := hinv.hm
    have hGc_out := hinv.hout
    have hB_sum := hinv.hB_sum
    have hiter_sp : hCur + thresholdIterSpace S E G₀.n G₀.m < 2 ^ w := by
      have h1 : 1 * thresholdIterSpace S E G₀.n G₀.m ≤
          curFuel * thresholdIterSpace S E G₀.n G₀.m :=
        Nat.mul_le_mul_right _ hfuel_pos
      have := hinv.hh_le; omega
    have h2m1_lt : hCur + 2 * G₀.m + 1 < 2 ^ w := by
      unfold thresholdIterSpace at hiter_sp; omega
    have hw2 : 2 < 2 ^ w := by omega
    have hw3 : 3 < 2 ^ w := by omega
    sep_apply free_split_of_le_th hCur (2 * G₀.m + 1) (2 ^ w - hCur) (by omega)
    have hsp_buf : Assn.free hCur (2 * G₀.m + 1) =
        Assn.list hCur (List.replicate G₀.m 0) *
        Assn.list (hCur + G₀.m) (List.replicate G₀.m 0) *
        ((hCur + 2 * G₀.m) ↦ 0) := by
      unfold Assn.free
      rw [show 2 * G₀.m + 1 = G₀.m + (G₀.m + 1) by omega,
        list_replicate_split hCur G₀.m (G₀.m + 1),
        list_replicate_split (hCur + G₀.m) G₀.m 1]
      have h2m : hCur + G₀.m + G₀.m = hCur + 2 * G₀.m := by omega
      rw [h2m]; simp [Assn.list, mul_assoc]
    sep_apply hsp_buf
    have hfree_step :
        Assn.free (hCur + (2 * G₀.m + 1)) (2 ^ w - hCur - (2 * G₀.m + 1)) =
          Assn.free (hCur + 2 * G₀.m + 1) (2 ^ w - (hCur + 2 * G₀.m + 1)) := by
      congr 1; omega
    sep_apply hfree_step
    have hwadj_Gc :
        Assn.list o (offsets G₀.n (outAdj G₀)) * Assn.list b (targets G₀.n (outAdj G₀)) *
          Assn.list curWt (wTargets G_cur) = wadj o b curWt G_cur := by
      unfold wadj; rw [hGc_n, hGc_out]; rfl
    sep_apply hwadj_Gc
    have hGc_fits : ThresholdFits G_cur curB w :=
      thresholdFits_mono hGc_n hGc_m (by rw [hGc_n]; exact hinv.hU) hfits
    have hstep_sp : hCur + 2 * G₀.m + 1 + G_cur.n + csStepSpace S E G_cur.n G_cur.m < 2 ^ w := by
      rw [hGc_n, hGc_m]; unfold thresholdIterSpace at hiter_sp; omega
    have hGc_val := hinv.hval
    have hGc_low := hinv.hlow
    have hB1_lt : curB + 1 < 2 ^ w := by
      have := thresholdFits_enc_M_lt (G := G₀) (B := B₀) (M := curB) (by omega) hfits; omega
    sep_step; sep_step
    sep_step from (G_cur, curB)
    sep_apply hwadj_Gc.symm
    sep_step; sep_step
    have hhh_next :
        h_2 + (curFuel - 1) * thresholdIterSpace S E G₀.n G₀.m +
          baseThresholdSpace S E G₀.n G₀.m 48 ≤
        h + thresholdLoopSpace S E G₀.n G₀.m fuel₀ := by
      have h1 : curFuel * thresholdIterSpace S E G₀.n G₀.m =
          (curFuel - 1) * thresholdIterSpace S E G₀.n G₀.m +
            thresholdIterSpace S E G₀.n G₀.m := by
        conv_lhs => rw [hfuel_pred]; rw [Nat.succ_mul]
      have h2 := hinv.hh_le
      rw [h1] at h2
      have hstep_end : h_2 ≤ hCur + 2 * G₀.m + 1 + G₀.n + csStepSpace S E G₀.n G₀.m := by
        rw [hGc_n, hGc_m] at h_6; omega
      unfold thresholdIterSpace at h2 ⊢
      omega
    have hstep_cost_eq : thresholdStepCost C_rs G_cur.n G_cur.m =
        thresholdStepCost C_rs G₀.n G₀.m := by rw [hGc_n, hGc_m]
    have hcost_z : (curFuel : ℤ) * (thresholdIterCost C_rs G₀.n G₀.m : ℤ) =
        ((curFuel - 1 : ℕ) : ℤ) * (thresholdIterCost C_rs G₀.n G₀.m : ℤ) +
        ((thresholdStepCost C_rs G_cur.n G_cur.m : ℤ) + 120) := by
      rw [hstep_cost_eq]
      have h1 : curFuel * thresholdIterCost C_rs G₀.n G₀.m =
          (curFuel - 1) * thresholdIterCost C_rs G₀.n G₀.m +
          (thresholdStepCost C_rs G₀.n G₀.m + 120) := by
        conv_lhs => rw [hfuel_pred]; rw [Nat.succ_mul]
        unfold thresholdIterCost; rfl
      have h2 := congrArg (Nat.cast (R := ℤ)) h1
      push_cast at h2; exact h2
    set M := (curB + 1) / 2
    set R := curB - M
    sep_step
    · -- ok == 1: curWt := wM + m, curB := M + 2 * (R / 3) + 1
      obtain ⟨φ, hwt_adj, hlow_adj, hφ_bnd⟩ := (‹ok = 1 → _›) hcond_1
      have harith := threshold_step_arith_ok hGc_val hB_gt
        (by rw [← hfuel_pred]; exact hinv.hpow) hφ_bnd
      have hB'_lt : M + 2 * (R / 3) + 1 < 2 ^ w := by omega
      have hgo'_lt :
          (if 0 < curFuel - 1 then 1 else 0) * (if 48 < M + 2 * (R / 3) + 1 then 1 else 0) < 2 ^ w := by
        split_ifs <;> omega
      rw [hwt_adj]
      sep_run
      · rw [show curB_1 = M + 2 * (R / 3) + 1 by omega]
        refine ⟨hGc_val.adjust φ, hGc_n, by rw [adjust_m]; exact hGc_m,
          by rw [outAdj_adjust]; exact hGc_out, go_bits_gt48 _ _,
          by have := hinv.hfuel_le; omega, by omega, harith.2.1, hlow_adj,
          by have h1 := harith.2.2; rw [hGc_n] at h1; dsimp only [M, R]; have := hinv.hU; omega,
          fun M' hM' => hinv.hrel M' ((isThreshold_adjust G_cur φ).mp hM'),
          go_iff_gt48 _ _, hhh_next, by omega⟩
    · -- ok == 0: curWt := wM, curM := curM + M, curB := R
      have hok0 : ok = 0 := by
        rcases (‹ok = 0 ∨ ok = 1›) with h0 | h1
        · exact h0
        · exact absurd h1 hcond_1
      have hneg_GM : HasNegCycle (shiftWeights G_cur (M : ℤ)) := (‹ok = 0 → _›) hok0
      have harith := threshold_step_arith_fail (G := G_cur) hB_gt
        (by rw [← hfuel_pred]; exact hinv.hpow)
      have hgo'_lt :
          (if 0 < curFuel - 1 then 1 else 0) * (if 48 < R then 1 else 0) < 2 ^ w := by
        split_ifs <;> omega
      sep_run
      · rw [show curB_1 = R by omega, show curM_1 = curM + M by omega]
        refine ⟨shiftWeights_isValid hGc_val (M : ℤ), hGc_n,
          by rw [shiftWeights_m]; exact hGc_m,
          by rw [outAdj_shiftWeights]; exact hGc_out, go_bits_gt48 _ _,
          by have := hinv.hfuel_le; omega, by omega, harith.2.1,
          fun e he => by
            rcases List.mem_map.mp he with ⟨e', he', rfl⟩
            have := hGc_low e' he'; dsimp only; omega,
          by have h1 := harith.2.2; rw [hGc_n] at h1; dsimp only [M, R]; have := hinv.hU; omega,
          fun M' hM' => by
            have := hinv.hrel (M + M') (isThreshold_shift hGc_val hneg_GM hM')
            rwa [← Nat.add_assoc] at this,
          go_iff_gt48 _ _, hhh_next, by omega⟩
  · -- while exit: go = 0 → curB ≤ 48
    have hnot_go : ¬ (0 < curFuel ∧ 48 < curB) := fun h1 => by
      have := hinv.hgo_iff.mpr h1; omega
    have hB_le48 : curB ≤ 48 := by
      by_cases hf0 : curFuel = 0
      · have hp := hinv.hpow
        rw [hf0] at hp; simp at hp; omega
      · omega
    have hGc_n := hinv.hn
    have hGc_m := hinv.hm
    have hGc_out := hinv.hout
    have hGc_val := hinv.hval
    have hGc_low := hinv.hlow
    have hB_sum := hinv.hB_sum
    have hGc_fits : ThresholdFits G_cur curB w :=
      thresholdFits_mono hGc_n hGc_m (by rw [hGc_n]; exact hinv.hU) hfits
    have hbase_sp_le : baseThresholdSpace S E G_cur.n G_cur.m curB ≤
        baseThresholdSpace S E G₀.n G₀.m 48 := by
      rw [hGc_n, hGc_m]; unfold baseThresholdSpace
      exact Nat.mul_le_mul_right _ hB_le48
    have hbase_cost_le : baseThresholdCost C_rs G_cur.n G_cur.m curB ≤
        baseThresholdCost C_rs G₀.n G₀.m 48 := by
      rw [hGc_n, hGc_m]; unfold baseThresholdCost
      have := Nat.mul_le_mul_right (baseIterCost C_rs G₀.n G₀.m) hB_le48
      omega
    have hbase_sp : hCur + baseThresholdSpace S E G_cur.n G_cur.m curB < 2 ^ w := by
      have := hinv.hh_le; omega
    have hwadj_Gc :
        Assn.list o (offsets G₀.n (outAdj G₀)) * Assn.list b (targets G₀.n (outAdj G₀)) *
          Assn.list curWt (wTargets G_cur) = wadj o b curWt G_cur := by
      unfold wadj; rw [hGc_n, hGc_out]; rfl
    sep_apply hwadj_Gc
    sep_step from (G_cur, curB)
    sep_apply hwadj_Gc.symm
    sep_apply hwadj₀.symm
    sep_step; sep_step
    sep_run
    · have := hinv.hh_le; omega
    · exact hinv.hrel Mstar ‹IsThreshold G_cur Mstar›
  · -- initial credits
    rw [hwt_len]; unfold thresholdLoopCost; push_cast; wr_omega
  · -- initial invariant
    refine ⟨hG₀, rfl, rfl, rfl, go_bits_gt48 _ _, le_rfl, by omega, hpow₀, hlow₀, le_rfl,
      fun M' hM' => by simpa using hM', go_iff_gt48 _ _,
      by unfold thresholdLoopSpace; omega, by omega⟩

/-! ## Procedure 4: `slowThresholdProg` -/

/-- Deterministic `slowThreshold` on WordRAM: computes `Mstar = Threshold(G)` (`IsThreshold G Mstar`
and `Mstar ≤ minNegWeight G`), writing `Mstar` to `resOut` and returning the new heap pointer. -/
wram_def slowThresholdProg (minP logP loopP : ℕ) (o, b, wt, n, m, resOut, h) {
  B := minP(wt, m)
  if B == 0 {
    mem[resOut] := 0
    return h
  }
  lgB := logP(B)
  fuel := 9 * (lgB + 1)
  h := loopP(o, b, wt, n, m, B, fuel, resOut, h)
  return h
}

def slowThresholdSpec (w S E : ℕ) : Spec Graph where
  pre := fun G args => ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (resOut : ℕ) (oldRes : ℕ) (h : ℕ),
    ⌜args = [o, b, wt, G.n, G.m, resOut, h] ∧
      G.IsValid ∧ ThresholdFits G (minNegWeight G) w ∧
      h + slowThresholdSpace S E G.n G.m (minNegWeight G) < 2 ^ w⌝ *
      wadj o b wt G * (resOut ↦ oldRes) * Assn.free h (2 ^ w - h)
  post := fun G args hEnd => ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (resOut : ℕ) (h : ℕ) (Mstar : ℕ),
    ⌜args = [o, b, wt, G.n, G.m, resOut, h] ∧
      hEnd ≤ h + slowThresholdSpace S E G.n G.m (minNegWeight G) ∧
      IsThreshold G Mstar ∧ Mstar ≤ minNegWeight G⌝ *
      wadj o b wt G * (resOut ↦ Mstar) * Assn.gc * Assn.free hEnd (2 ^ w - hEnd)

theorem slowThreshold_meets {w : ℕ} {p : Program} {f minP logP loopP : ℕ}
    {C_rs S E : ℕ}
    (hp : p.procs[f]? = some (slowThresholdProg minP logP loopP))
    (hmin : Meets w p minP ((graphMinNegWeightSpec w).withCost fun G _ => 55 * G.m + 20))
    (hlog : Meets w p logP ((log2Spec w).withCost fun x _ => 12 * Nat.size x + 17))
    (hloop : Meets w p loopP ((slowThresholdLoopSpec w S E).withCost fun x _ =>
      thresholdLoopCost C_rs x.1.n x.1.m x.2.2)) :
    Meets w p f ((slowThresholdSpec w S E).withCost fun G _ =>
      slowThresholdCost C_rs G.n G.m (minNegWeight G)) := by
  sep_enter G with hG hfits hmem
  have hw10 : 10 < 2 ^ w := by have := hfits.1; omega
  have hG_ev : EdgesValid G := hG.1
  have hwadj_G : wadj o b wt G =
      Assn.list o (offsets G.n (outAdj G)) * Assn.list b (targets G.n (outAdj G)) *
        Assn.list wt (wTargets G) := rfl
  sep_apply hwadj_G
  sep_step from G
  sep_apply hwadj_G.symm
  sep_step
  · -- minNegWeight G = 0 → G is nonnegative → IsThreshold G 0
    have hnn : G.IsNonneg := fun e he => by
      have := neg_minNegWeight_le he; omega
    have hth0 : IsThreshold G 0 := by
      refine ⟨?_, fun M hM => by omega⟩
      rw [Nat.cast_zero, shiftWeights_zero]
      exact noNegCycle_of_isNonneg hnn
    sep_apply (show (resOut ↦ oldRes) ≤ (resOut ↦ oldRes) * Assn.gc from Assn.le_mul_gc _)
    sep_run
    · unfold slowThresholdCost; push_cast; wr_omega
  · -- 0 < minNegWeight G
    have hB_pos : 0 < minNegWeight G := by omega
    have hB_lt : minNegWeight G < 2 ^ w := by
      have := thresholdFits_enc_M_lt (G := G) (B := minNegWeight G) (M := minNegWeight G)
        (by omega) hfits; omega
    have hlog_lt : Nat.log 2 (minNegWeight G) + 1 ≤ minNegWeight G := by
      have h1 : 2 ^ Nat.log 2 (minNegWeight G) ≤ minNegWeight G :=
        Nat.pow_log_le_self 2 (by omega)
      have h2 : Nat.log 2 (minNegWeight G) < 2 ^ Nat.log 2 (minNegWeight G) :=
        Nat.lt_two_pow_self
      omega
    have hfuel_lt : 9 * (Nat.log 2 (minNegWeight G) + 1) < 2 ^ w := by
      have h1 : 9 * (Nat.log 2 (minNegWeight G) + 1) ≤ (12 * G.n + 1) * minNegWeight G + 48 := by
        have h2 : 9 * minNegWeight G ≤ (12 * G.n + 1) * minNegWeight G + 48 := by
          cases hn : G.n with
          | zero =>
            have hempty : G.edges = [] := by
              cases he : G.edges with
              | nil => rfl
              | cons e es =>
                have := (hG.1 e (by rw [he]; simp)).1; omega
            have hB0 : minNegWeight G = 0 := by simp [minNegWeight, hempty]
            omega
          | succ k => nlinarith
        omega
      have h2 : G.maxWeight + (12 * G.n + 1) * minNegWeight G + 48 ≤
          28 * (G.n + 1) ^ 2 * (G.maxWeight + (12 * G.n + 1) * minNegWeight G + 48) :=
        Nat.le_mul_of_pos_left _ (by positivity)
      have hf1 := hfits.1
      omega
    sep_step
    sep_step from (minNegWeight G)
    sep_step
    have hpow := pow_thresholdIterCount (minNegWeight G)
    have hfuel_eq : 9 * (Nat.log 2 (minNegWeight G) + 1) = thresholdIterCount (minNegWeight G) := rfl
    have hlow : ∀ e ∈ G.edges, -((minNegWeight G : ℕ) : ℤ) ≤ e.2.2 :=
      fun _ he => neg_minNegWeight_le he
    have hloop_sp : h + thresholdLoopSpace S E G.n G.m (thresholdIterCount (minNegWeight G)) < 2 ^ w :=
      hmem
    sep_step from (G, minNegWeight G, thresholdIterCount (minNegWeight G))
    sep_run
    · unfold slowThresholdCost; push_cast; wr_omega
    · exact h_2

/-! ## Module and `NoRand` -/

def thresholdMod : Module String := ⟨[
  ("baseThreshold", fun idx =>
    baseThresholdProg (idx "arrAddConstZ") (idx "scalingPotential")),
  ("thresholdStep", fun idx =>
    thresholdStepProg (idx "arrAddConstZ") (idx "checkedScale") (idx "graphAdjust")),
  ("slowThresholdLoop", fun idx =>
    slowThresholdLoopProg (idx "copy") (idx "thresholdStep") (idx "baseThreshold")),
  ("slowThreshold", fun idx =>
    slowThresholdProg (idx "graphMinNegWeight") (idx "log2") (idx "slowThresholdLoop"))
]⟩

theorem thresholdMod_noRand : thresholdMod.NoRand := by wram_no_rand

end NegSSSP.Reduction
