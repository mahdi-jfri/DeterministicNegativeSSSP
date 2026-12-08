module

public import WordRAM.Sep.Tactic
public import WordRAM.Sep.CostSpec
public import WordRAM.Std.Array
public import WordRAM.Syntax
public import WordRAM.Module
public import NegSSSP.Wram.Filter
public import NegSSSP.Reduction.Prog.Spec
public import NegSSSP.Reduction.Prog.Scaling
public import NegSSSP.Reduction.Prog.CycleFinder
public import NegSSSP.Reduction.Prog.Threshold

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import NegSSSP.Graph.Path
import NegSSSP.Graph.Dist

/-!
# Deterministic negative-cycle finding on WordRAM (`NegSSSP.Reduction.findNegCycle`)

This file implements deterministic `FindNegCycle` ([BCF23, `alg:find-negative-cycle`,
`lem:reduction-to-threshold`]) on WordRAM, split into three small procedures:

1. `findNegCyclePhase1`: scales `G` by `k = G.n ^ 3 + 1` to obtain `G₀`, runs `slowThresholdProg`
   on `G₀` to obtain `Mstar` (`IsThreshold G₀ Mstar ∧ Mstar ≤ minNegWeight G₀`), shifts `G₀` by
   `Mstar` to obtain `G_sh` (`¬ HasNegCycle G_sh`), and calls `graphAddSource` to obtain
   `G₁ = addSource G_sh` (`G₁.n = G.n + 1`, `G₁.m = G.m + G.n`, `¬ HasNegCycle G₁`).
2. `findNegCyclePhase2`: runs `scalingSSSPProg` on `(G₁, G.n)` (which must succeed with `ok = 1`
   and exact distances `φ v = G₁.dist G.n v` for all `v < G.n`), adjusts `G_sh` by `φ` to obtain
   `G_adj`, filters edges of weight `≤ G.n` via `graphFilterWeightLe` to obtain `G₂`, and calls
   `findCycleProg` on `G₂` to write a simple negative cycle `c` (`G.IsNegCycle c`) into `cycOut`
   and its length into `lenOut`.
3. `findNegCycleProg`: allocates the intermediate graph buffers and calls `findNegCyclePhase1`
   followed by `findNegCyclePhase2`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std NegSSSP NegSSSP.Graph NegSSSP.Wram NegSSSP.Spec

namespace NegSSSP.Reduction

/-! ## Word-size, space, and cost definitions -/

/-- Word-size precondition for `findNegCycleProg` on `G`. -/
def FindNegCycleFits (G : Graph) (w : ℕ) : Prop :=
  let K := G.n ^ 3 + 1
  let U := (12 * G.n + 2) * K * G.maxWeight
  2 * ((G.n + 2) ^ 2 + 28 * (G.n + 2) ^ 2 * (U + 48) + 6) < 2 ^ w ∧
  (G.n + 4) ^ (2 * restrictedSSSPFit) < 2 ^ w ∧
  (G.n + 3) ^ nonnegSSSPFit *
    (16 * (G.n + 2) ^ 2 * (2 * K * G.maxWeight + 1) + 2) ^ nonnegSSSPFit < 2 ^ w ∧
  G.m + 2 * G.n + 1 < 2 ^ w

/-- Heap cells used by `findNegCyclePhase1`. -/
def fncPhase1Space (S E n m Wneg : ℕ) : ℕ :=
  m + slowThresholdSpace S E n m ((n ^ 3 + 1) * Wneg)

/-- Time bound of `findNegCyclePhase1`. -/
def fncPhase1Cost (C_rs n m Wneg : ℕ) : ℕ :=
  slowThresholdCost C_rs n m ((n ^ 3 + 1) * Wneg) + 240 * m + 60 * n + 260

/-- Heap cells used by `findNegCyclePhase2`. -/
noncomputable def fncPhase2Space (S E n m Wneg : ℕ) : ℕ :=
  1 + scalingSSSPSpace S E (n + 1) (m + n) ((n ^ 3 + 1) * Wneg) +
    m + filterSpace n m + findCycleSpace n m

/-- Time bound of `findNegCyclePhase2`. -/
noncomputable def fncPhase2Cost (C_rs C_dij n m Wneg : ℕ) : ℕ :=
  scalingSSSPCost C_rs C_dij (n + 1) (m + n) ((n ^ 3 + 1) * Wneg) +
    findCycleCost n m + filterSpace n m + 300 * m + 160 * n + 320

/-- Total heap cells used by `findNegCycleProg`. -/
noncomputable def findNegCycleSpace (S E n m Wneg : ℕ) : ℕ :=
  3 * m + 3 * n + 3 + fncPhase1Space S E n m Wneg + fncPhase2Space S E n m Wneg

/-- Total time bound of `findNegCycleProg`. -/
noncomputable def findNegCycleCost (C_rs C_dij n m Wneg : ℕ) : ℕ :=
  fncPhase1Cost C_rs n m Wneg + fncPhase2Cost C_rs C_dij n m Wneg + 120

/-! ## Pure mathematical helper lemmas -/

private theorem free_split_of_le_fnc (a k r : ℕ) (hk : k ≤ r) :
    Assn.free a r = Assn.free a k * Assn.free (a + k) (r - k) := by
  unfold Assn.free
  have heq : r = k + (r - k) := by omega
  conv_lhs => rw [heq]
  exact list_replicate_split a k (r - k)

private theorem free_to_tank_zero_fnc (a k : ℕ) :
    Assn.free a k = Assn.tank a (k + 0) * $ (-(k : ℤ)) := by
  unfold Assn.tank
  rw [Nat.add_zero, mul_assoc, ← Assn.credits_add]
  simp

private theorem maxWeight_pos_of_hasNegCycle {G : Graph} (hneg : HasNegCycle G) :
    1 ≤ G.maxWeight := by
  by_contra h0
  have hmw0 : G.maxWeight = 0 := by omega
  have hnn : G.IsNonneg := fun e he => by
    have := (abs_le_maxWeight he).1
    omega
  exact noNegCycle_of_isNonneg hnn hneg

private theorem minNegWeight_scaleWeights_le (G : Graph) (k : ℕ) :
    minNegWeight (scaleWeights G k) ≤ k * minNegWeight G := by
  refine minNegWeight_le fun e he => ?_
  rcases List.mem_map.mp he with ⟨e', he', rfl⟩
  dsimp only
  have h1 : -((minNegWeight G : ℕ) : ℤ) ≤ e'.2.2 := neg_minNegWeight_le he'
  have hk : (0 : ℤ) ≤ (k : ℤ) := Nat.cast_nonneg k
  push_cast
  nlinarith

private theorem minNegWeight_shiftWeights_le' (G : Graph) (M : ℕ) :
    minNegWeight (shiftWeights G (M : ℤ)) ≤ minNegWeight G := by
  refine minNegWeight_le fun e he => ?_
  rcases List.mem_map.mp he with ⟨e', he', rfl⟩
  dsimp only
  have := neg_minNegWeight_le he'
  omega

private theorem minNegWeight_addSource_le (G : Graph) :
    minNegWeight (addSource G) ≤ minNegWeight G := by
  refine minNegWeight_le fun e he => ?_
  simp only [addSource, List.mem_append, List.mem_map, List.mem_range] at he
  rcases he with h1 | ⟨v, _, rfl⟩
  · exact neg_minNegWeight_le h1
  · simp

private theorem slowThresholdSpace_mono {S E n m a b : ℕ} (h : a ≤ b) :
    slowThresholdSpace S E n m a ≤ slowThresholdSpace S E n m b := by
  unfold slowThresholdSpace thresholdLoopSpace thresholdIterCount
  have hlog : Nat.log 2 a ≤ Nat.log 2 b := Nat.log_mono_right h
  have hmul : (9 * (Nat.log 2 a + 1)) * thresholdIterSpace S E n m ≤
      (9 * (Nat.log 2 b + 1)) * thresholdIterSpace S E n m :=
    Nat.mul_le_mul_right _ (by omega)
  omega

private theorem slowThresholdCost_mono {C_rs n m a b : ℕ} (h : a ≤ b) :
    slowThresholdCost C_rs n m a ≤ slowThresholdCost C_rs n m b := by
  unfold slowThresholdCost thresholdLoopCost thresholdIterCount
  have hlog : Nat.log 2 a ≤ Nat.log 2 b := Nat.log_mono_right h
  have hsize : a.size ≤ b.size := by
    rw [Nat.size_le]; exact lt_of_le_of_lt h (Nat.lt_size_self b)
  have hmul : (9 * (Nat.log 2 a + 1)) * thresholdIterCost C_rs n m ≤
      (9 * (Nat.log 2 b + 1)) * thresholdIterCost C_rs n m :=
    Nat.mul_le_mul_right _ (by omega)
  omega

private theorem scalingSSSPSpace_mono {S E n m a b : ℕ} (h : a ≤ b) :
    scalingSSSPSpace S E n m a ≤ scalingSSSPSpace S E n m b := by
  unfold scalingSSSPSpace scalingPotSpace scalingLoopSpace scalingIterCount
  have hlog : Nat.log 2 (4 * n * a) ≤ Nat.log 2 (4 * n * b) :=
    Nat.log_mono_right (Nat.mul_le_mul_left (4 * n) h)
  have hmul : (2 * (Nat.log 2 (4 * n * a) + 1)) * scalingIterSpace S E n m ≤
      (2 * (Nat.log 2 (4 * n * b) + 1)) * scalingIterSpace S E n m :=
    Nat.mul_le_mul_right _ (by omega)
  omega

private theorem scalingSSSPCost_mono {C_rs C_dij n m a b : ℕ} (h : a ≤ b) :
    scalingSSSPCost C_rs C_dij n m a ≤ scalingSSSPCost C_rs C_dij n m b := by
  unfold scalingSSSPCost scalingPotCost scalingLoopCost scalingIterCount
  have hle : 4 * n * a ≤ 4 * n * b := Nat.mul_le_mul_left (4 * n) h
  have hlog : Nat.log 2 (4 * n * a) ≤ Nat.log 2 (4 * n * b) := Nat.log_mono_right hle
  have hsize : (4 * n * a).size ≤ (4 * n * b).size := by
    rw [Nat.size_le]; exact lt_of_le_of_lt hle (Nat.lt_size_self _)
  have hmul : (2 * (Nat.log 2 (4 * n * a) + 1)) * scalingIterCost C_rs n m ≤
      (2 * (Nat.log 2 (4 * n * b) + 1)) * scalingIterCost C_rs n m :=
    Nat.mul_le_mul_right _ (by omega)
  omega

private theorem findCycleSpace_mono_m {n m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    findCycleSpace n m₁ ≤ findCycleSpace n m₂ := by
  unfold findCycleSpace sccSpace
  have hpow : (4 * n + 4 * m₁ + 12) ^ sccWordConst ≤ (4 * n + 4 * m₂ + 12) ^ sccWordConst :=
    Nat.pow_le_pow_left (by omega) _
  omega

private theorem findCycleCost_mono_m {n m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    findCycleCost n m₁ ≤ findCycleCost n m₂ := by
  unfold findCycleCost
  have hmul : computeSCCConst * (n + m₁ + 1) ≤ computeSCCConst * (n + m₂ + 1) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

private theorem fncFits_thresholdFits {G : Graph} {w : ℕ} (hfits : FindNegCycleFits G w) :
    let G₀ := scaleWeights G (G.n ^ 3 + 1)
    ThresholdFits G₀ (minNegWeight G₀) w := by
  intro G₀
  obtain ⟨hf1, hf2, _, hmn⟩ := hfits
  set K := G.n ^ 3 + 1
  have hmw : G₀.maxWeight ≤ K * G.maxWeight := scaleWeights_maxWeight_le G K
  have hwn : minNegWeight G₀ ≤ K * G.maxWeight :=
    le_trans (minNegWeight_scaleWeights_le G K) (Nat.mul_le_mul_left K (minNegWeight_le_maxWeight G))
  have hU : G₀.maxWeight + (12 * G.n + 1) * minNegWeight G₀ ≤ (12 * G.n + 2) * K * G.maxWeight := by
    have h1 : (12 * G.n + 1) * minNegWeight G₀ ≤ (12 * G.n + 1) * (K * G.maxWeight) :=
      Nat.mul_le_mul_left _ hwn
    have h2 : K * G.maxWeight + (12 * G.n + 1) * (K * G.maxWeight) =
        (12 * G.n + 2) * K * G.maxWeight := by ring
    omega
  have hsq : (G.n + 1) ^ 2 ≤ (G.n + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hprod : 28 * (G.n + 1) ^ 2 * (G₀.maxWeight + (12 * G.n + 1) * minNegWeight G₀ + 48) ≤
      28 * (G.n + 2) ^ 2 * ((12 * G.n + 2) * K * G.maxWeight + 48) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 28 hsq) (by omega)
  refine ⟨?_, ?_, ?_⟩
  · change 2 * ((G.n + 1) ^ 2 + 28 * (G.n + 1) ^ 2 *
      (G₀.maxWeight + (12 * G.n + 1) * minNegWeight G₀ + 48) + 6) < 2 ^ w
    omega
  · have hpow : (G.n + 3) ^ (2 * restrictedSSSPFit) ≤ (G.n + 4) ^ (2 * restrictedSSSPFit) :=
      Nat.pow_le_pow_left (by omega) _
    change (G.n + 3) ^ (2 * restrictedSSSPFit) < 2 ^ w
    omega
  · change G₀.m + G.n < 2 ^ w
    have hm0 : G₀.m = G.m := by simp [G₀, scaleWeights, Graph.m]
    omega

private theorem fncFits_scalingSSSPFits {G : Graph} {Mstar w : ℕ}
    (hM : Mstar ≤ minNegWeight (scaleWeights G (G.n ^ 3 + 1)))
    (hfits : FindNegCycleFits G w) :
    ScalingSSSPFits (addSource (shiftWeights (scaleWeights G (G.n ^ 3 + 1)) (Mstar : ℤ))) w := by
  set K := G.n ^ 3 + 1
  set G₀ := scaleWeights G K
  set G_sh := shiftWeights G₀ (Mstar : ℤ)
  set G₁ := addSource G_sh
  obtain ⟨hf1, hf2, hf3, hmn⟩ := hfits
  have hmw0 : G₀.maxWeight ≤ K * G.maxWeight := scaleWeights_maxWeight_le G K
  have hwn0 : minNegWeight G₀ ≤ K * G.maxWeight :=
    le_trans (minNegWeight_scaleWeights_le G K) (Nat.mul_le_mul_left K (minNegWeight_le_maxWeight G))
  have hmw_sh : G_sh.maxWeight ≤ 2 * K * G.maxWeight := by
    have h1 := shiftWeights_maxWeight_le G₀ (Mstar : ℤ)
    have hMa : (Mstar : ℤ).natAbs = Mstar := Int.natAbs_natCast Mstar
    have h2 : 2 * K * G.maxWeight = K * G.maxWeight + K * G.maxWeight := by ring
    change (shiftWeights G₀ (Mstar : ℤ)).maxWeight ≤ _
    omega
  have hmw1 : G₁.maxWeight ≤ 2 * K * G.maxWeight := by
    rw [addSource_maxWeight]; exact hmw_sh
  have hU_ge : 2 * K * G.maxWeight ≤ (12 * G.n + 2) * K * G.maxWeight := by
    have : 2 * (K * G.maxWeight) ≤ (12 * G.n + 2) * (K * G.maxWeight) :=
      Nat.mul_le_mul_right _ (by omega)
    linarith
  have hpoly : 4 * (G.n + 1) * G₁.maxWeight + 24 * (G.n + 2) ^ 2 * G₁.maxWeight ≤
      28 * (G.n + 2) ^ 2 * ((12 * G.n + 2) * K * G.maxWeight + 48) := by
    have h1 : G.n + 1 ≤ (G.n + 2) ^ 2 := by nlinarith
    have h2 : 4 * (G.n + 1) * G₁.maxWeight ≤ 4 * (G.n + 2) ^ 2 * G₁.maxWeight := by nlinarith
    have h3 : 4 * (G.n + 2) ^ 2 * G₁.maxWeight + 24 * (G.n + 2) ^ 2 * G₁.maxWeight =
        28 * (G.n + 2) ^ 2 * G₁.maxWeight := by ring
    have h4 : 28 * (G.n + 2) ^ 2 * G₁.maxWeight ≤
        28 * (G.n + 2) ^ 2 * ((12 * G.n + 2) * K * G.maxWeight + 48) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  have hn1 : G₁.n = G.n + 1 := rfl
  have hm1 : G₁.m = G.m + G.n := by
    simp [G₁, addSource, G_sh, shiftWeights, G₀, scaleWeights, Graph.m]
  have hnn2 : G.n + 1 + 1 = G.n + 2 := by omega
  have hnn3 : G.n + 1 + 2 = G.n + 3 := by omega
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [hn1, hnn2]; dsimp only [K] at hpoly; omega
  · rw [hn1]; exact hf2
  · rw [hn1, hm1]; omega
  · rw [hn1, hnn2, hnn3]
    have hpow : (16 * (G.n + 2) ^ 2 * (G₁.maxWeight + 1) + 2) ^ nonnegSSSPFit ≤
        (16 * (G.n + 2) ^ 2 * (2 * K * G.maxWeight + 1) + 2) ^ nonnegSSSPFit := by
      refine Nat.pow_le_pow_left ?_ _
      have : 16 * (G.n + 2) ^ 2 * (G₁.maxWeight + 1) ≤
          16 * (G.n + 2) ^ 2 * (2 * K * G.maxWeight + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    have hmul := Nat.mul_le_mul_left ((G.n + 3) ^ nonnegSSSPFit) hpow
    exact lt_of_le_of_lt hmul hf3

private theorem fncFits_adjustFits {G : Graph} {Mstar w : ℕ} {φ : ℕ → ℤ}
    (hG : EdgesValid G)
    (hM : Mstar ≤ minNegWeight (scaleWeights G (G.n ^ 3 + 1)))
    (hφ : ∀ v < G.n,
      -((G.n * (shiftWeights (scaleWeights G (G.n ^ 3 + 1)) (Mstar : ℤ)).maxWeight : ℕ) : ℤ) ≤
        φ v ∧ φ v ≤ 0)
    (hfits : FindNegCycleFits G w) :
    AdjustFits w (shiftWeights (scaleWeights G (G.n ^ 3 + 1)) (Mstar : ℤ)) φ := by
  set K := G.n ^ 3 + 1
  set G₀ := scaleWeights G K
  set G_sh := shiftWeights G₀ (Mstar : ℤ)
  have hmw0 : G₀.maxWeight ≤ K * G.maxWeight := scaleWeights_maxWeight_le G K
  have hwn0 : minNegWeight G₀ ≤ K * G.maxWeight :=
    le_trans (minNegWeight_scaleWeights_le G K) (Nat.mul_le_mul_left K (minNegWeight_le_maxWeight G))
  have hmw_sh : G_sh.maxWeight ≤ 2 * K * G.maxWeight := by
    have h1 := shiftWeights_maxWeight_le G₀ (Mstar : ℤ)
    have hMa : (Mstar : ℤ).natAbs = Mstar := Int.natAbs_natCast Mstar
    have h2 : 2 * K * G.maxWeight = K * G.maxWeight + K * G.maxWeight := by ring
    change (shiftWeights G₀ (Mstar : ℤ)).maxWeight ≤ _
    omega
  have hsh_ev : EdgesValid G_sh := by
    intro e he
    rcases List.mem_map.mp he with ⟨e', he', rfl⟩
    rcases List.mem_map.mp he' with ⟨e'', he'', rfl⟩
    exact hG e'' he''
  have hbound : (G.n + 1) * G_sh.maxWeight ≤ (12 * G.n + 2) * K * G.maxWeight := by
    have h1 : (G.n + 1) * G_sh.maxWeight ≤ (G.n + 1) * (2 * K * G.maxWeight) :=
      Nat.mul_le_mul_left _ hmw_sh
    have h2 : (G.n + 1) * (2 * K * G.maxWeight) ≤ (12 * G.n + 2) * (K * G.maxWeight) := by
      have : (G.n + 1) * 2 ≤ 12 * G.n + 2 := by omega
      nlinarith
    linarith
  have hU_poly : (12 * G.n + 2) * K * G.maxWeight ≤
      28 * (G.n + 2) ^ 2 * ((12 * G.n + 2) * K * G.maxWeight + 48) := by
    have h1 : (12 * G.n + 2) * K * G.maxWeight ≤ (12 * G.n + 2) * K * G.maxWeight + 48 := by omega
    exact le_trans h1 (Nat.le_mul_of_pos_left _ (by positivity))
  have hf1 : 2 * ((G.n + 2) ^ 2 + 28 * (G.n + 2) ^ 2 * ((12 * G.n + 2) * K * G.maxWeight + 48) + 6) < 2 ^ w :=
    hfits.1
  intro e he
  have hv := hsh_ev e he
  have hfu := hφ e.1 hv.1
  have hfv := hφ e.2.1 hv.2
  have hew := abs_le_maxWeight he
  have hsum : G_sh.maxWeight + G.n * G_sh.maxWeight = (G.n + 1) * G_sh.maxWeight := by ring
  exact ⟨encInt_lt_of_natAbs_lt (by omega), encInt_lt_of_natAbs_lt (by omega)⟩

private theorem fncFits_mul_and_shift {G : Graph} {w : ℕ}
    (hneg : HasNegCycle G) (hfits : FindNegCycleFits G w) :
    let K : ℕ := G.n ^ 3 + 1
    K < 2 ^ w ∧
    (∀ z ∈ (List.range G.n).flatMap (outWts G), encInt ((K : ℤ) * z) < 2 ^ w) ∧
    (∀ Mstar ≤ minNegWeight (scaleWeights G K),
      2 * Mstar < 2 ^ w ∧
      ∀ z ∈ (List.range G.n).flatMap (outWts (scaleWeights G K)),
        encInt (z + (Mstar : ℤ)) < 2 ^ w) := by
  intro K
  have hmw_pos : 1 ≤ G.maxWeight := maxWeight_pos_of_hasNegCycle hneg
  have hf1 : 2 * ((G.n + 2) ^ 2 + 28 * (G.n + 2) ^ 2 * ((12 * G.n + 2) * K * G.maxWeight + 48) + 6) < 2 ^ w :=
    hfits.1
  have hU_poly : (12 * G.n + 2) * K * G.maxWeight ≤
      28 * (G.n + 2) ^ 2 * ((12 * G.n + 2) * K * G.maxWeight + 48) := by
    have h1 : (12 * G.n + 2) * K * G.maxWeight ≤ (12 * G.n + 2) * K * G.maxWeight + 48 := by omega
    exact le_trans h1 (Nat.le_mul_of_pos_left _ (by positivity))
  have hK_le : K ≤ (12 * G.n + 2) * K * G.maxWeight := by
    have h1 : K ≤ K * G.maxWeight := Nat.le_mul_of_pos_right K hmw_pos
    have h2 : K * G.maxWeight ≤ (12 * G.n + 2) * (K * G.maxWeight) :=
      Nat.le_mul_of_pos_left _ (by omega)
    linarith
  have h2Kmw : 2 * K * G.maxWeight ≤ (12 * G.n + 2) * K * G.maxWeight := by
    have : 2 * (K * G.maxWeight) ≤ (12 * G.n + 2) * (K * G.maxWeight) :=
      Nat.mul_le_mul_right _ (by omega)
    linarith
  refine ⟨by omega, fun z hz => ?_, fun Mstar hM => ?_⟩
  · have hz_abs : z.natAbs ≤ G.maxWeight := by
      simp only [List.mem_flatMap, List.mem_range, outWts, List.mem_map] at hz
      rcases hz with ⟨u, _, ⟨v, w'⟩, hmem, rfl⟩
      have hmemE : (u, v, w') ∈ G.edges := by
        simp only [outEdges, List.mem_map, List.mem_filter] at hmem
        rcases hmem with ⟨⟨a, b, c⟩, ⟨he, hf⟩, heq⟩
        have ha : a = u := by simpa using hf
        subst ha; cases heq; exact he
      have := abs_le_maxWeight hmemE; dsimp only at this; omega
    have hnat : ((K : ℤ) * z).natAbs ≤ K * G.maxWeight := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.mul_le_mul_left K hz_abs
    have h2sum : 2 * K * G.maxWeight = K * G.maxWeight + K * G.maxWeight := by ring
    exact encInt_lt_of_natAbs_lt (by omega)
  · have hmw0 : (scaleWeights G K).maxWeight ≤ K * G.maxWeight := scaleWeights_maxWeight_le G K
    have hwn0 : minNegWeight (scaleWeights G K) ≤ K * G.maxWeight :=
      le_trans (minNegWeight_scaleWeights_le G K)
        (Nat.mul_le_mul_left K (minNegWeight_le_maxWeight G))
    have h2sum : 2 * K * G.maxWeight = K * G.maxWeight + K * G.maxWeight := by ring
    refine ⟨by omega, fun z hz => ?_⟩
    have hz_abs : z.natAbs ≤ (scaleWeights G K).maxWeight := by
      simp only [List.mem_flatMap, List.mem_range, outWts, List.mem_map] at hz
      rcases hz with ⟨u, _, ⟨v, w'⟩, hmem, rfl⟩
      have hmemE : (u, v, w') ∈ (scaleWeights G K).edges := by
        simp only [outEdges, List.mem_map, List.mem_filter] at hmem
        rcases hmem with ⟨⟨a, b, c⟩, ⟨he, hf⟩, heq⟩
        have ha : a = u := by simpa using hf
        subst ha; cases heq; exact he
      have := abs_le_maxWeight hmemE; dsimp only at this; omega
    have hnat : (z + (Mstar : ℤ)).natAbs ≤ 2 * K * G.maxWeight := by omega
    exact encInt_lt_of_natAbs_lt (by omega)

/-- Extract the exact finite potential `φ : ℕ → ℤ` from `RepresentsExactDist (addSource G_sh) G_sh.n`
when `¬ HasNegCycle (addSource G_sh)`. -/
private theorem extract_phi_of_addSource_dist {G_sh : Graph} (hGsh : G_sh.IsValid)
    (hno : ¬ HasNegCycle (addSource G_sh)) {reached dists : List ℕ}
    (hrep : RepresentsExactDist (addSource G_sh) G_sh.n reached dists) :
    ∃ φ : ℕ → ℤ,
      dists.take G_sh.n = encPhi G_sh.n φ ∧
      ∀ v < (addSource G_sh).n, (addSource G_sh).dist G_sh.n v = ((φ v : ℝ) : EReal) := by
  set G₁ := addSource G_sh
  have hno_simp : ∀ c, ¬ G₁.IsNegCycle c := fun c hc =>
    hno ((hasNegCycle_iff_exists_isNegCycle G₁).mpr ⟨c, hc⟩)
  have hex : ∀ v < G₁.n, ∃ z : ℤ, G₁.dist G_sh.n v = ((z : ℝ) : EReal) := fun v hv =>
    Graph.exists_int_dist_of_no_negCycle hno_simp (addSource_reaches_all hGsh hv)
  classical
  let φ : ℕ → ℤ := fun v => if hv : v < G₁.n then (hex v hv).choose else 0
  have hφ_dist : ∀ v < G₁.n, G₁.dist G_sh.n v = ((φ v : ℝ) : EReal) := fun v hv => by
    simp only [φ, hv, ↓reduceDIte]; exact (hex v hv).choose_spec
  refine ⟨φ, ?_, hφ_dist⟩
  have hd_len : dists.length = G_sh.n + 1 := hrep.2.1
  unfold encPhi
  apply List.ext_getElem
  · simp [hd_len]
  · intro i hi1 hi2
    have hi : i < G_sh.n := by simp at hi2; exact hi2
    have hi1_n : i < G₁.n := by change i < G_sh.n + 1; omega
    rw [List.getElem_take, List.getElem_map, List.getElem_range]
    have hri := hrep.2.2 i hi1_n
    rcases hri with ⟨_, htop⟩ | ⟨_, z, hdist_z, hget_z⟩
    · rw [hφ_dist i hi1_n] at htop
      exact absurd htop (EReal.coe_ne_top _)
    · have hzeq : z = φ i := by
        rw [hφ_dist i hi1_n] at hdist_z
        exact_mod_cast hdist_z.symm
      rw [← List.getD_eq_getElem dists 0 (by omega), hget_z, hzeq]

/-! ## Procedure 1: `findNegCyclePhase1` -/

/-- Phase 1 of `findNegCycle`: scales `G` by `G.n ^ 3 + 1` to obtain `G₀`, finds its exact
threshold `Mstar`, builds `G_sh = shiftWeights G₀ Mstar`, and adds a zero-weight super-source
to build `G₁ = addSource G_sh`. Returns the new heap pointer. -/
wram_def findNegCyclePhase1 (mulP threshP addP addSrcP : ℕ)
    (o, b, wt, n, m, wtShOut, o1Out, b1Out, wt1Out, mOut, h) {
  scaleK := n * n * n + 1
  wt0 := h
  h := h + m
  x := mulP(wt, wt0, m, scaleK)
  h := threshP(o, b, wt0, n, m, mOut, h)
  Mstar := mem[mOut]
  x := addP(wt0, wtShOut, m, 2 * Mstar)
  x := addSrcP(o, b, wtShOut, o1Out, b1Out, wt1Out, n, m)
  return h
}

def findNegCyclePhase1Spec (w S E : ℕ) : Spec Graph where
  pre := fun G args => ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (wtShOut : ℕ) (o1Out : ℕ) (b1Out : ℕ)
      (wt1Out : ℕ) (mOut : ℕ) (oldM : ℕ) (h : ℕ),
    ⌜args = [o, b, wt, G.n, G.m, wtShOut, o1Out, b1Out, wt1Out, mOut, h] ∧
      G.IsValid ∧ HasNegCycle G ∧ FindNegCycleFits G w ∧
      h + fncPhase1Space S E G.n G.m (minNegWeight G) < 2 ^ w⌝ *
      wadj o b wt G *
      Assn.list wtShOut (List.replicate G.m 0) *
      Assn.list o1Out (List.replicate (G.n + 2) 0) *
      Assn.list b1Out (List.replicate (G.m + G.n) 0) *
      Assn.list wt1Out (List.replicate (G.m + G.n) 0) *
      (mOut ↦ oldM) * Assn.free h (2 ^ w - h)
  post := fun G args hEnd => ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (wtShOut : ℕ) (o1Out : ℕ) (b1Out : ℕ)
      (wt1Out : ℕ) (mOut : ℕ) (h : ℕ) (Mstar : ℕ),
    let G₀ := scaleWeights G (G.n ^ 3 + 1)
    let G_sh := shiftWeights G₀ (Mstar : ℤ)
    let G₁ := addSource G_sh
    ⌜args = [o, b, wt, G.n, G.m, wtShOut, o1Out, b1Out, wt1Out, mOut, h] ∧
      hEnd ≤ h + fncPhase1Space S E G.n G.m (minNegWeight G) ∧
      IsThreshold G₀ Mstar ∧ Mstar ≤ minNegWeight G₀⌝ *
      wadj o b wt G *
      Assn.list wtShOut (wTargets G_sh) *
      wadj o1Out b1Out wt1Out G₁ *
      (mOut ↦ Mstar) * Assn.gc * Assn.free hEnd (2 ^ w - hEnd)

theorem findNegCyclePhase1_meets {w : ℕ} {p : Program} {f mulP threshP addP addSrcP : ℕ}
    {C_rs S E : ℕ}
    (hp : p.procs[f]? = some (findNegCyclePhase1 mulP threshP addP addSrcP))
    (hmul : Meets w p mulP ((arrMulNatZSpec w).withCost fun x _ => 110 * x.1.length + 25))
    (hthresh : Meets w p threshP ((slowThresholdSpec w S E).withCost fun G _ =>
      slowThresholdCost C_rs G.n G.m (minNegWeight G)))
    (hadd : Meets w p addP ((arrAddConstZSpec w).withCost fun x _ => 75 * x.1.length + 20))
    (haddSrc : Meets w p addSrcP ((graphAddSourceSpec w).withCost fun G _ =>
      45 * G.m + 45 * G.n + 120)) :
    Meets w p f ((findNegCyclePhase1Spec w S E).withCost fun G _ =>
      fncPhase1Cost C_rs G.n G.m (minNegWeight G)) := by
  sep_enter G with hG hneg hfits hmem
  set K := G.n ^ 3 + 1
  have hK_eq : G.n * G.n * G.n + 1 = K := by dsimp [K]; ring
  have hms := fncFits_mul_and_shift hneg hfits
  have hK_lt : K < 2 ^ w := hms.1
  have hn2_lt : G.n * G.n < 2 ^ w := by
    have : G.n * G.n ≤ G.n ^ 3 + 1 := by
      cases hn : G.n with | zero => simp | succ k => nlinarith
    omega
  have hn3_lt : G.n * G.n * G.n < 2 ^ w := by omega
  have hw2 : 2 < 2 ^ w := by have := hfits.1; omega
  have hmem_raw : h + G.m + slowThresholdSpace S E G.n G.m (K * minNegWeight G) < 2 ^ w := by
    unfold fncPhase1Space at hmem; dsimp only [K]; omega
  sep_apply free_split_of_le_fnc h G.m (2 ^ w - h) (by omega)
  sep_apply (show Assn.free h G.m = Assn.list h (List.replicate G.m 0) from rfl)
  have hfree1 : Assn.free (h + G.m) (2 ^ w - h - G.m) = Assn.free (h + G.m) (2 ^ w - (h + G.m)) := by
    congr 1; omega
  sep_apply hfree1
  set zs := (List.range G.n).flatMap (outWts G)
  have hzs_len : zs.length = G.m := by
    have := length_wTargets_eq hG.1; simpa [wTargets, zs] using this
  have hwadj_G : wadj o b wt G =
      Assn.list o (offsets G.n (outAdj G)) * Assn.list b (targets G.n (outAdj G)) *
        Assn.list wt (zs.map encInt) := rfl
  sep_apply hwadj_G
  sep_step; sep_step; sep_step
  have hK_mul_fit : ∀ z ∈ zs, encInt ((K : ℤ) * z) < 2 ^ w := hms.2.1
  sep_step from (zs, K)
  set G₀ := scaleWeights G K
  have hG₀_val : G₀.IsValid := scaleWeights_isValid hG K
  have hG₀_n : G₀.n = G.n := rfl
  have hG₀_m : G₀.m = G.m := by simp [G₀, scaleWeights, Graph.m]
  have hG₀_fits : ThresholdFits G₀ (minNegWeight G₀) w := fncFits_thresholdFits hfits
  have hG₀_neg : minNegWeight G₀ ≤ K * minNegWeight G := minNegWeight_scaleWeights_le G K
  have hth_sp_le : slowThresholdSpace S E G₀.n G₀.m (minNegWeight G₀) ≤
      slowThresholdSpace S E G.n G.m (K * minNegWeight G) := by
    rw [hG₀_n, hG₀_m]; exact slowThresholdSpace_mono hG₀_neg
  have hth_cost_le : slowThresholdCost C_rs G₀.n G₀.m (minNegWeight G₀) ≤
      slowThresholdCost C_rs G.n G.m (K * minNegWeight G) := by
    rw [hG₀_n, hG₀_m]; exact slowThresholdCost_mono hG₀_neg
  have hth_sp : h + G.m + slowThresholdSpace S E G₀.n G₀.m (minNegWeight G₀) < 2 ^ w := by omega
  have hwadj_G₀ :
      Assn.list o (offsets G.n (outAdj G)) * Assn.list b (targets G.n (outAdj G)) *
        Assn.list h (zs.map fun z => encInt ((K : ℤ) * z)) = wadj o b h G₀ := by
    unfold wadj; rw [hG₀_n, outAdj_scaleWeights, wTargets_scaleWeights]; rfl
  sep_apply hwadj_G₀
  sep_step from G₀
  sep_apply hwadj_G₀.symm
  sep_step
  have hM_props := hms.2.2 Mstar ‹Mstar ≤ minNegWeight G₀›
  have h2M_lt : 2 * Mstar < 2 ^ w := hM_props.1
  have h2M_enc : 2 * Mstar = encInt (Mstar : ℤ) := (encInt_ofNat Mstar).symm
  set zs₀ := (List.range G₀.n).flatMap (outWts G₀)
  have hzs₀_len : zs₀.length = G.m := by
    have := length_wTargets_eq hG₀_val.1
    rw [hG₀_m] at this; simpa [wTargets, zs₀] using this
  have hwt0_eq : zs.map (fun z => encInt ((K : ℤ) * z)) = zs₀.map encInt := by
    have := wTargets_scaleWeights G K
    simpa [wTargets, zs, zs₀, G₀] using this.symm
  have hzs₀_fit : ∀ z ∈ zs₀, encInt (z + (Mstar : ℤ)) < 2 ^ w := hM_props.2
  rw [hwt0_eq]
  sep_step from (zs₀, (Mstar : ℤ))
  set G_sh := shiftWeights G₀ (Mstar : ℤ)
  have hGsh_val : G_sh.IsValid := shiftWeights_isValid hG₀_val (Mstar : ℤ)
  have hGsh_ev : EdgesValid G_sh := hGsh_val.1
  have hGsh_n : G_sh.n = G.n := rfl
  have hGsh_m : G_sh.m = G.m := by rw [shiftWeights_m, hG₀_m]
  have hGsh_mn_lt : G_sh.m + G_sh.n < 2 ^ w := by have := hfits.2.2.2; omega
  have hwadj_Gsh :
      Assn.list o (offsets G.n (outAdj G)) * Assn.list b (targets G.n (outAdj G)) *
        Assn.list wtShOut (zs₀.map fun z => encInt (z + (Mstar : ℤ))) = wadj o b wtShOut G_sh := by
    unfold wadj; rw [hGsh_n, outAdj_shiftWeights, outAdj_scaleWeights, wTargets_shiftWeights]; rfl
  have hrep_n2 : G.n + 2 = G_sh.n + 2 := rfl
  have hrep_mn : G.m + G.n = G_sh.m + G_sh.n := by omega
  rw [hrep_mn]
  sep_apply hwadj_Gsh
  sep_step from G_sh
  sep_apply hwadj_Gsh.symm
  sep_apply hwadj_G.symm
  have hwtSh_eq : zs₀.map (fun z => encInt (z + (Mstar : ℤ))) = wTargets G_sh :=
    (wTargets_shiftWeights G₀ (Mstar : ℤ)).symm
  rw [hwtSh_eq]
  dsimp only [K] at hth_sp_le hth_cost_le
  sep_run
  · unfold fncPhase1Cost; push_cast; wr_omega
  · unfold fncPhase1Space; omega

/-! ## Procedure 2: `findNegCyclePhase2` -/

/-- Phase 2 of `findNegCycle`: runs `scalingSSSPProg` on `(G₁, G.n)` to obtain exact distances `φ`,
adjusts `G_sh` by `φ` to get `G_adj`, filters edges with weight `≤ G.n` to get `G₂`, and calls
`findCycleProg` on `G₂` to write a simple negative cycle of `G` into `cycOut` and its length
into `lenOut`. Returns the new heap pointer. -/
wram_def findNegCyclePhase2 (ssspP adjP filtP cycP : ℕ)
    (o, b, wtSh, o1, b1, wt1, n, m, cycOut, lenOut, h) {
  okC := h
  h := h + 1
  h := ssspP(o1, b1, wt1, n + 1, m + n, n, okC, h)
  distsA := h - (9 * (n + 1) + 1) + (n + 1)
  wtAdj := h
  h := h + m
  x := adjP(o, b, wtSh, distsA, wtAdj, n)
  m2 := filtP(o, b, wtAdj, n, m, 2 * n, h)
  o2 := h + m
  b2 := h + n + 1 + m
  h := h + n + 1 + 3 * m
  h := cycP(o2, b2, n, m2, cycOut, lenOut, h)
  return h
}

def findNegCyclePhase2Spec (w S E : ℕ) : Spec (Graph × ℕ) where
  pre := fun (G, Mstar) args => ⨆ (o : ℕ) (b : ℕ) (wtSh : ℕ) (o1 : ℕ) (b1 : ℕ) (wt1 : ℕ)
      (cycOut : ℕ) (lenOut : ℕ) (oldLen : ℕ) (h : ℕ),
    let G₀ := scaleWeights G (G.n ^ 3 + 1)
    let G_sh := shiftWeights G₀ (Mstar : ℤ)
    let G₁ := addSource G_sh
    ⌜args = [o, b, wtSh, o1, b1, wt1, G.n, G.m, cycOut, lenOut, h] ∧
      G.IsValid ∧ HasNegCycle G ∧ IsThreshold G₀ Mstar ∧ Mstar ≤ minNegWeight G₀ ∧
      FindNegCycleFits G w ∧
      h + fncPhase2Space S E G.n G.m (minNegWeight G) < 2 ^ w⌝ *
      wadj o b wtSh G_sh * wadj o1 b1 wt1 G₁ *
      Assn.list cycOut (List.replicate G.n 0) * (lenOut ↦ oldLen) * Assn.free h (2 ^ w - h)
  post := fun (G, Mstar) args hEnd => ⨆ (o : ℕ) (b : ℕ) (wtSh : ℕ) (o1 : ℕ) (b1 : ℕ) (wt1 : ℕ)
      (cycOut : ℕ) (lenOut : ℕ) (h : ℕ) (cyc : List ℕ),
    let G₀ := scaleWeights G (G.n ^ 3 + 1)
    let G_sh := shiftWeights G₀ (Mstar : ℤ)
    let G₁ := addSource G_sh
    ⌜args = [o, b, wtSh, o1, b1, wt1, G.n, G.m, cycOut, lenOut, h] ∧
      hEnd ≤ h + fncPhase2Space S E G.n G.m (minNegWeight G) ∧
      G.IsNegCycle cyc ∧ 1 ≤ cyc.length ∧ cyc.length ≤ G.n⌝ *
      wadj o b wtSh G_sh * wadj o1 b1 wt1 G₁ *
      Assn.list cycOut cyc *
      Assn.list (cycOut + cyc.length) (List.replicate (G.n - cyc.length) 0) *
      (lenOut ↦ cyc.length) * Assn.gc * Assn.free hEnd (2 ^ w - hEnd)

theorem findNegCyclePhase2_meets {w : ℕ} {p : Program} {f ssspP adjP filtP cycP : ℕ}
    {C_rs C_dij S E : ℕ}
    (hp : p.procs[f]? = some (findNegCyclePhase2 ssspP adjP filtP cycP))
    (hsssp : Meets w p ssspP ((scalingSSSPSpec w S E).withCost fun x _ =>
      scalingSSSPCost C_rs C_dij x.1.n x.1.m (minNegWeight x.1)))
    (hadj : Meets w p adjP ((graphAdjustSpec w).withCost fun x _ => 135 * x.1.m + 60 * x.1.n + 30))
    (hfilt : Meets w p filtP ((graphFilterWeightLeSpec w).withCost fun x _ =>
      145 * x.1.m + 75 * x.1.n + 120))
    (hcyc : Meets w p cycP ((findCycleSpec w).withCost fun G _ => findCycleCost G.n G.m)) :
    Meets w p f ((findNegCyclePhase2Spec w S E).withCost fun x _ =>
      fncPhase2Cost C_rs C_dij x.1.n x.1.m (minNegWeight x.1)) := by
  sep_enter ⟨G, Mstar⟩ with hG hneg hth hMle hfits hmem
  set K := G.n ^ 3 + 1
  set G₀ := scaleWeights G K
  set G_sh := shiftWeights G₀ (Mstar : ℤ)
  set G₁ := addSource G_sh
  have hG₀_val : G₀.IsValid := scaleWeights_isValid hG K
  have hGsh_val : G_sh.IsValid := shiftWeights_isValid hG₀_val (Mstar : ℤ)
  have hG₁_val : G₁.IsValid := addSource_isValid hGsh_val
  have hG₁_no : ¬ HasNegCycle G₁ := fun h => hth.1 ((hasNegCycle_addSource_iff hGsh_val).mp h)
  have hGsh_n : G_sh.n = G.n := rfl
  have hGsh_m : G_sh.m = G.m := by simp [G_sh, shiftWeights, G₀, scaleWeights, Graph.m]
  have hG₁_n : G₁.n = G.n + 1 := rfl
  have hG₁_m : G₁.m = G.m + G.n := by
    simp [G₁, addSource, G_sh, shiftWeights, G₀, scaleWeights, Graph.m]
  have hG₁_fits : ScalingSSSPFits G₁ w := fncFits_scalingSSSPFits hMle hfits
  have hG₁_neg : minNegWeight G₁ ≤ K * minNegWeight G :=
    le_trans (minNegWeight_addSource_le G_sh)
      (le_trans (minNegWeight_shiftWeights_le' G₀ Mstar) (minNegWeight_scaleWeights_le G K))
  have hsssp_sp_le : scalingSSSPSpace S E G₁.n G₁.m (minNegWeight G₁) ≤
      scalingSSSPSpace S E (G.n + 1) (G.m + G.n) (K * minNegWeight G) := by
    rw [hG₁_n, hG₁_m]; exact scalingSSSPSpace_mono hG₁_neg
  have hsssp_cost_le : scalingSSSPCost C_rs C_dij G₁.n G₁.m (minNegWeight G₁) ≤
      scalingSSSPCost C_rs C_dij (G.n + 1) (G.m + G.n) (K * minNegWeight G) := by
    rw [hG₁_n, hG₁_m]; exact scalingSSSPCost_mono hG₁_neg
  have hmem_raw :
      h + 1 + scalingSSSPSpace S E (G.n + 1) (G.m + G.n) (K * minNegWeight G) +
        G.m + filterSpace G.n G.m + findCycleSpace G.n G.m < 2 ^ w := by
    unfold fncPhase2Space at hmem; dsimp only [K]; omega
  have h9n_lt : 9 * (G.n + 1) + 1 < 2 ^ w := by
    have hf1 : 2 * ((G.n + 2) ^ 2 + 28 * (G.n + 2) ^ 2 * ((12 * G.n + 2) * K * G.maxWeight + 48) + 6) < 2 ^ w :=
      hfits.1
    have h1 : 9 * (G.n + 1) + 1 ≤ 28 * (G.n + 2) ^ 2 * 48 := by nlinarith
    have h2 : 28 * (G.n + 2) ^ 2 * 48 ≤
        28 * (G.n + 2) ^ 2 * ((12 * G.n + 2) * K * G.maxWeight + 48) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  have hw9 : 9 < 2 ^ w := by omega
  have h2n_lt : 2 * G.n < 2 ^ w := by omega
  have h2n_enc : 2 * G.n = encInt (G.n : ℤ) := (encInt_ofNat G.n).symm
  -- Split 1 cell for okC
  sep_apply free_split_of_le_fnc h 1 (2 ^ w - h) (by omega)
  sep_apply (show Assn.free h 1 = (h ↦ 0) by unfold Assn.free; simp [Assn.list])
  have hfree1 : Assn.free (h + 1) (2 ^ w - h - 1) = Assn.free (h + 1) (2 ^ w - (h + 1)) := by
    congr 1
  sep_apply hfree1
  have hsssp_sp : h + 1 + scalingSSSPSpace S E G₁.n G₁.m (minNegWeight G₁) < 2 ^ w := by omega
  have hs1_lt : G.n < G₁.n := by rw [hG₁_n]; omega
  have hmn_lt : G.m + G.n < 2 ^ w := by have := hfits.2.2.2; omega
  sep_step; sep_step
  sep_step from (G₁, G.n)
  -- Since ¬ HasNegCycle G₁, ok must be 1
  have hok1 : ok = 1 := by
    rcases (‹ok = 0 ∨ ok = 1›) with h0 | h1
    · exact absurd ((‹ok = 0 → HasNegCycle G₁›) h0) hG₁_no
    · exact h1
  obtain ⟨htd_le, hrep⟩ := (‹ok = 1 → _›) hok1
  have htd_eq : treeDistSpace G₁.n = 9 * (G.n + 1) + 1 := by unfold treeDistSpace; rw [hG₁_n]
  obtain ⟨φ, hφ_take, hφ_dist⟩ := extract_phi_of_addSource_dist hGsh_val hG₁_no hrep
  have hper := findNegCycle_perCall hG hneg hth hφ_dist
  -- Split dists into take G.n (= encPhi G.n φ) and drop G.n
  have hdists_split :
      Assn.list (h_1 - treeDistSpace G₁.n + G₁.n) dists =
        Assn.list (h_1 - treeDistSpace G₁.n + G₁.n) (encPhi G.n φ) *
        Assn.list (h_1 - treeDistSpace G₁.n + G₁.n + G.n) (dists.drop G.n) := by
    rw [hGsh_n] at hφ_take
    conv_lhs => rw [← List.take_append_drop G.n dists]
    rw [Assn.list_append, hφ_take]
    have hlen : (encPhi G.n φ).length = G.n := by simp [encPhi]
    rw [hlen]
  sep_apply hdists_split
  -- Split m + filterSpace G.n G.m from free at h_1
  have h2_le : h_1 ≤ h + 1 + scalingSSSPSpace S E (G.n + 1) (G.m + G.n) (K * minNegWeight G) := by
    omega
  have hrem_avail : G.m + filterSpace G.n G.m ≤ 2 ^ w - h_1 := by omega
  sep_apply free_split_of_le_fnc h_1 G.m (2 ^ w - h_1) (by omega)
  sep_apply (show Assn.free h_1 G.m = Assn.list h_1 (List.replicate G.m 0) from rfl)
  sep_apply free_split_of_le_fnc (h_1 + G.m) (filterSpace G.n G.m) (2 ^ w - h_1 - G.m) (by omega)
  sep_apply free_to_tank_zero_fnc (h_1 + G.m) (filterSpace G.n G.m)
  have hfree_cyc :
      Assn.free (h_1 + G.m + filterSpace G.n G.m) (2 ^ w - h_1 - G.m - filterSpace G.n G.m) =
        Assn.free (h_1 + G.m + G.n + 1 + 3 * G.m) (2 ^ w - (h_1 + G.m + G.n + 1 + 3 * G.m)) := by
    unfold filterSpace; congr 1 <;> omega
  sep_apply hfree_cyc
  have hadj_fits : AdjustFits w G_sh φ := fncFits_adjustFits hG.1 hMle hper.2.2 hfits
  have hGsh_ev : EdgesValid G_sh := hGsh_val.1
  have hdistA_eq : h_1 - (9 * (G.n + 1) + 1) + (G.n + 1) = h_1 - treeDistSpace G₁.n + G₁.n := by
    rw [htd_eq, hG₁_n]
  have h2m_lt : h_1 + G.m < 2 ^ w := by omega
  sep_step; sep_step; sep_step
  rw [show distsA = h_1 - treeDistSpace G₁.n + G₁.n by omega]
  have hrep_m_sh : Assn.list h_1 (List.replicate G.m 0) = Assn.list h_1 (List.replicate G_sh.m 0) := by
    rw [hGsh_m]
  sep_apply hrep_m_sh
  sep_step from (G_sh, φ)
  -- Step 3: graphFilterWeightLe on (G_sh.adjust φ, G.n)
  set G_adj := G_sh.adjust φ
  have hGadj_val : G_adj.IsValid := hGsh_val.adjust φ
  have hGadj_ev : EdgesValid G_adj := hGadj_val.1
  have hGadj_n : G_adj.n = G.n := rfl
  have hGadj_m : G_adj.m = G.m := by rw [adjust_m, hGsh_m]
  have hwadj_Gsh : wadj o b wtSh G_sh =
      Assn.list o (offsets G.n (outAdj G_sh)) * Assn.list b (targets G.n (outAdj G_sh)) *
        Assn.list wtSh (wTargets G_sh) := rfl
  have hwadj_Gadj :
      Assn.list o (offsets G.n (outAdj G_sh)) * Assn.list b (targets G.n (outAdj G_sh)) *
        Assn.list h_1 (wTargets G_adj) = wadj o b h_1 G_adj := by
    unfold wadj; rw [hGadj_n, outAdj_adjust]; rfl
  sep_apply hwadj_Gsh
  sep_apply hwadj_Gadj
  have hfilt_sp : h_1 + G.m + filterSpace G_adj.n G_adj.m < 2 ^ w := by
    rw [hGadj_n, hGadj_m]; omega
  have htank_adj : Assn.tank (h_1 + G.m) (filterSpace G.n G.m + 0) =
      Assn.tank (h_1 + G.m) (filterSpace G_adj.n G_adj.m + 0) := by
    rw [hGadj_n, hGadj_m]
  sep_apply htank_adj
  sep_step from (G_adj, (G.n : ℤ), 0)
  sep_apply hwadj_Gadj.symm
  sep_apply hwadj_Gsh.symm
  -- Step 4: findCycleProg on G₂ = filterWeightLe G_adj (G.n : ℤ)
  set G₂ := filterWeightLe G_adj (G.n : ℤ)
  have hG₂_eq : G₂ = filterEdgesLe G_adj (G.n : ℤ) := rfl
  have hG₂_val : G₂.IsValid := filterEdgesLe_isValid hGadj_val (G.n : ℤ)
  have hG₂_ev : EdgesValid G₂ := hG₂_val.1
  have hG₂_n : G₂.n = G.n := rfl
  have hG₂_m_le : G₂.m ≤ G.m := by
    rw [← hGadj_m]; exact List.length_filter_le _ _
  have hG₂_cyc : ∃ c, G₂.IsCycle c := hper.1
  have hfc_sp_le : findCycleSpace G₂.n G₂.m ≤ findCycleSpace G.n G.m := by
    rw [hG₂_n]; exact findCycleSpace_mono_m hG₂_m_le
  have hfc_cost_le : findCycleCost G₂.n G₂.m ≤ findCycleCost G.n G.m := by
    rw [hG₂_n]; exact findCycleCost_mono_m hG₂_m_le
  have hwadj_G₂ :
      wadj (h_1 + G.m + G_adj.m) (h_1 + G.m + G_adj.n + 1 + G_adj.m)
        (h_1 + G.m + G_adj.n + 1 + 2 * G_adj.m) G₂ =
      Assn.adj (h_1 + G.m + G.m) (h_1 + G.m + G.n + 1 + G.m) G₂.n (outAdj G₂) *
        Assn.list (h_1 + G.m + G.n + 1 + 2 * G.m) (wTargets G₂) := by
    rw [hGadj_n, hGadj_m]; rfl
  sep_apply hwadj_G₂
  sep_apply (show Assn.tank (h_1 + G.m + filterSpace G_adj.n G_adj.m) 0 = 1 by
    unfold Assn.tank Assn.free; simp)
  have h3m_lt : h_1 + G.m + G.n + 1 + 3 * G.m < 2 ^ w := by
    unfold filterSpace at hmem_raw; omega
  have hfc_sp : h_1 + G.m + G.n + 1 + 3 * G.m + findCycleSpace G₂.n G₂.m < 2 ^ w := by
    unfold filterSpace at hmem_raw; omega
  have hGn2_lt : G₂.n + 2 < 2 ^ w := by have := hfits.1; rw [hG₂_n]; omega
  sep_step; sep_step; sep_step
  sep_step from G₂
  have hneg_cyc : G.IsNegCycle cyc := hper.2.1 cyc ‹G₂.IsCycle cyc› ‹cyc.Nodup›
  sep_apply (show Assn.list (cycOut + cyc.length) (List.replicate (G₂.n - cyc.length) 0) =
      Assn.list (cycOut + cyc.length) (List.replicate (G.n - cyc.length) 0) by rw [hG₂_n])
  sep_apply (show Assn.adj o2 b2 G₂.n (outAdj G₂) =
      Assn.list o2 (offsets G₂.n (outAdj G₂)) * Assn.list b2 (targets G₂.n (outAdj G₂)) from rfl)
  dsimp only [K] at hsssp_sp_le hsssp_cost_le h2_le
  sep_run
  · unfold fncPhase2Cost; push_cast; wr_omega
  · unfold fncPhase2Space filterSpace; omega

/-! ## Procedure 3: `findNegCycleProg` -/

/-- Deterministic `FindNegCycle` on WordRAM ([BCF23, `alg:find-negative-cycle`]): given valid `G`
with `HasNegCycle G`, writes a simple negative cycle `c` (`G.IsNegCycle c`) into `cycOut` and its
length into `lenOut`. Returns the new heap pointer. -/
wram_def findNegCycleProg (p1P p2P : ℕ) (o, b, wt, n, m, cycOut, lenOut, h) {
  wtSh := h
  o1 := h + m
  b1 := h + m + n + 2
  wt1 := h + 2 * m + 2 * n + 2
  mC := h + 3 * m + 3 * n + 2
  h := h + 3 * m + 3 * n + 3
  h := p1P(o, b, wt, n, m, wtSh, o1, b1, wt1, mC, h)
  h := p2P(o, b, wtSh, o1, b1, wt1, n, m, cycOut, lenOut, h)
  return h
}

def findNegCycleSpec (w S E : ℕ) : Spec Graph where
  pre := fun G args => ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (cycOut : ℕ) (lenOut : ℕ) (oldLen : ℕ) (h : ℕ),
    ⌜args = [o, b, wt, G.n, G.m, cycOut, lenOut, h] ∧
      G.IsValid ∧ HasNegCycle G ∧ FindNegCycleFits G w ∧
      h + findNegCycleSpace S E G.n G.m (minNegWeight G) < 2 ^ w⌝ *
      wadj o b wt G * Assn.list cycOut (List.replicate G.n 0) * (lenOut ↦ oldLen) *
      Assn.free h (2 ^ w - h)
  post := fun G args hEnd => ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (cycOut : ℕ) (lenOut : ℕ) (h : ℕ)
      (cyc : List ℕ),
    ⌜args = [o, b, wt, G.n, G.m, cycOut, lenOut, h] ∧
      hEnd ≤ h + findNegCycleSpace S E G.n G.m (minNegWeight G) ∧
      G.IsNegCycle cyc ∧ 1 ≤ cyc.length ∧ cyc.length ≤ G.n⌝ *
      wadj o b wt G * Assn.list cycOut cyc *
      Assn.list (cycOut + cyc.length) (List.replicate (G.n - cyc.length) 0) *
      (lenOut ↦ cyc.length) * Assn.gc * Assn.free hEnd (2 ^ w - hEnd)

theorem findNegCycle_meets {w : ℕ} {p : Program} {f p1P p2P : ℕ}
    {C_rs C_dij S E : ℕ}
    (hp : p.procs[f]? = some (findNegCycleProg p1P p2P))
    (hp1 : Meets w p p1P ((findNegCyclePhase1Spec w S E).withCost fun G _ =>
      fncPhase1Cost C_rs G.n G.m (minNegWeight G)))
    (hp2 : Meets w p p2P ((findNegCyclePhase2Spec w S E).withCost fun x _ =>
      fncPhase2Cost C_rs C_dij x.1.n x.1.m (minNegWeight x.1))) :
    Meets w p f ((findNegCycleSpec w S E).withCost fun G _ =>
      findNegCycleCost C_rs C_dij G.n G.m (minNegWeight G)) := by
  sep_enter G with hG hneg hfits hmem
  have hmem_raw :
      h + (3 * G.m + 3 * G.n + 3) + fncPhase1Space S E G.n G.m (minNegWeight G) +
        fncPhase2Space S E G.n G.m (minNegWeight G) < 2 ^ w := by
    unfold findNegCycleSpace at hmem; omega
  have hw3 : 3 < 2 ^ w := by have := hfits.1; omega
  sep_apply free_split_of_le_fnc h (3 * G.m + 3 * G.n + 3) (2 ^ w - h) (by omega)
  have hsp_buf : Assn.free h (3 * G.m + 3 * G.n + 3) =
      Assn.list h (List.replicate G.m 0) *
      Assn.list (h + G.m) (List.replicate (G.n + 2) 0) *
      Assn.list (h + G.m + G.n + 2) (List.replicate (G.m + G.n) 0) *
      Assn.list (h + 2 * G.m + 2 * G.n + 2) (List.replicate (G.m + G.n) 0) *
      ((h + 3 * G.m + 3 * G.n + 2) ↦ 0) := by
    unfold Assn.free
    rw [show 3 * G.m + 3 * G.n + 3 = G.m + ((G.n + 2) + ((G.m + G.n) + ((G.m + G.n) + 1))) by omega,
      list_replicate_split h G.m _,
      list_replicate_split (h + G.m) (G.n + 2) _,
      list_replicate_split (h + G.m + (G.n + 2)) (G.m + G.n) _,
      list_replicate_split (h + G.m + (G.n + 2) + (G.m + G.n)) (G.m + G.n) 1]
    have ha1 : h + G.m + (G.n + 2) + (G.m + G.n) + (G.m + G.n) = h + 3 * G.m + 3 * G.n + 2 := by omega
    have ha2 : h + G.m + (G.n + 2) + (G.m + G.n) = h + 2 * G.m + 2 * G.n + 2 := by omega
    have ha3 : h + G.m + (G.n + 2) = h + G.m + G.n + 2 := by omega
    rw [ha1, ha2, ha3]
    simp [Assn.list, mul_assoc]
  sep_apply hsp_buf
  have hfree1 :
      Assn.free (h + (3 * G.m + 3 * G.n + 3)) (2 ^ w - h - (3 * G.m + 3 * G.n + 3)) =
        Assn.free (h + 3 * G.m + 3 * G.n + 3) (2 ^ w - (h + 3 * G.m + 3 * G.n + 3)) := by
    congr 1 <;> omega
  sep_apply hfree1
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step from G
  have hwadj_G : wadj o b wt G =
      Assn.list o (offsets G.n (outAdj G)) * Assn.list b (targets G.n (outAdj G)) *
        Assn.list wt (wTargets G) := rfl
  have hwadj_Gsh :
      Assn.list o (offsets G.n (outAdj G)) * Assn.list b (targets G.n (outAdj G)) *
        Assn.list h (wTargets (shiftWeights (scaleWeights G (G.n ^ 3 + 1)) (Mstar : ℤ))) =
      wadj o b h (shiftWeights (scaleWeights G (G.n ^ 3 + 1)) (Mstar : ℤ)) := by
    unfold wadj
    rw [outAdj_shiftWeights, outAdj_scaleWeights]; rfl
  sep_apply hwadj_G
  sep_apply hwadj_Gsh
  sep_step from (G, Mstar)
  sep_apply hwadj_Gsh.symm
  sep_apply hwadj_G.symm
  sep_run
  · unfold findNegCycleCost; push_cast; wr_omega
  · unfold findNegCycleSpace; omega

/-! ## Module and `NoRand` -/

def findNegCycleMod : Module String := ⟨[
  ("findNegCyclePhase1", fun idx =>
    findNegCyclePhase1 (idx "arrMulNatZ") (idx "slowThreshold")
      (idx "arrAddConstZ") (idx "bcfGraphAddSource")),
  ("findNegCyclePhase2", fun idx =>
    findNegCyclePhase2 (idx "scalingSSSP") (idx "graphAdjust")
      (idx "graphFilterWeightLe") (idx "findCycle")),
  ("findNegCycle", fun idx =>
    findNegCycleProg (idx "findNegCyclePhase1") (idx "findNegCyclePhase2"))
]⟩

theorem findNegCycleMod_noRand : findNegCycleMod.NoRand := by wram_no_rand

end NegSSSP.Reduction
