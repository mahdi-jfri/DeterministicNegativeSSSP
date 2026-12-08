module

public import NegSSSP.Reduction.Prog.CheckedScale
public import NegSSSP.Wram.WeightOps
public import WordRAM.Std.Bits

import NegSSSP.Graph.Path
import NegSSSP.Graph.NegCycle
import NegSSSP.Graph.Potential
import NegSSSP.Reduction.PathDist
import NegSSSP.Reduction.ScalingSSSP
import Mathlib.Tactic.Linarith

/-!
# WordRAM implementation of `scalingLoop`, `scalingPotential`, and `scalingSSSP`

This file implements the deterministic scaling algorithm of [BCF23, Section 4] (`alg:sssp`,
`thm:sssp-correctness`, `lem:sssp-termination`) on the WordRAM:

* `scalingLoopProg`: iterative `while` loop calling `checkedScaleProg`, `graphAdjust`, and
  `vecAddZ` for at most `fuel` iterations, maintaining the telescoping potential bound
  `-(3 * n * B₀ - 3 * n * B) ≤ Φ(v) ≤ 0` and exponential decay `2 ^ fuel * (B - 3) < 3 ^ fuel`.
* `scalingPotentialProg`: computes `Wneg = minNegWeight G`, returns immediately with `0` calls
  when `Wneg = 0`, and otherwise scales `G` by `4 * G.n` and runs `scalingLoopProg` with
  `fuel = 2 * (log2 (4 * n * Wneg) + 1) = scalingIterCount (4 * n * Wneg)`.
* `buildScalingPosGraph`: constructs `wadjNat` of `scalingPosGraph G Φ`.
* `scalingSSSPProg`: runs `scalingPotentialProg`, `buildScalingPosGraph`, Dijkstra (`nonnegSSSPSpec`),
  and `computeTreeDist` to compute exact distances `G.dist s` (or certify `HasNegCycle G`).
-/

@[expose] public section

namespace NegSSSP.Reduction

open WordRAM WordRAM.Sep WordRAM.Std
open NegSSSP NegSSSP.Graph NegSSSP.Wram NegSSSP.Spec

/-! ## Uniform per-call space and cost bounds -/

/-- Uniform upper bound on `restrictedSSSPCost H` for any `H` with `H.n = n + 1` and
`H.m ≤ m + n`. -/
def rsCallCostBound (n m : ℕ) : ℕ :=
  (2 * n + m + 2) * lg (n + 1) ^ 8

/-- Uniform upper bound on the heap cells consumed by one call to `checkedScaleProg`. -/
def csStepSpace (S E n m : ℕ) : ℕ :=
  scaleTrimSpace n m + S * (2 * n + m + 3) ^ E + treeDistSpace (n + 1)

/-- Uniform upper bound on the time of one call to `checkedScaleProg`. -/
def csStepCost (C_rs n m : ℕ) : ℕ :=
  C_rs * rsCallCostBound n m + 600 * m + 1450 * n + 2000

/-- Heap cells per iteration of `scalingLoopProg`. -/
def scalingIterSpace (S E n m : ℕ) : ℕ :=
  csStepSpace S E n m + m + 2 * n

/-- Total heap cells used by `scalingLoopProg` for `fuel` iterations. -/
def scalingLoopSpace (S E n m fuel : ℕ) : ℕ :=
  m + n + fuel * scalingIterSpace S E n m

/-- Time per iteration of `scalingLoopProg`. -/
def scalingIterCost (C_rs n m : ℕ) : ℕ :=
  csStepCost C_rs n m + 150 * m + 180 * n + 200

/-- Total time of `scalingLoopProg` for `fuel` iterations. -/
def scalingLoopCost (C_rs n m fuel : ℕ) : ℕ :=
  fuel * scalingIterCost C_rs n m + 60 * m + 60 * n + 180

/-- Word-size precondition for `scalingLoopProg` on `(G, B)`. -/
def ScalingLoopFits (G : Graph) (B w : ℕ) : Prop :=
  2 * ((G.n + 1) ^ 2 + G.maxWeight + 6 * (G.n + 1) * B + 6) < 2 ^ w ∧
  (G.n + 3) ^ (2 * restrictedSSSPFit) < 2 ^ w ∧
  G.m + G.n < 2 ^ w

/-- Word-size precondition for `scalingPotentialProg` on `G`. -/
def ScalingPotFits (G : Graph) (w : ℕ) : Prop :=
  2 * ((G.n + 1) ^ 2 + 4 * G.n * G.maxWeight + 24 * (G.n + 1) ^ 2 * G.maxWeight + 6) < 2 ^ w ∧
  (G.n + 3) ^ (2 * restrictedSSSPFit) < 2 ^ w ∧
  G.m + G.n < 2 ^ w

/-- Word-size precondition for `scalingSSSPProg` on `G`. -/
def ScalingSSSPFits (G : Graph) (w : ℕ) : Prop :=
  ScalingPotFits G w ∧
  (G.n + 2) ^ nonnegSSSPFit *
    (16 * (G.n + 1) ^ 2 * (G.maxWeight + 1) + 2) ^ nonnegSSSPFit < 2 ^ w

/-- Heap cells used by `scalingPotentialProg` on `(G.n, G.m, minNegWeight G)`. -/
def scalingPotSpace (S E n m Wneg : ℕ) : ℕ :=
  m + scalingLoopSpace S E n m (scalingIterCount (4 * n * Wneg))

/-- Time of `scalingPotentialProg` on `(G.n, G.m, minNegWeight G)`. -/
def scalingPotCost (C_rs n m Wneg : ℕ) : ℕ :=
  scalingLoopCost C_rs n m (scalingIterCount (4 * n * Wneg)) +
    130 * m + 20 * Nat.size (4 * n * Wneg) + 280

/-- Heap cells used by `scalingSSSPProg`. -/
def scalingSSSPSpace (S E n m Wneg : ℕ) : ℕ :=
  n + scalingPotSpace S E n m Wneg + 3 * m + nonnegSSSPSpace n + treeDistSpace n

/-- Time of `scalingSSSPProg` (including `C_dij * nonnegSSSPCost`). -/
def scalingSSSPCost (C_rs C_dij n m Wneg : ℕ) : ℕ :=
  scalingPotCost C_rs n m Wneg +
    C_dij * ((n + m + 1) * lg n) +
    360 * m + 700 * n + 700

/-! ## Pure math helper lemmas -/

theorem restrictedSSSPCost_scaleCall_le {G : Graph} (hG : G.IsValid) {W : ℕ} (hW : 0 < W)
    (hlow : ∀ e ∈ G.edges, -(3 * (W : ℤ)) < e.2.2) :
    restrictedSSSPCost (trimHeavyEdges (buildScaleGraph G W)) ≤ rsCallCostBound G.n G.m := by
  have hpre := scaleCall_isPreRestricted hG hW hlow
  unfold restrictedSSSPCost rsCallCostBound
  rw [hpre.2.2.1]
  have hm := hpre.2.2.2.1
  exact Nat.mul_le_mul_right _ (by omega)

theorem space_scaleCall_le {space : ℕ → ℕ → ℕ} {S E : ℕ} (hsp : PolySpaceBounded space S E)
    {G : Graph} (hG : G.IsValid) {W : ℕ} (hW : 0 < W)
    (hlow : ∀ e ∈ G.edges, -(3 * (W : ℤ)) < e.2.2) :
    space (G.n + 1) (trimHeavyEdges (buildScaleGraph G W)).m ≤ S * (2 * G.n + G.m + 3) ^ E := by
  have hpre := scaleCall_isPreRestricted hG hW hlow
  have hb := hsp (G.n + 1) (trimHeavyEdges (buildScaleGraph G W)).m
  have hm := hpre.2.2.2.1
  exact hb.trans (Nat.mul_le_mul_left S (Nat.pow_le_pow_left (by omega) E))

theorem checkedScaleSpace_le_csStepSpace {space : ℕ → ℕ → ℕ} {S E : ℕ}
    (hsp : PolySpaceBounded space S E) {G : Graph} (hG : G.IsValid) {W : ℕ} (hW : 0 < W)
    (hlow : ∀ e ∈ G.edges, -(3 * (W : ℤ)) < e.2.2) :
    checkedScaleSpace space G.n G.m (trimHeavyEdges (buildScaleGraph G W)).m ≤
      csStepSpace S E G.n G.m := by
  unfold checkedScaleSpace csStepSpace
  have := space_scaleCall_le hsp hG hW hlow
  omega

private theorem adjust_maxWeight_le {G : Graph} (hG : EdgesValid G) {Φ : ℕ → ℤ} {M : ℕ}
    (hΦ : ∀ v < G.n, -((M : ℤ)) ≤ Φ v ∧ Φ v ≤ 0) :
    (G.adjust Φ).maxWeight ≤ G.maxWeight + M := by
  refine Graph.maxWeight_le fun e he => ?_
  simp only [Graph.adjust, List.mem_map] at he
  obtain ⟨⟨u, v, c⟩, hm, rfl⟩ := he
  have hvalid : u < G.n ∧ v < G.n := hG (u, v, c) hm
  have hc : -(G.maxWeight : ℤ) ≤ c ∧ c ≤ (G.maxWeight : ℤ) := abs_le_maxWeight hm
  have hu := hΦ u hvalid.1
  have hv := hΦ v hvalid.2
  dsimp only
  omega

private theorem scalingLoop_step_arith {G₀ : Graph} {B₀ B fuel : ℕ} {Φ φ : ℕ → ℤ}
    (hB_gt : 3 < B) (hB_le : B ≤ B₀)
    (hpow : 2 ^ (fuel + 1) * (B - 3) < 3 ^ (fuel + 1))
    (hΦ : ∀ v < G₀.n, -((3 * G₀.n * B₀ - 3 * G₀.n * B : ℕ) : ℤ) ≤ Φ v ∧ Φ v ≤ 0)
    (hφ : ∀ v < G₀.n, -((G₀.n * (B / 3 + 1) : ℕ) : ℤ) ≤ φ v ∧ φ v ≤ 0) :
    let B' := 2 * (B / 3) + 1
    let Φ' := fun v => Φ v + φ v
    B' < B ∧ B' ≤ B₀ ∧ 2 ^ fuel * (B' - 3) < 3 ^ fuel ∧
    (∀ v < G₀.n, -((3 * G₀.n * B₀ - 3 * G₀.n * B' : ℕ) : ℤ) ≤ Φ' v ∧ Φ' v ≤ 0) ∧
    (∀ v < G₀.n, -((3 * G₀.n * B₀ : ℕ) : ℤ) ≤ Φ' v ∧ Φ' v ≤ 0) := by
  intro B' Φ'
  have hB'_lt : B' < B := by dsimp [B']; omega
  have hB'_le : B' ≤ B₀ := by omega
  have hshrink : 3 * (B' - 3) ≤ 2 * (B - 3) := by dsimp [B']; omega
  have hpow' : 2 ^ fuel * (B' - 3) < 3 ^ fuel := by
    have h1 : 3 * (2 ^ fuel * (B' - 3)) ≤ 2 ^ (fuel + 1) * (B - 3) := by
      calc 3 * (2 ^ fuel * (B' - 3)) = 2 ^ fuel * (3 * (B' - 3)) := by ring
        _ ≤ 2 ^ fuel * (2 * (B - 3)) := Nat.mul_le_mul_left _ hshrink
        _ = 2 ^ (fuel + 1) * (B - 3) := by rw [Nat.pow_succ]; ring
    have h2 : 3 * (2 ^ fuel * (B' - 3)) < 3 * 3 ^ fuel := by
      calc 3 * (2 ^ fuel * (B' - 3)) ≤ 2 ^ (fuel + 1) * (B - 3) := h1
        _ < 3 ^ (fuel + 1) := hpow
        _ = 3 * 3 ^ fuel := by rw [Nat.pow_succ]; ring
    omega
  have htel : (B / 3 + 1) + 3 * B' ≤ 3 * B := by dsimp [B']; omega
  have hΦ' : ∀ v < G₀.n, -((3 * G₀.n * B₀ - 3 * G₀.n * B' : ℕ) : ℤ) ≤ Φ' v ∧ Φ' v ≤ 0 := by
    intro v hv
    obtain ⟨h1, h2⟩ := hΦ v hv
    obtain ⟨h3, h4⟩ := hφ v hv
    have hmul : G₀.n * (B / 3 + 1) + 3 * G₀.n * B' ≤ 3 * G₀.n * B := by
      have := Nat.mul_le_mul_left G₀.n htel
      nlinarith
    have hle1 : 3 * G₀.n * B ≤ 3 * G₀.n * B₀ := Nat.mul_le_mul_left (3 * G₀.n) hB_le
    have hle2 : 3 * G₀.n * B' ≤ 3 * G₀.n * B₀ := Nat.mul_le_mul_left (3 * G₀.n) hB'_le
    dsimp [Φ']
    constructor
    · omega
    · omega
  refine ⟨hB'_lt, hB'_le, hpow', hΦ', fun v hv => ?_⟩
  obtain ⟨h1, h2⟩ := hΦ' v hv
  exact ⟨by omega, h2⟩

private theorem scalingLoop_step_fits {G₀ : Graph} {B₀ B w : ℕ} {Φ : ℕ → ℤ}
    (hG₀ : G₀.IsValid) (hB_gt : 3 < B) (hB_le : B ≤ B₀)
    (hΦ : ∀ v < G₀.n, -((3 * G₀.n * B₀ : ℕ) : ℤ) ≤ Φ v ∧ Φ v ≤ 0)
    (hfits : ScalingLoopFits G₀ B₀ w) :
    CheckedScaleFits (G₀.adjust Φ) (B / 3 + 1) w := by
  obtain ⟨hf1, hf2, hmn⟩ := hfits
  have hW_le : B / 3 + 1 ≤ B₀ := by omega
  have hmw : (G₀.adjust Φ).maxWeight ≤ G₀.maxWeight + 3 * G₀.n * B₀ :=
    adjust_maxWeight_le hG₀.1 hΦ
  have h1 : 3 * G₀.n * B₀ + (G₀.n + 1) * (B / 3 + 1) ≤ 6 * (G₀.n + 1) * B₀ := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · change 2 * ((G₀.n + 1) ^ 2 + (G₀.adjust Φ).maxWeight + (G₀.n + 1) * (B / 3 + 1) + 6) < 2 ^ w
    omega
  · exact hf2
  · simp only [Graph.adjust, Graph.m, List.length_map]; exact hmn

private theorem scalingLoop_adjustFits {G₀ : Graph} {B₀ B w : ℕ} {Φ φ : ℕ → ℤ}
    (hG₀ : G₀.IsValid) (hB_gt : 3 < B) (hB_le : B ≤ B₀)
    (hΦ : ∀ v < G₀.n, -((3 * G₀.n * B₀ : ℕ) : ℤ) ≤ Φ v ∧ Φ v ≤ 0)
    (hφ : ∀ v < G₀.n, -((G₀.n * (B / 3 + 1) : ℕ) : ℤ) ≤ φ v ∧ φ v ≤ 0)
    (hfits : ScalingLoopFits G₀ B₀ w) :
    AdjustFits w (G₀.adjust Φ) φ := by
  obtain ⟨hf1, _, _⟩ := hfits
  have hmw : (G₀.adjust Φ).maxWeight ≤ G₀.maxWeight + 3 * G₀.n * B₀ :=
    adjust_maxWeight_le hG₀.1 hΦ
  have hW_le : B / 3 + 1 ≤ B₀ := by omega
  have h1 : 3 * G₀.n * B₀ + 2 * (G₀.n * (B / 3 + 1)) ≤ 6 * (G₀.n + 1) * B₀ := by nlinarith
  intro e he
  have hvalid := (hG₀.adjust Φ).1 e he
  have hew := abs_le_maxWeight he
  have hfu := hφ e.1 hvalid.1
  have hfv := hφ e.2.1 hvalid.2
  have hb1 : (e.2.2 + φ e.1).natAbs ≤ G₀.maxWeight + 3 * G₀.n * B₀ + G₀.n * (B / 3 + 1) := by omega
  have hb2 : (e.2.2 + φ e.1 - φ e.2.1).natAbs ≤
      G₀.maxWeight + 3 * G₀.n * B₀ + 2 * (G₀.n * (B / 3 + 1)) := by omega
  exact ⟨encInt_lt_of_natAbs_lt (by omega), encInt_lt_of_natAbs_lt (by omega)⟩

private theorem scalingPotFits_to_loopFits {G : Graph} {w : ℕ} (hfits : ScalingPotFits G w) :
    ScalingLoopFits (scaleWeights G (4 * G.n)) (4 * G.n * minNegWeight G) w := by
  obtain ⟨hf1, hf2, hmn⟩ := hfits
  have hmw : (scaleWeights G (4 * G.n)).maxWeight ≤ 4 * G.n * G.maxWeight :=
    scaleWeights_maxWeight_le G (4 * G.n)
  have hwn : minNegWeight G ≤ G.maxWeight := minNegWeight_le_maxWeight G
  have h1 : 6 * (G.n + 1) * (4 * G.n * minNegWeight G) ≤ 24 * (G.n + 1) ^ 2 * G.maxWeight := by
    have hle1 : G.n * minNegWeight G ≤ (G.n + 1) * G.maxWeight :=
      Nat.mul_le_mul (Nat.le_succ _) hwn
    calc 6 * (G.n + 1) * (4 * G.n * minNegWeight G)
        = 24 * (G.n + 1) * (G.n * minNegWeight G) := by ring
      _ ≤ 24 * (G.n + 1) * ((G.n + 1) * G.maxWeight) := Nat.mul_le_mul_left _ hle1
      _ = 24 * (G.n + 1) ^ 2 * G.maxWeight := by ring
  refine ⟨?_, hf2, ?_⟩
  · change 2 * ((G.n + 1) ^ 2 + (scaleWeights G (4 * G.n)).maxWeight +
      6 * (G.n + 1) * (4 * G.n * minNegWeight G) + 6) < 2 ^ w
    omega
  · change (scaleWeights G (4 * G.n)).m + G.n < 2 ^ w
    simp [scaleWeights, Graph.m]; exact hmn

private theorem scalingPosGraph_maxWeight_le {G : Graph} (hG : EdgesValid G) {Φ : ℕ → ℤ}
    (hΦ : ∀ v < G.n, -((12 * G.n ^ 2 * minNegWeight G : ℕ) : ℤ) ≤ Φ v ∧ Φ v ≤ 0) :
    (scalingPosGraph G Φ).maxWeight ≤ 16 * (G.n + 1) ^ 2 * (G.maxWeight + 1) := by
  have hG0_ev : EdgesValid (scaleWeights G (4 * G.n)) := by
    intro e he; simp only [scaleWeights, List.mem_map] at he
    obtain ⟨e', he', rfl⟩ := he; exact hG e' he'
  have hmw0 : (scaleWeights G (4 * G.n)).maxWeight ≤ 4 * G.n * G.maxWeight :=
    scaleWeights_maxWeight_le G (4 * G.n)
  have hmw1 : ((scaleWeights G (4 * G.n)).adjust Φ).maxWeight ≤
      (scaleWeights G (4 * G.n)).maxWeight + 12 * G.n ^ 2 * minNegWeight G :=
    adjust_maxWeight_le hG0_ev hΦ
  have hmw2 : (scalingPosGraph G Φ).maxWeight ≤
      ((scaleWeights G (4 * G.n)).adjust Φ).maxWeight := by
    refine Graph.maxWeight_le fun e he => ?_
    simp only [scalingPosGraph, Graph.posPart, List.mem_map] at he
    obtain ⟨e', he', rfl⟩ := he
    have := Graph.natAbs_le_maxWeight he'
    dsimp only; omega
  have hwn : minNegWeight G ≤ G.maxWeight := minNegWeight_le_maxWeight G
  have hsum : 4 * G.n * G.maxWeight + 12 * G.n ^ 2 * minNegWeight G ≤
      16 * (G.n + 1) ^ 2 * (G.maxWeight + 1) := by nlinarith
  omega

private theorem cs_cost_le_csStepCost {C_rs : ℕ}
    {G : Graph} (hG : G.IsValid) {W : ℕ} (hW : 0 < W)
    (hlow : ∀ e ∈ G.edges, -(3 * (W : ℤ)) < e.2.2) :
    C_rs * restrictedSSSPCost (trimHeavyEdges (buildScaleGraph G W)) +
      600 * G.m + 1450 * G.n + 2000 ≤ csStepCost C_rs G.n G.m := by
  have hc1 := restrictedSSSPCost_scaleCall_le hG hW hlow
  unfold csStepCost
  have hmul1 : C_rs * restrictedSSSPCost (trimHeavyEdges (buildScaleGraph G W)) ≤
      C_rs * rsCallCostBound G.n G.m := Nat.mul_le_mul_left C_rs hc1
  omega

private theorem scalingLoop_vadd_encInt_lt {G₀ : Graph} {B₀ w : ℕ} {Φ' : ℕ → ℤ}
    (hΦ' : ∀ v < G₀.n, -((3 * G₀.n * B₀ : ℕ) : ℤ) ≤ Φ' v ∧ Φ' v ≤ 0)
    (hfits : ScalingLoopFits G₀ B₀ w) :
    ∀ v < G₀.n, encInt (Φ' v) < 2 ^ w := by
  intro v hv
  have hb := hΦ' v hv
  have h1 : 3 * G₀.n * B₀ ≤ 6 * (G₀.n + 1) * B₀ := by nlinarith
  have := hfits.1
  exact encInt_lt_of_natAbs_lt (by omega)

private theorem treeDist_maxWeight_encInt_lt {G : Graph} {s w : ℕ} (hs : s < G.n)
    (hfits : ScalingPotFits G w) (par : ℕ → ℕ)
    {v : ℕ} {d : ℤ} (hd : treeDist G s par v = some d) :
    encInt d < 2 ^ w := by
  have hge := treeDist_ge_of_edges_ge hs par
    (B := -(G.maxWeight : ℤ)) (fun e he => (abs_le_maxWeight he).1) (by omega) hd
  have hle := treeDist_le_of_edges_le hs par
    (B := (G.maxWeight : ℤ)) (fun e he => (abs_le_maxWeight he).2) (by omega) hd
  have hle_n : ((G.n - 1 : ℕ) : ℤ) ≤ (G.n : ℤ) := by omega
  have hbound : -(((G.n * G.maxWeight : ℕ) : ℤ)) ≤ d ∧ d ≤ (((G.n * G.maxWeight : ℕ) : ℤ)) := by
    push_cast; constructor <;> nlinarith
  have h1 : G.n * G.maxWeight ≤ 4 * G.n * G.maxWeight := by nlinarith
  have := hfits.1
  exact encInt_lt_of_natAbs_lt (by omega)

private theorem go_flag_bits (fuel B : ℕ) :
    (if 0 < fuel then 1 else 0) * (if 3 < B then 1 else 0) = 0 ∨
    (if 0 < fuel then 1 else 0) * (if 3 < B then 1 else 0) = 1 := by
  split_ifs <;> simp

private theorem go_flag_iff {ok fuel B : ℕ} (hok : ok = 1) :
    (if 0 < fuel then 1 else 0) * (if 3 < B then 1 else 0) = 1 ↔
    (ok = 1 ∧ 0 < fuel ∧ 3 < B) := by
  subst hok; split_ifs <;> simp_all

private theorem free_split_of_le' (a k r : ℕ) (hk : k ≤ r) :
    Assn.free a r = Assn.free a k * Assn.free (a + k) (r - k) := by
  unfold Assn.free
  have heq : r = k + (r - k) := by omega
  conv_lhs => rw [heq]
  exact list_replicate_split a k (r - k)

/-! ## Procedure 1a: `scalingStepProg` -/

/-- One iteration of the deterministic scaling loop: calls `checkedScaleProg` with `W = curB / 3 + 1`
and, if `ok = 1`, adjusts `curWt` into `nextWt` and adds `stepPhi` to `curPhi` into `nextPhi`.
Returns the new heap pointer. -/
wram_def scalingStepProg (csP adjP vaddP : ℕ)
    (o, b, n, m, curWt, curPhi, curB, nextWt, nextPhi, okOut, h) {
  W := curB / 3 + 1
  stepPhi := h
  h := h + n
  h := csP(o, b, curWt, n, m, W, stepPhi, okOut, h)
  ok := mem[okOut]
  if ok == 1 {
    x := adjP(o, b, curWt, stepPhi, nextWt, n)
    x := vaddP(curPhi, stepPhi, nextPhi, n)
  }
  return h
}

def scalingStepSpec (w S E : ℕ) : Spec (Graph × ℕ × ℕ × (ℕ → ℤ)) where
  pre := fun (G₀, B₀, curB, Φ) args => ⨆ (o : ℕ) (b : ℕ) (curWt : ℕ) (curPhi : ℕ)
      (nextWt : ℕ) (nextPhi : ℕ) (okOut : ℕ) (oldOk : ℕ) (h : ℕ),
    ⌜args = [o, b, G₀.n, G₀.m, curWt, curPhi, curB, nextWt, nextPhi, okOut, h] ∧
      G₀.IsValid ∧ 3 < curB ∧ curB ≤ B₀ ∧
      (∀ e ∈ (G₀.adjust Φ).edges, -(curB : ℤ) ≤ e.2.2) ∧
      (∀ v < G₀.n, -((3 * G₀.n * B₀ - 3 * G₀.n * curB : ℕ) : ℤ) ≤ Φ v ∧ Φ v ≤ 0) ∧
      ScalingLoopFits G₀ B₀ w ∧
      h + G₀.n + csStepSpace S E G₀.n G₀.m < 2 ^ w⌝ *
      wadj o b curWt (G₀.adjust Φ) * Assn.list curPhi (encPhi G₀.n Φ) *
      Assn.list nextWt (List.replicate G₀.m 0) * Assn.list nextPhi (List.replicate G₀.n 0) *
      (okOut ↦ oldOk) * Assn.free h (2 ^ w - h)
  post := fun (G₀, B₀, curB, Φ) args hEnd => ⨆ (o : ℕ) (b : ℕ) (curWt : ℕ) (curPhi : ℕ)
      (nextWt : ℕ) (nextPhi : ℕ) (okOut : ℕ) (h : ℕ) (ok : ℕ) (wtOut : List ℕ) (phiOut : List ℕ),
    ⌜args = [o, b, G₀.n, G₀.m, curWt, curPhi, curB, nextWt, nextPhi, okOut, h] ∧
      (ok = 0 ∨ ok = 1) ∧ h ≤ hEnd ∧ hEnd ≤ h + G₀.n + csStepSpace S E G₀.n G₀.m ∧
      (ok = 1 → ∃ φ : ℕ → ℤ,
        wtOut = wTargets (G₀.adjust (fun v => Φ v + φ v)) ∧
        phiOut = encPhi G₀.n (fun v => Φ v + φ v) ∧
        (∀ e ∈ (G₀.adjust (fun v => Φ v + φ v)).edges,
          -((2 * (curB / 3) + 1 : ℕ) : ℤ) ≤ e.2.2) ∧
        (∀ v < G₀.n,
          -((3 * G₀.n * B₀ - 3 * G₀.n * (2 * (curB / 3) + 1) : ℕ) : ℤ) ≤ Φ v + φ v ∧
          Φ v + φ v ≤ 0)) ∧
      (ok = 0 → HasNegCycle G₀)⌝ *
      wadj o b curWt (G₀.adjust Φ) * Assn.list curPhi (encPhi G₀.n Φ) *
      Assn.list nextWt wtOut * Assn.list nextPhi phiOut *
      (okOut ↦ ok) * Assn.gc * Assn.free hEnd (2 ^ w - hEnd)

theorem scalingStep_meets {w : ℕ} {p : Program} {f csP adjP vaddP : ℕ}
    {space : ℕ → ℕ → ℕ} {C_rs S E : ℕ}
    (hsp : PolySpaceBounded space S E)
    (hp : p.procs[f]? = some (scalingStepProg csP adjP vaddP))
    (hcs : Meets w p csP ((checkedScaleSpec w space).withCost fun x _ =>
      let H_trim := trimHeavyEdges (buildScaleGraph x.1 x.2)
      C_rs * restrictedSSSPCost H_trim +
        600 * x.1.m + 1450 * x.1.n + 2000))
    (hadj : Meets w p adjP ((graphAdjustSpec w).withCost fun x _ => 135 * x.1.m + 60 * x.1.n + 30))
    (hvadd : Meets w p vaddP ((vecAddZSpec w).withCost fun x _ => 80 * x.1 + 20)) :
    Meets w p f ((scalingStepSpec w S E).withCost fun x _ =>
      csStepCost C_rs x.1.n x.1.m + 150 * x.1.m + 180 * x.1.n + 120) := by
  sep_enter ⟨G₀, B₀, curB, Φ⟩ with hG₀ hB_gt hB_le hGc_low hΦ_bound hfits hmem
  set G_cur := G₀.adjust Φ
  have hGc_val : G_cur.IsValid := hG₀.adjust Φ
  have hGc_n : G_cur.n = G₀.n := rfl
  have hGc_m : G_cur.m = G₀.m := by simp [G_cur, Graph.adjust, Graph.m]
  have hΦ_abs : ∀ v < G₀.n, -((3 * G₀.n * B₀ : ℕ) : ℤ) ≤ Φ v ∧ Φ v ≤ 0 := fun v hv =>
    ⟨by have := (hΦ_bound v hv).1; omega, (hΦ_bound v hv).2⟩
  set W := curB / 3 + 1
  have hW_pos : 0 < W := by omega
  have hGc_low3 : ∀ e ∈ G_cur.edges, -(3 * (W : ℤ)) < e.2.2 := fun e he => by
    have := hGc_low e he; omega
  have hcs_fits : CheckedScaleFits G_cur W w :=
    scalingLoop_step_fits hG₀ hB_gt hB_le hΦ_abs hfits
  have hcs_sp :
      h + G₀.n + checkedScaleSpace space G_cur.n G_cur.m
        (trimHeavyEdges (buildScaleGraph G_cur W)).m < 2 ^ w := by
    have := checkedScaleSpace_le_csStepSpace hsp hGc_val hW_pos hGc_low3
    rw [hGc_n, hGc_m] at this ⊢; omega
  have hcs_cost_le :
      C_rs * restrictedSSSPCost (trimHeavyEdges (buildScaleGraph G_cur W)) +
        600 * G_cur.m + 1450 * G_cur.n + 2000 ≤ csStepCost C_rs G₀.n G₀.m := by
    have h1 := cs_cost_le_csStepCost (C_rs := C_rs) hGc_val hW_pos hGc_low3
    rwa [← hGc_n, ← hGc_m]
  sep_apply free_split_of_le' h G₀.n (2 ^ w - h) (by omega)
  sep_apply (show Assn.free h G₀.n = Assn.list h (List.replicate G₀.n 0) from rfl)
  have hfree_after_n :
      Assn.free (h + G₀.n) (2 ^ w - h - G₀.n) = Assn.free (h + G₀.n) (2 ^ w - (h + G₀.n)) := by
    congr 1; omega
  sep_apply hfree_after_n
  sep_step; sep_step; sep_step
  sep_step from (G_cur, W)
  sep_step
  have hcs_end_le : h_2 ≤ h + G₀.n + csStepSpace S E G₀.n G₀.m := by
    have := checkedScaleSpace_le_csStepSpace hsp hGc_val hW_pos hGc_low3
    rw [hGc_n, hGc_m] at this
    rw [hh_2, hh_1, hGc_n, hGc_m]; omega
  sep_step
  · -- ok == 1
    obtain ⟨φ, hφ_enc, hφ_edges, hφ_bnd⟩ := (‹ok = 1 → _›) hcond
    have hadj_fits : AdjustFits w G_cur φ :=
      scalingLoop_adjustFits hG₀ hB_gt hB_le hΦ_abs hφ_bnd hfits
    have hΦ_next :
        (∀ v < G₀.n,
          -((3 * G₀.n * B₀ - 3 * G₀.n * (2 * (curB / 3) + 1) : ℕ) : ℤ) ≤ Φ v + φ v ∧
          Φ v + φ v ≤ 0) ∧
        (∀ v < G₀.n, -((3 * G₀.n * B₀ : ℕ) : ℤ) ≤ Φ v + φ v ∧ Φ v + φ v ≤ 0) := by
      have htel : W + 3 * (2 * (curB / 3) + 1) ≤ 3 * curB := by omega
      have hB'_le : 2 * (curB / 3) + 1 ≤ B₀ := by omega
      have hle1 : 3 * G₀.n * curB ≤ 3 * G₀.n * B₀ := Nat.mul_le_mul_left (3 * G₀.n) hB_le
      have hle2 : 3 * G₀.n * (2 * (curB / 3) + 1) ≤ 3 * G₀.n * B₀ :=
        Nat.mul_le_mul_left (3 * G₀.n) hB'_le
      have hmul : G₀.n * W + 3 * G₀.n * (2 * (curB / 3) + 1) ≤ 3 * G₀.n * curB := by
        have := Nat.mul_le_mul_left G₀.n htel
        nlinarith
      have h1 : ∀ v < G₀.n,
          -((3 * G₀.n * B₀ - 3 * G₀.n * (2 * (curB / 3) + 1) : ℕ) : ℤ) ≤ Φ v + φ v ∧
          Φ v + φ v ≤ 0 := fun v hv => by
        obtain ⟨a1, a2⟩ := hΦ_bound v hv
        obtain ⟨b1, b2⟩ := hφ_bnd v hv
        rw [hGc_n] at b1
        exact ⟨by omega, by omega⟩
      exact ⟨h1, fun v hv => ⟨by have := (h1 v hv).1; omega, (h1 v hv).2⟩⟩
    have hvadd_fits : ∀ v < G₀.n, encInt (Φ v + φ v) < 2 ^ w :=
      scalingLoop_vadd_encInt_lt hΦ_next.2 hfits
    have hGc_ev : EdgesValid G_cur := hGc_val.1
    have hadj_comp : G_cur.adjust φ = G₀.adjust (fun v => Φ v + φ v) :=
      Graph.adjust_adjust G₀ Φ φ
    have hlow_next : ∀ e ∈ (G₀.adjust (fun v => Φ v + φ v)).edges,
        -((2 * (curB / 3) + 1 : ℕ) : ℤ) ≤ e.2.2 := by
      rw [← hadj_comp]
      intro e he
      have := hφ_edges e he
      omega
    rw [hφ_enc]
    sep_step
    sep_step from (G_cur, φ)
    sep_step from (G₀.n, Φ, φ)
    rw [hadj_comp]
    sep_run
    · exact fun _ => ⟨φ, rfl, rfl, hlow_next, hΦ_next.1⟩
  · -- ok == 0
    have hok0 : ok = 0 := by
      rcases (‹ok = 0 ∨ ok = 1›) with h0 | h1
      · exact h0
      · exact absurd h1 hcond
    have hneg₀ : HasNegCycle G₀ := (hasNegCycle_adjust_iff G₀ Φ).mp ((‹ok = 0 → _›) hok0)
    sep_run

/-! ## Procedure 1b: `scalingLoopProg` -/

/-- Iterative deterministic scaling loop: drives all edge weights of `G` from `≥ -B` up to `≥ -3`
in at most `fuel` calls to `scalingStepProg`, writing `ok ∈ {0, 1}` to `okOut` and (when
`ok = 1`) the accumulated potential `encPhi G.n Φ` to `phiOut`. Returns the new heap pointer. -/
wram_def scalingLoopProg (copyP stepP : ℕ) (o, b, wt, n, m, B, fuel, phiOut, okOut, h) {
  mem[okOut] := 1
  curWt := h
  curPhi := h + m
  h := h + m + n
  x := copyP(wt, curWt, m)
  curB := B
  curFuel := fuel
  go := (0 < curFuel) * (3 < curB)
  while go {
    nextWt := h
    nextPhi := h + m
    h := h + m + n
    h := stepP(o, b, n, m, curWt, curPhi, curB, nextWt, nextPhi, okOut, h)
    ok := mem[okOut]
    curFuel := curFuel - 1
    if ok == 1 {
      curWt := nextWt
      curPhi := nextPhi
      curB := 2 * (curB / 3) + 1
      go := (0 < curFuel) * (3 < curB)
    } else {
      go := 0
    }
  }
  ok := mem[okOut]
  if ok == 1 {
    x := copyP(curPhi, phiOut, n)
  }
  return h
}

/-- Loop invariant for `scalingLoopProg`. -/
structure ScalingLoopInv (G₀ : Graph) (B₀ fuel₀ S E h₀ w : ℕ)
    (curWt curPhi curB curFuel go ok h : ℕ) (Φ : ℕ → ℤ) : Prop where
  hok : ok = 0 ∨ ok = 1
  hgo : go = 0 ∨ go = 1
  hfuel_le : curFuel ≤ fuel₀
  hB_le : curB ≤ B₀
  hpow : ok = 1 → 2 ^ curFuel * (curB - 3) < 3 ^ curFuel
  hlow : ok = 1 → ∀ e ∈ (G₀.adjust Φ).edges, -(curB : ℤ) ≤ e.2.2
  hΦ : ok = 1 → ∀ v < G₀.n,
    -((3 * G₀.n * B₀ - 3 * G₀.n * curB : ℕ) : ℤ) ≤ Φ v ∧ Φ v ≤ 0
  hgo_iff : go = 1 ↔ (ok = 1 ∧ 0 < curFuel ∧ 3 < curB)
  hneg : ok = 0 → HasNegCycle G₀
  hh_le : h + curFuel * scalingIterSpace S E G₀.n G₀.m ≤
    h₀ + scalingLoopSpace S E G₀.n G₀.m fuel₀
  hh_lt : h < 2 ^ w

def scalingLoopSpec (w S E : ℕ) : Spec (Graph × ℕ × ℕ) where
  pre := fun (G, B, fuel) args => ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (phiOut : ℕ) (okOut : ℕ)
      (oldOk : ℕ) (h : ℕ),
    ⌜args = [o, b, wt, G.n, G.m, B, fuel, phiOut, okOut, h] ∧
      G.IsValid ∧ (∀ e ∈ G.edges, -(B : ℤ) ≤ e.2.2) ∧
      2 ^ fuel * (B - 3) < 3 ^ fuel ∧
      ScalingLoopFits G B w ∧
      h + scalingLoopSpace S E G.n G.m fuel < 2 ^ w⌝ *
      wadj o b wt G * Assn.list phiOut (List.replicate G.n 0) * (okOut ↦ oldOk) *
      Assn.free h (2 ^ w - h)
  post := fun (G, B, fuel) args hEnd => ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (phiOut : ℕ) (okOut : ℕ)
      (ok : ℕ) (phiWords : List ℕ) (h : ℕ),
    ⌜args = [o, b, wt, G.n, G.m, B, fuel, phiOut, okOut, h] ∧
      hEnd ≤ h + scalingLoopSpace S E G.n G.m fuel ∧
      (ok = 0 ∨ ok = 1) ∧ phiWords.length = G.n ∧
      (ok = 1 → ∃ Φ : ℕ → ℤ, phiWords = encPhi G.n Φ ∧
        (∀ e ∈ (G.adjust Φ).edges, (-3 : ℤ) ≤ e.2.2) ∧
        (∀ v < G.n, -((3 * G.n * B : ℕ) : ℤ) ≤ Φ v ∧ Φ v ≤ 0)) ∧
      (ok = 0 → HasNegCycle G)⌝ *
      wadj o b wt G * Assn.list phiOut phiWords * (okOut ↦ ok) *
      Assn.gc * Assn.free hEnd (2 ^ w - hEnd)

theorem scalingLoop_meets {w : ℕ} {p : Program} {f copyP stepP : ℕ}
    {C_rs S E : ℕ}
    (hp : p.procs[f]? = some (scalingLoopProg copyP stepP))
    (hcopy : Meets w p copyP ((copySpec w).withCost fun x _ => 17 * x.1.length + 10))
    (hstep : Meets w p stepP ((scalingStepSpec w S E).withCost fun x _ =>
      csStepCost C_rs x.1.n x.1.m + 150 * x.1.m + 180 * x.1.n + 120)) :
    Meets w p f ((scalingLoopSpec w S E).withCost fun x _ =>
      scalingLoopCost C_rs x.1.n x.1.m x.2.2) := by
  sep_enter ⟨G₀, B₀, fuel₀⟩ with hG₀ hlow₀ hpow₀ hfits hmem
  have hw4 : 4 < 2 ^ w := by have := hfits.1; omega
  have hB0_lt : B₀ < 2 ^ w := by
    have := hfits.1
    have : B₀ ≤ 6 * (G₀.n + 1) * B₀ := by nlinarith
    omega
  have hmem_raw : h + G₀.m + G₀.n + fuel₀ * scalingIterSpace S E G₀.n G₀.m < 2 ^ w := by
    unfold scalingLoopSpace at hmem; omega
  have hwadj₀ : wadj o b wt G₀ =
      Assn.list o (offsets G₀.n (outAdj G₀)) * Assn.list b (targets G₀.n (outAdj G₀)) *
        Assn.list wt (wTargets G₀) := rfl
  sep_apply hwadj₀
  sep_apply free_split_of_le' h (G₀.m + G₀.n) (2 ^ w - h) (by omega)
  have hsp_mn : Assn.free h (G₀.m + G₀.n) =
      Assn.list h (List.replicate G₀.m 0) * Assn.list (h + G₀.m) (List.replicate G₀.n 0) :=
    list_replicate_split h G₀.m G₀.n
  sep_apply hsp_mn
  sep_step; sep_step; sep_step; sep_step
  have hwt_len : (wTargets G₀).length = G₀.m := length_wTargets_eq hG₀.1
  sep_step from (wTargets G₀, List.replicate G₀.m 0)
  have hgo0_lt : (if 0 < fuel₀ then 1 else 0) * (if 3 < B₀ then 1 else 0) < 2 ^ w := by
    split_ifs <;> omega
  sep_step; sep_step; sep_step
  have hphi0 : List.replicate G₀.n 0 = encPhi G₀.n (fun _ => 0) := by
    simp [encPhi, List.map_const']
  have hG0_adj0 : G₀.adjust (fun _ => 0) = G₀ := by
    cases G₀ with | mk n edges =>
      simp only [Graph.adjust, Graph.mk.injEq, true_and]
      induction edges with | nil => rfl | cons e es ih => simp
  have hwt0 : wTargets G₀ = wTargets (G₀.adjust fun _ => 0) := by rw [hG0_adj0]
  have hfree0 : Assn.free (h + (G₀.m + G₀.n)) (2 ^ w - h - (G₀.m + G₀.n)) =
      Assn.free (h + G₀.m + G₀.n) (2 ^ w - (h + G₀.m + G₀.n)) := by
    congr 1 <;> omega
  sep_apply hfree0
  rw [hphi0, hwt0]
  sep_apply (show (okOut ↦ 1) ≤ (okOut ↦ 1) * Assn.gc from Assn.le_mul_gc _)
  sep_while
    (fun (t : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × (ℕ → ℤ)) =>
      let hCur := t.1
      let curWt := t.2.1
      let curPhi := t.2.2.1
      let xv := t.2.2.2.1
      let curB := t.2.2.2.2.1
      let curFuel := t.2.2.2.2.2.1
      let go := t.2.2.2.2.2.2.1
      let nextWt := t.2.2.2.2.2.2.2.1
      let nextPhi := t.2.2.2.2.2.2.2.2.1
      let okR := t.2.2.2.2.2.2.2.2.2.1
      let okVal := t.2.2.2.2.2.2.2.2.2.2.1
      let Φ := t.2.2.2.2.2.2.2.2.2.2.2
      (⟨[o, b, wt, G₀.n, G₀.m, B₀, fuel₀, phiOut, okOut, hCur, curWt, curPhi, xv,
          curB, curFuel, go, nextWt, nextPhi, okR],
        ScalingLoopInv G₀ B₀ fuel₀ S E h w curWt curPhi curB curFuel go okVal hCur Φ,
        (curFuel * scalingIterCost C_rs G₀.n G₀.m + 25 * G₀.n + 35 : ℕ),
        [Assn.list o (offsets G₀.n (outAdj G₀)),
         Assn.list b (targets G₀.n (outAdj G₀)),
         Assn.list wt (wTargets G₀),
         Assn.list phiOut (List.replicate G₀.n 0),
         (okOut ↦ okVal),
         Assn.list curWt (wTargets (G₀.adjust Φ)),
         Assn.list curPhi (encPhi G₀.n Φ),
         Assn.gc,
         Assn.free hCur (2 ^ w - hCur)]⟩ : SInv))
    (fun t => t.2.2.2.2.2.1 + t.2.2.2.2.2.2.1)
    from (h + G₀.m + G₀.n, h, h + G₀.m, 0, B₀, fuel₀,
      (if 0 < fuel₀ then 1 else 0) * (if 3 < B₀ then 1 else 0),
      0, 0, 0, 1, fun _ => 0)
    with ⟨hCur, curWt, curPhi, xv, curB, curFuel, go, nextWt, nextPhi, okR, okVal, Φ⟩
  · -- while body: go ≠ 0 → go = 1
    have hgo1 : go = 1 := by
      rcases hinv.hgo with h0 | h1
      · omega
      · exact h1
    obtain ⟨hok1, hfuel_pos, hB_gt⟩ := hinv.hgo_iff.mp hgo1
    have hfuel_pred : curFuel = (curFuel - 1) + 1 := by omega
    have hiter_sp : hCur + scalingIterSpace S E G₀.n G₀.m < 2 ^ w := by
      have h1 : 1 * scalingIterSpace S E G₀.n G₀.m ≤
          curFuel * scalingIterSpace S E G₀.n G₀.m :=
        Nat.mul_le_mul_right _ hfuel_pos
      have := hinv.hh_le; omega
    have hmn_lt : hCur + G₀.m + G₀.n < 2 ^ w := by unfold scalingIterSpace at hiter_sp; omega
    sep_apply free_split_of_le' hCur (G₀.m + G₀.n) (2 ^ w - hCur) (by omega)
    have hsp_mn2 : Assn.free hCur (G₀.m + G₀.n) =
        Assn.list hCur (List.replicate G₀.m 0) *
          Assn.list (hCur + G₀.m) (List.replicate G₀.n 0) :=
      list_replicate_split hCur G₀.m G₀.n
    sep_apply hsp_mn2
    have hfree_step :
        Assn.free (hCur + (G₀.m + G₀.n)) (2 ^ w - hCur - (G₀.m + G₀.n)) =
          Assn.free (hCur + G₀.m + G₀.n) (2 ^ w - (hCur + G₀.m + G₀.n)) := by
      congr 1 <;> omega
    sep_apply hfree_step
    have hwadj_Gc :
        Assn.list o (offsets G₀.n (outAdj G₀)) * Assn.list b (targets G₀.n (outAdj G₀)) *
          Assn.list curWt (wTargets (G₀.adjust Φ)) = wadj o b curWt (G₀.adjust Φ) := by
      unfold wadj; rw [show (G₀.adjust Φ).n = G₀.n from rfl, outAdj_adjust]; rfl
    sep_apply hwadj_Gc
    have hstep_sp : hCur + G₀.m + G₀.n + G₀.n + csStepSpace S E G₀.n G₀.m < 2 ^ w := by
      unfold scalingIterSpace at hiter_sp; omega
    have hstep_low := hinv.hlow hok1
    have hstep_Φ := hinv.hΦ hok1
    have hstep_B_le := hinv.hB_le
    sep_step; sep_step; sep_step
    sep_step from (G₀, B₀, curB, Φ)
    sep_apply hwadj_Gc.symm
    sep_step; sep_step
    have hhh_next :
        h_3 + (curFuel - 1) * scalingIterSpace S E G₀.n G₀.m ≤
          h + scalingLoopSpace S E G₀.n G₀.m fuel₀ := by
      have h1 : curFuel * scalingIterSpace S E G₀.n G₀.m =
          (curFuel - 1) * scalingIterSpace S E G₀.n G₀.m +
            scalingIterSpace S E G₀.n G₀.m := by
        conv_lhs => rw [hfuel_pred]; rw [Nat.succ_mul]
      have h2 := hinv.hh_le
      rw [h1] at h2
      unfold scalingIterSpace at h2 ⊢
      omega
    have hcost_z : (curFuel : ℤ) * (scalingIterCost C_rs G₀.n G₀.m : ℤ) =
        ((curFuel - 1 : ℕ) : ℤ) * (scalingIterCost C_rs G₀.n G₀.m : ℤ) +
        ((csStepCost C_rs G₀.n G₀.m : ℤ) + 150 * G₀.m + 180 * G₀.n + 200) := by
      have h1 : curFuel * scalingIterCost C_rs G₀.n G₀.m =
          (curFuel - 1) * scalingIterCost C_rs G₀.n G₀.m +
          (csStepCost C_rs G₀.n G₀.m + 150 * G₀.m + 180 * G₀.n + 200) := by
        conv_lhs => rw [hfuel_pred]; rw [Nat.succ_mul]
        unfold scalingIterCost; rfl
      have h2 := congrArg (Nat.cast (R := ℤ)) h1
      push_cast at h2; exact h2
    sep_step
    · -- ok == 1
      obtain ⟨φ, hwt_out, hphi_out, hlow_next, hΦ_next⟩ := (‹ok = 1 → _›) hcond_1
      have hB'_le : 2 * (curB / 3) + 1 ≤ B₀ := by omega
      have hB'_lt : 2 * (curB / 3) + 1 < 2 ^ w := by omega
      have hpow_next : 2 ^ (curFuel - 1) * (2 * (curB / 3) + 1 - 3) < 3 ^ (curFuel - 1) := by
        have hshrink : 3 * (2 * (curB / 3) + 1 - 3) ≤ 2 * (curB - 3) := by omega
        have hpow_cur : 2 ^ ((curFuel - 1) + 1) * (curB - 3) < 3 ^ ((curFuel - 1) + 1) := by
          rw [← hfuel_pred]; exact hinv.hpow hok1
        have h1 : 3 * (2 ^ (curFuel - 1) * (2 * (curB / 3) + 1 - 3)) ≤
            2 ^ ((curFuel - 1) + 1) * (curB - 3) := by
          calc 3 * (2 ^ (curFuel - 1) * (2 * (curB / 3) + 1 - 3))
              = 2 ^ (curFuel - 1) * (3 * (2 * (curB / 3) + 1 - 3)) := by ring
            _ ≤ 2 ^ (curFuel - 1) * (2 * (curB - 3)) := Nat.mul_le_mul_left _ hshrink
            _ = 2 ^ ((curFuel - 1) + 1) * (curB - 3) := by rw [Nat.pow_succ]; ring
        have h2 : 3 ^ ((curFuel - 1) + 1) = 3 * 3 ^ (curFuel - 1) := by rw [Nat.pow_succ]; ring
        omega
      have hgo'_lt :
          (if 0 < curFuel - 1 then 1 else 0) * (if 3 < 2 * (curB / 3) + 1 then 1 else 0) < 2 ^ w := by
        split_ifs <;> omega
      rw [hwt_out, hphi_out]
      sep_step; sep_step; sep_step; sep_step
      · split_ifs <;> omega
      · rw [show curB_1 = 2 * (curB / 3) + 1 by omega]
        refine ⟨Or.inr hcond_1, go_flag_bits _ _, by have := hinv.hfuel_le; omega,
          hB'_le, fun _ => hpow_next, fun _ => hlow_next, fun _ => hΦ_next,
          go_flag_iff hcond_1, fun h0 => by omega, hhh_next, by omega⟩
    · -- ok == 0
      have hok0 : ok = 0 := by
        rcases (‹ok = 0 ∨ ok = 1›) with h0 | h1
        · exact h0
        · exact absurd h1 hcond_1
      have hneg₀ : HasNegCycle G₀ := (‹ok = 0 → _›) hok0
      sep_step
      · refine ⟨Or.inl hok0, Or.inl rfl, by have := hinv.hfuel_le; omega, hinv.hB_le,
          fun h1 => by omega, fun h1 => by omega, fun h1 => by omega,
          ⟨fun h => by omega, fun ⟨h1, _, _⟩ => by omega⟩, fun _ => hneg₀, hhh_next, by omega⟩
  · -- while exit: go = 0
    sep_step
    sep_step
    · -- okVal = 1: copy curPhi to phiOut
      have hnot_go : ¬ (okVal = 1 ∧ 0 < curFuel ∧ 3 < curB) := by
        intro h1; have := hinv.hgo_iff.mpr h1; omega
      have hB_le3 : curB ≤ 3 := by
        by_cases hf0 : curFuel = 0
        · have hp := hinv.hpow hcond
          rw [hf0] at hp; simp at hp; omega
        · omega
      have hlow3 : ∀ e ∈ (G₀.adjust Φ).edges, (-3 : ℤ) ≤ e.2.2 := fun e he => by
        have := hinv.hlow hcond e he; omega
      have hΦ_abs : ∀ v < G₀.n, -((3 * G₀.n * B₀ : ℕ) : ℤ) ≤ Φ v ∧ Φ v ≤ 0 := fun v hv => by
        have := hinv.hΦ hcond v hv
        exact ⟨by omega, this.2⟩
      sep_step from (encPhi G₀.n Φ, List.replicate G₀.n 0)
      sep_apply hwadj₀.symm
      sep_run
      · have := hinv.hh_le; omega
      · intro _; exact ⟨Φ, rfl, hlow3, hΦ_abs⟩
    · -- okVal = 0: HasNegCycle G₀
      have hok0 : okVal = 0 := by
        rcases hinv.hok with h0 | h1
        · exact h0
        · exact absurd h1 hcond
      have hneg₀ := hinv.hneg hok0
      sep_apply hwadj₀.symm
      sep_run
      · have := hinv.hh_le; omega
  · -- initial credits
    rw [← hwt0, hwt_len]
    unfold scalingLoopCost; push_cast; wr_omega
  · -- initial invariant
    refine ⟨Or.inr rfl, go_flag_bits _ _, le_rfl, le_rfl, fun _ => hpow₀, fun _ => ?_,
      fun _ v hv => ?_, go_flag_iff rfl, fun h0 => by omega, ?_, by omega⟩
    · rw [hG0_adj0]; exact hlow₀
    · simp
    · unfold scalingLoopSpace; omega

/-! ## Procedure 2: `scalingPotentialProg` -/

/-- Compute a scaling potential `Φ` for `scaleWeights G (4 * G.n)` (with all adjusted weights
`≥ -3`) or certify `HasNegCycle G`. Returns the new heap pointer. -/
wram_def scalingPotentialProg (minP mulP logP loopP : ℕ) (o, b, wt, n, m, phiOut, okOut, h) {
  Wneg := minP(wt, m)
  if Wneg == 0 {
    mem[okOut] := 1
    return h
  }
  scaleK := 4 * n
  wt0 := h
  h := h + m
  x := mulP(wt, wt0, m, scaleK)
  B0 := scaleK * Wneg
  lgB := logP(B0)
  fuel := 2 * (lgB + 1)
  h := loopP(o, b, wt0, n, m, B0, fuel, phiOut, okOut, h)
  return h
}

def scalingPotentialSpec (w S E : ℕ) : Spec Graph where
  pre G args := ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (phiOut : ℕ) (okOut : ℕ) (oldOk : ℕ) (h : ℕ),
    ⌜args = [o, b, wt, G.n, G.m, phiOut, okOut, h] ∧
      G.IsValid ∧ ScalingPotFits G w ∧
      h + scalingPotSpace S E G.n G.m (minNegWeight G) < 2 ^ w⌝ *
      wadj o b wt G * Assn.list phiOut (List.replicate G.n 0) * (okOut ↦ oldOk) *
      Assn.free h (2 ^ w - h)
  post G args hEnd := ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (phiOut : ℕ) (okOut : ℕ)
      (ok : ℕ) (phiWords : List ℕ) (h : ℕ),
    ⌜args = [o, b, wt, G.n, G.m, phiOut, okOut, h] ∧
      hEnd ≤ h + scalingPotSpace S E G.n G.m (minNegWeight G) ∧
      (ok = 0 ∨ ok = 1) ∧ phiWords.length = G.n ∧
      (ok = 1 → ∃ Φ : ℕ → ℤ, phiWords = encPhi G.n Φ ∧
        (∀ e ∈ ((scaleWeights G (4 * G.n)).adjust Φ).edges, (-3 : ℤ) ≤ e.2.2) ∧
        (∀ v < G.n, -((12 * G.n ^ 2 * minNegWeight G : ℕ) : ℤ) ≤ Φ v ∧ Φ v ≤ 0) ∧
        ¬ HasNegCycle G) ∧
      (ok = 0 → HasNegCycle G)⌝ *
      wadj o b wt G * Assn.list phiOut phiWords * (okOut ↦ ok) *
      Assn.gc * Assn.free hEnd (2 ^ w - hEnd)

theorem scalingPotential_meets {w : ℕ} {p : Program} {f minP mulP logP loopP : ℕ}
    {C_rs S E : ℕ}
    (hp : p.procs[f]? = some (scalingPotentialProg minP mulP logP loopP))
    (hmin : Meets w p minP ((graphMinNegWeightSpec w).withCost fun G _ => 55 * G.m + 20))
    (hmul : Meets w p mulP ((arrMulNatZSpec w).withCost fun x _ => 70 * x.1.length + 20))
    (hlog : Meets w p logP ((log2Spec w).withCost fun x _ => 12 * Nat.size x + 17))
    (hloop : Meets w p loopP ((scalingLoopSpec w S E).withCost fun x _ =>
      scalingLoopCost C_rs x.1.n x.1.m x.2.2)) :
    Meets w p f ((scalingPotentialSpec w S E).withCost fun G _ =>
      scalingPotCost C_rs G.n G.m (minNegWeight G)) := by
  sep_enter G with hG hfits hmem
  have hG_ev : EdgesValid G := hG.1
  have hw4 : 4 < 2 ^ w := by have := hfits.1; omega
  have hw2 : 2 < 2 ^ w := by omega
  have hwadj : wadj o b wt G =
      Assn.list o (offsets G.n (outAdj G)) * Assn.list b (targets G.n (outAdj G)) *
        Assn.list wt (wTargets G) := rfl
  sep_apply hwadj
  sep_step from G
  sep_step
  · -- Wneg == 0: G is nonnegative
    sep_step
    sep_apply hwadj.symm
    have hnonneg : ∀ e ∈ G.edges, (0 : ℤ) ≤ e.2.2 := fun e he => by
      have hge := neg_minNegWeight_le he
      rw [hcond] at hge; omega
    have hge3 : ∀ e ∈ ((scaleWeights G (4 * G.n)).adjust (fun _ => 0)).edges, (-3 : ℤ) ≤ e.2.2 := by
      intro e he
      simp only [Graph.adjust, scaleWeights, List.mem_map] at he
      obtain ⟨_, ⟨e', he', rfl⟩, rfl⟩ := he
      have := hnonneg e' he'
      dsimp only; nlinarith
    have hnoNeg : ¬ HasNegCycle G := scalingPotential_noNegCycle_of_ge3 hG hge3
    have hphi0 : List.replicate G.n 0 = encPhi G.n (fun _ => 0) := by
      simp [encPhi, List.map_const']
    sep_run
    · unfold scalingPotCost; push_cast; wr_omega
    · intro _
      exact ⟨fun _ => 0, hphi0, hge3, fun _ _ => ⟨Int.neg_nonpos_of_nonneg (Int.natCast_nonneg _), le_rfl⟩, hnoNeg⟩
  · -- Wneg ≠ 0: scale by 4 * n and call scalingLoopProg
    have hWneg_pos : 0 < minNegWeight G := by omega
    set zs := (List.range G.n).flatMap (outWts G)
    have hzs_len : zs.length = G.m := by
      have h1 : (zs.map encInt).length = G.m := length_wTargets_eq hG.1
      simpa using h1
    have hzs_fit : ∀ z ∈ zs, encInt (((4 * G.n : ℕ) : ℤ) * z) < 2 ^ w := by
      intro z hz
      obtain ⟨e, he, rfl⟩ := (flatMap_outWts_mem_iff hG.1).mp hz
      have habs : e.2.2.natAbs ≤ G.maxWeight := Graph.natAbs_le_maxWeight he
      have hnat : (((4 * G.n : ℕ) : ℤ) * e.2.2).natAbs ≤ 4 * G.n * G.maxWeight := by
        rw [Int.natAbs_mul, Int.natAbs_natCast]
        exact Nat.mul_le_mul_left _ habs
      have := hfits.1
      exact encInt_lt_of_natAbs_lt (by omega)
    have hmem_raw :
        h + G.m + scalingLoopSpace S E G.n G.m (scalingIterCount (4 * G.n * minNegWeight G)) <
          2 ^ w := by
      unfold scalingPotSpace at hmem; omega
    have h4n_lt : 4 * G.n < 2 ^ w := by
      have : 4 * G.n ≤ 2 * (G.n + 1) ^ 2 := by nlinarith
      have := hfits.1; omega
    have hB0_lt : 4 * G.n * minNegWeight G < 2 ^ w := by
      have hwn := minNegWeight_le_maxWeight G
      have h1 : 4 * G.n * minNegWeight G ≤ 4 * G.n * G.maxWeight := Nat.mul_le_mul_left _ hwn
      have := hfits.1; omega
    have hfuel_lt : 2 * (Nat.log 2 (4 * G.n * minNegWeight G) + 1) < 2 ^ w := by
      have hlg : Nat.log 2 (4 * G.n * minNegWeight G) ≤ 4 * G.n * minNegWeight G :=
        Nat.log_le_self 2 _
      have := hfits.1
      have hwn := minNegWeight_le_maxWeight G
      have h1 : 4 * G.n * minNegWeight G ≤ 4 * G.n * G.maxWeight := Nat.mul_le_mul_left _ hwn
      omega
    sep_apply free_split_of_le' h G.m (2 ^ w - h) (by omega)
    sep_apply (show Assn.free h G.m = Assn.list h (List.replicate G.m 0) from rfl)
    have hfree_m : Assn.free (h + G.m) (2 ^ w - h - G.m) = Assn.free (h + G.m) (2 ^ w - (h + G.m)) := by
      congr 1; omega
    sep_apply hfree_m
    sep_step; sep_step; sep_step; sep_step
    sep_step from (zs, 4 * G.n)
    set G₀ := scaleWeights G (4 * G.n)
    have hG₀_val : G₀.IsValid := scaleWeights_isValid hG (4 * G.n)
    have hG₀_n : G₀.n = G.n := rfl
    have hG₀_m : G₀.m = G.m := by simp [G₀, scaleWeights, Graph.m]
    have hG₀_low : ∀ e ∈ G₀.edges, -((4 * G.n * minNegWeight G : ℕ) : ℤ) ≤ e.2.2 := by
      intro e he
      simp only [G₀, scaleWeights, List.mem_map] at he
      obtain ⟨e', he', rfl⟩ := he
      have := neg_minNegWeight_le he'
      dsimp only; push_cast; nlinarith
    have hwadj_G₀ :
        Assn.list o (offsets G.n (outAdj G)) * Assn.list b (targets G.n (outAdj G)) *
          Assn.list h (zs.map fun z => encInt (((4 * G.n : ℕ) : ℤ) * z)) =
        wadj o b h G₀ := by
      rw [← wTargets_scaleWeights G (4 * G.n)]
      unfold wadj; rw [hG₀_n, outAdj_scaleWeights]; rfl
    sep_apply hwadj_G₀
    sep_step
    sep_step from (4 * G.n * minNegWeight G)
    sep_step
    have hpow_B0 := pow_scalingIterCount (4 * G.n * minNegWeight G)
    have hloop_fits := scalingPotFits_to_loopFits hfits
    have hh1_sp :
        h_1 + scalingLoopSpace S E G₀.n G₀.m (scalingIterCount (4 * G.n * minNegWeight G)) < 2 ^ w := by
      rw [hh_1, hG₀_n, hG₀_m]; exact hmem_raw
    have hfuel_eq : fuel = scalingIterCount (4 * G.n * minNegWeight G) := by
      rw [hfuel, hlgB]; rfl
    sep_step from (G₀, 4 * G.n * minNegWeight G, scalingIterCount (4 * G.n * minNegWeight G))
    sep_apply hwadj_G₀.symm
    sep_apply hwadj.symm
    sep_run
    · unfold scalingPotCost; rw [hG₀_n, hG₀_m]; push_cast; wr_omega
    · unfold scalingPotSpace; rw [hG₀_n, hG₀_m] at h_6; omega
    · intro hok1
      obtain ⟨Φ, hΦ_enc, hΦ_ge3, hΦ_bnd⟩ := h_9 hok1
      refine ⟨Φ, hΦ_enc, hΦ_ge3, fun v hv => ?_, scalingPotential_noNegCycle_of_ge3 hG hΦ_ge3⟩
      have hb := hΦ_bnd v hv
      have heq : 3 * G.n * (4 * G.n * minNegWeight G) = 12 * G.n ^ 2 * minNegWeight G := by ring
      rw [← heq]; exact hb
    · intro hok0
      have hneg0 : HasNegCycle G₀ := by tauto
      have hpos : 0 < 4 * G.n := by
        cases hgn : G.n with
        | zero =>
          exfalso
          obtain ⟨c, hc, _⟩ := hneg0
          cases c with
          | nil => exact absurd rfl hc.1
          | cons v _ =>
            have := hc.2.2.1 v (by simp)
            rw [hG₀_n, hgn] at this; omega
        | succ k => omega
      exact (hasNegCycle_scaleWeights_iff hG hpos).mp hneg0

/-! ## Procedure 3: `buildScalingPosGraph` and `scalingSSSPProg` -/

/-- Build `wadjNat o b wtPos (scalingPosGraph G Φ)` from `wadj o b wt G` and `encPhi G.n Φ`. -/
wram_def buildScalingPosGraph (mulP adjP posP : ℕ) (o, b, wt, phi, wtSc, wtAdj, wtPos, n, m) {
  scaleK := 4 * n
  x := mulP(wt, wtSc, m, scaleK)
  x := adjP(o, b, wtSc, phi, wtAdj, n)
  x := posP(wtAdj, wtPos, m)
  return 0
}

def buildScalingPosGraphSpec (w : ℕ) : Spec (Graph × (ℕ → ℤ)) where
  pre := fun (G, Φ) args => ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (phi : ℕ) (wtSc : ℕ)
      (wtAdj : ℕ) (wtPos : ℕ),
    ⌜args = [o, b, wt, phi, wtSc, wtAdj, wtPos, G.n, G.m] ∧
      G.IsValid ∧ ScalingPotFits G w ∧
      (∀ v < G.n, -((12 * G.n ^ 2 * minNegWeight G : ℕ) : ℤ) ≤ Φ v ∧ Φ v ≤ 0)⌝ *
      wadj o b wt G * Assn.list phi (encPhi G.n Φ) *
      Assn.list wtSc (List.replicate G.m 0) *
      Assn.list wtAdj (List.replicate G.m 0) *
      Assn.list wtPos (List.replicate G.m 0)
  post := fun (G, Φ) args v => ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (phi : ℕ) (wtSc : ℕ)
      (wtAdj : ℕ) (wtPos : ℕ),
    ⌜args = [o, b, wt, phi, wtSc, wtAdj, wtPos, G.n, G.m] ∧ v = 0⌝ *
      wadj o b wt G * Assn.list phi (encPhi G.n Φ) *
      Assn.list wtSc (wTargets (scaleWeights G (4 * G.n))) *
      Assn.list wtAdj (wTargets ((scaleWeights G (4 * G.n)).adjust Φ)) *
      Assn.list wtPos (wTargetsNat (scalingPosGraph G Φ))

theorem buildScalingPosGraph_meets {w : ℕ} {p : Program} {f mulP adjP posP : ℕ}
    (hp : p.procs[f]? = some (buildScalingPosGraph mulP adjP posP))
    (hmul : Meets w p mulP ((arrMulNatZSpec w).withCost fun x _ => 70 * x.1.length + 20))
    (hadj : Meets w p adjP ((graphAdjustSpec w).withCost fun x _ => 135 * x.1.m + 60 * x.1.n + 30))
    (hpos : Meets w p posP ((graphPosPartNatSpec w).withCost fun G _ => 40 * G.m + 15)) :
    Meets w p f ((buildScalingPosGraphSpec w).withCost fun x _ => 255 * x.1.m + 70 * x.1.n + 120) := by
  sep_enter ⟨G, Φ⟩ with hG hfits hΦ
  have hw4 : 4 < 2 ^ w := by have := hfits.1; omega
  have hw2 : 2 < 2 ^ w := by omega
  have h4n_lt : 4 * G.n < 2 ^ w := by
    have : 4 * G.n ≤ 2 * (G.n + 1) ^ 2 := by nlinarith
    have := hfits.1; omega
  set zs := (List.range G.n).flatMap (outWts G)
  have hzs_len : zs.length = G.m := by
    have h1 : (zs.map encInt).length = G.m := length_wTargets_eq hG.1
    simpa using h1
  have hzs_fit : ∀ z ∈ zs, encInt (((4 * G.n : ℕ) : ℤ) * z) < 2 ^ w := by
    intro z hz
    obtain ⟨e, he, rfl⟩ := (flatMap_outWts_mem_iff hG.1).mp hz
    have habs := Graph.natAbs_le_maxWeight he
    have hnat : (((4 * G.n : ℕ) : ℤ) * e.2.2).natAbs ≤ 4 * G.n * G.maxWeight := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]; exact Nat.mul_le_mul_left _ habs
    have := hfits.1
    exact encInt_lt_of_natAbs_lt (by omega)
  have hwadj : wadj o b wt G =
      Assn.list o (offsets G.n (outAdj G)) * Assn.list b (targets G.n (outAdj G)) *
        Assn.list wt (wTargets G) := rfl
  sep_apply hwadj
  sep_step
  sep_step from (zs, 4 * G.n)
  set G₀ := scaleWeights G (4 * G.n)
  have hG₀_val : G₀.IsValid := scaleWeights_isValid hG (4 * G.n)
  have hG₀_ev : EdgesValid G₀ := hG₀_val.1
  have hG₀_n : G₀.n = G.n := rfl
  have hG₀_m : G₀.m = G.m := by simp [G₀, scaleWeights, Graph.m]
  have hwtSc_eq : zs.map (fun z => encInt (((4 * G.n : ℕ) : ℤ) * z)) = wTargets G₀ :=
    (wTargets_scaleWeights G (4 * G.n)).symm
  have hwadj_G₀ :
      Assn.list o (offsets G.n (outAdj G)) * Assn.list b (targets G.n (outAdj G)) *
        Assn.list wtSc (zs.map fun z => encInt (((4 * G.n : ℕ) : ℤ) * z)) =
      wadj o b wtSc G₀ := by
    rw [hwtSc_eq]; unfold wadj; rw [hG₀_n, outAdj_scaleWeights]; rfl
  sep_apply hwadj_G₀
  have hadj_fits : AdjustFits w G₀ Φ := by
    have hmw0 : G₀.maxWeight ≤ 4 * G.n * G.maxWeight := scaleWeights_maxWeight_le G (4 * G.n)
    have hwn := minNegWeight_le_maxWeight G
    have h12 : 12 * G.n ^ 2 * minNegWeight G ≤ 12 * (G.n + 1) ^ 2 * G.maxWeight := by nlinarith
    have h24 : 2 * (12 * G.n ^ 2 * minNegWeight G) ≤ 24 * (G.n + 1) ^ 2 * G.maxWeight := by nlinarith
    have := hfits.1
    intro e he
    have hvalid := hG₀_val.1 e he
    have hew := abs_le_maxWeight he
    have hfu := hΦ e.1 hvalid.1
    have hfv := hΦ e.2.1 hvalid.2
    have hb1 : (e.2.2 + Φ e.1).natAbs ≤ 4 * G.n * G.maxWeight + 12 * G.n ^ 2 * minNegWeight G := by
      omega
    have hb2 : (e.2.2 + Φ e.1 - Φ e.2.1).natAbs ≤
        4 * G.n * G.maxWeight + 2 * (12 * G.n ^ 2 * minNegWeight G) := by omega
    exact ⟨encInt_lt_of_natAbs_lt (by omega), encInt_lt_of_natAbs_lt (by omega)⟩
  sep_step from (G₀, Φ)
  sep_apply hwadj_G₀.symm
  rw [hwtSc_eq]
  sep_apply hwadj.symm
  have hGadj_ev : EdgesValid (G₀.adjust Φ) := (hG₀_val.adjust Φ).1
  have hGadj_m : (G₀.adjust Φ).m = G.m := by simp [G₀, Graph.adjust, scaleWeights, Graph.m]
  sep_step from (G₀.adjust Φ)
  sep_run

/-- Full deterministic scaling SSSP ([BCF23, `alg:sssp`]):
runs `scalingPotentialProg`; if `ok = 1`, builds `G* = scalingPosGraph G Φ`, runs Dijkstra (`dijP`),
and computes exact distances `(reached, dists)` via `computeTreeDist`. Writes `ok ∈ {0, 1}` to
`okOut` and returns `hEnd` (when `ok = 1`, `reached` is at `hEnd - treeDistSpace n` and `dists` is
at `hEnd - treeDistSpace n + n`). -/
wram_def scalingSSSPProg (potP bpgP dijP tdP : ℕ) (o, b, wt, n, m, s, okOut, h) {
  phiOut := h
  h := h + n
  h := potP(o, b, wt, n, m, phiOut, okOut, h)
  ok := mem[okOut]
  if ok == 0 {
    return h
  }
  wtSc := h
  wtAdj := h + m
  wtPos := h + m + m
  hDij := h + m + m + m
  x := bpgP(o, b, wt, phiOut, wtSc, wtAdj, wtPos, n, m)
  hTD := dijP(o, b, wtPos, n, m, s, hDij)
  hEnd := tdP(o, b, wt, hDij + n, n, s, hTD)
  return hEnd
}

/-- `reached` and `dists` represent the exact SSSP distances `G.dist s` on `0, …, G.n - 1`. -/
def RepresentsExactDist (G : Graph) (s : ℕ) (reached dists : List ℕ) : Prop :=
  reached.length = G.n ∧ dists.length = G.n ∧
  ∀ v < G.n,
    (reached.getD v 0 = 0 ∧ G.dist s v = ⊤) ∨
    (reached.getD v 0 ≠ 0 ∧ ∃ d : ℤ, G.dist s v = ((d : ℝ) : EReal) ∧ dists.getD v 0 = encInt d)

private theorem representsExactDist_of_isSPT {G : Graph} {s : ℕ} (hs : s < G.n)
    {par : ℕ → ℕ} (hspt : G.IsSPT s par) {reached dists : List ℕ}
    (hrep : RepresentsDistOpt G.n (treeDist G s par) reached dists) :
    RepresentsExactDist G s reached dists := by
  refine ⟨hrep.1, hrep.2.1, fun v hv => ?_⟩
  have htd := treeDist_eq_dist_of_isSPT hs hspt hv
  have hrv := hrep.2.2 v hv
  cases hval : treeDist G s par v with
  | none =>
    rw [hval] at htd hrv
    exact Or.inl ⟨hrv, htd⟩
  | some d =>
    rw [hval] at htd hrv
    exact Or.inr ⟨hrv.1, d, htd, hrv.2⟩

def scalingSSSPSpec (w S E : ℕ) : Spec (Graph × ℕ) where
  pre := fun (G, s) args => ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (okOut : ℕ) (oldOk : ℕ) (h : ℕ),
    ⌜args = [o, b, wt, G.n, G.m, s, okOut, h] ∧
      G.IsValid ∧ s < G.n ∧ ScalingSSSPFits G w ∧
      h + scalingSSSPSpace S E G.n G.m (minNegWeight G) < 2 ^ w⌝ *
      wadj o b wt G * (okOut ↦ oldOk) * Assn.free h (2 ^ w - h)
  post := fun (G, s) args hEnd => ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (okOut : ℕ)
      (ok : ℕ) (h : ℕ) (reached : List ℕ) (dists : List ℕ),
    ⌜args = [o, b, wt, G.n, G.m, s, okOut, h] ∧
      hEnd ≤ h + scalingSSSPSpace S E G.n G.m (minNegWeight G) ∧
      (ok = 0 ∨ ok = 1) ∧
      (ok = 1 → treeDistSpace G.n ≤ hEnd ∧ RepresentsExactDist G s reached dists) ∧
      (ok = 0 → HasNegCycle G)⌝ *
      wadj o b wt G * (okOut ↦ ok) *
      Assn.list (hEnd - treeDistSpace G.n) reached *
      Assn.list (hEnd - treeDistSpace G.n + G.n) dists *
      Assn.gc * Assn.free hEnd (2 ^ w - hEnd)

theorem scalingSSSP_meets {w : ℕ} {p : Program} {f potP bpgP dijP tdP : ℕ}
    {C_rs C_dij S E : ℕ}
    (hp : p.procs[f]? = some (scalingSSSPProg potP bpgP dijP tdP))
    (hpot : Meets w p potP ((scalingPotentialSpec w S E).withCost fun G _ =>
      scalingPotCost C_rs G.n G.m (minNegWeight G)))
    (hbpg : Meets w p bpgP ((buildScalingPosGraphSpec w).withCost fun x _ =>
      255 * x.1.m + 70 * x.1.n + 120))
    (hdij : Meets w p dijP ((nonnegSSSPSpec w).withCost fun x _ =>
      C_dij * nonnegSSSPCost x.1))
    (htd : Meets w p tdP ((computeTreeDistSpec w).withCost fun x _ =>
      70 * x.1.m + 570 * x.1.n + 400)) :
    Meets w p f ((scalingSSSPSpec w S E).withCost fun x _ =>
      scalingSSSPCost C_rs C_dij x.1.n x.1.m (minNegWeight x.1)) := by
  sep_enter ⟨G, s⟩ with hG hs hfits hmem
  obtain ⟨hpotFits, hdijFits⟩ := hfits
  have hw4 : 4 < 2 ^ w := by have := hpotFits.1; omega
  have hw2 : 2 < 2 ^ w := by omega
  have hmem_raw :
      h + G.n + scalingPotSpace S E G.n G.m (minNegWeight G) + 3 * G.m +
        nonnegSSSPSpace G.n + treeDistSpace G.n < 2 ^ w := by
    unfold scalingSSSPSpace at hmem; omega
  sep_apply free_split_of_le' h G.n (2 ^ w - h) (by omega)
  sep_apply (show Assn.free h G.n = Assn.list h (List.replicate G.n 0) from rfl)
  have hfree_n : Assn.free (h + G.n) (2 ^ w - h - G.n) = Assn.free (h + G.n) (2 ^ w - (h + G.n)) := by
    congr 1; omega
  sep_apply hfree_n
  sep_step; sep_step
  -- Step 1: scalingPotentialProg
  sep_step from G
  sep_step
  sep_step
  · -- ok == 0: HasNegCycle G
    have hneg : HasNegCycle G := h_7 hcond
    sep_apply (show (okOut ↦ ok) = (okOut ↦ ok) *
        Assn.list (h_2 - treeDistSpace G.n) [] *
        Assn.list (h_2 - treeDistSpace G.n + G.n) [] by simp)
    sep_run
    · unfold scalingSSSPCost
      have hpos : (0 : ℤ) ≤ ↑(C_dij * ((G.n + G.m + 1) * lg G.n)) := Nat.cast_nonneg _
      push_cast at hpos ⊢; wr_omega
    · unfold scalingSSSPSpace; omega
  · -- ok == 1: run buildScalingPosGraph, Dijkstra, computeTreeDist
    have hok1 : ok = 1 := by
      rcases h_4 with h0 | h1
      · exact absurd h0 hcond
      · exact h1
    obtain ⟨Φ, hΦ_enc, hΦ_ge3, hΦ_bnd, _⟩ := h_6 hok1
    -- Split 3 * m + nonnegSSSPSpace n + treeDistSpace n from free
    have hrem_ge : 3 * G.m + nonnegSSSPSpace G.n + treeDistSpace G.n ≤ 2 ^ w - h_2 := by omega
    sep_apply free_split_of_le' h_2 (3 * G.m) (2 ^ w - h_2) (by omega)
    have hsp3m : Assn.free h_2 (3 * G.m) =
        Assn.list h_2 (List.replicate G.m 0) *
        Assn.list (h_2 + G.m) (List.replicate G.m 0) *
        Assn.list (h_2 + G.m + G.m) (List.replicate G.m 0) := by
      unfold Assn.free
      rw [show 3 * G.m = G.m + (G.m + G.m) by omega,
        list_replicate_split h_2 G.m (G.m + G.m),
        list_replicate_split (h_2 + G.m) G.m G.m, mul_assoc]
    sep_apply hsp3m
    sep_apply free_split_of_le' (h_2 + 3 * G.m) (nonnegSSSPSpace G.n)
      (2 ^ w - h_2 - 3 * G.m) (by omega)
    sep_step; sep_step; sep_step; sep_step; sep_step
    rw [hΦ_enc]
    -- Step 2: buildScalingPosGraph
    sep_step from (G, Φ)
    -- Construct wadjNat o b wtPos (scalingPosGraph G Φ)
    set Gstar := scalingPosGraph G Φ
    have hGs_n : Gstar.n = G.n := rfl
    have hGs_m : Gstar.m = G.m := by
      simp [Gstar, scalingPosGraph, Graph.posPart, Graph.adjust, scaleWeights, Graph.m]
    have hGs_val : Gstar.IsValid := ((scaleWeights_isValid hG (4 * G.n)).adjust Φ).posPart
    have hGs_nn : Gstar.IsNonneg := fun e he => by
      simp only [Gstar, scalingPosGraph, Graph.posPart, List.mem_map] at he
      rcases he with ⟨e', _, rfl⟩
      exact le_max_left 0 _
    have hGs_wf : WordFits nonnegSSSPFit Gstar w := by
      unfold WordFits
      rw [hGs_n]
      have hmw := scalingPosGraph_maxWeight_le hG.1 hΦ_bnd
      dsimp only [Gstar]
      calc (G.n + 2) ^ nonnegSSSPFit * ((scalingPosGraph G Φ).maxWeight + 2) ^ nonnegSSSPFit
          ≤ (G.n + 2) ^ nonnegSSSPFit *
              (16 * (G.n + 1) ^ 2 * (G.maxWeight + 1) + 2) ^ nonnegSSSPFit :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
        _ < 2 ^ w := hdijFits
    have hwadj_G : wadj o b wt G =
        Assn.list o (offsets G.n (outAdj G)) * Assn.list b (targets G.n (outAdj G)) *
          Assn.list wt (wTargets G) := rfl
    have hwadjNat_Gs :
        Assn.list o (offsets G.n (outAdj G)) * Assn.list b (targets G.n (outAdj G)) *
          Assn.list (h_2 + G.m + G.m) (wTargetsNat Gstar) =
        wadjNat o b (h_2 + G.m + G.m) Gstar := by
      unfold wadjNat
      rw [hGs_n, show outAdj Gstar = outAdj G by
        simp only [Gstar, scalingPosGraph, outAdj_posPart, outAdj_adjust, outAdj_scaleWeights]]
      rfl
    sep_apply hwadj_G
    sep_apply hwadjNat_Gs
    have hfree_dij :
        Assn.free (h_2 + 3 * G.m) (nonnegSSSPSpace G.n) =
          Assn.free (h_2 + G.m + G.m + G.m) (nonnegSSSPSpace Gstar.n) *
            Assn.tank (h_2 + G.m + G.m + G.m + nonnegSSSPSpace Gstar.n) 0 := by
      rw [hGs_n]
      have h1 : h_2 + 3 * G.m = h_2 + G.m + G.m + G.m := by omega
      rw [h1]; unfold Assn.tank Assn.free; simp
    sep_apply hfree_dij
    have hhDij_sp : hDij + nonnegSSSPSpace Gstar.n < 2 ^ w := by rw [hGs_n]; omega
    -- Step 3: Dijkstra (nonnegSSSPSpec)
    sep_step from (Gstar, s, 0)
    sep_apply hwadjNat_Gs.symm
    sep_apply hwadj_G.symm
    -- Step 4: computeTreeDist on (G, s, par)
    have hpar_len : par.length = G.n := by rw [← hGs_n]; exact h_10.1
    have hspt_G : G.IsSPT s (fun v => par.getD v 0) :=
      scalingPotential_spt_of_ge3 hG hΦ_ge3 h_10.2
    have htd_fits : ∀ v < G.n, ∀ d,
        treeDist G s (fun x => par.getD x 0) v = some d → encInt d < 2 ^ w :=
      fun _ _ _ hd => treeDist_maxWeight_encInt_lt hs hpotFits _ hd
    have hfree_td :
        Assn.free (h_2 + 3 * G.m + nonnegSSSPSpace G.n)
          (2 ^ w - h_2 - 3 * G.m - nonnegSSSPSpace G.n) =
        Assn.free hTD (treeDistSpace G.n + (2 ^ w - (hTD + treeDistSpace G.n))) := by
      rw [hhTD, hhDij, hGs_n]
      have h1 : h_2 + 3 * G.m + nonnegSSSPSpace G.n = h_2 + G.m + G.m + G.m + nonnegSSSPSpace G.n := by
        omega
      rw [h1]; congr 1; omega
    sep_apply hfree_td
    have hpar_addr : Assn.list (hDij + Gstar.n) par = Assn.list (hDij + G.n) par := by rw [hGs_n]
    sep_apply hpar_addr
    have hhTD_sp : hTD + treeDistSpace G.n < 2 ^ w := by rw [hhTD, hGs_n]; omega
    sep_step from (G, s, par, 2 ^ w - (hTD + treeDistSpace G.n))
    have hrep_exact : RepresentsExactDist G s reached dists :=
      representsExactDist_of_isSPT hs hspt_G h_11
    have htd_sub : hEnd - treeDistSpace G.n = hTD := by omega
    sep_apply (show Assn.tank (hDij + nonnegSSSPSpace Gstar.n) 0 = 1 by
      unfold Assn.tank Assn.free; simp)
    sep_apply (show Assn.free (hTD + treeDistSpace G.n) (2 ^ w - (hTD + treeDistSpace G.n)) =
        Assn.free hEnd (2 ^ w - hEnd) by rw [hhEnd])
    sep_apply (show Assn.list hTD reached = Assn.list (hEnd - treeDistSpace G.n) reached by
      rw [htd_sub])
    sep_apply (show Assn.list (hTD + G.n) dists =
        Assn.list (hEnd - treeDistSpace G.n + G.n) dists by rw [htd_sub])
    sep_run
    · have hnc : nonnegSSSPCost Gstar = (G.n + G.m + 1) * lg G.n := by
        unfold nonnegSSSPCost; rw [hGs_n, hGs_m]
      rw [hnc]; unfold scalingSSSPCost; push_cast; wr_omega
    · unfold scalingSSSPSpace; rw [hhEnd, hhTD, hGs_n]; omega
    · intro _; exact ⟨by omega, hrep_exact⟩

/-! ## Module and `NoRand` -/

def scalingMod (dijName : String := "nonnegSSSP") : Module String := ⟨[
  ("scalingStep", fun idx =>
    scalingStepProg (idx "checkedScale") (idx "graphAdjust") (idx "vecAddZ")),
  ("scalingLoop", fun idx =>
    scalingLoopProg (idx "copy") (idx "scalingStep")),
  ("scalingPotential", fun idx =>
    scalingPotentialProg (idx "graphMinNegWeight") (idx "arrMulNatZ")
      (idx "log2") (idx "scalingLoop")),
  ("buildScalingPosGraph", fun idx =>
    buildScalingPosGraph (idx "arrMulNatZ") (idx "graphAdjust") (idx "graphPosPartNat")),
  ("scalingSSSP", fun idx =>
    scalingSSSPProg (idx "scalingPotential") (idx "buildScalingPosGraph")
      (idx dijName) (idx "computeTreeDist"))
]⟩

theorem scalingMod_noRand (dijName : String := "nonnegSSSP") : (scalingMod dijName).NoRand := by
  wram_no_rand

end NegSSSP.Reduction
