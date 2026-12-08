module

public import NegSSSP.Reduction.ScalingSSSP

import NegSSSP.Graph.Path
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deterministic threshold search ([BCF23, Section 5.2, `alg:slow-threshold`])

This file formalizes `Threshold` ([BCF23, `def:threshold`]) and its deterministic implementation
via `slowThreshold` (following [BCF23, `alg:slow-threshold`, `lem:slow-threshold`], replacing
`TestScale` with a single call of `checkedScale` and `DetectNegCycle` with the exact deterministic
`detectNegCycle`).

[BCF23, Sections 4–5] flips no coins of its own: its boosting in `TestScale` and drift analysis in
Section 5.3's `FastThreshold` only handle the failure probability of its randomized restricted
solver, while its `Scale` relies on that solver never halting on a graph with a negative cycle
instead of checking the returned tree. Because `checkedScale` checks the tree potential directly
and is exact in `1` call to a deterministic `rs`, `slowThreshold` makes `1` call per recursive
level instead of `O(log n)`, achieving `O(log(nW))` calls to `rs` in total without Section 5.3's
`FastThreshold` (see `corrections/paper.md`, entry 7).
-/

@[expose] public section

namespace NegSSSP.Reduction

open NegSSSP
open NegSSSP.Graph

/-- **Threshold** ([BCF23, `def:threshold`]): `M* : ℕ` is the smallest nonnegative integer such
that `G^{+M*}` (`shiftWeights G M*`) has no negative cycle. -/
def IsThreshold (G : Graph) (Mstar : ℕ) : Prop :=
  ¬ HasNegCycle (shiftWeights G (Mstar : ℤ)) ∧
  ∀ M : ℕ, M < Mstar → HasNegCycle (shiftWeights G (M : ℤ))

/-- Number of recursive levels of `slowThresholdLoop` sufficient to reduce `B` below `49`. -/
def thresholdIterCount (B : ℕ) : ℕ :=
  9 * (Nat.log 2 B + 1)

/-- Base case of `slowThreshold` ([BCF23, `alg:slow-threshold`, lines 3–7]): given `G` whose
minimum weight is at least `-B`, scan `t = B - 1, …, 0` using `detectNegCycle` and return the
first `t + 1` where `G^{+t}` has a negative cycle (or `0` if none). Also returns the `rs` call
trace and maximum intermediate weight. -/
def baseThreshold (rs : Graph → ℕ → (ℕ → ℕ)) (G : Graph) : ℕ → ℕ × List (Graph × ℕ) × ℕ
  | 0 => (0, [], G.maxWeight)
  | t + 1 =>
    let Gt := shiftWeights G (t : ℤ)
    let (hasNeg, calls, maxW) := detectNegCycle rs Gt
    if hasNeg then
      (t + 1, calls, max G.maxWeight maxW)
    else
      let (mstar, calls', maxW') := baseThreshold rs G t
      (mstar, calls ++ calls', max (max G.maxWeight maxW) maxW')

/-- Recursive deterministic threshold search ([BCF23, `alg:slow-threshold`], with 1-call
`checkedScale` in place of `TestScale`). Given `G` with all weights `≥ -B`, computes
`Threshold(G)` together with the `rs` call trace and maximum intermediate weight. -/
def slowThresholdLoop (rs : Graph → ℕ → (ℕ → ℕ)) :
    Graph → ℕ → ℕ → ℕ × List (Graph × ℕ) × ℕ
  | G, B, 0 => baseThreshold rs G B
  | G, B, fuel + 1 =>
    if B ≤ 48 then
      baseThreshold rs G B
    else
      let M := (B + 1) / 2
      let R := B - M
      let Ws := R / 3 + 1
      let GM := shiftWeights G (M : ℤ)
      let call := scaleCall GM Ws
      let m0 := max G.maxWeight (max GM.maxWeight (buildScaleGraph GM Ws).maxWeight)
      match checkedScale rs GM Ws with
      | some φ =>
        let G' := G.adjust φ
        let B' := M + 2 * (R / 3) + 1
        let (mstar, calls', m') := slowThresholdLoop rs G' B' fuel
        (mstar, call :: calls', max m0 m')
      | none =>
        let (mstar, calls', m') := slowThresholdLoop rs GM R fuel
        (M + mstar, call :: calls', max m0 m')

/-- Deterministic `Threshold(G)` ([BCF23, `lem:slow-threshold`], deterministic with `O(log(nW))`
calls to `rs`). -/
def slowThreshold (rs : Graph → ℕ → (ℕ → ℕ)) (G : Graph) :
    ℕ × List (Graph × ℕ) × ℕ :=
  let B := minNegWeight G
  slowThresholdLoop rs G B (thresholdIterCount B)

end NegSSSP.Reduction

/-! ## Proofs -/

public section

namespace NegSSSP.Reduction

open NegSSSP
open NegSSSP.Graph

/-! ### Basic properties of `IsThreshold` -/

theorem hasNegCycle_shiftWeights_anti {G : Graph} (hG : G.IsValid) {M₁ M₂ : ℤ}
    (hle : M₁ ≤ M₂) (h : HasNegCycle (shiftWeights G M₂)) :
    HasNegCycle (shiftWeights G M₁) := by
  rcases h with ⟨c, hc, hw⟩
  have hcG : G.IsCycle c := (shiftWeights_isCycle_iff G M₂ c).mp hc
  rw [cycleWeight_shiftWeights hG M₂ hcG] at hw
  refine ⟨c, (shiftWeights_isCycle_iff G M₁ c).mpr hcG, ?_⟩
  rw [cycleWeight_shiftWeights hG M₁ hcG]
  have hclen : (0 : ℤ) ≤ (c.length : ℤ) := Nat.cast_nonneg _
  nlinarith

theorem isThreshold_adjust (G : Graph) (φ : ℕ → ℤ) {Mstar : ℕ} :
    IsThreshold (G.adjust φ) Mstar ↔ IsThreshold G Mstar := by
  unfold IsThreshold
  have hiff : ∀ M : ℕ, HasNegCycle (shiftWeights (G.adjust φ) (M : ℤ)) ↔
      HasNegCycle (shiftWeights G (M : ℤ)) := by
    intro M
    rw [← shiftWeights_adjust]
    exact hasNegCycle_adjust_iff (shiftWeights G (M : ℤ)) φ
  simp only [hiff]

theorem isThreshold_shift {G : Graph} (hG : G.IsValid) {M M' : ℕ}
    (hneg : HasNegCycle (shiftWeights G (M : ℤ)))
    (hth : IsThreshold (shiftWeights G (M : ℤ)) M') :
    IsThreshold G (M + M') := by
  constructor
  · have heq : shiftWeights G ((M + M' : ℕ) : ℤ) =
        shiftWeights (shiftWeights G (M : ℤ)) (M' : ℤ) := by
      rw [shiftWeights_shiftWeights]; push_cast; rfl
    rw [heq]
    exact hth.1
  · intro k hk
    by_cases hkm : k < M
    · exact hasNegCycle_shiftWeights_anti hG (by omega) hneg
    · have hlt : k - M < M' := by omega
      have heq : shiftWeights G (k : ℤ) =
          shiftWeights (shiftWeights G (M : ℤ)) ((k - M : ℕ) : ℤ) := by
        rw [shiftWeights_shiftWeights]
        congr 1
        omega
      rw [heq]
      exact hth.2 (k - M) hlt

theorem isThreshold_le_bound {G : Graph} {Mstar B : ℕ}
    (hth : IsThreshold G Mstar) (hB : ∀ e ∈ G.edges, -(B : ℤ) ≤ e.2.2) : Mstar ≤ B := by
  by_contra hgt
  have hneg := hth.2 B (by omega)
  have hnn : (shiftWeights G (B : ℤ)).IsNonneg := by
    intro e he
    rcases List.mem_map.mp he with ⟨e', he', rfl⟩
    dsimp only
    have := hB e' he'
    omega
  exact noNegCycle_of_isNonneg hnn hneg

/-! ### Monotonicity of `scalingIterCount` and arithmetic bounds -/

private theorem scalingIterCount_mono {a b : ℕ} (h : a ≤ b) :
    scalingIterCount a ≤ scalingIterCount b := by
  unfold scalingIterCount
  have := Nat.log_mono_right (b := 2) h
  omega

private theorem threshold_step_shrink (B : ℕ) (hB : ¬ B ≤ 48) :
    12 * ((B + 1) / 2 + 2 * ((B - (B + 1) / 2) / 3) + 1) ≤ 11 * B := by
  omega

private theorem threshold_step_telescope (B : ℕ) (hB : ¬ B ≤ 48) :
    ((B - (B + 1) / 2) / 3 + 1) +
      12 * ((B + 1) / 2 + 2 * ((B - (B + 1) / 2) / 3) + 1) ≤ 12 * B := by
  omega

theorem pow_thresholdIterCount (B : ℕ) :
    11 ^ thresholdIterCount B * B < 12 ^ thresholdIterCount B := by
  unfold thresholdIterCount
  set t := Nat.log 2 B + 1
  have ht : 1 ≤ t := Nat.succ_le_succ (Nat.zero_le _)
  have hBlt : B < 2 ^ t := Nat.lt_pow_succ_log_self (by decide) B
  have hbase : 2 * 11 ^ 9 < 12 ^ 9 := by norm_num
  have hpow : (2 * 11 ^ 9) ^ t < (12 ^ 9) ^ t := Nat.pow_lt_pow_left hbase (by omega)
  have h1 : (2 * 11 ^ 9) ^ t = 11 ^ (9 * t) * 2 ^ t := by
    rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm]
  have h2 : (12 ^ 9) ^ t = 12 ^ (9 * t) := by rw [← Nat.pow_mul]
  rw [h1, h2] at hpow
  have h3 : 11 ^ (9 * t) * B < 11 ^ (9 * t) * 2 ^ t :=
    Nat.mul_lt_mul_of_pos_left hBlt (by positivity)
  omega

/-! ### Correctness and bounds of `baseThreshold` -/

theorem baseThreshold_spec {rs : Graph → ℕ → (ℕ → ℕ)} (hrs : IsRestrictedSolver rs)
    (G : Graph) (hG : G.IsValid) (B : ℕ)
    (hB_no : ¬ HasNegCycle (shiftWeights G (B : ℤ)))
    (Bmax : ℕ) (hBle : B ≤ Bmax) (hlow : ∀ e ∈ G.edges, -(Bmax : ℤ) ≤ e.2.2) :
    let out := baseThreshold rs G B
    IsThreshold G out.1 ∧
    out.2.1.length ≤ B * scalingIterCount (4 * G.n * Bmax) ∧
    (∀ c ∈ out.2.1, c.1.IsValid ∧ c.1.n = G.n + 1 ∧ c.1.m ≤ G.m + G.n ∧
      c.2 = G.n ∧ c.2 < c.1.n ∧ ∀ e ∈ c.1.edges, -1 ≤ e.2.2 ∧ e.2.2 ≤ c.1.n) ∧
    out.2.2 ≤ (4 * G.n + 1) * G.maxWeight + (4 * G.n + 12 * G.n * G.n) * Bmax + 2 := by
  induction B with
  | zero =>
    dsimp only [baseThreshold]
    refine ⟨⟨hB_no, fun M hM => by omega⟩, by simp, by simp, ?_⟩
    have h1 : G.maxWeight ≤ (4 * G.n + 1) * G.maxWeight :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    omega
  | succ t ih =>
    dsimp only [baseThreshold]
    set Gt := shiftWeights G (t : ℤ)
    have hGt_val : Gt.IsValid := shiftWeights_isValid hG (t : ℤ)
    have hGt_n : Gt.n = G.n := rfl
    have hGt_m : Gt.m = G.m := shiftWeights_m G (t : ℤ)
    have hGt_max : Gt.maxWeight ≤ G.maxWeight + t := by
      have := shiftWeights_maxWeight_le G (t : ℤ)
      simpa using this
    have hGt_neg : minNegWeight Gt ≤ Bmax := by
      refine minNegWeight_le fun e he => ?_
      rcases List.mem_map.mp he with ⟨e', he', rfl⟩
      dsimp only
      have := hlow e' he'
      omega
    have hdet_iff := detectNegCycle_eq_true_iff hrs hGt_val
    have hpot := scalingPotential_bounds hrs hGt_val
    have hdet_len : (detectNegCycle rs Gt).2.1.length ≤ scalingIterCount (4 * G.n * Bmax) := by
      change (scalingPotential rs Gt).2.1.length ≤ _
      have h1 := hpot.2.1
      split_ifs at h1 with h0
      · omega
      · rw [hGt_n] at h1
        exact le_trans h1 (scalingIterCount_mono (Nat.mul_le_mul_left (4 * G.n) hGt_neg))
    have hdet_calls : ∀ c ∈ (detectNegCycle rs Gt).2.1,
        c.1.IsValid ∧ c.1.n = G.n + 1 ∧ c.1.m ≤ G.m + G.n ∧
        c.2 = G.n ∧ c.2 < c.1.n ∧ ∀ e ∈ c.1.edges, -1 ≤ e.2.2 ∧ e.2.2 ≤ c.1.n := by
      intro c hc
      have h := hpot.2.2.1 c hc
      rw [hGt_n, hGt_m] at h
      exact h
    have hdet_max : (detectNegCycle rs Gt).2.2 ≤
        (4 * G.n + 1) * G.maxWeight + (4 * G.n + 12 * G.n * G.n) * Bmax + 2 := by
      change (scalingPotential rs Gt).2.2 ≤ _
      have h1 := hpot.2.2.2.1
      rw [hGt_n] at h1
      have h2 : 4 * G.n * Gt.maxWeight ≤ 4 * G.n * (G.maxWeight + Bmax) :=
        Nat.mul_le_mul_left (4 * G.n) (by omega)
      have h3 : 12 * G.n * G.n * minNegWeight Gt ≤ 12 * G.n * G.n * Bmax :=
        Nat.mul_le_mul_left (12 * G.n * G.n) hGt_neg
      have h4 : 4 * G.n * (G.maxWeight + Bmax) + 12 * G.n * G.n * Bmax + 2 ≤
          (4 * G.n + 1) * G.maxWeight + (4 * G.n + 12 * G.n * G.n) * Bmax + 2 := by
        have : (4 * G.n + 1) * G.maxWeight + (4 * G.n + 12 * G.n * G.n) * Bmax + 2 =
            4 * G.n * (G.maxWeight + Bmax) + 12 * G.n * G.n * Bmax + 2 + G.maxWeight := by ring
        omega
      omega
    have hGmax_le : G.maxWeight ≤
        (4 * G.n + 1) * G.maxWeight + (4 * G.n + 12 * G.n * G.n) * Bmax + 2 := by
      have h1 : G.maxWeight ≤ (4 * G.n + 1) * G.maxWeight :=
        Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      omega
    split_ifs with hneg
    · have hhas : HasNegCycle Gt := hdet_iff.mp hneg
      refine ⟨⟨hB_no, fun M hM => ?_⟩, ?_, hdet_calls, max_le hGmax_le hdet_max⟩
      · exact hasNegCycle_shiftWeights_anti hG (by omega) hhas
      · have h1 : 1 * scalingIterCount (4 * G.n * Bmax) ≤
            (t + 1) * scalingIterCount (4 * G.n * Bmax) :=
          Nat.mul_le_mul_right _ (by omega)
        exact le_trans hdet_len (by simpa using h1)
    · have hno_t : ¬ HasNegCycle Gt := fun h => hneg (hdet_iff.mpr h)
      obtain ⟨hth_t, hlen_t, hcalls_t, hmax_t⟩ := ih hno_t (by omega)
      refine ⟨hth_t, ?_, ?_, max_le (max_le hGmax_le hdet_max) hmax_t⟩
      · change ((detectNegCycle rs Gt).2.1 ++ (baseThreshold rs G t).2.1).length ≤ _
        rw [List.length_append]
        have hmul : (t + 1) * scalingIterCount (4 * G.n * Bmax) =
            scalingIterCount (4 * G.n * Bmax) + t * scalingIterCount (4 * G.n * Bmax) := by ring
        rw [hmul]
        exact Nat.add_le_add hdet_len hlen_t
      · intro c hc
        rcases List.mem_append.mp hc with h1 | h2
        · exact hdet_calls c h1
        · exact hcalls_t c h2

/-! ### Correctness and bounds of `slowThresholdLoop` and `slowThreshold` -/

theorem slowThresholdLoop_spec {rs : Graph → ℕ → (ℕ → ℕ)} (hrs : IsRestrictedSolver rs)
    (G : Graph) (B fuel : ℕ) (hG : G.IsValid)
    (hB : ∀ e ∈ G.edges, -(B : ℤ) ≤ e.2.2)
    (hfuel : 11 ^ fuel * B < 12 ^ fuel) :
    let out := slowThresholdLoop rs G B fuel
    IsThreshold G out.1 ∧
    out.2.1.length ≤ fuel + 48 * scalingIterCount (192 * G.n) ∧
    (∀ c ∈ out.2.1, c.1.IsValid ∧ c.1.n = G.n + 1 ∧ c.1.m ≤ G.m + G.n ∧
      c.2 = G.n ∧ c.2 < c.1.n ∧ ∀ e ∈ c.1.edges, -1 ≤ e.2.2 ∧ e.2.2 ≤ c.1.n) ∧
    out.2.2 ≤ (4 * G.n + 1) * (G.maxWeight + (12 * G.n + 1) * B) +
      (4 * G.n + 12 * G.n * G.n) * 48 + 2 := by
  induction fuel generalizing G B with
  | zero =>
    simp only [pow_zero, one_mul] at hfuel
    have hB0 : B = 0 := by omega
    subst hB0
    dsimp only [slowThresholdLoop, baseThreshold]
    have hnn : G.IsNonneg := fun e he => by have := hB e he; omega
    have hno : ¬ HasNegCycle (shiftWeights G (0 : ℤ)) := by
      rw [shiftWeights_zero]; exact noNegCycle_of_isNonneg hnn
    refine ⟨⟨hno, fun M hM => by omega⟩, by simp, by simp, ?_⟩
    have h1 : G.maxWeight ≤ (4 * G.n + 1) * (G.maxWeight + (12 * G.n + 1) * 0) := by
      simpa using Nat.le_mul_of_pos_left G.maxWeight (Nat.succ_pos (4 * G.n))
    omega
  | succ fuel ih =>
    dsimp only [slowThresholdLoop]
    split_ifs with hBle
    · have hB_no : ¬ HasNegCycle (shiftWeights G (B : ℤ)) := by
        refine noNegCycle_of_isNonneg ?_
        intro e he
        rcases List.mem_map.mp he with ⟨e', he', rfl⟩
        dsimp only
        have := hB e' he'
        omega
      have hlow48 : ∀ e ∈ G.edges, -((48 : ℕ) : ℤ) ≤ e.2.2 := fun e he => by
        have := hB e he; omega
      obtain ⟨hth, hlen, hcalls, hmax⟩ :=
        baseThreshold_spec hrs G hG B hB_no 48 hBle hlow48
      refine ⟨hth, ?_, hcalls, ?_⟩
      · have h1 : B * scalingIterCount (4 * G.n * 48) ≤ 48 * scalingIterCount (192 * G.n) := by
          have heq : 4 * G.n * 48 = 192 * G.n := by ring
          rw [heq]
          exact Nat.mul_le_mul_right _ hBle
        omega
      · have h1 : (4 * G.n + 1) * G.maxWeight ≤
            (4 * G.n + 1) * (G.maxWeight + (12 * G.n + 1) * B) :=
          Nat.mul_le_mul_left _ (by omega)
        omega
    · set M := (B + 1) / 2
      set R := B - M
      set Ws := R / 3 + 1
      set GM := shiftWeights G (M : ℤ)
      have hGM_val : GM.IsValid := shiftWeights_isValid hG (M : ℤ)
      have hGM_n : GM.n = G.n := rfl
      have hGM_m : GM.m = G.m := shiftWeights_m G (M : ℤ)
      have hWs_pos : 0 < Ws := by omega
      have hGM_low_R : ∀ e ∈ GM.edges, -(R : ℤ) ≤ e.2.2 := by
        intro e he
        rcases List.mem_map.mp he with ⟨e', he', rfl⟩
        dsimp only
        have := hB e' he'
        omega
      have hGM_low_Ws : ∀ e ∈ GM.edges, -(3 * (Ws : ℤ)) < e.2.2 := by
        intro e he
        have := hGM_low_R e he
        omega
      have hcall := scaleCall_spec hGM_val hWs_pos hGM_low_Ws
      rw [hGM_n, hGM_m] at hcall
      have hGM_max : GM.maxWeight ≤ G.maxWeight + M := by
        have := shiftWeights_maxWeight_le G (M : ℤ)
        simpa using this
      have hm0 : max G.maxWeight (max GM.maxWeight (buildScaleGraph GM Ws).maxWeight) ≤
          (4 * G.n + 1) * (G.maxWeight + (12 * G.n + 1) * B) +
            (4 * G.n + 12 * G.n * G.n) * 48 + 2 := by
        have hb := buildScaleGraph_maxWeight_le GM hWs_pos
        have hMle : M ≤ B := by omega
        have h1 : G.maxWeight + M ≤ G.maxWeight + (12 * G.n + 1) * B := by
          have : M ≤ (12 * G.n + 1) * B :=
            le_trans hMle (Nat.le_mul_of_pos_left B (Nat.succ_pos (12 * G.n)))
          omega
        have h2 : G.maxWeight + (12 * G.n + 1) * B ≤
            (4 * G.n + 1) * (G.maxWeight + (12 * G.n + 1) * B) :=
          Nat.le_mul_of_pos_left _ (Nat.succ_pos (4 * G.n))
        exact max_le (by omega) (max_le (by omega) (by omega))
      cases hcs : checkedScale rs GM Ws with
      | some φ =>
        dsimp only
        obtain ⟨hφ_wt, hφ_bnd⟩ := checkedScale_some hGM_val hWs_pos hGM_low_Ws hcs
        set G' := G.adjust φ
        set B' := M + 2 * (R / 3) + 1
        have hG'_val : G'.IsValid := hG.adjust φ
        have hG'_n : G'.n = G.n := rfl
        have hG'_m : G'.m = G.m := adjust_m G φ
        have hG'_low : ∀ e ∈ G'.edges, -(B' : ℤ) ≤ e.2.2 := by
          intro e he
          rcases List.mem_map.mp he with ⟨⟨u, v, w⟩, hmem, rfl⟩
          dsimp only
          have hmem' : (u, v, w + (M : ℤ) + φ u - φ v) ∈ (GM.adjust φ).edges := by
            rw [Graph.adjust, List.mem_map]
            exact ⟨(u, v, w + (M : ℤ)), List.mem_map.mpr ⟨(u, v, w), hmem, rfl⟩, rfl⟩
          have hwt := hφ_wt _ hmem'
          dsimp only at hwt
          omega
        have hshrink : 12 * B' ≤ 11 * B := threshold_step_shrink B hBle
        have hfuel' : 11 ^ fuel * B' < 12 ^ fuel := by
          have h1 : 12 * (11 ^ fuel * B') ≤ 11 ^ (fuel + 1) * B := by
            calc 12 * (11 ^ fuel * B')
                = 11 ^ fuel * (12 * B') := by ring
              _ ≤ 11 ^ fuel * (11 * B) := Nat.mul_le_mul_left _ hshrink
              _ = 11 ^ (fuel + 1) * B := by rw [pow_succ]; ring
          have h2 : 12 ^ (fuel + 1) = 12 * 12 ^ fuel := by rw [pow_succ]; ring
          omega
        have hG'_max : G'.maxWeight ≤ G.maxWeight + G.n * Ws :=
          adjust_maxWeight_le_of_nonpos hG (by simpa [hGM_n] using hφ_bnd)
        have htele : Ws + 12 * B' ≤ 12 * B := threshold_step_telescope B hBle
        have hphi_dec : G'.maxWeight + (12 * G.n + 1) * B' ≤
            G.maxWeight + (12 * G.n + 1) * B := by
          have hB'_le : B' ≤ B := by omega
          have hmul : G.n * Ws + 12 * G.n * B' ≤ 12 * G.n * B := by
            have := Nat.mul_le_mul_left G.n htele
            linarith
          have hL : (12 * G.n + 1) * B' = 12 * G.n * B' + B' := by ring
          have hR : (12 * G.n + 1) * B = 12 * G.n * B + B := by ring
          omega
        obtain ⟨hth', hlen', hcalls', hmax'⟩ := ih G' B' hG'_val hG'_low hfuel'
        refine ⟨(isThreshold_adjust G φ).mp hth', ?_, ?_, ?_⟩
        · rw [hG'_n] at hlen'
          change ((scaleCall GM Ws) :: (slowThresholdLoop rs G' B' fuel).2.1).length ≤ _
          simp only [List.length_cons]
          exact Nat.le_trans (Nat.succ_le_succ hlen') (by omega)
        · intro c hc
          rcases List.mem_cons.mp hc with rfl | hc'
          · exact hcall
          · have h := hcalls' c hc'; rw [hG'_n, hG'_m] at h; exact h
        · rw [hG'_n] at hmax'
          have hmul : (4 * G.n + 1) * (G'.maxWeight + (12 * G.n + 1) * B') ≤
              (4 * G.n + 1) * (G.maxWeight + (12 * G.n + 1) * B) :=
            Nat.mul_le_mul_left _ hphi_dec
          have h2 : (slowThresholdLoop rs G' B' fuel).2.2 ≤
              (4 * G.n + 1) * (G.maxWeight + (12 * G.n + 1) * B) +
                (4 * G.n + 12 * G.n * G.n) * 48 + 2 :=
            le_trans hmax' (Nat.add_le_add_right (Nat.add_le_add_right hmul _) 2)
          exact max_le hm0 h2
      | none =>
        dsimp only
        have hGM_neg : HasNegCycle GM := checkedScale_none_hasNegCycle hrs hGM_val hWs_pos hGM_low_Ws hcs
        have hshrink : 12 * R ≤ 11 * B := by omega
        have hfuel' : 11 ^ fuel * R < 12 ^ fuel := by
          have h1 : 12 * (11 ^ fuel * R) ≤ 11 ^ (fuel + 1) * B := by
            calc 12 * (11 ^ fuel * R)
                = 11 ^ fuel * (12 * R) := by ring
              _ ≤ 11 ^ fuel * (11 * B) := Nat.mul_le_mul_left _ hshrink
              _ = 11 ^ (fuel + 1) * B := by rw [pow_succ]; ring
          have h2 : 12 ^ (fuel + 1) = 12 * 12 ^ fuel := by rw [pow_succ]; ring
          omega
        have hphi_dec : GM.maxWeight + (12 * G.n + 1) * R ≤
            G.maxWeight + (12 * G.n + 1) * B := by
          have hMR : M + R = B := by omega
          have hRle : R ≤ B := by omega
          have hmul : 12 * G.n * R ≤ 12 * G.n * B := Nat.mul_le_mul_left (12 * G.n) hRle
          have hL : (12 * G.n + 1) * R = 12 * G.n * R + R := by ring
          have hR : (12 * G.n + 1) * B = 12 * G.n * B + B := by ring
          omega
        obtain ⟨hth', hlen', hcalls', hmax'⟩ := ih GM R hGM_val hGM_low_R hfuel'
        refine ⟨isThreshold_shift hG hGM_neg hth', ?_, ?_, ?_⟩
        · rw [hGM_n] at hlen'
          change ((scaleCall GM Ws) :: (slowThresholdLoop rs GM R fuel).2.1).length ≤ _
          simp only [List.length_cons]
          exact Nat.le_trans (Nat.succ_le_succ hlen') (by omega)
        · intro c hc
          rcases List.mem_cons.mp hc with rfl | hc'
          · exact hcall
          · have h := hcalls' c hc'; rw [hGM_n, hGM_m] at h; exact h
        · rw [hGM_n] at hmax'
          have hmul : (4 * G.n + 1) * (GM.maxWeight + (12 * G.n + 1) * R) ≤
              (4 * G.n + 1) * (G.maxWeight + (12 * G.n + 1) * B) :=
            Nat.mul_le_mul_left _ hphi_dec
          have h2 : (slowThresholdLoop rs GM R fuel).2.2 ≤
              (4 * G.n + 1) * (G.maxWeight + (12 * G.n + 1) * B) +
                (4 * G.n + 12 * G.n * G.n) * 48 + 2 :=
            le_trans hmax' (Nat.add_le_add_right (Nat.add_le_add_right hmul _) 2)
          exact max_le hm0 h2

/-- **Deterministic `SlowThreshold` ([BCF23, `lem:slow-threshold`], deterministic)**:
computes the exact threshold `M* = Threshold(G)` with at most
`9 * (Nat.log 2 (minNegWeight G) + 1) + 48 * scalingIterCount (192 * G.n)` calls to `rs`,
each on a valid graph of `G.n + 1` vertices and at most `G.m + G.n` edges, with polynomial
intermediate weights. -/
theorem slowThreshold_spec {rs : Graph → ℕ → (ℕ → ℕ)} (hrs : IsRestrictedSolver rs)
    {G : Graph} (hG : G.IsValid) :
    let out := slowThreshold rs G
    IsThreshold G out.1 ∧
    out.1 ≤ minNegWeight G ∧
    out.2.1.length ≤ thresholdIterCount (minNegWeight G) + 48 * scalingIterCount (192 * G.n) ∧
    (∀ c ∈ out.2.1, c.1.IsValid ∧ c.1.n = G.n + 1 ∧ c.1.m ≤ G.m + G.n ∧
      c.2 = G.n ∧ c.2 < c.1.n ∧ ∀ e ∈ c.1.edges, -1 ≤ e.2.2 ∧ e.2.2 ≤ c.1.n) ∧
    out.2.2 ≤ (4 * G.n + 1) * (G.maxWeight + (12 * G.n + 1) * minNegWeight G) +
      (4 * G.n + 12 * G.n * G.n) * 48 + 2 := by
  dsimp only [slowThreshold]
  have hspec := slowThresholdLoop_spec hrs G (minNegWeight G) (thresholdIterCount (minNegWeight G))
    hG (fun _ he => neg_minNegWeight_le he) (pow_thresholdIterCount (minNegWeight G))
  exact ⟨hspec.1, isThreshold_le_bound hspec.1 (fun _ he => neg_minNegWeight_le he),
    hspec.2.1, hspec.2.2.1, hspec.2.2.2⟩

end NegSSSP.Reduction
