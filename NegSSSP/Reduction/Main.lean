module

public import NegSSSP.Statement.Main
public import NegSSSP.Reduction.FindNegCycle

import NegSSSP.Graph.Path
import NegSSSP.Graph.Dist
import NegSSSP.Graph.NegCycle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deterministic reduction from general SSSP to restricted SSSP (Lemma 5.2, [BCF23])

This file combines the deterministic scaling SSSP algorithm (`ScalingSSSP.lean`) and the
deterministic negative-cycle finder (`FindNegCycle.lean`) into the complete black-box reduction
`ssspReduction` from general SSSP to restricted SSSP (Lemma 5.2, citing [BCF23, Sections 4–5]).

## Interface and main theorems

The reduction takes three black-box tools through their minimal specifications (proven
non-vacuous in `Scale.lean`):

* `rs` satisfying `IsRestrictedSolver rs` (Definition 5.1: returns a shortest-path tree on
  valid restricted instances; arbitrary elsewhere),
* `dij` satisfying `IsDijkstra dij` (Dijkstra's algorithm on valid nonnegative graphs),
* `fc` satisfying `IsCycleFinder fc` (directed cycle search).

Main results:

* `ssspReduction_correct`: semantic correctness on `SSSPResult` (exact distances when `G` has
  no negative cycle; a simple negative cycle `Graph.IsNegCycle` otherwise).
* `ssspReduction_isSSSPAnswer`: the encoded output satisfies `IsSSSPAnswer G s` for every valid
  `G` and `s < G.n`.
* `ssspReduction_calls_le_nat` and `ssspReduction_calls_le_real`: the number of calls to `rs`
  is `0` when `minNegWeight G = 0`, at most `133 * Nat.log 2 (n * W + 2) + 922`, and at most
  `1055 * Real.logb 2 (n * W + 2)`.
* `ssspReduction_calls_spec`: every call `(H, s_H)` to `rs` satisfies `H.IsValid`,
  `H.n ≤ G.n + 2`, `H.m ≤ G.m + 2 * G.n + 1`, `s_H < H.n`, and edge weights in `[-1, H.n]`.
* `ssspReduction_maxWeight_le` and `ssspReduction_dists_abs_le`: every intermediate edge weight
  is bounded by `70 * (n + 1) ^ 5 * W + 768 * (n + 1) ^ 2 + 2`, and every finite output
  distance satisfies `|d| ≤ n * W`.
* `ssspReduction_auxCalls_spec`: at most `1` call to `dij` (on a valid nonnegative graph of at
  most `G.n + 1` vertices and `G.m + G.n` edges) and at most `1` call to `fc` (on a valid graph
  of `G.n` vertices and at most `G.m` edges).
-/

@[expose] public section

namespace NegSSSP.Reduction

open NegSSSP
open NegSSSP.Graph

/-- Structured output of the SSSP reduction before word encoding: either a distance function
`v ↦ some z` (integer) / `none` (`+∞`), or a simple negative cycle. -/
inductive SSSPResult where
  | dists (d : ℕ → Option ℤ)
  | negCycle (c : List ℕ)

/-- Encode a distance (`some z` as `encodeInt z`, `none` as `[2, 0]` for `+∞`). -/
def encodeDist : Option ℤ → List ℕ
  | some z => encodeInt z
  | none => [2, 0]

/-- Encode an `SSSPResult` into the word-list format of `IsSSSPAnswer` (`O(n)`). -/
def SSSPResult.encode (n : ℕ) : SSSPResult → List ℕ
  | .dists d => 0 :: ((List.range n).map fun v => encodeDist (d v)).flatten
  | .negCycle c => 1 :: c.length :: c

/-- Complete deterministic reduction from general SSSP to restricted SSSP ([BCF23, Sections 4–5],
made deterministic): first run `scalingSSSP`; if it succeeds, return the distances; if it
fails (`G` has a negative cycle), run `findNegCycle` to return a simple negative cycle.
Also returns the exact list of `(H, s_H)` arguments passed to `rs` and the maximum edge weight
across all intermediate graphs. -/
def ssspReduction (rs : Graph → ℕ → (ℕ → ℕ)) (dij : Graph → ℕ → (ℕ → ℕ))
    (fc : Graph → Option (List ℕ)) (G : Graph) (s : ℕ) :
    SSSPResult × List (Graph × ℕ) × ℕ :=
  let (res, calls₁, maxW₁) := scalingSSSP rs dij G s
  match res with
  | some d => (.dists d, calls₁, maxW₁)
  | none =>
    let (c, calls₂, maxW₂) := findNegCycle rs dij fc G
    (.negCycle c, calls₁ ++ calls₂, max maxW₁ maxW₂)

/-- The word-encoded output of `ssspReduction`. -/
def ssspReductionOutput (rs : Graph → ℕ → (ℕ → ℕ)) (dij : Graph → ℕ → (ℕ → ℕ))
    (fc : Graph → Option (List ℕ)) (G : Graph) (s : ℕ) : List ℕ :=
  (ssspReduction rs dij fc G s).1.encode G.n

/-- The exact list of `(H, s_H)` instances on which `ssspReduction` invokes `rs`. -/
def ssspReductionCalls (rs : Graph → ℕ → (ℕ → ℕ)) (dij : Graph → ℕ → (ℕ → ℕ))
    (fc : Graph → Option (List ℕ)) (G : Graph) (s : ℕ) : List (Graph × ℕ) :=
  (ssspReduction rs dij fc G s).2.1

/-- Maximum edge weight across all intermediate graphs constructed during `ssspReduction`. -/
def ssspReductionMaxWeight (rs : Graph → ℕ → (ℕ → ℕ)) (dij : Graph → ℕ → (ℕ → ℕ))
    (fc : Graph → Option (List ℕ)) (G : Graph) (s : ℕ) : ℕ :=
  (ssspReduction rs dij fc G s).2.2

/-- The list of `(Gstar, s')` instances passed to Dijkstra (`dij`) during `ssspReduction`. -/
def ssspReductionDijCalls (rs : Graph → ℕ → (ℕ → ℕ)) (G : Graph) (s : ℕ) : List (Graph × ℕ) :=
  match (scalingPotential rs G).1 with
  | some Φ => [(scalingPosGraph G Φ, s)]
  | none =>
    let G₀ := scaleWeights G (G.n ^ 3 + 1)
    let Mstar := (slowThreshold rs G₀).1
    let G₁ := addSource (shiftWeights G₀ (Mstar : ℤ))
    match (scalingPotential rs G₁).1 with
    | some Φ₁ => [(scalingPosGraph G₁ Φ₁, G.n)]
    | none => []

/-- The list of graphs passed to `findCycle` (`fc`) during `ssspReduction`. -/
def ssspReductionCycleCalls (rs : Graph → ℕ → (ℕ → ℕ)) (dij : Graph → ℕ → (ℕ → ℕ))
    (G : Graph) : List Graph :=
  match (scalingPotential rs G).1 with
  | some _ => []
  | none => [findNegCycleGraph2 rs dij G]

/-- Polynomial upper bound on intermediate edge weights during `ssspReduction`. -/
def reductionWeightBound (n W : ℕ) : ℕ :=
  70 * (n + 1) ^ 5 * W + 768 * (n + 1) ^ 2 + 2

end NegSSSP.Reduction

/-! ## Proofs -/

public section

namespace NegSSSP.Reduction

open NegSSSP
open NegSSSP.Graph

/-! ### Correctness -/

/-- Semantic correctness of `ssspReduction`: returns exact distances when `G` has no negative
cycle, and a simple negative cycle (`Graph.IsNegCycle`) otherwise. -/
theorem ssspReduction_correct {rs : Graph → ℕ → (ℕ → ℕ)} {dij : Graph → ℕ → (ℕ → ℕ)}
    {fc : Graph → Option (List ℕ)}
    (hrs : IsRestrictedSolver rs) (hdij : IsDijkstra dij) (hfc : IsCycleFinder fc)
    {G : Graph} (hG : G.IsValid) {s : ℕ} (hs : s < G.n) :
    match (ssspReduction rs dij fc G s).1 with
    | .dists d =>
      ¬ HasNegCycle G ∧
      ∀ v < G.n, match d v with
        | some z => G.dist s v = ((z : ℝ) : EReal)
        | none => G.dist s v = ⊤
    | .negCycle c => G.IsNegCycle c := by
  unfold ssspReduction
  dsimp only
  cases hsp : (scalingSSSP rs dij G s).1 with
  | some d =>
    exact scalingSSSP_some hrs hdij hG hs hsp
  | none =>
    have hneg : HasNegCycle G := (scalingSSSP_none_iff hrs hG s).mp hsp
    exact findNegCycle_isNegCycle hrs hdij hfc hG hneg

/-- **Main correctness theorem (Lemma 5.2, model)**: for every valid graph `G` and source
`s < G.n`, `ssspReductionOutput rs dij fc G s` satisfies `IsSSSPAnswer G s`.

Departure from the paper: Section 5 (`5_SSSP.tex:3, 16–20`) cites [BCF23, Sections 4 and 5] as a
black-box deterministic reduction to restricted SSSP. While [BCF23, Sections 4 and 5] flips no
coins of its own—its probabilistic machinery only handles the failure probability of its randomized
restricted solver—its `Scale` uses the solver's tree without checking it, which is sound only for
[BCF23]'s own solver (which never halts on a graph with a negative cycle) and fails for a general
deterministic restricted solver or `kSSSP`. As recorded in `corrections/paper.md`, entry 7, this
formalization obtains a deterministic black-box `O(log(nW))`-call reduction by verifying the tree
potential after each call to `rs` (`checkedScale`), running `2(⌊log₂(4nW)⌋ + 1)` checked steps for
exact negative-cycle detection (`detectNegCycle`), and using a single `checkedScale` call per level
in [BCF23, Section 5.2]'s `SlowThreshold` (removing the `O(log n)` boosting factor without
Section 5.3's `FastThreshold`). In addition, Claim 2 of [BCF23, `lem:reduction-to-threshold`] is
proved via a simple negative cycle of `G₀^{+(M* - 1)}` rather than a minimum-weight cycle of
`G`. -/
theorem ssspReduction_isSSSPAnswer {rs : Graph → ℕ → (ℕ → ℕ)} {dij : Graph → ℕ → (ℕ → ℕ)}
    {fc : Graph → Option (List ℕ)}
    (hrs : IsRestrictedSolver rs) (hdij : IsDijkstra dij) (hfc : IsCycleFinder fc)
    {G : Graph} (hG : G.IsValid) {s : ℕ} (hs : s < G.n) :
    IsSSSPAnswer G s (ssspReductionOutput rs dij fc G s) := by
  unfold ssspReductionOutput
  have hcorr := ssspReduction_correct hrs hdij hfc hG hs
  cases hres : (ssspReduction rs dij fc G s).1 with
  | dists d =>
    rw [hres] at hcorr
    refine Or.inl ⟨(List.range G.n).map fun v => encodeDist (d v), by simp, ?_, rfl⟩
    intro v hv
    have hget : ((List.range G.n).map fun v => encodeDist (d v)).getD v [] = encodeDist (d v) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hv]
      rfl
    rw [hget]
    have hd := hcorr.2 v hv
    cases hdv : d v with
    | some z =>
      rw [hdv] at hd
      exact Or.inl ⟨z, hd, rfl⟩
    | none =>
      rw [hdv] at hd
      exact Or.inr ⟨hd, rfl⟩
  | negCycle c =>
    rw [hres] at hcorr
    exact Or.inr ⟨c, hcorr, rfl⟩

/-- Bound on finite output distances: if `ssspReduction` returns `.dists d`, then every finite
distance `d v = some z` satisfies `z.natAbs ≤ G.n * G.maxWeight`. -/
theorem ssspReduction_dists_abs_le {rs : Graph → ℕ → (ℕ → ℕ)} {dij : Graph → ℕ → (ℕ → ℕ)}
    {fc : Graph → Option (List ℕ)}
    (hrs : IsRestrictedSolver rs) (hdij : IsDijkstra dij) (hfc : IsCycleFinder fc)
    {G : Graph} (hG : G.IsValid) {s : ℕ} (hs : s < G.n)
    {d : ℕ → Option ℤ} (hd : (ssspReduction rs dij fc G s).1 = .dists d)
    {v : ℕ} (hv : v < G.n) {z : ℤ} (hz : d v = some z) :
    z.natAbs ≤ G.n * G.maxWeight := by
  have hcorr := ssspReduction_correct hrs hdij hfc hG hs
  rw [hd] at hcorr
  have hdist := hcorr.2 v hv
  rw [hz] at hdist
  exact Graph.dist_natAbs_le_of_no_negCycle
    (fun c hc => hcorr.1 ((hasNegCycle_iff_exists_isNegCycle G).mpr ⟨c, hc⟩)) hdist

/-! ### Counting `rs` calls, graph sizes, and intermediate number bounds -/

private theorem nat_log_le_of_lt_pow {a k : ℕ} (h : a < 2 ^ (k + 1)) :
    Nat.log 2 a ≤ k := by
  by_contra hgt
  have hle : k + 1 ≤ Nat.log 2 a := by omega
  have hpow : 2 ^ (k + 1) ≤ 2 ^ Nat.log 2 a := Nat.pow_le_pow_right (by decide) hle
  have ha0 : a ≠ 0 := by intro h0; subst h0; simp at hgt
  have hlog : 2 ^ Nat.log 2 a ≤ a := Nat.pow_log_le_self 2 ha0
  omega

private theorem scalingSSSP_calls_eq' (rs : Graph → ℕ → (ℕ → ℕ)) (dij : Graph → ℕ → (ℕ → ℕ))
    (G : Graph) (s : ℕ) :
    (scalingSSSP rs dij G s).2.1 = (scalingPotential rs G).2.1 := by
  unfold scalingSSSP
  rcases scalingPotential rs G with ⟨res, calls, maxW⟩
  cases res <;> rfl

private theorem scalingSSSP_maxW_eq' (rs : Graph → ℕ → (ℕ → ℕ)) (dij : Graph → ℕ → (ℕ → ℕ))
    (G : Graph) (s : ℕ) :
    (scalingSSSP rs dij G s).2.2 = (scalingPotential rs G).2.2 := by
  unfold scalingSSSP
  rcases scalingPotential rs G with ⟨res, calls, maxW⟩
  cases res <;> rfl

/-- Exact `Nat.log 2` bound on the number of calls to `rs`: `0` when `minNegWeight G = 0`, and
at most `133 * Nat.log 2 (G.n * G.maxWeight + 2) + 922` in general. -/
theorem ssspReduction_calls_le_nat {rs : Graph → ℕ → (ℕ → ℕ)} {dij : Graph → ℕ → (ℕ → ℕ)}
    {fc : Graph → Option (List ℕ)}
    (hrs : IsRestrictedSolver rs) (hdij : IsDijkstra dij)
    {G : Graph} (hG : G.IsValid) (s : ℕ) :
    (minNegWeight G = 0 → ssspReductionCalls rs dij fc G s = []) ∧
    (ssspReductionCalls rs dij fc G s).length ≤
      133 * Nat.log 2 (G.n * G.maxWeight + 2) + 922 := by
  unfold ssspReductionCalls ssspReduction
  dsimp only
  have hpot := scalingPotential_bounds hrs hG
  by_cases hW0 : minNegWeight G = 0
  · have hno : ¬ HasNegCycle G := noNegCycle_of_isNonneg (isNonneg_of_minNegWeight_eq_zero hW0)
    have hsp_ne : (scalingSSSP rs dij G s).1 ≠ none :=
      fun h => hno ((scalingSSSP_none_iff hrs hG s).mp h)
    obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.mp hsp_ne
    rw [hd]
    dsimp only
    rw [scalingSSSP_calls_eq']
    have hemp := hpot.1 hW0
    exact ⟨fun _ => hemp, by rw [hemp]; simp⟩
  · -- Here `minNegWeight G ≥ 1`, hence `G.n ≥ 1` and `G.maxWeight ≥ 1`
    have hn_pos : 1 ≤ G.n := by
      by_contra h0
      have hn0 : G.n = 0 := by omega
      have hemp : G.edges = [] := by
        cases h : G.edges with
        | nil => rfl
        | cons e _ => have := (hG.1 e (by simp [h])).1; omega
      have : minNegWeight G = 0 := by simp [minNegWeight, hemp]
      exact hW0 this
    have hW_pos : 1 ≤ G.maxWeight := by
      have := minNegWeight_le_maxWeight G; omega
    set X := G.n * G.maxWeight
    have hn_le_X : G.n ≤ X := Nat.le_mul_of_pos_right G.n hW_pos
    have hW_le_X : G.maxWeight ≤ X := Nat.le_mul_of_pos_left G.maxWeight hn_pos
    set L := Nat.log 2 (X + 2)
    have hX_lt : X < 2 ^ (L + 1) := by
      have h1 : X + 2 < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (b := 2) (by decide) (X + 2)
      omega
    -- Bound 1: `calls₁.length ≤ 2 * L + 6`
    have hcalls1 : (scalingSSSP rs dij G s).2.1.length ≤ 2 * L + 6 := by
      rw [scalingSSSP_calls_eq']
      have h1 := hpot.2.1
      simp only [hW0, ↓reduceIte] at h1
      have hlt : 4 * G.n * minNegWeight G < 2 ^ (L + 3) := by
        have hle : 4 * G.n * minNegWeight G ≤ 4 * X := by
          have := Nat.mul_le_mul_left (4 * G.n) (minNegWeight_le_maxWeight G)
          simpa [X, Nat.mul_assoc] using this
        have hpow : 2 ^ (L + 3) = 4 * 2 ^ (L + 1) := by ring
        omega
      have hlog : Nat.log 2 (4 * G.n * minNegWeight G) ≤ L + 2 := nat_log_le_of_lt_pow hlt
      unfold scalingIterCount at h1
      omega
    -- Bound 2: `findNegCycle` calls `≤ 131 * L + 916`
    have hcalls2 : (findNegCycle rs dij fc G).2.1.length ≤ 131 * L + 916 := by
      have hfb := (findNegCycle_bounds hrs hdij (fc := fc) hG).1
      set W₀ := (G.n ^ 3 + 1) * G.maxWeight
      have hW0_le : W₀ ≤ 2 * X ^ 3 := by
        have h1 : G.n ^ 3 + 1 ≤ 2 * G.n ^ 3 := by
          have : 1 ≤ G.n ^ 3 := Nat.one_le_pow 3 G.n hn_pos
          omega
        have h2 : G.n ^ 3 * G.maxWeight ≤ X ^ 3 := by
          have hW_pow : G.maxWeight ≤ G.maxWeight ^ 3 := by
            have h1 : 1 ≤ G.maxWeight ^ 2 := Nat.one_le_pow 2 G.maxWeight hW_pos
            have := Nat.mul_le_mul_left G.maxWeight h1
            linarith [show G.maxWeight * G.maxWeight ^ 2 = G.maxWeight ^ 3 by ring]
          calc G.n ^ 3 * G.maxWeight
              ≤ G.n ^ 3 * G.maxWeight ^ 3 := Nat.mul_le_mul_left _ hW_pow
            _ = X ^ 3 := by dsimp [X]; ring
        have hmul1 : W₀ ≤ 2 * G.n ^ 3 * G.maxWeight := Nat.mul_le_mul_right G.maxWeight h1
        have hmul2 : 2 * (G.n ^ 3 * G.maxWeight) ≤ 2 * X ^ 3 := Nat.mul_le_mul_left 2 h2
        have hassoc : 2 * G.n ^ 3 * G.maxWeight = 2 * (G.n ^ 3 * G.maxWeight) := by ring
        omega
      -- `thresholdIterCount W₀ ≤ 27 * L + 36`
      have ht1 : thresholdIterCount W₀ ≤ 27 * L + 36 := by
        have hlt : W₀ < 2 ^ (3 * L + 4) := by
          have hp3 : X ^ 3 < (2 ^ (L + 1)) ^ 3 := Nat.pow_lt_pow_left hX_lt (by decide)
          have heq : 2 ^ (3 * L + 4) = 2 * (2 ^ (L + 1)) ^ 3 := by
            rw [← Nat.pow_mul]; rw [show 3 * L + 4 = (L + 1) * 3 + 1 by omega, pow_succ]; ring
          omega
        have hlog : Nat.log 2 W₀ ≤ 3 * L + 3 := nat_log_le_of_lt_pow hlt
        unfold thresholdIterCount; omega
      -- `48 * scalingIterCount (192 * G.n) ≤ 96 * L + 864`
      have ht2 : 48 * scalingIterCount (192 * G.n) ≤ 96 * L + 864 := by
        have hlt : 192 * G.n < 2 ^ (L + 9) := by
          have h1 : 192 * G.n ≤ 256 * X := by nlinarith
          have heq : 2 ^ (L + 9) = 256 * 2 ^ (L + 1) := by ring
          omega
        have hlog : Nat.log 2 (192 * G.n) ≤ L + 8 := nat_log_le_of_lt_pow hlt
        unfold scalingIterCount; omega
      -- `scalingIterCount (4 * (G.n + 1) * W₀) ≤ 8 * L + 16`
      have ht3 : scalingIterCount (4 * (G.n + 1) * W₀) ≤ 8 * L + 16 := by
        have hlt : 4 * (G.n + 1) * W₀ < 2 ^ (4 * L + 8) := by
          have h1 : G.n + 1 ≤ 2 * X := by omega
          have h2 : 4 * (G.n + 1) * W₀ ≤ 16 * X ^ 4 := by
            have ha : (G.n + 1) * W₀ ≤ (2 * X) * (2 * X ^ 3) := Nat.mul_le_mul h1 hW0_le
            have hb : 4 * ((2 * X) * (2 * X ^ 3)) = 16 * X ^ 4 := by ring
            linarith [Nat.mul_le_mul_left 4 ha]
          have hp4 : X ^ 4 < (2 ^ (L + 1)) ^ 4 := Nat.pow_lt_pow_left hX_lt (by decide)
          have heq : 2 ^ (4 * L + 8) = 16 * (2 ^ (L + 1)) ^ 4 := by
            rw [← Nat.pow_mul, show 4 * L + 8 = (L + 1) * 4 + 4 by omega, pow_add]
            ring
          omega
        have hlog : Nat.log 2 (4 * (G.n + 1) * W₀) ≤ 4 * L + 7 := nat_log_le_of_lt_pow hlt
        unfold scalingIterCount; omega
      omega
    refine ⟨fun h => absurd h hW0, ?_⟩
    cases hsp : (scalingSSSP rs dij G s).1 with
    | some d =>
      dsimp only
      exact le_trans hcalls1 (by omega)
    | none =>
      dsimp only
      change ((scalingSSSP rs dij G s).2.1 ++ (findNegCycle rs dij fc G).2.1).length ≤ _
      rw [List.length_append]
      exact le_trans (Nat.add_le_add hcalls1 hcalls2) (by omega)

/-- Real-logarithm `O(log(nW + 2))` bound on the number of calls to `rs`:
`(calls.length : ℝ) ≤ 1055 * Real.logb 2 (G.n * G.maxWeight + 2)`. -/
theorem ssspReduction_calls_le_real {rs : Graph → ℕ → (ℕ → ℕ)} {dij : Graph → ℕ → (ℕ → ℕ)}
    {fc : Graph → Option (List ℕ)}
    (hrs : IsRestrictedSolver rs) (hdij : IsDijkstra dij)
    {G : Graph} (hG : G.IsValid) (s : ℕ) :
    ((ssspReductionCalls rs dij fc G s).length : ℝ) ≤
      1055 * Real.logb 2 ((G.n * G.maxWeight + 2 : ℕ) : ℝ) := by
  have hnat := (ssspReduction_calls_le_nat hrs hdij (fc := fc) hG s).2
  set K := G.n * G.maxWeight + 2
  have hK2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show 2 ≤ K by omega)
  have hlog_ge1 : (1 : ℝ) ≤ Real.logb 2 (K : ℝ) := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hK2
  have hnat_log_le : (Nat.log 2 K : ℝ) ≤ Real.logb 2 (K : ℝ) := by
    have hpow : ((2 ^ Nat.log 2 K : ℕ) : ℝ) ≤ (K : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : K ≠ 0)
    have h1 : Real.logb 2 ((2 ^ Nat.log 2 K : ℕ) : ℝ) ≤ Real.logb 2 (K : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) hpow
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num),
      mul_one] at h1
    exact h1
  have hcast : ((ssspReductionCalls rs dij fc G s).length : ℝ) ≤ 133 * (Nat.log 2 K : ℝ) + 922 := by
    exact_mod_cast hnat
  linarith

/-- Size and weight specification of every `(H, s_H)` call passed to `rs` by `ssspReduction`:
`H` is valid, `H.n ≤ G.n + 2`, `H.m ≤ G.m + 2 * G.n + 1`, `s_H < H.n`, and every edge weight
of `H` lies in `{-1, …, H.n}`. -/
theorem ssspReduction_calls_spec {rs : Graph → ℕ → (ℕ → ℕ)} {dij : Graph → ℕ → (ℕ → ℕ)}
    {fc : Graph → Option (List ℕ)}
    (hrs : IsRestrictedSolver rs) (hdij : IsDijkstra dij)
    {G : Graph} (hG : G.IsValid) (s : ℕ) :
    ∀ c ∈ ssspReductionCalls rs dij fc G s,
      c.1.IsValid ∧ c.1.n ≤ G.n + 2 ∧ c.1.m ≤ G.m + 2 * G.n + 1 ∧
      c.2 < c.1.n ∧ ∀ e ∈ c.1.edges, -1 ≤ e.2.2 ∧ e.2.2 ≤ c.1.n := by
  unfold ssspReductionCalls ssspReduction
  dsimp only
  have hpot := (scalingPotential_bounds hrs hG).2.2.1
  have hfb := (findNegCycle_bounds hrs hdij (fc := fc) hG).2.1
  cases hsp : (scalingSSSP rs dij G s).1 with
  | some d =>
    intro c hc
    rw [scalingSSSP_calls_eq'] at hc
    have h := hpot c hc
    exact ⟨h.1, by omega, by omega, h.2.2.2.2.1, h.2.2.2.2.2⟩
  | none =>
    intro c hc
    rcases List.mem_append.mp hc with h1 | h2
    · rw [scalingSSSP_calls_eq'] at h1
      have h := hpot c h1
      exact ⟨h.1, by omega, by omega, h.2.2.2.2.1, h.2.2.2.2.2⟩
    · exact hfb c h2

/-- Polynomial upper bound on edge weights of every intermediate graph constructed during
`ssspReduction` (for word-size sizing of WordRAM programs). -/
theorem ssspReduction_maxWeight_le {rs : Graph → ℕ → (ℕ → ℕ)} {dij : Graph → ℕ → (ℕ → ℕ)}
    {fc : Graph → Option (List ℕ)}
    (hrs : IsRestrictedSolver rs) (hdij : IsDijkstra dij)
    {G : Graph} (hG : G.IsValid) (s : ℕ) :
    ssspReductionMaxWeight rs dij fc G s ≤ reductionWeightBound G.n G.maxWeight := by
  unfold ssspReductionMaxWeight ssspReduction reductionWeightBound
  dsimp only
  set n := G.n
  set W := G.maxWeight
  set W₀ := (n ^ 3 + 1) * W
  have hW₀_le : W₀ ≤ (n + 1) ^ 3 * W := by
    have h1 : n ^ 3 + 1 ≤ (n + 1) ^ 3 := by
      have : (n + 1) ^ 3 = n ^ 3 + 3 * n ^ 2 + 3 * n + 1 := by ring
      omega
    exact Nat.mul_le_mul_right W h1
  have hm1 : (scalingSSSP rs dij G s).2.2 ≤ 70 * (n + 1) ^ 5 * W + 768 * (n + 1) ^ 2 + 2 := by
    rw [scalingSSSP_maxW_eq']
    have h1 : (scalingPotential rs G).2.2 ≤ 4 * n * W + 12 * n * n * minNegWeight G + 2 :=
      (scalingPotential_bounds hrs hG).2.2.2.1
    have h2 : 12 * n * n * minNegWeight G ≤ 12 * n * n * W :=
      Nat.mul_le_mul_left _ (minNegWeight_le_maxWeight G)
    have h3 : 4 * n + 12 * n * n ≤ 70 * (n + 1) ^ 5 := by
      have h5 : (n + 1) ^ 5 = n ^ 5 + 5 * n ^ 4 + 10 * n ^ 3 + 10 * n ^ 2 + 5 * n + 1 := by ring
      have hsq : 12 * n * n = 12 * n ^ 2 := by ring
      omega
    have h4 : (4 * n + 12 * n * n) * W ≤ 70 * (n + 1) ^ 5 * W := Nat.mul_le_mul_right W h3
    have h5 : 4 * n * W + 12 * n * n * W = (4 * n + 12 * n * n) * W := by ring
    omega
  have hm2 : (findNegCycle rs dij fc G).2.2 ≤ 70 * (n + 1) ^ 5 * W + 768 * (n + 1) ^ 2 + 2 := by
    have h1 : (findNegCycle rs dij fc G).2.2 ≤
        (4 * n + 1) * (W₀ + (12 * n + 1) * W₀) + (4 * n + 12 * n * n) * 48 +
          8 * (n + 1) * W₀ + 12 * (n + 1) * (n + 1) * W₀ + 2 * (n + 1) * W₀ + 2 :=
      (findNegCycle_bounds hrs hdij (fc := fc) hG).2.2.1
    have hc1 : (4 * n + 1) * (12 * n + 2) ≤ 48 * (n + 1) ^ 2 := by
      have hL : (4 * n + 1) * (12 * n + 2) = 48 * n ^ 2 + 20 * n + 2 := by ring
      have hR : 48 * (n + 1) ^ 2 = 48 * n ^ 2 + 96 * n + 48 := by ring
      omega
    have hc2 : (4 * n + 1) * (W₀ + (12 * n + 1) * W₀) = (4 * n + 1) * (12 * n + 2) * W₀ := by
      ring
    have hc3 : 8 * (n + 1) * W₀ + 12 * (n + 1) * (n + 1) * W₀ + 2 * (n + 1) * W₀ ≤
        22 * (n + 1) ^ 2 * W₀ := by
      have h10 : 10 * (n + 1) ≤ 10 * (n + 1) ^ 2 := by
        have : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
        omega
      have hsum : (8 * (n + 1) + 12 * (n + 1) * (n + 1) + 2 * (n + 1)) ≤ 22 * (n + 1) ^ 2 := by
        have hsq : 12 * (n + 1) * (n + 1) = 12 * (n + 1) ^ 2 := by ring
        omega
      have hmul := Nat.mul_le_mul_right W₀ hsum
      have hL : 8 * (n + 1) * W₀ + 12 * (n + 1) * (n + 1) * W₀ + 2 * (n + 1) * W₀ =
          (8 * (n + 1) + 12 * (n + 1) * (n + 1) + 2 * (n + 1)) * W₀ := by ring
      omega
    have hc4 : (4 * n + 1) * (12 * n + 2) * W₀ ≤ 48 * (n + 1) ^ 2 * W₀ :=
      Nat.mul_le_mul_right W₀ hc1
    have hc5 : 70 * (n + 1) ^ 2 * W₀ ≤ 70 * (n + 1) ^ 5 * W := by
      have hmul := Nat.mul_le_mul_left (70 * (n + 1) ^ 2) hW₀_le
      have heq : 70 * (n + 1) ^ 2 * ((n + 1) ^ 3 * W) = 70 * (n + 1) ^ 5 * W := by ring
      omega
    have hc6 : (4 * n + 12 * n * n) * 48 ≤ 768 * (n + 1) ^ 2 := by
      have hL : (4 * n + 12 * n * n) * 48 = 576 * n ^ 2 + 192 * n := by ring
      have hR : 768 * (n + 1) ^ 2 = 768 * n ^ 2 + 1536 * n + 768 := by ring
      omega
    have hsum70 : 48 * (n + 1) ^ 2 * W₀ + 22 * (n + 1) ^ 2 * W₀ = 70 * (n + 1) ^ 2 * W₀ := by ring
    omega
  cases hsp : (scalingSSSP rs dij G s).1 with
  | some d => exact hm1
  | none => exact max_le hm1 hm2

/-- Counts and input specifications of the auxiliary calls to `dij` (at most `1` call on a
valid nonnegative graph of at most `G.n + 1` vertices and `G.m + G.n` edges) and `fc` (at most
`1` call on a valid graph of `G.n` vertices and at most `G.m` edges). -/
theorem ssspReduction_auxCalls_spec {rs : Graph → ℕ → (ℕ → ℕ)} {dij : Graph → ℕ → (ℕ → ℕ)}
    (hrs : IsRestrictedSolver rs) (hdij : IsDijkstra dij)
    {G : Graph} (hG : G.IsValid) {s : ℕ} (hs : s < G.n) :
    (ssspReductionDijCalls rs G s).length ≤ 1 ∧
    (∀ dcall ∈ ssspReductionDijCalls rs G s,
      dcall.1.IsValid ∧ dcall.1.IsNonneg ∧ dcall.1.n ≤ G.n + 1 ∧ dcall.1.m ≤ G.m + G.n ∧
      dcall.2 < dcall.1.n ∧ dcall.1.maxWeight ≤ reductionWeightBound G.n G.maxWeight) ∧
    (ssspReductionCycleCalls rs dij G).length ≤ 1 ∧
    (∀ G₂ ∈ ssspReductionCycleCalls rs dij G, G₂.IsValid ∧ G₂.n = G.n ∧ G₂.m ≤ G.m) := by
  unfold ssspReductionDijCalls ssspReductionCycleCalls
  cases hpot : (scalingPotential rs G).1 with
  | some Φ =>
    refine ⟨by simp, ?_, by simp, by simp⟩
    intro dcall hd
    simp only [List.mem_singleton] at hd
    subst hd
    have hval : (scalingPosGraph G Φ).IsValid :=
      ((scaleWeights_isValid hG (4 * G.n)).adjust Φ).posPart
    have hnn : (scalingPosGraph G Φ).IsNonneg := Graph.isNonneg_posPart _
    have hm : (scalingPosGraph G Φ).m = G.m := by
      unfold scalingPosGraph; rw [posPart_m, adjust_m, scaleWeights_m]
    have hmw : (scalingPosGraph G Φ).maxWeight ≤ reductionWeightBound G.n G.maxWeight := by
      have h1 := (scalingPotential_bounds hrs hG).2.2.2.2 Φ hpot
      have h2 : 12 * G.n * G.n * minNegWeight G ≤ 12 * G.n * G.n * G.maxWeight :=
        Nat.mul_le_mul_left _ (minNegWeight_le_maxWeight G)
      have h3 : 4 * G.n + 12 * G.n * G.n ≤ 70 * (G.n + 1) ^ 5 := by
        have h5 : (G.n + 1) ^ 5 = G.n ^ 5 + 5 * G.n ^ 4 + 10 * G.n ^ 3 + 10 * G.n ^ 2 + 5 * G.n + 1 := by ring
        have hsq : 12 * G.n * G.n = 12 * G.n ^ 2 := by ring
        omega
      have h4 : (4 * G.n + 12 * G.n * G.n) * G.maxWeight ≤ 70 * (G.n + 1) ^ 5 * G.maxWeight :=
        Nat.mul_le_mul_right G.maxWeight h3
      have h5 : 4 * G.n * G.maxWeight + 12 * G.n * G.n * G.maxWeight =
          (4 * G.n + 12 * G.n * G.n) * G.maxWeight := by ring
      unfold reductionWeightBound
      omega
    exact ⟨hval, hnn, by simp [scalingPosGraph, Graph.posPart, Graph.adjust, scaleWeights],
      by dsimp only; omega, hs, hmw⟩
  | none =>
    dsimp only
    set G₀ := scaleWeights G (G.n ^ 3 + 1)
    set Mstar := (slowThreshold rs G₀).1
    set G_sh := shiftWeights G₀ (Mstar : ℤ)
    set G₁ := addSource G_sh
    have hG₀_val : G₀.IsValid := scaleWeights_isValid hG _
    have hth := slowThreshold_spec hrs hG₀_val
    have hGsh_val : G_sh.IsValid := shiftWeights_isValid hG₀_val (Mstar : ℤ)
    have hG₁_val : G₁.IsValid := addSource_isValid hGsh_val
    have hG₁_n : G₁.n = G.n + 1 := rfl
    have hG₁_m : G₁.m = G.m + G.n := by
      rw [show G₁ = addSource G_sh from rfl, addSource_m,
        show G_sh.m = G.m from by rw [shiftWeights_m, scaleWeights_m]]
      rfl
    have hfb := findNegCycle_bounds hrs hdij (fc := fun _ => none) hG
    have hcyc_ok : ∀ G₂ ∈ [findNegCycleGraph2 rs dij G], G₂.IsValid ∧ G₂.n = G.n ∧ G₂.m ≤ G.m := by
      intro G₂ hG₂
      simp only [List.mem_singleton] at hG₂
      subst hG₂
      exact hfb.2.2.2
    cases hpot₁ : (scalingPotential rs G₁).1 with
    | none => exact ⟨by simp, by simp, by simp, hcyc_ok⟩
    | some Φ₁ =>
      refine ⟨by simp, ?_, by simp, hcyc_ok⟩
      intro dcall hd
      simp only [List.mem_singleton] at hd
      subst hd
      have hval : (scalingPosGraph G₁ Φ₁).IsValid :=
        ((scaleWeights_isValid hG₁_val (4 * G₁.n)).adjust Φ₁).posPart
      have hnn : (scalingPosGraph G₁ Φ₁).IsNonneg := Graph.isNonneg_posPart _
      have hm : (scalingPosGraph G₁ Φ₁).m = G.m + G.n := by
        unfold scalingPosGraph; rw [posPart_m, adjust_m, scaleWeights_m, hG₁_m]
      have hmw : (scalingPosGraph G₁ Φ₁).maxWeight ≤ reductionWeightBound G.n G.maxWeight := by
        have h1 := (scalingPotential_bounds hrs hG₁_val).2.2.2.2 Φ₁ hpot₁
        set W₀ := (G.n ^ 3 + 1) * G.maxWeight
        have hG₀_max : G₀.maxWeight ≤ W₀ := scaleWeights_maxWeight_le G _
        have hG₀_neg : minNegWeight G₀ ≤ W₀ := le_trans (minNegWeight_le_maxWeight G₀) hG₀_max
        have hMstar_le : Mstar ≤ W₀ := le_trans hth.2.1 hG₀_neg
        have hG₁_max : G₁.maxWeight ≤ 2 * W₀ := by
          rw [show G₁ = addSource G_sh from rfl, addSource_maxWeight]
          have hs' : G_sh.maxWeight ≤ G₀.maxWeight + Mstar := by
            simpa [G_sh] using shiftWeights_maxWeight_le G₀ (Mstar : ℤ)
          omega
        have hG₁_neg : minNegWeight G₁ ≤ W₀ := by
          rw [show G₁ = addSource G_sh from rfl, addSource_minNegWeight]
          have : minNegWeight G_sh ≤ minNegWeight G₀ := by
            refine minNegWeight_le fun e he => ?_
            rcases List.mem_map.mp he with ⟨e', he', rfl⟩
            dsimp only
            have := neg_minNegWeight_le he'
            omega
          omega
        rw [hG₁_n] at h1
        have h2 : 4 * (G.n + 1) * G₁.maxWeight ≤ 8 * (G.n + 1) * W₀ := by
          have := Nat.mul_le_mul_left (4 * (G.n + 1)) hG₁_max; linarith
        have h3 : 12 * (G.n + 1) * (G.n + 1) * minNegWeight G₁ ≤
            12 * (G.n + 1) * (G.n + 1) * W₀ := Nat.mul_le_mul_left _ hG₁_neg
        have h4 : 8 * (G.n + 1) + 12 * (G.n + 1) * (G.n + 1) ≤ 70 * (G.n + 1) ^ 2 := by
          have hsq : 12 * (G.n + 1) * (G.n + 1) = 12 * (G.n + 1) ^ 2 := by ring
          have hle : G.n + 1 ≤ (G.n + 1) ^ 2 := by
            have heq : (G.n + 1) ^ 2 = G.n ^ 2 + 2 * G.n + 1 := by ring
            omega
          omega
        have h5 : 8 * (G.n + 1) * W₀ + 12 * (G.n + 1) * (G.n + 1) * W₀ ≤
            70 * (G.n + 1) ^ 2 * W₀ := by
          have := Nat.mul_le_mul_right W₀ h4
          have hL : 8 * (G.n + 1) * W₀ + 12 * (G.n + 1) * (G.n + 1) * W₀ =
              (8 * (G.n + 1) + 12 * (G.n + 1) * (G.n + 1)) * W₀ := by ring
          omega
        have hW₀_le : W₀ ≤ (G.n + 1) ^ 3 * G.maxWeight := by
          have : G.n ^ 3 + 1 ≤ (G.n + 1) ^ 3 := by
            have heq : (G.n + 1) ^ 3 = G.n ^ 3 + 3 * G.n ^ 2 + 3 * G.n + 1 := by ring
            omega
          exact Nat.mul_le_mul_right G.maxWeight this
        have h6 : 70 * (G.n + 1) ^ 2 * W₀ ≤ 70 * (G.n + 1) ^ 5 * G.maxWeight := by
          have := Nat.mul_le_mul_left (70 * (G.n + 1) ^ 2) hW₀_le
          have heq : 70 * (G.n + 1) ^ 2 * ((G.n + 1) ^ 3 * G.maxWeight) =
              70 * (G.n + 1) ^ 5 * G.maxWeight := by ring
          omega
        unfold reductionWeightBound
        omega
      exact ⟨hval, hnn, by simp [scalingPosGraph, Graph.posPart, Graph.adjust, scaleWeights, hG₁_n],
        by dsimp only; omega, by simp [scalingPosGraph, Graph.posPart, Graph.adjust, scaleWeights, hG₁_n], hmw⟩

end NegSSSP.Reduction
