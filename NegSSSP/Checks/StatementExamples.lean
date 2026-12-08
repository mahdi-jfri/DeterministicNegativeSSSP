module

public import NegSSSP.Statement.Main

/-!
# Examples of the definitions of the statement

This file checks the definitions of `NegSSSP/Statement/` on small graphs, so that a reader can see
that they mean what the docstrings say.

* `G₁` has one edge `0 → 1` of weight `7`. Its paths are `(0)`, `(1)` and `(0, 1)`. So
  `dist(0, 1) = 7`, `dist(1, 0) = +∞` and `dist(0, 0) = 0`, and `[0, 0, 0, 0, 7]` answers SSSP from
  `0`.
* `G₂` has one loop `0 → 0` of weight `-1`. The path `(0, …, 0)` with `k` edges weighs `-k`, so
  `dist(0, 0) = -∞`. The output cannot write `-∞`, so every answer on `G₂` from `0` is a negative
  cycle, for example `[1, 1, 0]`.
* `G₃` is the triangle `0 → 1 → 2 → 0` with weights `2`, `-5` and `1`, a negative cycle of weight
  `-2`, which answers SSSP from `0` as `[1, 3, 0, 1, 2]`. Going around it twice is not an answer,
  since the cycle of an answer has distinct vertices.
-/

namespace NegSSSP.Examples

open Graph

/-! ## One edge -/

/-- One edge `0 → 1` of weight `7`. -/
def G₁ : Graph := ⟨2, [(0, 1, 7)]⟩

theorem G₁_isValid : G₁.IsValid := by unfold Graph.IsValid G₁; decide

theorem G₁_adj {u v : ℕ} : G₁.Adj u v ↔ u = 0 ∧ v = 1 := by
  simp [Graph.Adj, G₁]

/-- The paths of `G₁` are `(0)`, `(1)` and `(0, 1)`. -/
theorem G₁_paths {p : List ℕ} (h : G₁.IsPath p) : p = [0] ∨ p = [1] ∨ p = [0, 1] := by
  obtain ⟨hne, hv, hc⟩ := h
  rcases p with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  · exact absurd rfl hne
  · have : a < 2 := hv a (by simp)
    interval_cases a <;> simp
  · obtain ⟨rfl, rfl⟩ := G₁_adj.1 (List.isChain_cons_cons.1 hc).1
    simp
  · have h1 := List.isChain_cons_cons.1 hc
    have h2 := List.isChain_cons_cons.1 h1.2
    have := G₁_adj.1 h1.1
    have := G₁_adj.1 h2.1
    omega

theorem G₁_isPath_01 : G₁.IsPathFromTo 0 1 [0, 1] :=
  ⟨⟨by simp, by decide, List.isChain_pair.2 (G₁_adj.2 ⟨rfl, rfl⟩)⟩, rfl, rfl⟩

theorem G₁_isPath_single {u : ℕ} (hu : u < 2) : G₁.IsPathFromTo u u [u] :=
  ⟨⟨by simp, by simpa [G₁] using hu, List.isChain_singleton _⟩, rfl, rfl⟩

/-- `dist(0, 1) = 7`. -/
theorem G₁_dist_01 : G₁.dist 0 1 = ((7 : ℝ) : EReal) := by
  apply le_antisymm
  · refine (iInf₂_le [0, 1] G₁_isPath_01).trans_eq ?_
    rw [show G₁.weight [0, 1] = 7 by decide]
    norm_num
  · refine le_iInf₂ fun p hp => ?_
    rcases G₁_paths hp.1 with rfl | rfl | rfl
    · simp [IsPathFromTo] at hp
    · simp [IsPathFromTo] at hp
    · rw [show G₁.weight [0, 1] = 7 by decide]
      norm_num

/-- `dist(1, 0) = +∞`: no path goes from `1` to `0`. -/
theorem G₁_dist_10 : G₁.dist 1 0 = ⊤ := by
  refine le_antisymm le_top (le_iInf₂ fun p hp => ?_)
  rcases G₁_paths hp.1 with rfl | rfl | rfl <;> simp [IsPathFromTo] at hp

/-- `dist(0, 0) = 0`: the only path from `0` to `0` is `(0)`. -/
theorem G₁_dist_00 : G₁.dist 0 0 = ((0 : ℝ) : EReal) := by
  apply le_antisymm
  · refine (iInf₂_le [0] (G₁_isPath_single (by decide))).trans_eq ?_
    rw [show G₁.weight [0] = 0 by decide]
    norm_num
  · refine le_iInf₂ fun p hp => ?_
    rcases G₁_paths hp.1 with rfl | rfl | rfl
    · rw [show G₁.weight [0] = 0 by decide]
      norm_num
    · simp [IsPathFromTo] at hp
    · simp [IsPathFromTo] at hp

/-- `[0, 0, 0, 0, 7]` answers SSSP on `G₁` from `0`: the distances `0` and `7`. -/
theorem G₁_answer : IsSSSPAnswer G₁ 0 [0, 0, 0, 0, 7] := by
  refine Or.inl ⟨[[0, 0], [0, 7]], rfl, fun v hv => ?_, rfl⟩
  have : v < 2 := hv
  interval_cases v
  · exact Or.inl ⟨0, by rw [G₁_dist_00]; norm_num, by decide⟩
  · exact Or.inl ⟨7, by rw [G₁_dist_01]; norm_num, by decide⟩

/-! ## A negative loop -/

/-- One loop `0 → 0` of weight `-1`. -/
def G₂ : Graph := ⟨1, [(0, 0, -1)]⟩

theorem G₂_isPath (k : ℕ) : G₂.IsPathFromTo 0 0 (List.replicate (k + 1) 0) := by
  refine ⟨⟨by simp, by simp [G₂], ?_⟩, by simp [List.replicate_succ],
    by simp [List.getLast?_replicate]⟩
  induction k with
  | zero => exact List.isChain_singleton _
  | succ k ih =>
    rw [List.replicate_succ]
    exact List.isChain_cons_cons.2 ⟨⟨-1, by simp [G₂]⟩, ih⟩

theorem G₂_weight (k : ℕ) : G₂.weight (List.replicate (k + 1) 0) = -k := by
  simp [Graph.weight, G₂, Graph.wt, List.sum_replicate]

/-- `dist(0, 0) = -∞`: the path `(0, …, 0)` with `k` edges weighs `-k`, for every `k`. -/
theorem G₂_dist : G₂.dist 0 0 = ⊥ := by
  refine (EReal.eq_bot_iff_forall_lt _).2 fun y => ?_
  obtain ⟨k, hk⟩ := exists_nat_gt (-y)
  refine lt_of_le_of_lt (iInf₂_le _ (G₂_isPath k)) ?_
  rw [G₂_weight, EReal.coe_lt_coe_iff]
  push_cast
  linarith

/-- `(0)` is a negative cycle of `G₂`: the path `(0, 0)` weighs `-1`. -/
theorem G₂_isNegCycle : G₂.IsNegCycle [0] :=
  ⟨by simp, 0, rfl, (G₂_isPath 1).1, by
    rw [show [0] ++ [0] = List.replicate 2 0 from rfl, G₂_weight]; norm_num⟩

/-- `[1, 1, 0]` answers SSSP on `G₂` from `0`: the negative cycle `(0)`. -/
theorem G₂_answer : IsSSSPAnswer G₂ 0 [1, 1, 0] :=
  Or.inr ⟨[0], G₂_isNegCycle, rfl⟩

/-- Every answer on `G₂` from `0` is a negative cycle: no two words write `dist(0, 0) = -∞`. -/
theorem G₂_answer_isCycle {out : List ℕ} (h : IsSSSPAnswer G₂ 0 out) : out.head? = some 1 := by
  rcases h with ⟨ws, -, hws, -⟩ | ⟨c, -, rfl⟩
  · rcases hws 0 (by decide) with ⟨z, hz, -⟩ | ⟨hz, -⟩
    · rw [G₂_dist] at hz
      exact absurd hz (EReal.bot_ne_coe _)
    · rw [G₂_dist] at hz
      exact absurd hz bot_ne_top
  · rfl

/-! ## A negative triangle -/

/-- The triangle `0 → 1 → 2 → 0` with weights `2`, `-5` and `1`. -/
def G₃ : Graph := ⟨3, [(0, 1, 2), (1, 2, -5), (2, 0, 1)]⟩

theorem G₃_isValid : G₃.IsValid := by unfold Graph.IsValid G₃; decide

/-- `(0, 1, 2)` is a negative cycle of `G₃`: the path `(0, 1, 2, 0)` weighs `-2`. -/
theorem G₃_isNegCycle : G₃.IsNegCycle [0, 1, 2] := by
  refine ⟨by decide, 0, rfl, ⟨by simp, by decide, ?_⟩, by decide⟩
  simp only [List.cons_append, List.nil_append, List.isChain_cons_cons, List.isChain_singleton,
    and_true]
  exact ⟨⟨2, by simp [G₃]⟩, ⟨-5, by simp [G₃]⟩, ⟨1, by simp [G₃]⟩⟩

/-- `[1, 3, 0, 1, 2]` answers SSSP on `G₃` from `0`: the negative cycle `(0, 1, 2)`. -/
theorem G₃_answer : IsSSSPAnswer G₃ 0 [1, 3, 0, 1, 2] :=
  Or.inr ⟨[0, 1, 2], G₃_isNegCycle, rfl⟩

/-- Going around the triangle twice, `(0, 1, 2, 0, 1, 2)`, is a closed path of weight `-4` but not
a negative cycle in the sense of the statement: its vertices repeat. -/
theorem G₃_not_isNegCycle_twice : ¬ G₃.IsNegCycle [0, 1, 2, 0, 1, 2] :=
  fun h => absurd h.1 (by decide)

/-! ## Words -/

example : encodeInt 5 = [0, 5] := by decide
example : encodeInt (-3) = [1, 3] := by decide
example : G₃.encode = [3, 3, 0, 1, 0, 2, 1, 2, 1, 5, 2, 0, 0, 1] := by decide
example : G₃.maxWeight = 5 := by decide

end NegSSSP.Examples
