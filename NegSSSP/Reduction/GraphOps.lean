module

public import NegSSSP.Graph.Defs

import NegSSSP.Graph.Path
import NegSSSP.Graph.NegCycle
import Mathlib.Tactic.Linarith

/-!
# Named linear-time graph operations for the reduction

This file defines the named `O(m + n)` graph operations used throughout the deterministic
reduction in `NegSSSP/Reduction/`:

* `hasEdge`, `minNegWeight`, `scaleWeights`, `shiftWeights`, `addSource`, `filterEdgesLe`,
  `followPar`, `treeDist`, `findDupPrefix`, `simplifyCycle`, and `HasNegCycle`.

It also proves reduction-specific lemmas on `hasEdge`, `maxWeight`, `minNegWeight`,
uniform edge-weight bounds along paths and cycles, and `HasNegCycle`. General facts about
paths, distances, negative cycles, potentials, and shortest-path trees are imported from
`NegSSSP/Graph/`.
-/

@[expose] public section

namespace NegSSSP.Reduction

open NegSSSP
open NegSSSP.Graph

/-! ## Named linear-time graph operations -/

/-- Decidable check whether `(u, v)` is an edge of `G`. -/
def hasEdge (G : Graph) (u v : ℕ) : Bool :=
  G.edges.any fun e => e.1 = u ∧ e.2.1 = v

/-- The largest magnitude of a negative edge weight in `G`, or `0` if all weights are
nonnegative (`O(m)`). -/
def minNegWeight (G : Graph) : ℕ :=
  (G.edges.map fun e => if e.2.2 < 0 then e.2.2.natAbs else 0).foldr max 0

/-- Multiply every edge weight of `G` by `k : ℕ` (`O(m)`). -/
def scaleWeights (G : Graph) (k : ℕ) : Graph :=
  ⟨G.n, G.edges.map fun e => (e.1, e.2.1, (k : ℤ) * e.2.2)⟩

/-- Add `M : ℤ` to every edge weight of `G`: the graph `G^{+M}` of [BCF23, Section 5] (`O(m)`). -/
def shiftWeights (G : Graph) (M : ℤ) : Graph :=
  ⟨G.n, G.edges.map fun e => (e.1, e.2.1, e.2.2 + M)⟩

/-- Add an artificial source vertex `G.n` with weight-`0` edges to `0, …, G.n - 1` (`O(m + n)`). -/
def addSource (G : Graph) : Graph :=
  ⟨G.n + 1, G.edges ++ (List.range G.n).map fun v => (G.n, v, (0 : ℤ))⟩

/-- Keep only the edges of `G` with weight at most `B` (`O(m)`). -/
def filterEdgesLe (G : Graph) (B : ℤ) : Graph :=
  ⟨G.n, G.edges.filter fun e => e.2.2 ≤ B⟩

/-- Follow parent pointers backward from `v` to `s` for at most `fuel` edges, accumulating
weights in `G`. Returns `none` if `s` is not reached via valid edges of `G` within `fuel` steps. -/
def followPar (G : Graph) (s : ℕ) (par : ℕ → ℕ) : ℕ → ℕ → Option ℤ
  | 0, v => if v = s then some 0 else none
  | fuel + 1, v =>
    if v = s then some 0
    else
      let u := par v
      if u < G.n ∧ hasEdge G u v then
        match followPar G s par fuel u with
        | some d => some (d + G.wt u v)
        | none => none
      else none

/-- Compute distances from `s` along the parent function `par` in `G` (`O(n + m)` via traversal
from `s` on the parent tree; modeled with fuel `G.n - 1`). -/
def treeDist (G : Graph) (s : ℕ) (par : ℕ → ℕ) (v : ℕ) : Option ℤ :=
  if v < G.n then followPar G s par (G.n - 1) v else none

/-- Helper for `simplifyCycle`: scan `rest` with already-seen vertices stored in reverse order
in `seen`; on the first repeat `x`, return the simple cycle starting at `x`. -/
def findDupPrefix : List ℕ → List ℕ → Option (List ℕ)
  | _, [] => none
  | seen, x :: rest =>
    if x ∈ seen then
      some (x :: (seen.takeWhile (· ≠ x)).reverse)
    else
      findDupPrefix (x :: seen) rest

/-- Extract a simple cycle (distinct vertices) from any cycle `c` (`O(|c| + n)`). -/
def simplifyCycle (c : List ℕ) : List ℕ :=
  (findDupPrefix [] c).getD c

/-- `G` contains a (possibly non-simple) cycle of negative weight. -/
def HasNegCycle (G : Graph) : Prop :=
  ∃ c, G.IsCycle c ∧ G.cycleWeight c < 0

end NegSSSP.Reduction

/-! ## Reduction-specific lemmas on `hasEdge`, `maxWeight`, `minNegWeight`, and weight bounds -/

public section

namespace NegSSSP.Reduction

open NegSSSP
open NegSSSP.Graph

theorem hasEdge_iff_adj (G : Graph) (u v : ℕ) : hasEdge G u v = true ↔ G.Adj u v := by
  simp only [hasEdge, List.any_eq_true, decide_eq_true_eq, Graph.Adj]
  constructor
  · rintro ⟨⟨a, b, c⟩, hm, rfl, rfl⟩
    exact ⟨c, hm⟩
  · rintro ⟨c, hm⟩
    exact ⟨(u, v, c), hm, rfl, rfl⟩

/-! ### `maxWeight` and `minNegWeight` -/

private theorem foldr_max_zero_le {l : List ℕ} {B : ℕ} (h : ∀ x ∈ l, x ≤ B) :
    l.foldr max 0 ≤ B := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldr_cons]
    exact max_le (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

private theorem le_foldr_max_zero {l : List ℕ} {x : ℕ} (hx : x ∈ l) :
    x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at hx
  | cons a as ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact le_max_left _ _
    · exact le_trans (ih hx') (le_max_right _ _)

theorem abs_le_maxWeight {G : Graph} {e : ℕ × ℕ × ℤ} (he : e ∈ G.edges) :
    -(G.maxWeight : ℤ) ≤ e.2.2 ∧ e.2.2 ≤ (G.maxWeight : ℤ) := by
  have h := Graph.natAbs_le_maxWeight he
  omega

theorem neg_minNegWeight_le {G : Graph} {e : ℕ × ℕ × ℤ} (he : e ∈ G.edges) :
    -(minNegWeight G : ℤ) ≤ e.2.2 := by
  unfold minNegWeight
  by_cases hneg : e.2.2 < 0
  · have hm : e.2.2.natAbs ∈ G.edges.map fun e => if e.2.2 < 0 then e.2.2.natAbs else 0 :=
      List.mem_map.mpr ⟨e, he, by simp [hneg]⟩
    have hle := le_foldr_max_zero hm
    omega
  · omega

theorem minNegWeight_le {G : Graph} {B : ℕ} (h : ∀ e ∈ G.edges, -(B : ℤ) ≤ e.2.2) :
    minNegWeight G ≤ B :=
  foldr_max_zero_le fun x hx => by
    rcases List.mem_map.mp hx with ⟨e, he, rfl⟩
    have := h e he
    split_ifs <;> omega

theorem minNegWeight_le_maxWeight (G : Graph) : minNegWeight G ≤ G.maxWeight :=
  minNegWeight_le fun _ he => (abs_le_maxWeight he).1

theorem isNonneg_of_minNegWeight_eq_zero {G : Graph} (h : minNegWeight G = 0) : G.IsNonneg := by
  intro e he
  have := neg_minNegWeight_le he
  omega

/-! ### Uniform edge-weight bounds along paths and cycles -/

theorem weight_ge_of_edges_ge {G : Graph} {B : ℤ}
    (hB : ∀ e ∈ G.edges, B ≤ e.2.2) {p : List ℕ} (hp : G.IsPath p) :
    ((p.length - 1 : ℕ) : ℤ) * B ≤ G.weight p := by
  rcases p with _ | ⟨a, rest⟩
  · exact absurd rfl hp.1
  · induction rest generalizing a with
    | nil => simp [Graph.weight_singleton]
    | cons b r ih =>
      have hch := List.isChain_cons_cons.mp hp.2.2
      have hwt : B ≤ G.wt a b := hB _ (Graph.mem_edges_wt_of_adj hch.1)
      have hsub : G.IsPath (b :: r) :=
        ⟨by simp, fun v hv => hp.2.1 v (List.mem_cons_of_mem a hv), hch.2⟩
      have hih := ih b hsub
      rw [Graph.weight_cons_cons]
      simp only [List.length_cons, Nat.add_sub_cancel] at hih ⊢
      push_cast
      linarith

theorem weight_le_of_edges_le {G : Graph} {B : ℤ}
    (hB : ∀ e ∈ G.edges, e.2.2 ≤ B) {p : List ℕ} (hp : G.IsPath p) :
    G.weight p ≤ ((p.length - 1 : ℕ) : ℤ) * B := by
  rcases p with _ | ⟨a, rest⟩
  · exact absurd rfl hp.1
  · induction rest generalizing a with
    | nil => simp [Graph.weight_singleton]
    | cons b r ih =>
      have hch := List.isChain_cons_cons.mp hp.2.2
      have hwt : G.wt a b ≤ B := hB _ (Graph.mem_edges_wt_of_adj hch.1)
      have hsub : G.IsPath (b :: r) :=
        ⟨by simp, fun v hv => hp.2.1 v (List.mem_cons_of_mem a hv), hch.2⟩
      have hih := ih b hsub
      rw [Graph.weight_cons_cons]
      simp only [List.length_cons, Nat.add_sub_cancel] at hih ⊢
      push_cast
      linarith

theorem cycleWeight_ge_of_edges_ge {G : Graph} {B : ℤ}
    (hB : ∀ e ∈ G.edges, B ≤ e.2.2) {c : List ℕ} (hc : G.IsCycle c) :
    (c.length : ℤ) * B ≤ G.cycleWeight c := by
  obtain ⟨v, hv, hp⟩ := Graph.isCycle_iff.mp hc
  rw [Graph.cycleWeight_eq hv]
  have h := weight_ge_of_edges_ge hB hp
  simpa using h

theorem cycleWeight_le_of_edges_le {G : Graph} {B : ℤ}
    (hB : ∀ e ∈ G.edges, e.2.2 ≤ B) {c : List ℕ} (hc : G.IsCycle c) :
    G.cycleWeight c ≤ (c.length : ℤ) * B := by
  obtain ⟨v, hv, hp⟩ := Graph.isCycle_iff.mp hc
  rw [Graph.cycleWeight_eq hv]
  have h := weight_le_of_edges_le hB hp
  simpa using h

/-- `HasNegCycle G` is equivalent to the existence of a simple negative cycle (`IsNegCycle`). -/
theorem hasNegCycle_iff_exists_isNegCycle (G : Graph) :
    HasNegCycle G ↔ ∃ c, G.IsNegCycle c := by
  constructor
  · rintro ⟨c, hc, hw⟩
    obtain ⟨c', hc', _⟩ := Graph.exists_isNegCycle_of_isCycle hc hw
    exact ⟨c', hc'⟩
  · rintro ⟨c, hc⟩
    obtain ⟨hcyc, _, hw⟩ := Graph.isNegCycle_iff.mp hc
    exact ⟨c, hcyc, hw⟩

/-- Convenience wrapper around `Graph.dist_triangle_of_reaches` for integer distances along an
edge. -/
theorem dist_triangle_int {G : Graph} (hG : G.IsValid) {s u v : ℕ} {du dv : ℤ}
    (hdu : G.dist s u = ((du : ℝ) : EReal)) (hdv : G.dist s v = ((dv : ℝ) : EReal))
    (hadj : G.Adj u v) : dv ≤ du + G.wt u v := by
  have hsu : G.Reaches s u := Graph.dist_ne_top_iff.mp (by rw [hdu]; exact EReal.coe_ne_top _)
  have huv : G.Reaches u v := hG.reaches_of_adj hadj
  have htri := Graph.dist_triangle_of_reaches hsu huv
  have huv_le : G.dist u v ≤ ((G.wt u v : ℝ) : EReal) := by
    have h := Graph.dist_le_weight (hG.isPathFromTo_pair hadj)
    rwa [Graph.weight_pair] at h
  have hle : ((dv : ℝ) : EReal) ≤ ((du : ℝ) : EReal) + ((G.wt u v : ℝ) : EReal) := by
    calc ((dv : ℝ) : EReal) = G.dist s v := hdv.symm
      _ ≤ G.dist s u + G.dist u v := htri
      _ ≤ ((du : ℝ) : EReal) + ((G.wt u v : ℝ) : EReal) := by
          rw [hdu]; exact add_le_add le_rfl huv_le
  rw [← EReal.coe_add] at hle
  have hreal : (dv : ℝ) ≤ (du : ℝ) + (G.wt u v : ℝ) := EReal.coe_le_coe_iff.mp hle
  exact_mod_cast hreal

end NegSSSP.Reduction
