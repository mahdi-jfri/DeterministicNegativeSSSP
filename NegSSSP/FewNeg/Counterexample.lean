module

public import NegSSSP.FewNeg.Lemma55
import Mathlib.Data.EReal.Operations

/-!
# Counterexample to running plain Dijkstra on the layered graph `G'` of Lemma 5.5

This file formalizes the counterexample to Appendix A's use of plain Dijkstra in Lemma 5.5
(see `corrections/paper.md`, entry 9).

In Appendix A (proof of Lemma 5.5), the paper builds the `(k + 1)`-layer graph `G'` and writes:
"Run Dijkstra's algorithm from `s_1` in `G'`, and return `min_{i ∈ [k+1]} dist_{G'}(s_1, u_i)` as
`dist_G(s, u)`." However, `G'` contains negative interlayer edges, on which Dijkstra's algorithm
(settling each vertex at most once in order of tentative distance) can settle a vertex before its
shortest path arrives through a negative interlayer edge.

## The counterexample

Take `k = 1`, `s = 0`, and the 4-vertex DAG `cexGraph` with edges:
- `0 → 1` of weight `1`
- `0 → 2` of weight `-1`
- `1 → 2` of weight `-3`
- `2 → 3` of weight `0`

Every edge goes strictly upward (`u < v`), so `cexGraph` is acyclic (no negative cycle) and every
path uses at most one edge entering vertex `2`, hence at most `1` negative edge. The true distances
from `0` are `0, 1, -2, -2`.

In the 2-layer graph `cexLayered = layeredGraph cexGraph 1` (layer 0 = `{0, 1, 2, 3}`, layer 1 =
`{4, 5, 6, 7}`), the edges reachable from `s_1 = 0` are:
- `0 → 1` (weight `1`, layer 0),
- `0 → 6` (weight `-1`, interlayer),
- `1 → 6` (weight `-3`, interlayer),
- `6 → 7` (weight `0`, layer 1).

Plain Dijkstra from `0`:
1. Settles `0` (distance `0`) and relaxes `1` to `1` and `6` to `-1`.
2. Settles `6` (minimum unsettled distance `-1 < 1`) and relaxes `7` to `-1`.
3. Settles `7` (minimum unsettled distance `-1 < 1`).
4. Settles `1` (distance `1`). The edge `1 → 6` has weight `-3`, giving `1 + (-3) = -2 < -1`, but
   `6` is already settled.

Thus standard Dijkstra (which skips settled vertices) returns `-1` for both `6` and `7` (and `+∞`
for `2` and `3`), giving `-1 ≠ -2` for vertices `2` and `3`. Even the variant that updates the
tentative distance of an already-settled vertex without re-inserting it into the queue leaves
`7` at `-1 ≠ -2` (giving `-1 ≠ -2` for vertex `3`).

The fix formalized in `NegSSSP/FewNeg/Lemma55.lean` applies Lemma 5.4 to `G'` instead of plain
Dijkstra, using `layeredGraph_scc_edges_nonneg`.
-/

namespace NegSSSP.FewNeg

open NegSSSP

/-! ## Counterexample graph and plain Dijkstra model -/

@[expose] public section

/-- The 4-vertex, 4-edge DAG counterexample: `(0, 1, 1)`, `(0, 2, -1)`, `(1, 2, -3)`, `(2, 3, 0)`. -/
def cexGraph : Graph :=
  ⟨4, [(0, 1, 1), (0, 2, -1), (1, 2, -3), (2, 3, 0)]⟩

/-- The 2-layer graph `G'` built by Lemma 5.5 for `cexGraph` and `k = 1`. -/
def cexLayered : Graph :=
  layeredGraph cexGraph 1

/-- Order on `Option ℤ` with `none` representing `+∞`. -/
def optIntLt : Option ℤ → Option ℤ → Bool
  | some a, some b => decide (a < b)
  | some _, none => true
  | none, _ => false

/-- Minimum on `Option ℤ` with `none` representing `+∞`. -/
def optIntMin : Option ℤ → Option ℤ → Option ℤ
  | some a, some b => some (min a b)
  | some a, none => some a
  | none, b => b

/-- Convert an `Option ℤ` distance (`none = +∞`) to `EReal`. -/
noncomputable def optIntToEReal : Option ℤ → EReal
  | some z => ((z : ℝ) : EReal)
  | none => ⊤

/-- One step of plain Dijkstra on a graph with `n` vertices and edge list `es`: pick the unsettled
vertex `< n` of minimum finite tentative distance, mark it settled, and relax its outgoing edges
(if `relaxSettled = false`, only into unsettled vertices; if `relaxSettled = true`, updating
distances of settled vertices too, without re-opening them). -/
def plainDijkstraStep (relaxSettled : Bool) (n : ℕ) (es : List (ℕ × ℕ × ℤ))
    (state : List (Option ℤ) × List ℕ) : List (Option ℤ) × List ℕ :=
  let (dist, settled) := state
  let best : Option (ℕ × ℤ) :=
    (List.range n).foldl (fun acc v =>
      if settled.contains v then acc
      else match dist.getD v none with
        | none => acc
        | some dv =>
          match acc with
          | none => some (v, dv)
          | some (_, db) => if dv < db then some (v, dv) else acc) none
  match best with
  | none => (dist, settled)
  | some (u, du) =>
    let settled' := u :: settled
    let dist' := es.foldl (fun d e =>
      if e.1 == u && (relaxSettled || !(settled'.contains e.2.1)) then
        d.set e.2.1 (optIntMin (d.getD e.2.1 none) (some (du + e.2.2)))
      else d) dist
    (dist', settled')

/-- Run plain Dijkstra from source `s` for `G.n` settling iterations, returning the final array of
`Option ℤ` tentative distances. -/
def plainDijkstraTable (relaxSettled : Bool) (G : Graph) (s : ℕ) : List (Option ℤ) :=
  let es := G.edges
  let init : List (Option ℤ) := (List.replicate G.n none).set s (some 0)
  ((List.range G.n).foldl (fun st _ => plainDijkstraStep relaxSettled G.n es st) (init, [])).1

/-- Plain Dijkstra's computed distance in `EReal` from `s` to `v`. -/
noncomputable def plainDijkstraDist (relaxSettled : Bool) (G : Graph) (s v : ℕ) : EReal :=
  optIntToEReal ((plainDijkstraTable relaxSettled G s).getD v none)

end

/-! ## Private helper lemmas for `cexGraph` and `cexLayered` -/

section Helpers

private lemma cexGraph_edge_lt {u v : ℕ} (hadj : cexGraph.Adj u v) : u < v := by
  obtain ⟨c, hc⟩ := hadj
  simp only [cexGraph, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hc
  rcases hc with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> omega

private lemma chain_lt_head_lt_last {l : List ℕ} {a b : ℕ}
    (hch : l.IsChain (· < ·)) (hlen : 2 ≤ l.length)
    (hh : l.head? = some a) (hl : l.getLast? = some b) : a < b := by
  induction l generalizing a with
  | nil => simp at hlen
  | cons x rest ih =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    cases rest with
    | nil => simp at hlen
    | cons y tail =>
      obtain ⟨hxy, hch'⟩ := List.isChain_cons_cons.1 hch
      cases tail with
      | nil =>
        simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hl
        subst hl
        exact hxy
      | cons z zs =>
        have hl' : (y :: z :: zs).getLast? = some b := by simpa using hl
        exact lt_trans hxy (ih hch' (by simp) rfl hl')

private lemma cexGraph_neg_edge_head {u v : ℕ} (hadj : cexGraph.Adj u v)
    (hneg : cexGraph.wt u v < 0) : v = 2 := by
  obtain ⟨c, hc⟩ := hadj
  simp only [cexGraph, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hc
  rcases hc with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
  · exfalso; revert hneg; decide
  · rfl
  · rfl
  · exfalso; revert hneg; decide

private lemma cexGraph_negCount_zero_of_ge_two {p : List ℕ} (hch : p.IsChain cexGraph.Adj)
    (hge : ∀ v ∈ p, 2 ≤ v) : cexGraph.negCount p = 0 := by
  induction p with
  | nil => simp [Graph.negCount]
  | cons a rest ih =>
    cases rest with
    | nil => simp [Graph.negCount]
    | cons b tail =>
      obtain ⟨hadj, hch'⟩ := List.isChain_cons_cons.1 hch
      have ha : 2 ≤ a := hge a List.mem_cons_self
      have hlt : a < b := cexGraph_edge_lt hadj
      have hnn : ¬ cexGraph.wt a b < 0 := fun hneg => by
        have := cexGraph_neg_edge_head hadj hneg
        omega
      have hih := ih hch' fun v hv => hge v (List.mem_cons_of_mem _ hv)
      unfold Graph.negCount at hih ⊢
      simp only [List.tail_cons, List.zip_cons_cons, List.filter_cons,
        decide_eq_false hnn, Bool.false_eq_true, ↓reduceIte]
      exact hih

private lemma chain_lt_head_le {a : ℕ} {rest : List ℕ} (hch : (a :: rest).IsChain (· < ·)) :
    ∀ v ∈ a :: rest, a ≤ v := by
  induction rest generalizing a with
  | nil => intro v hv; simp at hv; omega
  | cons b bs ih =>
    obtain ⟨hab, hch'⟩ := List.isChain_cons_cons.1 hch
    intro v hv
    rcases List.mem_cons.1 hv with rfl | hmem
    · exact le_rfl
    · exact le_trans (le_of_lt hab) (ih hch' v hmem)

private lemma cexGraph_negCount_le_one_all {p : List ℕ} (hch : p.IsChain cexGraph.Adj) :
    cexGraph.negCount p ≤ 1 := by
  induction p with
  | nil => simp [Graph.negCount]
  | cons a rest ih =>
    cases rest with
    | nil => simp [Graph.negCount]
    | cons b tail =>
      obtain ⟨hadj, hch'⟩ := List.isChain_cons_cons.1 hch
      by_cases hneg : cexGraph.wt a b < 0
      · have hb : b = 2 := cexGraph_neg_edge_head hadj hneg
        subst hb
        have hge : ∀ v ∈ 2 :: tail, 2 ≤ v :=
          chain_lt_head_le (hch'.imp fun _ _ h => cexGraph_edge_lt h)
        have h0 := cexGraph_negCount_zero_of_ge_two hch' hge
        unfold Graph.negCount at h0 ⊢
        simp only [List.tail_cons, List.zip_cons_cons, List.filter_cons,
          decide_eq_true hneg, ↓reduceIte, List.length_cons]
        rw [List.tail_cons] at h0
        omega
      · have hih := ih hch'
        unfold Graph.negCount at hih ⊢
        simp only [List.tail_cons, List.zip_cons_cons, List.filter_cons,
          decide_eq_false hneg, Bool.false_eq_true, ↓reduceIte]
        exact hih

private lemma cexGraph_adj_0 {v : ℕ} (h : cexGraph.Adj 0 v) : v = 1 ∨ v = 2 := by
  obtain ⟨c, hc⟩ := h
  simp only [cexGraph, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hc
  rcases hc with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ <;> omega

private lemma cexGraph_adj_1 {v : ℕ} (h : cexGraph.Adj 1 v) : v = 2 := by
  obtain ⟨c, hc⟩ := h
  simp only [cexGraph, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hc
  rcases hc with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, rfl, _⟩ | ⟨h0, _⟩ <;> omega

private lemma cexGraph_adj_2 {v : ℕ} (h : cexGraph.Adj 2 v) : v = 3 := by
  obtain ⟨c, hc⟩ := h
  simp only [cexGraph, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hc
  rcases hc with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, rfl, _⟩ <;> omega

private lemma cexGraph_adj_3 {v : ℕ} (h : cexGraph.Adj 3 v) : False := by
  obtain ⟨c, hc⟩ := h
  simp only [cexGraph, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hc
  rcases hc with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ <;> omega

private lemma cexGraph_paths_from_zero {p : List ℕ} (hp : cexGraph.IsPath p)
    (hh : p.head? = some 0) :
    p = [0] ∨ p = [0, 1] ∨ p = [0, 2] ∨ p = [0, 1, 2] ∨ p = [0, 2, 3] ∨ p = [0, 1, 2, 3] := by
  obtain ⟨hne, _, hch⟩ := hp
  cases p with
  | nil => exact absurd rfl hne
  | cons a rest =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    cases rest with
    | nil => simp
    | cons b r1 =>
      obtain ⟨h0b, hch1⟩ := List.isChain_cons_cons.1 hch
      rcases cexGraph_adj_0 h0b with rfl | rfl
      · cases r1 with
        | nil => simp
        | cons c r2 =>
          obtain ⟨h1c, hch2⟩ := List.isChain_cons_cons.1 hch1
          obtain rfl := cexGraph_adj_1 h1c
          cases r2 with
          | nil => simp
          | cons d r3 =>
            obtain ⟨h2d, hch3⟩ := List.isChain_cons_cons.1 hch2
            obtain rfl := cexGraph_adj_2 h2d
            cases r3 with
            | nil => simp
            | cons e _ => exact absurd (List.isChain_cons_cons.1 hch3).1 cexGraph_adj_3
      · cases r1 with
        | nil => simp
        | cons c r2 =>
          obtain ⟨h2c, hch2⟩ := List.isChain_cons_cons.1 hch1
          obtain rfl := cexGraph_adj_2 h2c
          cases r2 with
          | nil => simp
          | cons d _ => exact absurd (List.isChain_cons_cons.1 hch2).1 cexGraph_adj_3

private lemma cexLayered_edges_eq :
    cexLayered.edges =
      [(0, 1, 1), (2, 3, 0), (4, 5, 1), (6, 7, 0), (0, 6, -1), (1, 6, -3)] := rfl

private lemma cexLayered_adj_cases {x y : ℕ} (hadj : cexLayered.Adj x y) :
    (x = 0 ∧ y = 1) ∨ (x = 2 ∧ y = 3) ∨ (x = 4 ∧ y = 5) ∨ (x = 6 ∧ y = 7) ∨
    (x = 0 ∧ y = 6) ∨ (x = 1 ∧ y = 6) := by
  obtain ⟨c, hc⟩ := hadj
  rw [cexLayered_edges_eq] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hc
  rcases hc with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ |
    ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> simp

private lemma cexLayered_adj_0 {v : ℕ} (h : cexLayered.Adj 0 v) : v = 1 ∨ v = 6 := by
  rcases cexLayered_adj_cases h with
    ⟨_, rfl⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, rfl⟩ | ⟨h0, _⟩ <;> omega

private lemma cexLayered_adj_1 {v : ℕ} (h : cexLayered.Adj 1 v) : v = 6 := by
  rcases cexLayered_adj_cases h with
    ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, rfl⟩ <;> omega

private lemma cexLayered_adj_6 {v : ℕ} (h : cexLayered.Adj 6 v) : v = 7 := by
  rcases cexLayered_adj_cases h with
    ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, rfl⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ <;> omega

private lemma cexLayered_adj_7 {v : ℕ} (h : cexLayered.Adj 7 v) : False := by
  rcases cexLayered_adj_cases h with
    ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ <;> omega

private lemma cexLayered_paths_from_zero {p : List ℕ} (hp : cexLayered.IsPath p)
    (hh : p.head? = some 0) :
    p = [0] ∨ p = [0, 1] ∨ p = [0, 6] ∨ p = [0, 1, 6] ∨ p = [0, 6, 7] ∨ p = [0, 1, 6, 7] := by
  obtain ⟨hne, _, hch⟩ := hp
  cases p with
  | nil => exact absurd rfl hne
  | cons a rest =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    cases rest with
    | nil => simp
    | cons b r1 =>
      obtain ⟨h0b, hch1⟩ := List.isChain_cons_cons.1 hch
      rcases cexLayered_adj_0 h0b with rfl | rfl
      · cases r1 with
        | nil => simp
        | cons c r2 =>
          obtain ⟨h1c, hch2⟩ := List.isChain_cons_cons.1 hch1
          obtain rfl := cexLayered_adj_1 h1c
          cases r2 with
          | nil => simp
          | cons d r3 =>
            obtain ⟨h6d, hch3⟩ := List.isChain_cons_cons.1 hch2
            obtain rfl := cexLayered_adj_6 h6d
            cases r3 with
            | nil => simp
            | cons e _ => exact absurd (List.isChain_cons_cons.1 hch3).1 cexLayered_adj_7
      · cases r1 with
        | nil => simp
        | cons c r2 =>
          obtain ⟨h6c, hch2⟩ := List.isChain_cons_cons.1 hch1
          obtain rfl := cexLayered_adj_6 h6c
          cases r2 with
          | nil => simp
          | cons d _ => exact absurd (List.isChain_cons_cons.1 hch2).1 cexLayered_adj_7

end Helpers

/-! ## Public counterexample theorems -/

public section

/-- `cexGraph` is a valid graph. -/
theorem cexGraph_isValid : cexGraph.IsValid := by
  unfold Graph.IsValid cexGraph
  decide

/-- `cexGraph` has no negative cycle (in fact it is acyclic: every edge increases the vertex
index). -/
theorem cexGraph_no_negCycle : ∀ c, ¬ cexGraph.IsNegCycle c := by
  rintro c ⟨_, v, hv, hpath, _⟩
  have hne : c ≠ [] := by intro h; simp [h] at hv
  have hch : (c ++ [v]).IsChain (· < ·) := hpath.2.2.imp fun _ _ h => cexGraph_edge_lt h
  have hlen : 2 ≤ (c ++ [v]).length := by cases c with | nil => exact absurd rfl hne | cons _ _ => simp
  have hhead : (c ++ [v]).head? = some v := by rw [List.head?_append_of_ne_nil _ hne, hv]
  have hlast : (c ++ [v]).getLast? = some v := by
    rw [List.getLast?_append_of_ne_nil _ (by simp)]; simp
  exact lt_irrefl v (chain_lt_head_lt_last hch hlen hhead hlast)

/-- Every (shortest) path from `0` in `cexGraph` uses at most `1` negative edge. -/
theorem cexGraph_shortest_negCount_le_one :
    ∀ v < cexGraph.n, ∀ p, cexGraph.IsShortestPath 0 v p → cexGraph.negCount p ≤ 1 :=
  fun _ _ _ hp => cexGraph_negCount_le_one_all hp.1.1.2.2

/-- True distance in `cexGraph`: `dist(0, 2) = -2` (via `0 → 1 → 2`). -/
theorem cexGraph_dist_0_2 : cexGraph.dist 0 2 = ((-2 : ℝ) : EReal) := by
  have hp012 : cexGraph.IsPathFromTo 0 2 [0, 1, 2] := by
    refine ⟨⟨by simp, by decide, ?_⟩, rfl, rfl⟩
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨⟨1, by simp [cexGraph]⟩, ⟨-3, by simp [cexGraph]⟩⟩
  apply le_antisymm
  · refine (iInf₂_le [0, 1, 2] hp012).trans_eq ?_
    rw [show cexGraph.weight [0, 1, 2] = -2 by decide]
    norm_num
  · refine le_iInf₂ fun p hp => ?_
    rcases cexGraph_paths_from_zero hp.1 hp.2.1 with
      rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Graph.IsPathFromTo] at hp
    · rw [show cexGraph.weight [0, 2] = -1 by decide]
      exact_mod_cast (by norm_num : (-2 : ℝ) ≤ -1)
    · rw [show cexGraph.weight [0, 1, 2] = -2 by decide]; norm_num

/-- True distance in `cexGraph`: `dist(0, 3) = -2` (via `0 → 1 → 2 → 3`). -/
theorem cexGraph_dist_0_3 : cexGraph.dist 0 3 = ((-2 : ℝ) : EReal) := by
  have hp0123 : cexGraph.IsPathFromTo 0 3 [0, 1, 2, 3] := by
    refine ⟨⟨by simp, by decide, ?_⟩, rfl, rfl⟩
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨⟨1, by simp [cexGraph]⟩, ⟨-3, by simp [cexGraph]⟩, ⟨0, by simp [cexGraph]⟩⟩
  apply le_antisymm
  · refine (iInf₂_le [0, 1, 2, 3] hp0123).trans_eq ?_
    rw [show cexGraph.weight [0, 1, 2, 3] = -2 by decide]
    norm_num
  · refine le_iInf₂ fun p hp => ?_
    rcases cexGraph_paths_from_zero hp.1 hp.2.1 with
      rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Graph.IsPathFromTo] at hp
    · rw [show cexGraph.weight [0, 2, 3] = -1 by decide]
      exact_mod_cast (by norm_num : (-2 : ℝ) ≤ -1)
    · rw [show cexGraph.weight [0, 1, 2, 3] = -2 by decide]; norm_num

/-- True distance in `cexLayered`: `dist(0, 6) = -2` (copy of vertex `2` in layer 1). -/
theorem cexLayered_dist_0_6 : cexLayered.dist 0 6 = ((-2 : ℝ) : EReal) := by
  have hp016 : cexLayered.IsPathFromTo 0 6 [0, 1, 6] := by
    refine ⟨⟨by simp, by decide, ?_⟩, rfl, rfl⟩
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨⟨1, by rw [cexLayered_edges_eq]; simp⟩, ⟨-3, by rw [cexLayered_edges_eq]; simp⟩⟩
  apply le_antisymm
  · refine (iInf₂_le [0, 1, 6] hp016).trans_eq ?_
    rw [show cexLayered.weight [0, 1, 6] = -2 by decide]
    norm_num
  · refine le_iInf₂ fun p hp => ?_
    rcases cexLayered_paths_from_zero hp.1 hp.2.1 with
      rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Graph.IsPathFromTo] at hp
    · rw [show cexLayered.weight [0, 6] = -1 by decide]
      exact_mod_cast (by norm_num : (-2 : ℝ) ≤ -1)
    · rw [show cexLayered.weight [0, 1, 6] = -2 by decide]; norm_num

/-- True distance in `cexLayered`: `dist(0, 7) = -2` (copy of vertex `3` in layer 1). -/
theorem cexLayered_dist_0_7 : cexLayered.dist 0 7 = ((-2 : ℝ) : EReal) := by
  have hp0167 : cexLayered.IsPathFromTo 0 7 [0, 1, 6, 7] := by
    refine ⟨⟨by simp, by decide, ?_⟩, rfl, rfl⟩
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨⟨1, by rw [cexLayered_edges_eq]; simp⟩, ⟨-3, by rw [cexLayered_edges_eq]; simp⟩,
      ⟨0, by rw [cexLayered_edges_eq]; simp⟩⟩
  apply le_antisymm
  · refine (iInf₂_le [0, 1, 6, 7] hp0167).trans_eq ?_
    rw [show cexLayered.weight [0, 1, 6, 7] = -2 by decide]
    norm_num
  · refine le_iInf₂ fun p hp => ?_
    rcases cexLayered_paths_from_zero hp.1 hp.2.1 with
      rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Graph.IsPathFromTo] at hp
    · rw [show cexLayered.weight [0, 6, 7] = -1 by decide]
      exact_mod_cast (by norm_num : (-2 : ℝ) ≤ -1)
    · rw [show cexLayered.weight [0, 1, 6, 7] = -2 by decide]; norm_num

/-- Standard plain Dijkstra (skipping settled vertices) on `cexLayered` from `0` computes
`[some 0, some 1, none, none, none, none, some (-1), some (-1)]`: it settles `6` and `7` at `-1`
before settling `1` at `1`. -/
theorem cexLayered_plainDijkstra_skip_table :
    plainDijkstraTable false cexLayered 0 =
      [some 0, some 1, none, none, none, none, some (-1), some (-1)] := by
  rfl

/-- Even the variant of plain Dijkstra that updates tentative distances of already-settled vertices
(without re-inserting them into the priority queue) computes
`[some 0, some 1, none, none, none, none, some (-2), some (-1)]`: vertex `7` retains the stale
distance `-1`. -/
theorem cexLayered_plainDijkstra_relaxAll_table :
    plainDijkstraTable true cexLayered 0 =
      [some 0, some 1, none, none, none, none, some (-2), some (-1)] := by
  rfl

/-- **Counterexample (standard Dijkstra)**: running plain Dijkstra on `cexLayered` gives the
wrong distance `-1 ≠ -2` for `6` (`2` in layer 1), and taking the layer minimum gives the wrong
distance `-1 ≠ -2 = dist_{cexGraph}(0, 2)` for vertex `2` (and similarly `-1 ≠ -2` for vertex `3`). -/
theorem cexLayered_plainDijkstra_wrong_skip :
    plainDijkstraDist false cexLayered 0 6 ≠ cexLayered.dist 0 6 ∧
    lemma55MinDist cexGraph 1 (plainDijkstraDist false cexLayered 0) 2 ≠ cexGraph.dist 0 2 ∧
    lemma55MinDist cexGraph 1 (plainDijkstraDist false cexLayered 0) 3 ≠ cexGraph.dist 0 3 := by
  have htab := cexLayered_plainDijkstra_skip_table
  have h2 : plainDijkstraDist false cexLayered 0 2 = ⊤ := by
    simp [plainDijkstraDist, htab, optIntToEReal]
  have h3 : plainDijkstraDist false cexLayered 0 3 = ⊤ := by
    simp [plainDijkstraDist, htab, optIntToEReal]
  have h6 : plainDijkstraDist false cexLayered 0 6 = ((-1 : ℝ) : EReal) := by
    simp [plainDijkstraDist, htab, optIntToEReal]
  have h7 : plainDijkstraDist false cexLayered 0 7 = ((-1 : ℝ) : EReal) := by
    simp [plainDijkstraDist, htab, optIntToEReal]
  have hmin2 : lemma55MinDist cexGraph 1 (plainDijkstraDist false cexLayered 0) 2 =
      ((-1 : ℝ) : EReal) := by
    simp [lemma55MinDist, List.range_succ, cexGraph, layerVertex, h2, h6]
  have hmin3 : lemma55MinDist cexGraph 1 (plainDijkstraDist false cexLayered 0) 3 =
      ((-1 : ℝ) : EReal) := by
    simp [lemma55MinDist, List.range_succ, cexGraph, layerVertex, h3, h7]
  rw [h6, cexLayered_dist_0_6, hmin2, cexGraph_dist_0_2, hmin3, cexGraph_dist_0_3]
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> norm_cast at h

/-- **Counterexample (relax-settled variant)**: even if plain Dijkstra overwrites the
distance of already-settled vertices without re-opening them, `7` (`3` in layer 1) still gets
`-1 ≠ -2`, so the returned distance for vertex `3` is `-1 ≠ -2 = dist_{cexGraph}(0, 3)`. -/
theorem cexLayered_plainDijkstra_wrong_relaxAll :
    plainDijkstraDist true cexLayered 0 7 ≠ cexLayered.dist 0 7 ∧
    lemma55MinDist cexGraph 1 (plainDijkstraDist true cexLayered 0) 3 ≠ cexGraph.dist 0 3 := by
  have htab := cexLayered_plainDijkstra_relaxAll_table
  have h3 : plainDijkstraDist true cexLayered 0 3 = ⊤ := by
    simp [plainDijkstraDist, htab, optIntToEReal]
  have h7 : plainDijkstraDist true cexLayered 0 7 = ((-1 : ℝ) : EReal) := by
    simp [plainDijkstraDist, htab, optIntToEReal]
  have hmin3 : lemma55MinDist cexGraph 1 (plainDijkstraDist true cexLayered 0) 3 =
      ((-1 : ℝ) : EReal) := by
    simp [lemma55MinDist, List.range_succ, cexGraph, layerVertex, h3, h7]
  rw [h7, cexLayered_dist_0_7, hmin3, cexGraph_dist_0_3]
  refine ⟨?_, ?_⟩ <;> intro h <;> norm_cast at h

/-- By contrast, Lemma 5.4 applies to `cexLayered` (all intra-SCC edges are nonnegative) and our
fixed Lemma 5.5 model recovers the exact distances `dist(0, 2) = -2` and `dist(0, 3) = -2`. -/
theorem cexGraph_lemma_5_5_fix_correct {comp' : ℕ → ℕ} (htopo' : cexLayered.IsTopoSCC comp')
    {dφ' : ℕ → EReal}
    (hdφ' : ∀ x < cexLayered.n,
      dφ' x = (cexLayered.adjust (lemma54Potential cexLayered comp')).dist
        (layerVertex cexGraph.n 0 0) x) :
    lemma55Dist cexGraph 1 comp' 0 dφ' 2 = ((-2 : ℝ) : EReal) ∧
    lemma55Dist cexGraph 1 comp' 0 dφ' 3 = ((-2 : ℝ) : EReal) := by
  have h := lemma_5_5 cexGraph_isValid cexGraph_no_negCycle (show 0 < cexGraph.n by decide) 1
    cexGraph_shortest_negCount_le_one htopo' hdφ'
  exact ⟨(h 2 (by decide)).trans cexGraph_dist_0_2, (h 3 (by decide)).trans cexGraph_dist_0_3⟩

end

end NegSSSP.FewNeg
