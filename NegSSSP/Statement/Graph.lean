module

public import Mathlib.Data.EReal.Basic

/-!
# Weighted directed graphs, paths and distances

This file defines the graph notions in the statement of Theorem 1.1 of B. Haeupler,
Y. Jiang and T. Saranurak, *Deterministic Negative-Weight Shortest Paths in Nearly Linear Time
via Path Covers* (arXiv:2511.08551v1), from Section 3 ("Preliminaries"):

> All graphs of this paper, unless specified, are directed graphs with edge weights, denoted by
> `G = (V, E, w)`. We assume edge weights are integers within the range `[-W, W]`. […] For a cycle
> or path `H`, we use `w(H)` to denote the sum of weights of edges on the cycle or path, and `|H|`
> to denote the number of edges on the cycle or path (note that a path can have repeated edges;
> in this case, both the weight and the number of such an edge are counted multiple times). […]
> In many cases of this paper, a path is not a simple path, so a path can have repeated vertices
> (but usually a shortest path is a simple path).

> We use `dist_G(s, t)` to denote the distance from `s` to `t`. […] We allow distance to be `+∞`
> (in the case of not connected) or `−∞` (in the case of reaching a negative cycle) so that every
> distance is well-defined.

How the definitions read the paper:

* A graph is given as the input of an algorithm: the vertices `0, …, n - 1` and a list of edges,
  each with its tail, its head and its weight. The paper writes `w(u, v)` for the weight of the
  edge `(u, v)`, so `E` is a set of ordered pairs: no two edges have the same tail and the same
  head (`Graph.IsValid`). An edge may be a loop `(v, v)`. The number of edges is `m`
  (`Graph.m`).
* A path (`Graph.IsPath`) is a nonempty list of vertices `(v_1, …, v_z)` in which each
  `(v_i, v_{i+1})` is an edge. Vertices and edges may repeat. Its weight `w(p)` (`Graph.weight`)
  is the sum of the weights of its `z - 1` edges, each counted as often as the path uses it. A
  path from `s` to `t` has `Start(p) = s` and `End(p) = t` (`Graph.IsPathFromTo`).
* The distance `dist_G(s, t)` (`Graph.dist`) is the infimum of `w(p)` over the paths `p` from `s`
  to `t`, in the extended reals: `+∞` when there is no path, `-∞` when the weights of these paths
  are unbounded below (some path from `s` to `t` passes through a negative cycle), and the weight
  of a shortest path otherwise. So its finite values are integers.
* A negative cycle (`Graph.IsNegCycle`) is a list `(v_1, …, v_k)` of distinct vertices with
  `k ≥ 1` such that `(v_1, …, v_k, v_1)` is a path of negative weight. The paper takes "negative
  cycle" from textbooks, where a cycle may repeat vertices. Asking for distinct vertices (a simple
  cycle, so `k ≤ n`) makes the statement stronger, and costs the algorithm little: every closed
  path of negative weight contains a simple cycle of negative weight.

The file also fixes how graphs and integers are written as lists of words.
-/

@[expose] public section

namespace NegSSSP

/-- A directed graph with integer edge weights: the vertices `0, …, n - 1` and a list of edges.
The edge `(u, v, c)` goes from `u` to `v` and has weight `c`. -/
structure Graph where
  /-- The number of vertices. -/
  n : ℕ
  /-- The edges: tail, head and weight. -/
  edges : List (ℕ × ℕ × ℤ)

namespace Graph

/-- The number of edges `m = |E|`. -/
def m (G : Graph) : ℕ :=
  G.edges.length

/-- `G` is a graph: the ends of every edge are vertices, and no two edges have the same tail and
the same head. Loops are allowed. -/
def IsValid (G : Graph) : Prop :=
  (∀ e ∈ G.edges, e.1 < G.n ∧ e.2.1 < G.n) ∧ (G.edges.map fun e => (e.1, e.2.1)).Nodup

/-- The largest absolute value of an edge weight, `0` if there is no edge: the least `W` with all
weights in `[-W, W]`. -/
def maxWeight (G : Graph) : ℕ :=
  (G.edges.map fun e => e.2.2.natAbs).foldr max 0

/-- `(u, v)` is an edge of `G`. -/
def Adj (G : Graph) (u v : ℕ) : Prop :=
  ∃ c, (u, v, c) ∈ G.edges

/-- The weight `w(u, v)` of the edge `(u, v)`: the weight of the first edge of the list from `u`
to `v` (in a graph there is at most one), and `0` if there is none. -/
def wt (G : Graph) (u v : ℕ) : ℤ :=
  ((G.edges.find? fun e => e.1 = u ∧ e.2.1 = v).map fun e => e.2.2).getD 0

/-- `p = (v_1, …, v_z)` is a path of `G`: `z ≥ 1`, every `v_i` is a vertex, and every
`(v_i, v_{i+1})` is an edge. Vertices and edges may repeat (Section 3). -/
def IsPath (G : Graph) (p : List ℕ) : Prop :=
  p ≠ [] ∧ (∀ v ∈ p, v < G.n) ∧ p.IsChain G.Adj

/-- `p` is a path from `s` to `t`: `Start(p) = s` and `End(p) = t`. -/
def IsPathFromTo (G : Graph) (s t : ℕ) (p : List ℕ) : Prop :=
  G.IsPath p ∧ p.head? = some s ∧ p.getLast? = some t

/-- The weight `w(p)` of `p = (v_1, …, v_z)`: the sum of `w(v_i, v_{i+1})` for `i < z`, with each
edge counted as often as `p` uses it. -/
def weight (G : Graph) (p : List ℕ) : ℤ :=
  ((p.zip p.tail).map fun e => G.wt e.1 e.2).sum

/-- The distance `dist_G(s, t)`: the infimum of `w(p)` over the paths `p` from `s` to `t`. It is
`+∞` when there is no such path and `-∞` when their weights are unbounded below. -/
noncomputable def dist (G : Graph) (s t : ℕ) : EReal :=
  ⨅ (p : List ℕ) (_ : G.IsPathFromTo s t p), ((G.weight p : ℝ) : EReal)

/-- `c = (v_1, …, v_k)` is a simple negative cycle of `G`: `k ≥ 1`, the `v_i` are distinct, and
`(v_1, …, v_k, v_1)` is a path of negative weight. -/
def IsNegCycle (G : Graph) (c : List ℕ) : Prop :=
  c.Nodup ∧ ∃ v, c.head? = some v ∧ G.IsPath (c ++ [v]) ∧ G.weight (c ++ [v]) < 0

end Graph

/-! ## Words -/

/-- An integer written as two words, its sign and its absolute value: `[0, z]` for `z ≥ 0` and
`[1, -z]` for `z < 0`. -/
def encodeInt (z : ℤ) : List ℕ :=
  if 0 ≤ z then [0, z.toNat] else [1, z.natAbs]

/-- The graph written as a list of words: `n`, `m`, then for each edge in order its tail, its head
and its weight (`encodeInt`). -/
def Graph.encode (G : Graph) : List ℕ :=
  G.n :: G.m :: G.edges.flatMap fun e => e.1 :: e.2.1 :: encodeInt e.2.2

/-- The two words `ws` write the value `x` of a distance: `encodeInt z` for an integer `z`, and
`[2, 0]` for `+∞`. No words write `-∞`. -/
def WritesDist (x : EReal) (ws : List ℕ) : Prop :=
  (∃ z : ℤ, x = ((z : ℝ) : EReal) ∧ ws = encodeInt z) ∨ (x = ⊤ ∧ ws = [2, 0])

end NegSSSP
