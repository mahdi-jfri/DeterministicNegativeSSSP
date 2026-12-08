module

public import NegSSSP.Statement.Graph
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Range

/-!
# Graph notions of Sections 3 and 5

This file defines the notions of Section 3 ("Preliminaries") of B. Haeupler, Y. Jiang and
T. Saranurak, *Deterministic Negative-Weight Shortest Paths in Nearly Linear Time via Path Covers*
(arXiv:2511.08551v1) that the later sections use, and the restricted graphs of Definition 5.1, on
the graphs of `NegSSSP/Statement/Graph.lean`. It holds definitions only. The facts about them are
proved in the other files of `NegSSSP/Graph/`.

> We write `deg^out_G(u)` to denote the number of edges `(u, v)` for `v ∈ V`, and `deg^in_G(v)` to
> denote the number of edges `(u, v)` for `u ∈ V`. We write `deg_G(v) = deg^out_G(v) + deg^in_G(v)`.
> We write […] `deg_G(A) = ∑_{v∈A} deg_G(v)`. (Section 3)

> We use `w_{≥0}` to denote the weight truncated at `0`, i.e., `w_{≥0}(e) = max{0, w(e)}` for every
> `e ∈ E`. Similarly, we write `G_{≥0} = (V, E, w_{≥0})`. (Section 3)

> We write `Bout_G(s, d) = {v ∈ V(G) | dist_G(s, v) ≤ d}` and
> `Bin_G(s, d) = {v ∈ V(G) | dist_G(v, s) ≤ d}`. (Section 3)

> Given a directed graph `G = (V, E, w)` and a vertex set `A ⊆ V`, the diameter of `A` is defined
> as `max_{s,t∈A} dist_{G[A]}(s, t)` where `G[A]` is the induced subgraph of `G` on `A`.
> (Section 3)

> Given a potential `φ : V → ℤ` and a graph `G = (V, E, w)`, we define an adjusted weight
> `w_φ(u, v) = w(u, v) + φ(u) - φ(v)`. We define the adjusted graph `G_φ = (V, E, w_φ)`.
> (Section 3)

> **Definition 5.1** ([BCF23]). A restricted graph is a directed graph `G = (V, E, w)` satisfying
> the edge weights lie in the set `{-1, 0, 1, …, n}`; for every cycle `C`, we have
> `w(C)/|C| ≥ 1`; there is a vertex `s ∈ V` with an edge of weight `0` from `s` to every other
> vertex. The problem restricted SSSP is: given a restricted graph, find a shortest-path tree
> from `s`.

How the definitions read the paper:

* Vertex sets that algorithms work on (`A` in Section 4, the balls) are finite sets of numbers
  (`Finset ℕ`). The diameter and the strongly connected components use `Set ℕ`, as in
  `NegSSSP/PathCover/Defs.lean`.
* `G[A]` (`Graph.induce`) keeps the numbering `0, …, n - 1` and the edges with both ends in `A`.
  Its vertices outside `A` have no edges. Its paths of at least one edge are the paths of `G` with
  all vertices in `A`, so for `s ∈ A` its distances from `s` are those of `Graph.distIn G A`.
* "Every shortest `s`-to-`v` path uses at most `k` negative edges" (Lemma 5.5, Section 5.1) reads
  `∀ p, G.IsShortestPath s v p → G.negCount p ≤ k`.
* Degrees count the edges of the list. A loop `(v, v)` counts once in `deg^out(v)` and once in
  `deg^in(v)`.
* `Graph.reverse` reverses every edge. In-balls and the backward growing of Section 4.2 are
  out-balls and forward growing in the reversed graph.
* A cycle (`Graph.IsCycle`) is a list `(v_1, …, v_k)` with `k ≥ 1` such that
  `(v_1, …, v_k, v_1)` is a path. Its vertices may repeat: the paper applies Definition 5.1 to a
  "(possibly non-simple) cycle" (Section 5.2). `|C| = k` is its number of edges, and
  `Graph.cycleWeight` is `w(C)`.
* A shortest-path tree from `s` (`Graph.IsSPT`) is given by a parent function `par`, as an
  algorithm writes it: for every vertex `v` that `s` reaches, the chain `v, par v, par (par v), …`
  reaches `s`, and read from `s` it is a simple shortest path from `s` to `v`. The paper takes the
  notion from textbooks (Section 3) and uses it in Definition 5.1, Lemma 3.1 and Section 4.2.
* In Definition 5.1, `n` is the number of vertices of the restricted graph itself, and the source
  `s` is given with the graph, as in "a restricted SSSP instance `(H, s)`" (Section 5.1).
-/

@[expose] public section

namespace NegSSSP

namespace Graph

/-! ## Paths, reachability, distances in induced subgraphs -/

/-- Every edge weight is nonnegative. -/
def IsNonneg (G : Graph) : Prop :=
  ∀ e ∈ G.edges, 0 ≤ e.2.2

/-- `p` is a simple path: a path with no repeated vertex. -/
def IsSimplePath (G : Graph) (p : List ℕ) : Prop :=
  G.IsPath p ∧ p.Nodup

/-- `u` reaches `v`: some path goes from `u` to `v`. -/
def Reaches (G : Graph) (u v : ℕ) : Prop :=
  ∃ p, G.IsPathFromTo u v p

/-- The strongly connected component of `u`: the vertices `v` such that `u` reaches `v` and `v`
reaches `u`. It is empty when `u` is not a vertex. -/
def scc (G : Graph) (u : ℕ) : Set ℕ :=
  {v | G.Reaches u v ∧ G.Reaches v u}

/-- The distance `dist_{G[A]}(s, t)` in the subgraph `G[A]` induced by the vertex set `A`: the
infimum of `w(p)` over the paths `p` of `G` from `s` to `t` whose vertices all lie in `A`. -/
noncomputable def distIn (G : Graph) (A : Set ℕ) (s t : ℕ) : EReal :=
  ⨅ (p : List ℕ) (_ : G.IsPathFromTo s t p ∧ ∀ v ∈ p, v ∈ A), ((G.weight p : ℝ) : EReal)

/-- `p` is a shortest path from `s` to `t`: a path from `s` to `t` whose weight is
`dist_G(s, t)`. -/
def IsShortestPath (G : Graph) (s t : ℕ) (p : List ℕ) : Prop :=
  G.IsPathFromTo s t p ∧ ((G.weight p : ℝ) : EReal) = G.dist s t

/-- The number of negative edges of the path `p`: the steps `(v_i, v_{i+1})` with
`w(v_i, v_{i+1}) < 0`, each counted as often as `p` uses it (Lemma 5.5, Section 5.1). -/
def negCount (G : Graph) (p : List ℕ) : ℕ :=
  ((p.zip p.tail).filter fun e => G.wt e.1 e.2 < 0).length

/-! ## Degrees -/

/-- The out-degree `deg^out_G(v)`: the number of edges `(v, x)`. -/
def outDeg (G : Graph) (v : ℕ) : ℕ :=
  (G.edges.filter fun e => e.1 = v).length

/-- The in-degree `deg^in_G(v)`: the number of edges `(x, v)`. -/
def inDeg (G : Graph) (v : ℕ) : ℕ :=
  (G.edges.filter fun e => e.2.1 = v).length

/-- The degree `deg_G(v) = deg^out_G(v) + deg^in_G(v)` (Section 3). -/
def deg (G : Graph) (v : ℕ) : ℕ :=
  G.outDeg v + G.inDeg v

/-- The degree of a vertex set, `deg_G(A) = ∑_{v∈A} deg_G(v)` (Section 3). -/
def degSum (G : Graph) (A : Finset ℕ) : ℕ :=
  ∑ v ∈ A, G.deg v

/-! ## Graphs made from a graph -/

/-- The induced subgraph `G[A]`: the same vertices `0, …, n - 1`, and the edges of `G` with both
ends in `A`. -/
def induce (G : Graph) (A : Finset ℕ) : Graph :=
  ⟨G.n, G.edges.filter fun e => e.1 ∈ A ∧ e.2.1 ∈ A⟩

/-- The reversed graph: the edge `(u, v)` of weight `c` becomes `(v, u)` of weight `c`. -/
def reverse (G : Graph) : Graph :=
  ⟨G.n, G.edges.map fun e => (e.2.1, e.1, e.2.2)⟩

/-- The adjusted graph `G_φ` of the potential `φ` (Section 3): the weight of `(u, v)` becomes
`w(u, v) + φ(u) - φ(v)`. -/
def adjust (G : Graph) (φ : ℕ → ℤ) : Graph :=
  ⟨G.n, G.edges.map fun e => (e.1, e.2.1, e.2.2 + φ e.1 - φ e.2.1)⟩

/-- The graph `G_{≥0}` of Section 3: the weight of every edge truncated at `0`,
`w_{≥0}(e) = max{0, w(e)}`. -/
def posPart (G : Graph) : Graph :=
  ⟨G.n, G.edges.map fun e => (e.1, e.2.1, max 0 e.2.2)⟩

/-! ## Balls -/

open Classical in
/-- The out-ball `Bout_G(s, r) = {v ∈ V(G) | dist_G(s, v) ≤ r}` (Section 3). -/
noncomputable def ballOut (G : Graph) (s : ℕ) (r : ℝ) : Finset ℕ :=
  (Finset.range G.n).filter fun v => G.dist s v ≤ (r : EReal)

open Classical in
/-- The in-ball `Bin_G(s, r) = {v ∈ V(G) | dist_G(v, s) ≤ r}` (Section 3). -/
noncomputable def ballIn (G : Graph) (s : ℕ) (r : ℝ) : Finset ℕ :=
  (Finset.range G.n).filter fun v => G.dist v s ≤ (r : EReal)

/-! ## Cycles and shortest-path trees -/

/-- `c = (v_1, …, v_k)` is a cycle of `G`: `k ≥ 1` and `(v_1, …, v_k, v_1)` is a path. Its
vertices may repeat. It has `|C| = k` edges. -/
def IsCycle (G : Graph) (c : List ℕ) : Prop :=
  c ≠ [] ∧ G.IsPath (c ++ c.take 1)

/-- The weight `w(C)` of the cycle `c = (v_1, …, v_k)`: the weight of the path
`(v_1, …, v_k, v_1)`. -/
def cycleWeight (G : Graph) (c : List ℕ) : ℤ :=
  G.weight (c ++ c.take 1)

/-- `par` is a shortest-path tree of `G` from `s`: for every vertex `v` that `s` reaches, there is
a simple shortest path `p = (s, …, v)` from `s` to `v` along which each vertex after the first
has the one before it as its parent. So the chain `v, par v, par (par v), …` reaches `s`, and
read from `s` it is `p`. -/
def IsSPT (G : Graph) (s : ℕ) (par : ℕ → ℕ) : Prop :=
  ∀ v, G.Reaches s v → ∃ p, G.IsPathFromTo s v p ∧ p.Nodup ∧
    ((G.weight p : ℝ) : EReal) = G.dist s v ∧ ∀ (i : ℕ) (h : i + 1 < p.length), par p[i + 1] = p[i]

/-- **Definition 5.1** (restricted graph, [BCF23]). `(G, s)` is a restricted SSSP instance: every
edge weight lies in `{-1, 0, 1, …, n}`, every cycle `C` has `w(C) ≥ |C|` (that is,
`w(C)/|C| ≥ 1`), and `s` is a vertex with an edge of weight `0` to every other vertex. -/
def IsRestricted (G : Graph) (s : ℕ) : Prop :=
  (∀ e ∈ G.edges, -1 ≤ e.2.2 ∧ e.2.2 ≤ G.n) ∧
    (∀ c, G.IsCycle c → (c.length : ℤ) ≤ G.cycleWeight c) ∧
    s < G.n ∧ ∀ v < G.n, v ≠ s → (s, v, 0) ∈ G.edges

end Graph

end NegSSSP
