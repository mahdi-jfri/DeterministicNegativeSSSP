module

public import NegSSSP.Graph.Defs

/-!
# Clustered graphs, projections, path covers and representatives

This file defines the notions of Section 1 ("The Path Covering Problem", "Bypassing the Barrier
via Projection"), Section 4.1 ("Definitions and the Main Theorem") and Section 4.2 (present
vertices and representatives) of arXiv:2511.08551v1 that Theorem 4.5 and Section 5 use. They are
not part of the statement of Theorem 1.1.

> We say a path `p` is a `d`-path if its length is at most `d`, and a subgraph `H ⊆ G` covers `p`
> if `p ⊆ E(H)`. A graph `H` is `d`-clustered if every strongly-connected component of `H` has
> diameter at most `d`. (Section 1)

> **Definition 4.1 (Graph Projections).** Let `G = (V, E, w)` be a graph. A projection onto `G` is
> a graph `G' = (V', E', w')` together with a projection map `π = π_{G'}` where `π` is a
> weight-preserving graph homomorphism: for every `(x, y) ∈ E(G')`, we have
> `(π(x), π(y)) ∈ E(G)` and `w'(x, y) = w(π(x), π(y))`.

> **Definition 4.2 (Path Covering).** Given a path `p = (v_1, …, v_z)` in `G`, we say that a
> projection `(G', π)` onto `G` covers `p` if there exists a path `p' = (v'_1, …, v'_z)` in `G'`
> such that `π(v'_i) = v_i` for every `i ∈ [z]`. We call `p'` the lift of `p`. The projection is
> `d`-path-covering if every simple path in `G` of length at most `d` is covered.

> **Definition 4.3 (Clustered Graphs).** We say that a directed graph `G'` is a `d`-clustered
> graph if every strongly connected component (SCC) of `G'` has diameter at most `d`.

> **Definition 4.4 (Path Cover).** A `d`-path cover of a directed graph `G = (V, E, w)` with
> diameter slack `λ` is a `d`-path-covering projection `G'` where `G'` is a `λ·d`-clustered graph.

> Let `G'` be a projection onto `G`. We say a vertex `v ∈ V(G)` is present (in the projection) if
> `π^{-1}(v) ≠ ∅`. We say the projection has representatives if every present vertex `v ∈ V(G)`
> has a unique representative `rep_{G'}(v) ∈ V(G')` with `π_{G'}(rep_{G'}(v)) = v`. (Section 4.2)

> Moreover, we prove a stronger statement: there exists a lift `p'` of `p` such that
> `Start(p') = rep(Start(p))`. (Section 4.3)

How the definitions read the paper:

* The paper does not define the length of a path. Section 4.3 measures it as the weight `w(p)`:
  a path "of length at most `d`" that starts outside the ball `Bin_{G[A]}(u, i·d)` cannot enter
  `Bin_{G[A]}(u, (i - 1)·d)`. In Appendix C all edges have weight `1` and the length counts the
  edges ("This path has length `1 + 1 + 3L = d`"). So the length of `p` is `Graph.weight G p`.
* The SCC of a vertex `u` (`Graph.scc`) is the set of vertices `v` such that `u` reaches `v` and
  `v` reaches `u`. Its diameter is the largest `dist_{G[U]}(s, t)` for `s, t` in it, so
  `Graph.IsClustered G d` asks `dist_{G[U]}(s, t) ≤ d` for all `s, t` in each SCC `U`.
* A projection `(G', π)` is a graph `G'` with a map `π` from its vertices to those of `G`
  (`Graph.IsProjection`). The output of an algorithm gives `π` as the list of its values.
* The representatives are a map `rep` from vertices of `G` to vertices of `G'`
  (`Graph.HasReps`), so each present vertex has one. `Graph.IsRepPathCover` is a path cover with
  representatives of all vertices of `G` in which every simple path of length at most `d` has a
  lift that starts at the representative of its first vertex. Section 4.3 proves this of the
  output of `PathCover`, and Section 5.2 uses it ("there is an edge from `End(p''_i)` to
  `Start(p''_{i+1})`": the edges between copies of `G'` in Section 5.1 end at representatives).
-/

@[expose] public section

namespace NegSSSP

namespace Graph

/-- **Definition 4.3** (Clustered Graphs). `G` is `d`-clustered: every strongly connected
component `U` of `G` has diameter at most `d`, that is, `dist_{G[U]}(s, t) ≤ d` for all `s` and
`t` in `U`. -/
def IsClustered (G : Graph) (d : ℝ) : Prop :=
  ∀ u, ∀ s ∈ G.scc u, ∀ t ∈ G.scc u, G.distIn (G.scc u) s t ≤ (d : EReal)

/-- **Definition 4.1** (Graph Projections). `(G', π)` is a projection onto `G`: `π` maps the
vertices of `G'` to vertices of `G`, and for every edge `(x, y)` of `G'`, `(π(x), π(y))` is an
edge of `G` with the same weight. -/
def IsProjection (G G' : Graph) (π : ℕ → ℕ) : Prop :=
  (∀ x < G'.n, π x < G.n) ∧
    ∀ e ∈ G'.edges, G.Adj (π e.1) (π e.2.1) ∧ e.2.2 = G.wt (π e.1) (π e.2.1)

/-- **Definition 4.2** (Path Covering). The projection `(G', π)` covers the path `p` of `G`: some
path `p' = (v'_1, …, v'_z)` of `G'`, the lift of `p`, has `π(v'_i) = v_i` for every `i`. -/
def Covers (G' : Graph) (π : ℕ → ℕ) (p : List ℕ) : Prop :=
  ∃ p', G'.IsPath p' ∧ p'.map π = p

/-- **Definition 4.2** (Path Covering). The projection `(G', π)` onto `G` is `d`-path-covering:
it covers every simple path of `G` of length at most `d`. -/
def IsPathCovering (G G' : Graph) (π : ℕ → ℕ) (d : ℝ) : Prop :=
  ∀ p, G.IsSimplePath p → (G.weight p : ℝ) ≤ d → G'.Covers π p

/-- **Definition 4.4** (Path Cover). `(G', π)` is a `d`-path cover of `G` with diameter slack
`lam`: a `d`-path-covering projection onto `G` such that `G'` is `lam·d`-clustered. -/
def IsPathCover (G G' : Graph) (π : ℕ → ℕ) (d lam : ℝ) : Prop :=
  G.IsProjection G' π ∧ G.IsPathCovering G' π d ∧ G'.IsClustered (lam * d)

/-- The vertex `v` of `G` is present in the projection `(G', π)` (Section 4.2): some vertex of `G'`
maps to `v`. -/
def IsPresent (G' : Graph) (π : ℕ → ℕ) (v : ℕ) : Prop :=
  ∃ x < G'.n, π x = v

/-- The projection `(G', π)` has the representatives `rep` for the vertices of `A` (Section 4.2):
for every `v ∈ A`, `rep v` is a vertex of `G'` with `π (rep v) = v`. -/
def HasReps (G' : Graph) (π rep : ℕ → ℕ) (A : Set ℕ) : Prop :=
  ∀ v ∈ A, rep v < G'.n ∧ π (rep v) = v

/-- `(G', π)` covers the path `p` with a lift that starts at the representative of the first
vertex of `p`: some path `p'` of `G'` has `p'.map π = p` and `Start(p') = rep(Start(p))`
(Section 4.3). -/
def CoversFromRep (G' : Graph) (π rep : ℕ → ℕ) (p : List ℕ) : Prop :=
  ∃ p', G'.IsPath p' ∧ p'.map π = p ∧ p'.head? = p.head?.map rep

/-- `(G', π, rep)` is a `d`-path cover of `G` with diameter slack `lam` and representatives, as
Section 4.3 proves of `PathCover(V)` and Section 5 uses it: a path cover (Definition 4.4) with
representatives of all vertices of `G`, in which every simple path of `G` of length at most `d`
has a lift that starts at the representative of its first vertex. -/
def IsRepPathCover (G G' : Graph) (π rep : ℕ → ℕ) (d lam : ℝ) : Prop :=
  G.IsPathCover G' π d lam ∧ HasReps G' π rep {v | v < G.n} ∧
    ∀ p, G.IsSimplePath p → (G.weight p : ℝ) ≤ d → G'.CoversFromRep π rep p

end Graph

end NegSSSP
