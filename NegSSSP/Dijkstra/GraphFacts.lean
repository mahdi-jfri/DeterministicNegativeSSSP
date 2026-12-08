module

public import NegSSSP.Graph.Defs
public import NegSSSP.Graph.Path
public import NegSSSP.Graph.Dist
public import NegSSSP.Graph.Degree
public import NegSSSP.Graph.NegCycle

/-!
# Graph layout for Dijkstra's algorithm

This file defines the weighted adjacency-list representation (`adjOfW`, `wtOfW`,
`RepresentsGraph`, `graphWAdj`) connecting `NegSSSP.Graph` to the CSR arrays used by the Word-RAM
Dijkstra procedures.
-/

@[expose] public section

namespace NegSSSP.Dijkstra

open NegSSSP

/-! ### Adjacency-list representation -/

/-- The unweighted neighbor list extracted from a weighted adjacency list `W`. -/
def adjOfW (W : ℕ → List (ℕ × ℕ)) (u : ℕ) : List ℕ :=
  (W u).map Prod.fst

/-- The weight list extracted from a weighted adjacency list `W`. -/
def wtOfW (W : ℕ → List (ℕ × ℕ)) (u : ℕ) : List ℕ :=
  (W u).map Prod.snd

/-- `W` is an adjacency-list representation of the valid nonnegative-weight graph `G`:
every vertex `u < G.n` lists each outgoing edge `(v, c)` with `(u, v, c) ∈ G.edges`,
with no duplicates (`(W u).length = G.outDeg u`). -/
def RepresentsGraph (G : Graph) (W : ℕ → List (ℕ × ℕ)) : Prop :=
  (∀ u < G.n, ∀ e ∈ W u, e.1 < G.n) ∧
  (∀ u < G.n, ∀ v c, (v, c) ∈ W u ↔ (u, v, (c : ℤ)) ∈ G.edges) ∧
  (∀ u < G.n, (W u).length = G.outDeg u)

/-- The canonical weighted adjacency list of `G`. -/
def graphWAdj (G : Graph) (u : ℕ) : List (ℕ × ℕ) :=
  (G.edges.filter fun e => e.1 = u).map fun e => (e.2.1, e.2.2.toNat)

theorem representsGraph_graphWAdj {G : Graph} (hv : G.IsValid) (hn : G.IsNonneg) :
    RepresentsGraph G (graphWAdj G) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u _ e he
    simp only [graphWAdj, List.mem_map, List.mem_filter, decide_eq_true_eq] at he
    obtain ⟨x, ⟨hx, _⟩, rfl⟩ := he
    exact (hv.1 x hx).2
  · intro u _ v c
    simp only [graphWAdj, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨a, b, w⟩, ⟨hmem, rfl⟩, hpair⟩
      simp only [Prod.mk.injEq] at hpair
      obtain ⟨rfl, rfl⟩ := hpair
      have hw := hn _ hmem
      have hcw : ((w.toNat : ℕ) : ℤ) = w := Int.toNat_of_nonneg hw
      rwa [hcw]
    · intro hmem
      refine ⟨(u, v, (c : ℤ)), ⟨hmem, rfl⟩, ?_⟩
      simp
  · intro u _
    simp [graphWAdj, Graph.outDeg]

end NegSSSP.Dijkstra
