module

public import NegSSSP.FewNeg.Lemma54
public import NegSSSP.FewNeg.Layered
import NegSSSP.Graph.NegCycle

/-!
# Lemma 5.5: SSSP when shortest paths have at most `k` negative edges

This file formalizes the model and proof of Lemma 5.5 (Section 5.1, proved in Appendix A) of
B. Haeupler, Y. Jiang and T. Saranurak, *Deterministic Negative-Weight Shortest Paths in Nearly
Linear Time via Path Covers* (arXiv:2511.08551v1):

> **Lemma 5.5 (SSSP with Few Negative Edges).** There is a deterministic algorithm which, given a
> directed graph `G = (V, E, w)` with no negative cycle, a source `s`, and an integer `k` such that
> every `s`-to-`v` shortest path uses at most `k` negative edges, computes `dist_G(s, ·)` in
> `O(km log n)` time.

## Proof structure

Using the `(k + 1)`-layer graph `G' = layeredGraph G k` from `NegSSSP/FewNeg/Layered.lean` (where
each layer holds the subgraph of nonnegative-weight edges of `G` — not `Graph.posPart` — and
interlayer edges hold the negative edges of `G`), we prove the two inequalities of Appendix A:
1. `layeredGraph_dist_ge` / `layeredGraph_min_dist_ge`: projecting any `s_1 → u_i` path in `G'`
   modulo `G.n` gives an `s → u` path in `G` of the same weight, so
   `dist_G(s, u) ≤ min_i dist_{G'}(s_1, u_i)`.
2. `layeredGraph_min_dist_le`: since `G` has no negative cycle, every reachable vertex `u` has a
   shortest path `p` from `s` (`Graph.exists_simple_shortest_of_no_negCycle`); by hypothesis `p`
   uses `z ≤ k` negative edges, and lifting `p` layer-by-layer across its negative edges yields an
   `s_1 → u_z` path in `G'` of weight `w(p)`, so `min_i dist_{G'}(s_1, u_i) ≤ dist_G(s, u)`.

## Departure from the paper

Departure from the paper: Appendix A runs "Dijkstra's algorithm from `s_1` in `G'`", but `G'` has
negative interlayer edges on which Dijkstra's algorithm can settle a vertex with the wrong distance
(see `corrections/paper.md`, entry 9 and the verified counterexample in
`NegSSSP/FewNeg/Counterexample.lean`). By `layeredGraph_scc_edges_nonneg`, every SCC of `G'` lies
inside a single layer whose edges are nonnegative, so Lemma 5.4 applies to `G'` with the same
`O(km log n)` bound. Our model `lemma55Dist` therefore computes `dist_{G'}(s_1, ·)` via Lemma 5.4
and returns `min_{0 ≤ i ≤ k} dist_{G'}(s_1, u_i)`.
-/

namespace NegSSSP.FewNeg

open NegSSSP

/-! ## Public definition for the Lemma 5.5 model -/

@[expose] public section

/-- The distance function returned by the model of Lemma 5.5: build `G' = layeredGraph G k`, compute
distances from `s_1 = layerVertex G.n 0 s` in `G'` via Lemma 5.4 (using topological SCC numbering
`comp'` of `G'` and Dijkstra's distances `dφ'` on `G'_φ'`), and return
`min_{0 ≤ i ≤ k} dist_{G'}(s_1, u_i)`. -/
noncomputable def lemma55Dist (G : Graph) (k : ℕ) (comp' : ℕ → ℕ) (s : ℕ)
    (dφ' : ℕ → EReal) (u : ℕ) : EReal :=
  lemma55MinDist G k
    (lemma54Dist (lemma54Potential (layeredGraph G k) comp') (layerVertex G.n 0 s) dφ') u

end

/-! ## Private helpers (path lifting into `layeredGraph` and `negCount` unfolding) -/

section Helpers

/-- Lifting a path `p` of `G` starting at layer `i` into `layeredGraph G k`: each nonnegative edge
stays in the current layer, and each negative edge advances by one layer. This is the exact
decomposition `p = p₁ ⊕ p₂ ⊕ ⋯ ⊕ p_z` of Appendix A. -/
private def liftPath (G : Graph) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | i, [v] => [layerVertex G.n i v]
  | i, a :: b :: rest =>
    layerVertex G.n i a :: liftPath G (if G.wt a b < 0 then i + 1 else i) (b :: rest)

end Helpers

/-! ## Public theorems: the two inequalities of Appendix A and Lemma 5.5 -/

public section

/-- **Lemma 5.5, first inequality** (Appendix A): projecting any `s_1 → u_i` path `P'` in `G'`
modulo `G.n` gives an `s → u` path in `G` of the same weight, so `dist_G(s, u) ≤ dist_{G'}(s_1, u_i)`
for every layer `i`. -/
theorem layeredGraph_dist_ge {G : Graph} (hG : G.IsValid) {k s u i : ℕ}
    (hs : s < G.n) (hu : u < G.n) :
    G.dist s u ≤ (layeredGraph G k).dist (layerVertex G.n 0 s) (layerVertex G.n i u) := by
  have hG' := layeredGraph_isValid hG k
  refine Graph.le_dist_iff.2 fun P' hP' => ?_
  have hproj_edge : ∀ {x y : ℕ}, (layeredGraph G k).Adj x y →
      G.Adj (x % G.n) (y % G.n) ∧ (layeredGraph G k).wt x y = G.wt (x % G.n) (y % G.n) := by
    intro x y ⟨c, hc⟩
    have hwt' : (layeredGraph G k).wt x y = c := hG'.wt_eq_of_mem hc
    rcases mem_layeredGraph_edges.1 hc with
      ⟨j, _, e, he, _, hEq⟩ | ⟨j, _, e, he, _, hEq⟩ <;>
    · simp only [Prod.mk.injEq] at hEq
      obtain ⟨rfl, rfl, rfl⟩ := hEq
      have hlt := hG.1 e he
      rw [layerVertex_mod hlt.1, layerVertex_mod hlt.2, hwt', hG.wt_eq_of_mem he]
      exact ⟨⟨e.2.2, he⟩, rfl⟩
  have hgn_pos : 0 < G.n := by omega
  have hproj_wt : ∀ (l : List ℕ), l.IsChain (layeredGraph G k).Adj →
      G.weight (l.map (· % G.n)) = (layeredGraph G k).weight l := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a rest ih =>
      intro hch
      cases rest with
      | nil => simp
      | cons b tail =>
        obtain ⟨hadj, hch'⟩ := List.isChain_cons_cons.1 hch
        rw [List.map_cons, List.map_cons, Graph.weight_cons_cons]
        change G.wt (a % G.n) (b % G.n) + G.weight ((b :: tail).map (· % G.n)) = _
        rw [ih hch', Graph.weight_cons_cons, (hproj_edge hadj).2]
  have hproj_path : G.IsPathFromTo s u (P'.map (· % G.n)) := by
    obtain ⟨⟨hne, _, hchain⟩, hhead, hlast⟩ := hP'
    refine ⟨⟨by simp [hne], ?_, ?_⟩, ?_, ?_⟩
    · intro v hv
      rcases List.mem_map.1 hv with ⟨x, _, rfl⟩
      exact Nat.mod_lt x hgn_pos
    · rw [List.isChain_map]
      exact hchain.imp fun _ _ h => (hproj_edge h).1
    · rw [List.head?_map, hhead, Option.map_some, layerVertex_mod hs]
    · rw [List.getLast?_map, hlast, Option.map_some, layerVertex_mod hu]
  calc G.dist s u ≤ ((G.weight (P'.map (· % G.n)) : ℝ) : EReal) := Graph.dist_le_weight hproj_path
    _ = (((layeredGraph G k).weight P' : ℝ) : EReal) := by rw [hproj_wt P' hP'.1.2.2]

/-- Taking the minimum over all `k + 1` layers preserves the first inequality:
`dist_G(s, u) ≤ min_i dist_{G'}(s_1, u_i)`. -/
theorem layeredGraph_min_dist_ge {G : Graph} (hG : G.IsValid) {k s u : ℕ}
    (hs : s < G.n) (hu : u < G.n) :
    G.dist s u ≤ lemma55MinDist G k ((layeredGraph G k).dist (layerVertex G.n 0 s)) u := by
  rw [lemma55MinDist_eq_iInf]
  exact le_iInf fun _ => layeredGraph_dist_ge hG hs hu

/-- **Lemma 5.5, second inequality** (Appendix A): if `G` has no negative cycle and every shortest
`s`-to-`u` path uses at most `k` negative edges, then lifting a shortest `s`-to-`u` path `p` by
incrementing the layer across each negative edge yields an `s_1 → u_z` path in `G'` (`z ≤ k`) of
weight `w(p) = dist_G(s, u)`, hence `min_i dist_{G'}(s_1, u_i) ≤ dist_G(s, u)`. -/
theorem layeredGraph_min_dist_le {G : Graph} (hG : G.IsValid)
    (hno : ∀ c, ¬ G.IsNegCycle c) {k s u : ℕ}
    (hneg : ∀ p, G.IsShortestPath s u p → G.negCount p ≤ k) :
    lemma55MinDist G k ((layeredGraph G k).dist (layerVertex G.n 0 s)) u ≤ G.dist s u := by
  by_cases hr : G.Reaches s u
  · obtain ⟨p, hp_ft, -, hp_dist⟩ := Graph.exists_simple_shortest_of_no_negCycle hno hr
    have hcount : G.negCount p ≤ k := hneg p ⟨hp_ft, hp_dist⟩
    have hG' := layeredGraph_isValid hG k
    have hlift : ∀ (q : List ℕ) (a b i : ℕ),
        G.IsPathFromTo a b q → i + G.negCount q ≤ k →
        (layeredGraph G k).IsPathFromTo (layerVertex G.n i a)
          (layerVertex G.n (i + G.negCount q) b) (liftPath G i q) ∧
        (layeredGraph G k).weight (liftPath G i q) = G.weight q := by
      intro q
      induction q with
      | nil =>
        intro a b i hq _
        exact absurd rfl hq.1.1
      | cons a rest ih =>
        intro a₀ b i hq hi
        obtain ⟨⟨_, hv, hchain⟩, hhead, hlast⟩ := hq
        simp only [List.head?_cons, Option.some.injEq] at hhead
        subst hhead
        cases rest with
        | nil =>
          simp only [List.getLast?_singleton, Option.some.injEq] at hlast
          subst hlast
          have ha : a < G.n := hv a List.mem_cons_self
          simp only [liftPath, Graph.negCount_singleton, Nat.add_zero, Graph.weight_singleton]
          refine ⟨⟨⟨List.cons_ne_nil _ _, ?_, List.isChain_singleton _⟩, rfl, rfl⟩, trivial⟩
          intro z hz
          simp only [List.mem_singleton] at hz
          subst hz
          exact layerVertex_lt (by omega) ha
        | cons x tail =>
          obtain ⟨hadj, hchain'⟩ := List.isChain_cons_cons.1 hchain
          have hv' : ∀ v ∈ x :: tail, v < G.n := fun v h => hv v (List.mem_cons_of_mem _ h)
          have hlast' : (x :: tail).getLast? = some b := by simpa using hlast
          have hq' : G.IsPathFromTo x b (x :: tail) :=
            ⟨⟨List.cons_ne_nil x tail, hv', hchain'⟩, rfl, hlast'⟩
          set i' : ℕ := if G.wt a x < 0 then i + 1 else i
          have hnc := Graph.negCount_cons_cons G a x tail
          have hi' : i' + G.negCount (x :: tail) ≤ k := by
            dsimp only [i']
            split_ifs at hnc ⊢ <;> omega
          have hlayer_end : i' + G.negCount (x :: tail) = i + G.negCount (a :: x :: tail) := by
            dsimp only [i']
            split_ifs at hnc ⊢ <;> omega
          obtain ⟨hrest_ft, hrest_wt⟩ := ih x b i' hq' hi'
          have hmem_ax : (a, x, G.wt a x) ∈ G.edges := hG.mem_edges_of_adj hadj
          have hedge' : (layerVertex G.n i a, layerVertex G.n i' x, G.wt a x) ∈
              (layeredGraph G k).edges := by
            rw [mem_layeredGraph_edges]
            by_cases hneg_ax : G.wt a x < 0
            · have hi'_eq : i' = i + 1 := by simp [i', hneg_ax]
              have hi_lt : i < k := by omega
              rw [hi'_eq]
              exact Or.inr ⟨i, hi_lt, (a, x, G.wt a x), hmem_ax, hneg_ax, rfl⟩
            · have hi'_eq : i' = i := by simp [i', hneg_ax]
              have hi_lt : i < k + 1 := by omega
              rw [hi'_eq]
              exact Or.inl ⟨i, hi_lt, (a, x, G.wt a x), hmem_ax, show 0 ≤ G.wt a x by omega, rfl⟩
          have hadj' : (layeredGraph G k).Adj (layerVertex G.n i a) (layerVertex G.n i' x) :=
            ⟨G.wt a x, hedge'⟩
          have hwt_ax' : (layeredGraph G k).wt (layerVertex G.n i a) (layerVertex G.n i' x) =
              G.wt a x := hG'.wt_eq_of_mem hedge'
          have hlift_ne : liftPath G i' (x :: tail) ≠ [] := hrest_ft.1.1
          have hlift_head : (liftPath G i' (x :: tail)).head? = some (layerVertex G.n i' x) :=
            hrest_ft.2.1
          cases hl : liftPath G i' (x :: tail) with
          | nil => exact absurd hl hlift_ne
          | cons y ys =>
            rw [hl] at hlift_head hrest_ft hrest_wt
            simp only [List.head?_cons, Option.some.injEq] at hlift_head
            subst hlift_head
            have ha_lt : a < G.n := hv a List.mem_cons_self
            refine ⟨⟨⟨by simp [liftPath], ?_, ?_⟩, by simp [liftPath], ?_⟩, ?_⟩
            · intro z hz
              simp only [liftPath] at hz
              rw [hl] at hz
              rcases List.mem_cons.1 hz with rfl | hmem
              · exact layerVertex_lt (by omega) ha_lt
              · exact hrest_ft.1.2.1 z hmem
            · simp only [liftPath]
              rw [hl]
              exact List.isChain_cons_cons.2 ⟨hadj', hrest_ft.1.2.2⟩
            · simp only [liftPath]
              rw [hl, List.getLast?_cons_cons, ← hlayer_end]
              exact hrest_ft.2.2
            · simp only [liftPath]
              rw [hl, Graph.weight_cons_cons, Graph.weight_cons_cons, hwt_ax', hrest_wt]
    obtain ⟨hp'_ft, hp'_wt⟩ := hlift p s u 0 hp_ft (by omega)
    simp only [Nat.zero_add] at hp'_ft
    rw [lemma55MinDist_eq_iInf]
    calc (⨅ i : Fin (k + 1),
            (layeredGraph G k).dist (layerVertex G.n 0 s) (layerVertex G.n i.1 u))
        ≤ (layeredGraph G k).dist (layerVertex G.n 0 s)
            (layerVertex G.n (G.negCount p) u) :=
          iInf_le (fun j : Fin (k + 1) =>
            (layeredGraph G k).dist (layerVertex G.n 0 s) (layerVertex G.n j.1 u))
            ⟨G.negCount p, Nat.lt_succ_of_le hcount⟩
      _ ≤ (((layeredGraph G k).weight (liftPath G 0 p) : ℝ) : EReal) := Graph.dist_le_weight hp'_ft
      _ = ((G.weight p : ℝ) : EReal) := by rw [hp'_wt]
      _ = G.dist s u := hp_dist
  · rw [Graph.dist_eq_top_iff.2 hr]
    exact le_top

/-- Combining the two inequalities of Appendix A: under the hypotheses of Lemma 5.5,
`min_{0 ≤ i ≤ k} dist_{G'}(s_1, u_i) = dist_G(s, u)`. -/
theorem layeredGraph_min_dist_eq {G : Graph} (hG : G.IsValid)
    (hno : ∀ c, ¬ G.IsNegCycle c) {k s u : ℕ} (hs : s < G.n) (hu : u < G.n)
    (hneg : ∀ p, G.IsShortestPath s u p → G.negCount p ≤ k) :
    lemma55MinDist G k ((layeredGraph G k).dist (layerVertex G.n 0 s)) u = G.dist s u :=
  le_antisymm (layeredGraph_min_dist_le hG hno hneg) (layeredGraph_min_dist_ge hG hs hu)

/-- **Lemma 5.5** (Section 5.1, Appendix A): model correctness.

Given a valid graph `G` with no negative cycle, a source `s < G.n`, and `k : ℕ` such that every
shortest `s`-to-`v` path uses at most `k` negative edges, let `G' = layeredGraph G k`. Every SCC
of `G'` lies inside a single layer whose edges are nonnegative (`layeredGraph_scc_edges_nonneg`),
so Lemma 5.4 applies to `G'` from `s_1 = layerVertex G.n 0 s`. Given a topological SCC numbering
`comp'` of `G'` and Dijkstra's distances `dφ'` on `G'_φ'` from `s_1`, the model `lemma55Dist`
returns `dist_G(s, u)` for every vertex `u < G.n`.

Departure from the paper: Appendix A runs Dijkstra's algorithm directly on `G'`, which fails
because `G'` has negative interlayer edges (see `corrections/paper.md`, entry 9 and
`NegSSSP/FewNeg/Counterexample.lean`). Calling Lemma 5.4 on `G'` fixes the proof while preserving
the `O(km log n)` time bound. -/
theorem lemma_5_5 {G : Graph} (hG : G.IsValid)
    (hno : ∀ c, ¬ G.IsNegCycle c)
    {s : ℕ} (hs : s < G.n) (k : ℕ)
    (hneg : ∀ v < G.n, ∀ p, G.IsShortestPath s v p → G.negCount p ≤ k)
    {comp' : ℕ → ℕ} (htopo' : (layeredGraph G k).IsTopoSCC comp')
    {dφ' : ℕ → EReal}
    (hdφ' : ∀ x < (layeredGraph G k).n,
      dφ' x = ((layeredGraph G k).adjust
        (lemma54Potential (layeredGraph G k) comp')).dist (layerVertex G.n 0 s) x) :
    ∀ u < G.n, lemma55Dist G k comp' s dφ' u = G.dist s u := by
  have hG' := layeredGraph_isValid hG k
  have hscc' := layeredGraph_scc_edges_nonneg hG k
  obtain ⟨_, _, hdist'⟩ := lemma_5_4_dist hG' hscc' htopo' (layerVertex G.n 0 s) hdφ'
  intro u hu
  unfold lemma55Dist
  rw [lemma55MinDist_eq_iInf]
  have hcongr : (⨅ i : Fin (k + 1),
        lemma54Dist (lemma54Potential (layeredGraph G k) comp') (layerVertex G.n 0 s) dφ'
          (layerVertex G.n i.1 u)) =
      (⨅ i : Fin (k + 1),
        (layeredGraph G k).dist (layerVertex G.n 0 s) (layerVertex G.n i.1 u)) := by
    refine iInf_congr fun i => hdist' (layerVertex G.n i.1 u) (layerVertex_lt i.2 hu)
  rw [hcongr, ← lemma55MinDist_eq_iInf]
  exact layeredGraph_min_dist_eq hG hno hs hu (hneg u hu)

end

end NegSSSP.FewNeg
