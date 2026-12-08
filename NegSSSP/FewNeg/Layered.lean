module

public import NegSSSP.Graph.Defs
import NegSSSP.Graph.NegCycle
import Mathlib.Data.EReal.Operations

/-!
# The `(k + 1)`-layer graph `G'` of Lemma 5.5

This file defines the `(k + 1)`-layer graph `layeredGraph G k` used in the proof of Lemma 5.5
(Appendix A of B. Haeupler, Y. Jiang and T. Saranurak, *Deterministic Negative-Weight Shortest
Paths in Nearly Linear Time via Path Covers*, arXiv:2511.08551v1), together with its size bounds,
validity, and the structural property needed to apply Lemma 5.4 to `G'`.

## Construction and notation

- Vertices are numbered `layerVertex G.n i u = i * G.n + u` for layer `i ∈ {0, …, k}` (0-indexed
  form of the paper's `i + 1 ∈ [k + 1]`) and `u ∈ {0, …, G.n - 1}`.
- Each layer `i ∈ {0, …, k}` holds a copy of `nonnegEdges G`, the subgraph of nonnegative-weight
  edges of `G`. Note that Appendix A calls this "`G_{≥0}` (the subgraph of nonnegative-weight
  edges)", reusing the symbol `G_{≥0}` from Section 3 (`Graph.posPart`, which truncates negative
  weights to `0`). As the parenthetical definition and the edge count
  `|E(G')| = (k + 1)|E_{≥0}| + k|E_{<0}|` in Appendix A show, each layer keeps only the edges of
  `G` with `w(e) ≥ 0` and omits negative edges.
- Between consecutive layers `i` and `i + 1` (for `i ∈ {0, …, k - 1}`), for each negative edge
  `(u, v, c)` of `G` (`c < 0`) we add the interlayer edge `(u_i, v_{i+1}, c)`.

## Premise of Lemma 5.4 for `G'`

Every edge of `G'` either stays in the same layer (and has nonnegative weight) or advances from
layer `i` to layer `i + 1`. Hence along every path in `G'` the layer index is nondecreasing
(`layeredGraph_reaches_layer_le`), every SCC of `G'` lies inside a single layer
(`layeredGraph_scc_same_layer`), and every edge inside an SCC of `G'` has nonnegative weight
(`layeredGraph_scc_edges_nonneg`). This establishes the premise of Lemma 5.4 for `G'`.
-/

namespace NegSSSP.FewNeg

open NegSSSP

/-! ## Public definitions -/

@[expose] public section

/-- The copy of vertex `u` in layer `i` (0-indexed: `i ∈ {0, …, k}`, corresponding to `u_{i+1}` in
Appendix A). -/
def layerVertex (n i u : ℕ) : ℕ :=
  i * n + u

/-- The nonnegative-weight edges of `G`: `{e ∈ E(G) | w(e) ≥ 0}` (called `E_{≥0}` in Appendix A;
this drops negative edges, unlike `Graph.posPart` of Section 3). -/
def nonnegEdges (G : Graph) : List (ℕ × ℕ × ℤ) :=
  G.edges.filter fun e => decide (0 ≤ e.2.2)

/-- The negative-weight edges of `G`: `{e ∈ E(G) | w(e) < 0}` (called `E_{<0}` in Appendix A). -/
def negEdges (G : Graph) : List (ℕ × ℕ × ℤ) :=
  G.edges.filter fun e => decide (e.2.2 < 0)

/-- The `(k + 1)`-layer graph `G'` of Lemma 5.5 (Appendix A): `k + 1` copies of the subgraph of
nonnegative-weight edges of `G`, together with interlayer edges `(u_i, v_{i+1})` for each negative
edge `(u, v)` of `G` and `i < k`. -/
def layeredGraph (G : Graph) (k : ℕ) : Graph where
  n := (k + 1) * G.n
  edges :=
    ((List.range (k + 1)).flatMap fun i =>
      (nonnegEdges G).map fun e => (layerVertex G.n i e.1, layerVertex G.n i e.2.1, e.2.2)) ++
    ((List.range k).flatMap fun i =>
      (negEdges G).map fun e => (layerVertex G.n i e.1, layerVertex G.n (i + 1) e.2.1, e.2.2))

/-- The layer minimum `min_{0 ≤ i ≤ k} d'(u_i)` of Lemma 5.5 (Appendix A), written as a fold over
the `k + 1` layers. -/
noncomputable def lemma55MinDist (G : Graph) (k : ℕ) (d' : ℕ → EReal) (u : ℕ) : EReal :=
  ((List.range (k + 1)).map fun i => d' (layerVertex G.n i u)).foldr min ⊤

end

/-! ## Private helper lemmas -/

section Helpers

private lemma foldr_min_top_le_of_mem {l : List EReal} {x : EReal} (hx : x ∈ l) :
    l.foldr min ⊤ ≤ x := by
  induction l with
  | nil => simp at hx
  | cons a t ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 hx with rfl | h
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih h)

private lemma le_foldr_min_top {l : List EReal} {b : EReal} (h : ∀ x ∈ l, b ≤ x) :
    b ≤ l.foldr min ⊤ := by
  induction l with
  | nil => exact le_top
  | cons a t ih =>
    simp only [List.foldr_cons, le_min_iff]
    exact ⟨h a List.mem_cons_self, ih fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

end Helpers

/-! ## Public theorems: coordinates, sizes, validity, and Lemma 5.4 premise -/

public section

/-- Coordinate bound: `layerVertex n i u < (k + 1) * n` for `i < k + 1` and `u < n`. -/
theorem layerVertex_lt {n k i u : ℕ} (hi : i < k + 1) (hu : u < n) :
    layerVertex n i u < (k + 1) * n := by
  unfold layerVertex
  have h1 : (i + 1) * n ≤ (k + 1) * n := Nat.mul_le_mul_right n hi
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

/-- The layer index of `layerVertex n i u` is `i` (when `u < n`). -/
theorem layerVertex_div {n i u : ℕ} (hu : u < n) :
    layerVertex n i u / n = i := by
  unfold layerVertex
  rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hu, Nat.add_zero]

/-- The projected vertex of `layerVertex n i u` is `u` (when `u < n`). -/
theorem layerVertex_mod {n i u : ℕ} (hu : u < n) :
    layerVertex n i u % n = u := by
  unfold layerVertex
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hu]

/-- Membership characterization of edges of `layeredGraph G k`. -/
theorem mem_layeredGraph_edges {G : Graph} {k : ℕ} {e' : ℕ × ℕ × ℤ} :
    e' ∈ (layeredGraph G k).edges ↔
      (∃ i < k + 1, ∃ e ∈ G.edges, 0 ≤ e.2.2 ∧
        e' = (layerVertex G.n i e.1, layerVertex G.n i e.2.1, e.2.2)) ∨
      (∃ i < k, ∃ e ∈ G.edges, e.2.2 < 0 ∧
        e' = (layerVertex G.n i e.1, layerVertex G.n (i + 1) e.2.1, e.2.2)) := by
  simp only [layeredGraph, nonnegEdges, negEdges, List.mem_append, List.mem_flatMap,
    List.mem_range, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro (⟨i, hi, e, ⟨he, hnn⟩, rfl⟩ | ⟨i, hi, e, ⟨he, hneg⟩, rfl⟩)
    · exact Or.inl ⟨i, hi, e, he, hnn, rfl⟩
    · exact Or.inr ⟨i, hi, e, he, hneg, rfl⟩
  · rintro (⟨i, hi, e, he, hnn, rfl⟩ | ⟨i, hi, e, he, hneg, rfl⟩)
    · exact Or.inl ⟨i, hi, e, ⟨he, hnn⟩, rfl⟩
    · exact Or.inr ⟨i, hi, e, ⟨he, hneg⟩, rfl⟩

/-- `layeredGraph G k` has `(k + 1) · n` vertices (Appendix A). -/
theorem layeredGraph_n (G : Graph) (k : ℕ) :
    (layeredGraph G k).n = (k + 1) * G.n := rfl

/-- Exact edge count of `layeredGraph G k`: `(k + 1)|E_{≥0}| + k|E_{<0}|` (Appendix A). -/
theorem layeredGraph_m_eq (G : Graph) (k : ℕ) :
    (layeredGraph G k).m = (k + 1) * (nonnegEdges G).length + k * (negEdges G).length := by
  unfold Graph.m layeredGraph
  simp only [List.length_append, List.length_flatMap, List.length_map, List.map_const',
    List.sum_replicate, smul_eq_mul, List.length_range]

/-- Edge count bound of `layeredGraph G k`: at most `(k + 1) · m`. -/
theorem layeredGraph_m_le (G : Graph) (k : ℕ) :
    (layeredGraph G k).m ≤ (k + 1) * G.m := by
  rw [layeredGraph_m_eq]
  have hpart : (nonnegEdges G).length + (negEdges G).length = G.m := by
    unfold nonnegEdges negEdges Graph.m
    induction G.edges with
    | nil => simp
    | cons e es ih =>
      simp only [List.filter_cons, List.length_cons]
      by_cases h : 0 ≤ e.2.2
      · have hnot : ¬ (e.2.2 < 0) := by omega
        simp [h, hnot]
        omega
      · have hneg : e.2.2 < 0 := by omega
        simp [h, hneg]
        omega
  calc (k + 1) * (nonnegEdges G).length + k * (negEdges G).length
      ≤ (k + 1) * (nonnegEdges G).length + (k + 1) * (negEdges G).length :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ k)) _
    _ = (k + 1) * ((nonnegEdges G).length + (negEdges G).length) := (Nat.mul_add ..).symm
    _ = (k + 1) * G.m := by rw [hpart]

/-- Every edge of `layeredGraph G k` carries the exact weight of an edge of `G`, so
`(layeredGraph G k).maxWeight ≤ G.maxWeight`. -/
theorem layeredGraph_maxWeight_le (G : Graph) (k : ℕ) :
    (layeredGraph G k).maxWeight ≤ G.maxWeight := by
  refine Graph.maxWeight_le fun e' he' => ?_
  rcases mem_layeredGraph_edges.1 he' with
    ⟨i, _, e, he, _, rfl⟩ | ⟨i, _, e, he, _, rfl⟩ <;>
    exact Graph.natAbs_le_maxWeight (e := e) he

/-- If `G` is valid, then `layeredGraph G k` is valid. -/
theorem layeredGraph_isValid {G : Graph} (hG : G.IsValid) (k : ℕ) :
    (layeredGraph G k).IsValid := by
  refine ⟨?_, ?_⟩
  · intro e' he'
    rcases mem_layeredGraph_edges.1 he' with
      ⟨i, hi, e, he, _, rfl⟩ | ⟨i, hi, e, he, _, rfl⟩
    · have hlt := hG.1 e he
      exact ⟨layerVertex_lt hi hlt.1, layerVertex_lt hi hlt.2⟩
    · have hlt := hG.1 e he
      exact ⟨layerVertex_lt (Nat.lt_succ_of_lt hi) hlt.1, layerVertex_lt (Nat.succ_lt_succ hi) hlt.2⟩
  · have hnd_filter : ∀ (p : ℕ × ℕ × ℤ → Bool),
        ((G.edges.filter p).map fun e => (e.1, e.2.1)).Nodup := fun p =>
      (hG.2).sublist ((List.filter_sublist).map _)
    unfold layeredGraph
    rw [List.map_append, List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · -- First half: intralayer edges.
      rw [List.map_flatMap, List.nodup_flatMap]
      refine ⟨fun i _ => ?_, ?_⟩
      · have hsub : ((nonnegEdges G).map fun e => (e.1, e.2.1)).Nodup := hnd_filter _
        rw [List.map_map]
        change ((nonnegEdges G).map
          ((fun p : ℕ × ℕ => (layerVertex G.n i p.1, layerVertex G.n i p.2)) ∘
            (fun e : ℕ × ℕ × ℤ => (e.1, e.2.1)))).Nodup
        rw [← List.map_map]
        refine hsub.map fun p₁ p₂ h => ?_
        simp only [Prod.mk.injEq, layerVertex] at h
        exact Prod.ext (by omega) (by omega)
      · refine (List.nodup_range (n := k + 1)).imp fun {i j} hne x hxi hxj => ?_
        dsimp only at hxi hxj
        rw [List.map_map] at hxi hxj
        rcases List.mem_map.1 hxi with ⟨e₁, he₁, rfl⟩
        rcases List.mem_map.1 hxj with ⟨e₂, he₂, hEq⟩
        have hlt₁ := hG.1 e₁ (List.mem_filter.1 he₁).1
        have hlt₂ := hG.1 e₂ (List.mem_filter.1 he₂).1
        have h1 : layerVertex G.n j e₂.1 = layerVertex G.n i e₁.1 := (Prod.mk.inj hEq).1
        have hdiv : layerVertex G.n j e₂.1 / G.n = layerVertex G.n i e₁.1 / G.n := by rw [h1]
        rw [layerVertex_div hlt₂.1, layerVertex_div hlt₁.1] at hdiv
        exact hne hdiv.symm
    · -- Second half: interlayer edges.
      rw [List.map_flatMap, List.nodup_flatMap]
      refine ⟨fun i _ => ?_, ?_⟩
      · have hsub : ((negEdges G).map fun e => (e.1, e.2.1)).Nodup := hnd_filter _
        rw [List.map_map]
        change ((negEdges G).map
          ((fun p : ℕ × ℕ => (layerVertex G.n i p.1, layerVertex G.n (i + 1) p.2)) ∘
            (fun e : ℕ × ℕ × ℤ => (e.1, e.2.1)))).Nodup
        rw [← List.map_map]
        refine hsub.map fun p₁ p₂ h => ?_
        simp only [Prod.mk.injEq, layerVertex] at h
        exact Prod.ext (by omega) (by omega)
      · refine (List.nodup_range (n := k)).imp fun {i j} hne x hxi hxj => ?_
        dsimp only at hxi hxj
        rw [List.map_map] at hxi hxj
        rcases List.mem_map.1 hxi with ⟨e₁, he₁, rfl⟩
        rcases List.mem_map.1 hxj with ⟨e₂, he₂, hEq⟩
        have hlt₁ := hG.1 e₁ (List.mem_filter.1 he₁).1
        have hlt₂ := hG.1 e₂ (List.mem_filter.1 he₂).1
        have h1 : layerVertex G.n j e₂.1 = layerVertex G.n i e₁.1 := (Prod.mk.inj hEq).1
        have hdiv : layerVertex G.n j e₂.1 / G.n = layerVertex G.n i e₁.1 / G.n := by rw [h1]
        rw [layerVertex_div hlt₂.1, layerVertex_div hlt₁.1] at hdiv
        exact hne hdiv.symm
    · -- Disjointness between intralayer and interlayer edges.
      intro p₁ hp₁ p₂ hp₂ hEq
      subst hEq
      rcases List.mem_map.1 hp₁ with ⟨e₁, he₁, rfl⟩
      rcases List.mem_map.1 hp₂ with ⟨e₂, he₂, hEq2⟩
      rcases List.mem_flatMap.1 he₁ with ⟨i₁, _, he₁'⟩
      rcases List.mem_map.1 he₁' with ⟨a₁, ha₁, rfl⟩
      rcases List.mem_flatMap.1 he₂ with ⟨i₂, _, he₂'⟩
      rcases List.mem_map.1 he₂' with ⟨a₂, ha₂, rfl⟩
      have hlt₁ := hG.1 a₁ (List.mem_filter.1 ha₁).1
      have hlt₂ := hG.1 a₂ (List.mem_filter.1 ha₂).1
      have ⟨h1, h2⟩ := Prod.mk.inj hEq2
      dsimp only at h1 h2
      have hd1 : layerVertex G.n i₂ a₂.1 / G.n = layerVertex G.n i₁ a₁.1 / G.n := by rw [h1]
      have hd2 : layerVertex G.n (i₂ + 1) a₂.2.1 / G.n = layerVertex G.n i₁ a₁.2.1 / G.n := by
        rw [h2]
      rw [layerVertex_div hlt₂.1, layerVertex_div hlt₁.1] at hd1
      rw [layerVertex_div hlt₂.2, layerVertex_div hlt₁.2] at hd2
      omega

/-- Every edge of `layeredGraph G k` stays in the same layer or moves to the next layer; if it
stays in the same layer, its weight is nonnegative. -/
theorem layeredGraph_edge_layer_le {G : Graph} (hG : G.IsValid) {k : ℕ}
    {e' : ℕ × ℕ × ℤ} (he' : e' ∈ (layeredGraph G k).edges) :
    e'.1 / G.n ≤ e'.2.1 / G.n ∧ (e'.1 / G.n = e'.2.1 / G.n → 0 ≤ e'.2.2) := by
  rcases mem_layeredGraph_edges.1 he' with
    ⟨i, _, e, he, hnn, rfl⟩ | ⟨i, _, e, he, _, rfl⟩
  · have hlt := hG.1 e he
    rw [layerVertex_div hlt.1, layerVertex_div hlt.2]
    exact ⟨le_rfl, fun _ => hnn⟩
  · have hlt := hG.1 e he
    rw [layerVertex_div hlt.1, layerVertex_div hlt.2]
    exact ⟨Nat.le_succ i, fun h => absurd h (by omega)⟩

/-- Along any path in `layeredGraph G k`, the layer index is nondecreasing. -/
theorem layeredGraph_reaches_layer_le {G : Graph} (hG : G.IsValid) {k x y : ℕ}
    (hr : (layeredGraph G k).Reaches x y) : x / G.n ≤ y / G.n := by
  obtain ⟨p, ⟨hne, _, hchain⟩, hhead, hlast⟩ := hr
  have haux : ∀ (l : List ℕ) (a : ℕ), l.IsChain (layeredGraph G k).Adj →
      l.head? = some a → l.getLast? = some y → a / G.n ≤ y / G.n := by
    intro l
    induction l with
    | nil => intro _ _ hh _; simp at hh
    | cons a rest ih =>
      intro a₀ hch hh hl
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst hh
      cases rest with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hl
        subst hl
        exact le_rfl
      | cons b tail =>
        obtain ⟨⟨c, hc⟩, hch'⟩ := List.isChain_cons_cons.1 hch
        exact le_trans (layeredGraph_edge_layer_le hG hc).1 (ih b hch' rfl (by simpa using hl))
  exact haux p x hchain hhead hlast

/-- Every SCC of `layeredGraph G k` lies inside a single layer. -/
theorem layeredGraph_scc_same_layer {G : Graph} (hG : G.IsValid) {k x y : ℕ}
    (hy : y ∈ (layeredGraph G k).scc x) : x / G.n = y / G.n :=
  le_antisymm (layeredGraph_reaches_layer_le hG hy.1) (layeredGraph_reaches_layer_le hG hy.2)

/-- **Premise of Lemma 5.4 for `layeredGraph G k`** (fix for `corrections/paper.md`, entry 9): every edge
inside an SCC of `layeredGraph G k` lies within a single layer and hence has nonnegative weight. -/
theorem layeredGraph_scc_edges_nonneg {G : Graph} (hG : G.IsValid) (k : ℕ) :
    ∀ e' ∈ (layeredGraph G k).edges, e'.2.1 ∈ (layeredGraph G k).scc e'.1 → 0 ≤ e'.2.2 := by
  intro e' he' hscc
  exact (layeredGraph_edge_layer_le hG he').2 (layeredGraph_scc_same_layer hG hscc)

/-- `lemma55MinDist` equals the infimum over `i : Fin (k + 1)`. -/
theorem lemma55MinDist_eq_iInf (G : Graph) (k : ℕ) (d' : ℕ → EReal) (u : ℕ) :
    lemma55MinDist G k d' u = ⨅ i : Fin (k + 1), d' (layerVertex G.n i.1 u) := by
  unfold lemma55MinDist
  apply le_antisymm
  · refine le_iInf fun i => foldr_min_top_le_of_mem ?_
    exact List.mem_map.2 ⟨i.1, List.mem_range.2 i.2, rfl⟩
  · refine le_foldr_min_top fun x hx => ?_
    rcases List.mem_map.1 hx with ⟨i, hi, rfl⟩
    exact iInf_le (fun j : Fin (k + 1) => d' (layerVertex G.n j.1 u)) ⟨i, List.mem_range.1 hi⟩

end

end NegSSSP.FewNeg
