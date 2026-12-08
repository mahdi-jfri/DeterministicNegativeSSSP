module

public import NegSSSP.PathCover.Correct
import Mathlib.Data.Finset.Card

/-!
# Relabeling of graphs, path covers, and `RepProj`

A word-RAM implementation of `PathCover` allocates vertices of `G'` in place in a different order
from the recursive model `pathCoverAt`. This file proves that renaming the vertices of `G'` by any
bijection `σ` of `{0, …, G'.n - 1}` (and optionally permuting its edge list) preserves every
property of Section 4:

* **Bijections on `{0, …, n - 1}`** (`IsVertexBij`): reflexivity, symmetry (via inverse `τ`),
  transitivity, and sum invariance `∑ v < n, g (σ v) = ∑ v < n, g v`.
* **Graph relabeling** (`relabelGraph`, `IsGraphRelabeling`): preserves `IsValid`, edge count `m`,
  edge weights, paths, path weights, reachability, SCCs, `distIn`, `IsClustered`, `IsProjection`,
  `Covers`, `IsPathCovering`, `IsPathCover`, `HasReps`, `CoversFromRep`, `IsRepPathCover`, and
  vertex-projection sums `∑_{v < n'} f (π v)` (including `∑_{v < n'} deg_G (π v)`).
* **`RepProj` relabeling** (`relabelProj`, `RepProj.IsRelabeling`): preserves `RepProj.IsValid`,
  `RepProj.ProjIn`, representative domains, `RepProj.HasFullReps`, `IsRepPathCover`,
  `PathCoverCorrect`, edge count, and degree sums; is reflexive, symmetric, transitive; and is
  congruent under `layeredProj` (`layeredProj_isRelabeling`).
-/

namespace NegSSSP.PathCover

open NegSSSP.Graph

/-! ## Definitions -/

@[expose] public section

/-- `σ` is a bijection of `{0, …, n - 1}` onto itself. -/
def IsVertexBij (n : ℕ) (σ : ℕ → ℕ) : Prop :=
  (∀ x < n, σ x < n) ∧
  (∀ x < n, ∀ y < n, σ x = σ y → x = y) ∧
  (∀ y < n, ∃ x < n, σ x = y)

/-- Rename every vertex `v` of `G'` to `σ v`. -/
def relabelGraph (G' : Graph) (σ : ℕ → ℕ) : Graph :=
  ⟨G'.n, G'.edges.map fun e => (σ e.1, σ e.2.1, e.2.2)⟩

/-- `G''` is obtained from `G'` by renaming every vertex `v < G'.n` to `σ v` (allowing edges to be
permuted in any order). -/
def IsGraphRelabeling (G' G'' : Graph) (σ : ℕ → ℕ) : Prop :=
  G''.n = G'.n ∧ IsVertexBij G'.n σ ∧
    G''.edges.Perm (G'.edges.map fun e => (σ e.1, σ e.2.1, e.2.2))

/-- Rename every vertex `v` of `P'` to `σ v` using inverse `τ` for `proj`. -/
def relabelProj (P' : RepProj) (σ τ : ℕ → ℕ) : RepProj where
  graph := relabelGraph P'.graph σ
  proj := fun y => P'.proj (τ y)
  rep := fun v => (P'.rep v).map σ

/-- `P''` is a relabeling of `P'` by `σ`: `P''.graph` is a relabeling of `P'.graph` by `σ`,
`P''.proj (σ x) = P'.proj x` on `{0, …, P'.graph.n - 1}`, and `P''.rep v = (P'.rep v).map σ`. -/
def RepProj.IsRelabeling (P' P'' : RepProj) (σ : ℕ → ℕ) : Prop :=
  IsGraphRelabeling P'.graph P''.graph σ ∧
  (∀ x < P'.graph.n, P''.proj (σ x) = P'.proj x) ∧
  (∀ v, P''.rep v = (P'.rep v).map σ)

/-- Block bijection on `layeredProj H Ps` applying `σs i` inside layer `i`. -/
def layeredRelabelMap : List RepProj → (ℕ → ℕ → ℕ) → ℕ → ℕ
  | [], _, x => x
  | P :: rest, σs, x =>
    if x < P.graph.n then σs 0 x
    else P.graph.n + layeredRelabelMap rest (fun i => σs (i + 1)) (x - P.graph.n)

end

/-! ## Vertex bijections -/

public section

theorem IsVertexBij.refl (n : ℕ) : IsVertexBij n id :=
  ⟨fun _ hx => hx, fun _ _ _ _ h => h, fun y hy => ⟨y, hy, rfl⟩⟩

theorem IsVertexBij.of_inv {n : ℕ} {σ τ : ℕ → ℕ}
    (hσ : ∀ x < n, σ x < n) (hτ : ∀ y < n, τ y < n)
    (hleft : ∀ x < n, τ (σ x) = x) (hright : ∀ y < n, σ (τ y) = y) :
    IsVertexBij n σ :=
  ⟨hσ, fun x hx y hy h => by rw [← hleft x hx, ← hleft y hy, h],
    fun y hy => ⟨τ y, hτ y hy, hright y hy⟩⟩

theorem IsVertexBij.exists_inv {n : ℕ} {σ : ℕ → ℕ} (hσ : IsVertexBij n σ) :
    ∃ τ : ℕ → ℕ, IsVertexBij n τ ∧ (∀ x < n, τ (σ x) = x) ∧ (∀ y < n, σ (τ y) = y) := by
  classical
  let τ : ℕ → ℕ := fun y => if h : y < n then (hσ.2.2 y h).choose else y
  have hτ_lt : ∀ y < n, τ y < n := fun y hy => by
    simp only [τ, hy, ↓reduceDIte]; exact (hσ.2.2 y hy).choose_spec.1
  have hright : ∀ y < n, σ (τ y) = y := fun y hy => by
    simp only [τ, hy, ↓reduceDIte]; exact (hσ.2.2 y hy).choose_spec.2
  have hleft : ∀ x < n, τ (σ x) = x := fun x hx =>
    hσ.2.1 _ (hτ_lt _ (hσ.1 x hx)) x hx (hright _ (hσ.1 x hx))
  exact ⟨τ, IsVertexBij.of_inv hτ_lt hσ.1 hright hleft, hleft, hright⟩

theorem IsVertexBij.trans {n : ℕ} {σ₁ σ₂ : ℕ → ℕ}
    (h₁ : IsVertexBij n σ₁) (h₂ : IsVertexBij n σ₂) : IsVertexBij n (σ₂ ∘ σ₁) := by
  refine ⟨fun x hx => h₂.1 _ (h₁.1 x hx), fun x hx y hy h => ?_, fun z hz => ?_⟩
  · exact h₁.2.1 x hx y hy (h₂.2.1 _ (h₁.1 x hx) _ (h₁.1 y hy) h)
  · obtain ⟨y, hy, rfl⟩ := h₂.2.2 z hz
    obtain ⟨x, hx, rfl⟩ := h₁.2.2 y hy
    exact ⟨x, hx, rfl⟩

/-- Reindexing a sum over `Finset.range n` by a vertex bijection `σ`. -/
theorem IsVertexBij.sum_range {n : ℕ} {σ : ℕ → ℕ} (hσ : IsVertexBij n σ) (g : ℕ → ℕ) :
    ∑ y ∈ Finset.range n, g y = ∑ x ∈ Finset.range n, g (σ x) := by
  symm
  refine Finset.sum_bij (fun x _ => σ x) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro x hx; exact Finset.mem_range.2 (hσ.1 x (Finset.mem_range.1 hx))
  · intro x hx y hy h; exact hσ.2.1 x (Finset.mem_range.1 hx) y (Finset.mem_range.1 hy) h
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := hσ.2.2 y (Finset.mem_range.1 hy)
    exact ⟨x, Finset.mem_range.2 hx, rfl⟩

/-! ## Graph relabeling: constructors, equivalence, validity, edge count, sums -/

theorem IsGraphRelabeling.refl (G' : Graph) : IsGraphRelabeling G' G' id :=
  ⟨rfl, IsVertexBij.refl G'.n, by simp⟩

theorem IsGraphRelabeling.of_relabelGraph (G' : Graph) {σ : ℕ → ℕ} (hσ : IsVertexBij G'.n σ) :
    IsGraphRelabeling G' (relabelGraph G' σ) σ :=
  ⟨rfl, hσ, List.Perm.refl _⟩

theorem IsGraphRelabeling.of_sameGraph {G' G'' : Graph}
    (hn : G''.n = G'.n) (hperm : G''.edges.Perm G'.edges) :
    IsGraphRelabeling G' G'' id :=
  ⟨hn, IsVertexBij.refl G'.n, by simpa using hperm⟩

/-- Construct `IsGraphRelabeling` from edge-set equivalence when both graphs are valid. -/
theorem IsGraphRelabeling.of_mem_edges {G' G'' : Graph} {σ : ℕ → ℕ}
    (hG' : G'.IsValid) (hG'' : G''.IsValid) (hn : G''.n = G'.n) (hσ : IsVertexBij G'.n σ)
    (hmem : ∀ u v c, (u, v, c) ∈ G''.edges ↔
      ∃ x y, (x, y, c) ∈ G'.edges ∧ σ x = u ∧ σ y = v) :
    IsGraphRelabeling G' G'' σ := by
  refine ⟨hn, hσ, ?_⟩
  have hnd'' : G''.edges.Nodup := List.Nodup.of_map (fun e => (e.1, e.2.1)) hG''.2
  have hnd_map : (G'.edges.map fun e => (σ e.1, σ e.2.1, e.2.2)).Nodup := by
    have hnd' : G'.edges.Nodup := List.Nodup.of_map (fun e => (e.1, e.2.1)) hG'.2
    refine hnd'.map_on ?_
    intro e₁ he₁ e₂ he₂ heq
    have h1 := hG'.1 e₁ he₁
    have h2 := hG'.1 e₂ he₂
    simp only [Prod.mk.injEq] at heq
    exact Prod.ext (hσ.2.1 _ h1.1 _ h2.1 heq.1)
      (Prod.ext (hσ.2.1 _ h1.2 _ h2.2 heq.2.1) heq.2.2)
  rw [List.perm_ext_iff_of_nodup hnd'' hnd_map]
  rintro ⟨u, v, c⟩
  rw [hmem, List.mem_map]
  constructor
  · rintro ⟨x, y, hxy, rfl, rfl⟩
    exact ⟨(x, y, c), hxy, rfl⟩
  · rintro ⟨⟨x, y, c'⟩, hxy, heq⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl, rfl⟩
    exact ⟨x, y, hxy, rfl, rfl⟩

/-- Relabeling preserves `Graph.IsValid`. -/
theorem IsGraphRelabeling.isValid {G' G'' : Graph} {σ : ℕ → ℕ}
    (hrel : IsGraphRelabeling G' G'' σ) (hG' : G'.IsValid) : G''.IsValid := by
  rcases hrel with ⟨hn, hσ, hperm⟩
  refine ⟨?_, ?_⟩
  · intro e he
    have he' := hperm.subset he
    rw [List.mem_map] at he'
    obtain ⟨e', he'm, rfl⟩ := he'
    have hlt := hG'.1 e' he'm
    rw [hn]
    exact ⟨hσ.1 _ hlt.1, hσ.1 _ hlt.2⟩
  · have hperm_pairs : (G''.edges.map fun e => (e.1, e.2.1)).Perm
        ((G'.edges.map fun e => (e.1, e.2.1)).map fun p => (σ p.1, σ p.2)) := by
      have h1 := hperm.map (fun e => (e.1, e.2.1))
      simpa [List.map_map, Function.comp_def] using h1
    rw [hperm_pairs.nodup_iff]
    refine hG'.2.map_on ?_
    intro p₁ hp₁ p₂ hp₂ heq
    rw [List.mem_map] at hp₁ hp₂
    obtain ⟨e₁, he₁, rfl⟩ := hp₁
    obtain ⟨e₂, he₂, rfl⟩ := hp₂
    have h1 := hG'.1 e₁ he₁
    have h2 := hG'.1 e₂ he₂
    simp only [Prod.mk.injEq] at heq
    exact Prod.ext (hσ.2.1 _ h1.1 _ h2.1 heq.1) (hσ.2.1 _ h1.2 _ h2.2 heq.2)

/-- Relabeling preserves the number of edges `m`. -/
theorem IsGraphRelabeling.m_eq {G' G'' : Graph} {σ : ℕ → ℕ}
    (hrel : IsGraphRelabeling G' G'' σ) : G''.m = G'.m := by
  unfold Graph.m
  rw [hrel.2.2.length_eq, List.length_map]

/-- Relabeling preserves sums of functions of `π(v)` (in particular `∑ deg_G(π(v))`). -/
theorem IsGraphRelabeling.sum_proj_eq {G' G'' : Graph} {σ π π'' : ℕ → ℕ}
    (hrel : IsGraphRelabeling G' G'' σ) (hπ : ∀ x < G'.n, π'' (σ x) = π x) (f : ℕ → ℕ) :
    ∑ v ∈ Finset.range G''.n, f (π'' v) = ∑ v ∈ Finset.range G'.n, f (π v) := by
  rw [hrel.1, hrel.2.1.sum_range (fun v => f (π'' v))]
  exact Finset.sum_congr rfl fun x hx => by rw [hπ x (Finset.mem_range.1 hx)]

/-- Symmetry of `IsGraphRelabeling` (with an explicit inverse `τ`) when `G'` is valid. -/
theorem IsGraphRelabeling.symm {G' G'' : Graph} {σ τ : ℕ → ℕ}
    (hrel : IsGraphRelabeling G' G'' σ) (hG' : G'.IsValid)
    (hτ_bij : IsVertexBij G'.n τ) (hleft : ∀ x < G'.n, τ (σ x) = x) :
    IsGraphRelabeling G'' G' τ := by
  rcases hrel with ⟨hn, _, hperm⟩
  refine ⟨hn.symm, hn ▸ hτ_bij, ?_⟩
  have hmap : (G'.edges.map fun e => (σ e.1, σ e.2.1, e.2.2)).map
      (fun e => (τ e.1, τ e.2.1, e.2.2)) = G'.edges := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id G'.edges]
    refine List.map_congr_left fun e he => ?_
    have hlt := hG'.1 e he
    simp only [Function.comp_def, id_eq, hleft _ hlt.1, hleft _ hlt.2]
  exact hmap ▸ (hperm.map (fun e => (τ e.1, τ e.2.1, e.2.2))).symm

theorem IsGraphRelabeling.exists_symm {G' G'' : Graph} {σ : ℕ → ℕ}
    (hrel : IsGraphRelabeling G' G'' σ) (hG' : G'.IsValid) :
    ∃ τ, IsGraphRelabeling G'' G' τ ∧ (∀ x < G'.n, τ (σ x) = x) ∧ (∀ y < G''.n, σ (τ y) = y) := by
  obtain ⟨τ, hτ, hleft, hright⟩ := hrel.2.1.exists_inv
  exact ⟨τ, hrel.symm hG' hτ hleft, hleft, hrel.1 ▸ hright⟩

/-- Transitivity of `IsGraphRelabeling`. -/
theorem IsGraphRelabeling.trans {G₁ G₂ G₃ : Graph} {σ₁ σ₂ : ℕ → ℕ}
    (h₁ : IsGraphRelabeling G₁ G₂ σ₁) (h₂ : IsGraphRelabeling G₂ G₃ σ₂) :
    IsGraphRelabeling G₁ G₃ (σ₂ ∘ σ₁) := by
  rcases h₁ with ⟨hn₁, hσ₁, hperm₁⟩
  rcases h₂ with ⟨hn₂, hσ₂, hperm₂⟩
  refine ⟨hn₂.trans hn₁, hσ₁.trans (hn₁ ▸ hσ₂), ?_⟩
  have h1 := hperm₁.map (fun e => (σ₂ e.1, σ₂ e.2.1, e.2.2))
  simpa [List.map_map, Function.comp_def] using hperm₂.trans h1

/-! ## Edge, path, weight, SCC, and clustering preservation -/

theorem IsGraphRelabeling.mem_edges_iff {G' G'' : Graph} {σ : ℕ → ℕ}
    (hrel : IsGraphRelabeling G' G'' σ) (hG' : G'.IsValid)
    {x y : ℕ} (hx : x < G'.n) (hy : y < G'.n) (c : ℤ) :
    (σ x, σ y, c) ∈ G''.edges ↔ (x, y, c) ∈ G'.edges := by
  rw [hrel.2.2.mem_iff, List.mem_map]
  constructor
  · rintro ⟨⟨a, b, c'⟩, hab, heq⟩
    have hlt := hG'.1 (a, b, c') hab
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨heq1, heq2, rfl⟩
    have ha : a = x := hrel.2.1.2.1 a hlt.1 x hx heq1
    have hb : b = y := hrel.2.1.2.1 b hlt.2 y hy heq2
    subst ha; subst hb
    exact hab
  · intro h; exact ⟨(x, y, c), h, rfl⟩

theorem IsGraphRelabeling.adj_iff {G' G'' : Graph} {σ : ℕ → ℕ}
    (hrel : IsGraphRelabeling G' G'' σ) (hG' : G'.IsValid)
    {x y : ℕ} (hx : x < G'.n) (hy : y < G'.n) :
    G''.Adj (σ x) (σ y) ↔ G'.Adj x y := by
  simp only [Graph.Adj, hrel.mem_edges_iff hG' hx hy]

theorem IsGraphRelabeling.wt_eq {G' G'' : Graph} {σ : ℕ → ℕ}
    (hrel : IsGraphRelabeling G' G'' σ) (hG' : G'.IsValid)
    {x y : ℕ} (hx : x < G'.n) (hy : y < G'.n) :
    G''.wt (σ x) (σ y) = G'.wt x y := by
  have hG'' := hrel.isValid hG'
  by_cases hadj : G'.Adj x y
  · have hm' := hG'.mem_edges_of_adj hadj
    have hm'' := (hrel.mem_edges_iff hG' hx hy _).2 hm'
    exact hG''.wt_eq_of_mem hm''
  · have hnot : ¬ G''.Adj (σ x) (σ y) := by rwa [hrel.adj_iff hG' hx hy]
    rw [wt_eq_zero_of_not_adj hnot, wt_eq_zero_of_not_adj hadj]

theorem IsGraphRelabeling.isPath_map {G' G'' : Graph} {σ : ℕ → ℕ}
    (hrel : IsGraphRelabeling G' G'' σ) (hG' : G'.IsValid) {p : List ℕ} (hp : G'.IsPath p) :
    G''.IsPath (p.map σ) := by
  refine ⟨by simp [hp.1], ?_, ?_⟩
  · intro y hy
    rw [List.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [hrel.1]
    exact hrel.2.1.1 x (hp.lt_n hx)
  · rw [List.isChain_iff_getElem]
    intro k hk
    simp only [List.length_map] at hk
    simp only [List.getElem_map]
    have hx := hp.lt_n (List.getElem_mem (by omega : k < p.length))
    have hy := hp.lt_n (List.getElem_mem (by omega : k + 1 < p.length))
    exact (hrel.adj_iff hG' hx hy).2 (hp.adj_getElem hk)

theorem IsGraphRelabeling.isPathFromTo_map {G' G'' : Graph} {σ : ℕ → ℕ}
    (hrel : IsGraphRelabeling G' G'' σ) (hG' : G'.IsValid) {s t : ℕ} {p : List ℕ}
    (hp : G'.IsPathFromTo s t p) :
    G''.IsPathFromTo (σ s) (σ t) (p.map σ) :=
  ⟨hrel.isPath_map hG' hp.1,
    by rw [List.head?_map, hp.2.1, Option.map_some],
    by rw [List.getLast?_map, hp.2.2, Option.map_some]⟩

theorem IsGraphRelabeling.weight_map {G' G'' : Graph} {σ : ℕ → ℕ}
    (hrel : IsGraphRelabeling G' G'' σ) (hG' : G'.IsValid) {p : List ℕ}
    (hlt : ∀ v ∈ p, v < G'.n) :
    G''.weight (p.map σ) = G'.weight p := by
  induction p with
  | nil => simp
  | cons a rest ih =>
    cases rest with
    | nil => simp
    | cons b rest' =>
      simp only [List.map_cons, weight_cons_cons]
      have ha : a < G'.n := hlt a (by simp)
      have hb : b < G'.n := hlt b (by simp)
      have htail := ih (fun v hv => hlt v (List.mem_cons_of_mem a hv))
      simp only [List.map_cons] at htail
      rw [hrel.wt_eq hG' ha hb, htail]

theorem IsGraphRelabeling.reaches_map {G' G'' : Graph} {σ : ℕ → ℕ}
    (hrel : IsGraphRelabeling G' G'' σ) (hG' : G'.IsValid) {s t : ℕ} (h : G'.Reaches s t) :
    G''.Reaches (σ s) (σ t) := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p.map σ, hrel.isPathFromTo_map hG' hp⟩

theorem IsGraphRelabeling.reaches_iff {G' G'' : Graph} {σ : ℕ → ℕ}
    (hrel : IsGraphRelabeling G' G'' σ) (hG' : G'.IsValid)
    {s t : ℕ} (hs : s < G'.n) (ht : t < G'.n) :
    G''.Reaches (σ s) (σ t) ↔ G'.Reaches s t := by
  constructor
  · intro h
    obtain ⟨τ, hsymm, hleft, _⟩ := hrel.exists_symm hG'
    have h' := hsymm.reaches_map (hrel.isValid hG') h
    rwa [hleft s hs, hleft t ht] at h'
  · exact hrel.reaches_map hG'

theorem IsGraphRelabeling.mem_scc_iff {G' G'' : Graph} {σ : ℕ → ℕ}
    (hrel : IsGraphRelabeling G' G'' σ) (hG' : G'.IsValid)
    {u x : ℕ} (hu : u < G'.n) (hx : x < G'.n) :
    σ x ∈ G''.scc (σ u) ↔ x ∈ G'.scc u := by
  simp only [Graph.scc, Set.mem_ofPred_eq, hrel.reaches_iff hG' hu hx, hrel.reaches_iff hG' hx hu]

theorem IsGraphRelabeling.isClustered {G' G'' : Graph} {σ : ℕ → ℕ}
    (hrel : IsGraphRelabeling G' G'' σ) (hG' : G'.IsValid) {D : ℝ}
    (hC : G'.IsClustered D) : G''.IsClustered D := by
  obtain ⟨τ, hsymm, hleft, hright⟩ := hrel.exists_symm hG'
  have hG'' := hrel.isValid hG'
  intro u s hs t ht
  have hu_lt : u < G''.n := by obtain ⟨p, hp⟩ := hs.1; exact hp.head_lt
  have hs_lt : s < G''.n := by obtain ⟨p, hp⟩ := hs.1; exact hp.last_lt
  have ht_lt : t < G''.n := by obtain ⟨p, hp⟩ := ht.1; exact hp.last_lt
  have hτu : τ u < G'.n := hrel.1 ▸ hsymm.2.1.1 u hu_lt
  have hτs : τ s < G'.n := hrel.1 ▸ hsymm.2.1.1 s hs_lt
  have hτt : τ t < G'.n := hrel.1 ▸ hsymm.2.1.1 t ht_lt
  have hs' : τ s ∈ G'.scc (τ u) := ⟨hsymm.reaches_map hG'' hs.1, hsymm.reaches_map hG'' hs.2⟩
  have ht' : τ t ∈ G'.scc (τ u) := ⟨hsymm.reaches_map hG'' ht.1, hsymm.reaches_map hG'' ht.2⟩
  have hdist_le : G''.distIn (G''.scc u) s t ≤ G'.distIn (G'.scc (τ u)) (τ s) (τ t) := by
    unfold Graph.distIn
    refine le_iInf₂ fun p hp => ?_
    have hp_map : G''.IsPathFromTo s t (p.map σ) := by
      have h1 := hrel.isPathFromTo_map hG' hp.1
      rwa [hright s hs_lt, hright t ht_lt] at h1
    have hp_scc : ∀ v ∈ p.map σ, v ∈ G''.scc u := by
      intro v hv
      rw [List.mem_map] at hv
      obtain ⟨x, hx, rfl⟩ := hv
      have hx_lt : x < G'.n := hp.1.1.lt_n hx
      have h1 := (hrel.mem_scc_iff hG' hτu hx_lt).2 (hp.2 x hx)
      rwa [hright u hu_lt] at h1
    have hwt := hrel.weight_map hG' (fun v hv => hp.1.1.lt_n hv)
    calc ⨅ q, ⨅ (_ : G''.IsPathFromTo s t q ∧ ∀ v ∈ q, v ∈ G''.scc u),
            ((G''.weight q : ℝ) : EReal)
        ≤ ((G''.weight (p.map σ) : ℝ) : EReal) := iInf₂_le (p.map σ) ⟨hp_map, hp_scc⟩
      _ = ((G'.weight p : ℝ) : EReal) := by rw [hwt]
  exact le_trans hdist_le (hC (τ u) (τ s) hs' (τ t) ht')

theorem IsGraphRelabeling.isClustered_iff {G' G'' : Graph} {σ : ℕ → ℕ}
    (hrel : IsGraphRelabeling G' G'' σ) (hG' : G'.IsValid) (D : ℝ) :
    G''.IsClustered D ↔ G'.IsClustered D := by
  constructor
  · intro hC
    obtain ⟨τ, hsymm, _, _⟩ := hrel.exists_symm hG'
    exact hsymm.isClustered (hrel.isValid hG') hC
  · exact hrel.isClustered hG'

/-! ## Projection, path covering, and `IsRepPathCover` preservation -/

theorem IsGraphRelabeling.isProjection_iff {G G' G'' : Graph} {σ π π'' : ℕ → ℕ}
    (hrel : IsGraphRelabeling G' G'' σ) (hG' : G'.IsValid)
    (hπ : ∀ x < G'.n, π'' (σ x) = π x) :
    G.IsProjection G'' π'' ↔ G.IsProjection G' π := by
  constructor
  · intro hP
    refine ⟨fun x hx => ?_, fun e he => ?_⟩
    · rw [← hπ x hx]
      exact hP.1 (σ x) (hrel.1 ▸ hrel.2.1.1 x hx)
    · have hlt := hG'.1 e he
      have he'' : (σ e.1, σ e.2.1, e.2.2) ∈ G''.edges :=
        (hrel.mem_edges_iff hG' hlt.1 hlt.2 e.2.2).2 he
      have h := hP.2 _ he''
      simpa only [hπ e.1 hlt.1, hπ e.2.1 hlt.2] using h
  · intro hP
    refine ⟨fun y hy => ?_, fun e he => ?_⟩
    · obtain ⟨x, hx, rfl⟩ := hrel.2.1.2.2 y (hrel.1 ▸ hy)
      rw [hπ x hx]
      exact hP.1 x hx
    · have he' := hrel.2.2.subset he
      rw [List.mem_map] at he'
      obtain ⟨e', he'm, rfl⟩ := he'
      have hlt := hG'.1 e' he'm
      have h := hP.2 e' he'm
      simpa only [hπ e'.1 hlt.1, hπ e'.2.1 hlt.2] using h

theorem IsGraphRelabeling.covers_iff {G' G'' : Graph} {σ π π'' : ℕ → ℕ}
    (hrel : IsGraphRelabeling G' G'' σ) (hG' : G'.IsValid)
    (hπ : ∀ x < G'.n, π'' (σ x) = π x) (p : List ℕ) :
    G''.Covers π'' p ↔ G'.Covers π p := by
  constructor
  · rintro ⟨q, hq, hmap⟩
    obtain ⟨τ, hsymm, _, hright⟩ := hrel.exists_symm hG'
    refine ⟨q.map τ, hsymm.isPath_map (hrel.isValid hG') hq, ?_⟩
    rw [List.map_map, ← hmap]
    refine List.map_congr_left fun y hy => ?_
    have hy_lt : y < G''.n := hq.lt_n hy
    have hτ_lt : τ y < G'.n := hrel.1 ▸ hsymm.2.1.1 y hy_lt
    simp only [Function.comp_def, ← hπ (τ y) hτ_lt, hright y hy_lt]
  · rintro ⟨q, hq, hmap⟩
    refine ⟨q.map σ, hrel.isPath_map hG' hq, ?_⟩
    rw [List.map_map, ← hmap]
    refine List.map_congr_left fun x hx => ?_
    simp only [Function.comp_def, hπ x (hq.lt_n hx)]

theorem IsGraphRelabeling.isPathCovering_iff {G G' G'' : Graph} {σ π π'' : ℕ → ℕ}
    (hrel : IsGraphRelabeling G' G'' σ) (hG' : G'.IsValid)
    (hπ : ∀ x < G'.n, π'' (σ x) = π x) (d : ℝ) :
    G.IsPathCovering G'' π'' d ↔ G.IsPathCovering G' π d := by
  simp only [Graph.IsPathCovering, hrel.covers_iff hG' hπ]

theorem IsGraphRelabeling.isPathCover_iff {G G' G'' : Graph} {σ π π'' : ℕ → ℕ}
    (hrel : IsGraphRelabeling G' G'' σ) (hG' : G'.IsValid)
    (hπ : ∀ x < G'.n, π'' (σ x) = π x) (d lam : ℝ) :
    G.IsPathCover G'' π'' d lam ↔ G.IsPathCover G' π d lam := by
  simp only [Graph.IsPathCover, hrel.isProjection_iff hG' hπ,
    hrel.isPathCovering_iff hG' hπ, hrel.isClustered_iff hG']

theorem IsGraphRelabeling.hasReps {G' G'' : Graph} {σ π π'' rep rep'' : ℕ → ℕ} {S : Set ℕ}
    (hrel : IsGraphRelabeling G' G'' σ)
    (hπ : ∀ x < G'.n, π'' (σ x) = π x) (hrep : ∀ v ∈ S, rep'' v = σ (rep v))
    (h : G'.HasReps π rep S) : G''.HasReps π'' rep'' S := by
  intro v hv
  have ⟨hlt, hp⟩ := h v hv
  rw [hrep v hv]
  exact ⟨hrel.1 ▸ hrel.2.1.1 _ hlt, by rw [hπ _ hlt, hp]⟩

theorem IsGraphRelabeling.coversFromRep {G' G'' : Graph} {σ π π'' rep rep'' : ℕ → ℕ} {p : List ℕ}
    (hrel : IsGraphRelabeling G' G'' σ) (hG' : G'.IsValid)
    (hπ : ∀ x < G'.n, π'' (σ x) = π x)
    (hrep : ∀ v, p.head? = some v → rep'' v = σ (rep v))
    (h : G'.CoversFromRep π rep p) : G''.CoversFromRep π'' rep'' p := by
  obtain ⟨q, hq, hmap, hhead⟩ := h
  refine ⟨q.map σ, hrel.isPath_map hG' hq, ?_, ?_⟩
  · rw [List.map_map, ← hmap]
    refine List.map_congr_left fun x hx => ?_
    simp only [Function.comp_def, hπ x (hq.lt_n hx)]
  · rw [List.head?_map, hhead]
    cases hp : p.head? with
    | none => simp
    | some v => simp [hrep v hp]

/-- Relabeling preserves `G.IsRepPathCover` (forward direction). -/
theorem IsGraphRelabeling.isRepPathCover {G G' G'' : Graph} {σ π π'' rep rep'' : ℕ → ℕ} {d lam : ℝ}
    (hrel : IsGraphRelabeling G' G'' σ) (hG' : G'.IsValid)
    (hπ : ∀ x < G'.n, π'' (σ x) = π x) (hrep : ∀ v < G.n, rep'' v = σ (rep v))
    (h : G.IsRepPathCover G' π rep d lam) : G.IsRepPathCover G'' π'' rep'' d lam := by
  refine ⟨(hrel.isPathCover_iff hG' hπ d lam).2 h.1,
    hrel.hasReps hπ hrep h.2.1, fun p hp hwt => ?_⟩
  refine hrel.coversFromRep hG' hπ (fun v hv => hrep v (hp.1.lt_n (List.mem_of_head? hv)))
    (h.2.2 p hp hwt)

/-- Relabeling preserves `G.IsRepPathCover` as an equivalence when `rep` maps into `{0, …, G'.n - 1}`
on `{v | v < G.n}`. -/
theorem IsGraphRelabeling.isRepPathCover_iff {G G' G'' : Graph} {σ π π'' rep rep'' : ℕ → ℕ}
    {d lam : ℝ} (hrel : IsGraphRelabeling G' G'' σ) (hG' : G'.IsValid)
    (hπ : ∀ x < G'.n, π'' (σ x) = π x) (hrep : ∀ v < G.n, rep'' v = σ (rep v))
    (hrep_lt : ∀ v < G.n, rep v < G'.n) :
    G.IsRepPathCover G'' π'' rep'' d lam ↔ G.IsRepPathCover G' π rep d lam := by
  constructor
  · intro h
    obtain ⟨τ, hsymm, hleft, hright⟩ := hrel.exists_symm hG'
    have hπ' : ∀ y < G''.n, π (τ y) = π'' y := fun y hy => by
      have hτ_lt : τ y < G'.n := hrel.1 ▸ hsymm.2.1.1 y hy
      rw [← hπ (τ y) hτ_lt, hright y hy]
    have hrep' : ∀ v < G.n, rep v = τ (rep'' v) := fun v hv => by
      rw [hrep v hv, hleft (rep v) (hrep_lt v hv)]
    exact hsymm.isRepPathCover (hrel.isValid hG') hπ' hrep' h
  · exact hrel.isRepPathCover hG' hπ hrep

/-! ## `RepProj` relabeling -/

theorem RepProj.IsRelabeling.refl (P' : RepProj) : P'.IsRelabeling P' id :=
  ⟨IsGraphRelabeling.refl P'.graph, fun _ _ => rfl, fun v => by simp⟩

theorem RepProj.IsRelabeling.of_relabelProj (P' : RepProj) {σ τ : ℕ → ℕ}
    (hσ : ∀ x < P'.graph.n, σ x < P'.graph.n) (hτ : ∀ y < P'.graph.n, τ y < P'.graph.n)
    (hleft : ∀ x < P'.graph.n, τ (σ x) = x) (hright : ∀ y < P'.graph.n, σ (τ y) = y) :
    P'.IsRelabeling (relabelProj P' σ τ) σ :=
  ⟨IsGraphRelabeling.of_relabelGraph P'.graph (IsVertexBij.of_inv hσ hτ hleft hright),
    fun x hx => by simp [relabelProj, hleft x hx],
    fun _ => rfl⟩

theorem RepProj.IsRelabeling.of_sameGraph {P' P'' : RepProj}
    (hn : P''.graph.n = P'.graph.n) (hperm : P''.graph.edges.Perm P'.graph.edges)
    (hπ : ∀ x < P'.graph.n, P''.proj x = P'.proj x) (hrep : ∀ v, P''.rep v = P'.rep v) :
    P'.IsRelabeling P'' id :=
  ⟨IsGraphRelabeling.of_sameGraph hn hperm, hπ, fun v => by simp [hrep v]⟩

theorem RepProj.IsRelabeling.of_mem_edges {P' P'' : RepProj} {σ : ℕ → ℕ}
    (hP' : P'.graph.IsValid) (hP'' : P''.graph.IsValid) (hn : P''.graph.n = P'.graph.n)
    (hσ : IsVertexBij P'.graph.n σ)
    (hmem : ∀ u v c, (u, v, c) ∈ P''.graph.edges ↔
      ∃ x y, (x, y, c) ∈ P'.graph.edges ∧ σ x = u ∧ σ y = v)
    (hπ : ∀ x < P'.graph.n, P''.proj (σ x) = P'.proj x)
    (hrep : ∀ v, P''.rep v = (P'.rep v).map σ) :
    P'.IsRelabeling P'' σ :=
  ⟨IsGraphRelabeling.of_mem_edges hP' hP'' hn hσ hmem, hπ, hrep⟩

theorem RepProj.IsRelabeling.trans {P₁ P₂ P₃ : RepProj} {σ₁ σ₂ : ℕ → ℕ}
    (h₁ : P₁.IsRelabeling P₂ σ₁) (h₂ : P₂.IsRelabeling P₃ σ₂) :
    P₁.IsRelabeling P₃ (σ₂ ∘ σ₁) := by
  refine ⟨h₁.1.trans h₂.1, fun x hx => ?_, fun v => ?_⟩
  · have hx₂ : σ₁ x < P₂.graph.n := h₁.1.1 ▸ h₁.1.2.1.1 x hx
    simp only [Function.comp_apply, h₂.2.1 _ hx₂, h₁.2.1 x hx]
  · rw [h₂.2.2 v, h₁.2.2 v, Option.map_map]

theorem RepProj.IsRelabeling.symm {P' P'' : RepProj} {σ τ : ℕ → ℕ}
    (hrel : P'.IsRelabeling P'' σ) (hP' : P'.graph.IsValid)
    (hrep_lt : ∀ v x, P'.rep v = some x → x < P'.graph.n)
    (hτ : IsVertexBij P'.graph.n τ)
    (hleft : ∀ x < P'.graph.n, τ (σ x) = x) (hright : ∀ y < P''.graph.n, σ (τ y) = y) :
    P''.IsRelabeling P' τ := by
  refine ⟨hrel.1.symm hP' hτ hleft, fun y hy => ?_, fun v => ?_⟩
  · have hτy : τ y < P'.graph.n := hτ.1 y (hrel.1.1 ▸ hy)
    rw [← hrel.2.1 (τ y) hτy, hright y hy]
  · rw [hrel.2.2 v]
    cases hr : P'.rep v with
    | none => simp
    | some x => simp [hleft x (hrep_lt v x hr)]

theorem RepProj.IsRelabeling.graph_isValid {P' P'' : RepProj} {σ : ℕ → ℕ}
    (hrel : P'.IsRelabeling P'' σ) (hP' : P'.graph.IsValid) : P''.graph.IsValid :=
  hrel.1.isValid hP'

theorem RepProj.IsRelabeling.m_eq {P' P'' : RepProj} {σ : ℕ → ℕ}
    (hrel : P'.IsRelabeling P'' σ) : P''.graph.m = P'.graph.m :=
  hrel.1.m_eq

theorem RepProj.IsRelabeling.sum_proj_eq {P' P'' : RepProj} {σ : ℕ → ℕ}
    (hrel : P'.IsRelabeling P'' σ) (f : ℕ → ℕ) :
    ∑ v ∈ Finset.range P''.graph.n, f (P''.proj v) =
      ∑ v ∈ Finset.range P'.graph.n, f (P'.proj v) :=
  hrel.1.sum_proj_eq hrel.2.1 f

theorem RepProj.IsRelabeling.isValid {G : Graph} {P' P'' : RepProj} {σ : ℕ → ℕ}
    (hrel : P'.IsRelabeling P'' σ) (hP' : P'.IsValid G) : P''.IsValid G := by
  refine ⟨hrel.1.isValid hP'.1, (hrel.1.isProjection_iff hP'.1 hrel.2.1).2 hP'.2.1, ?_⟩
  intro v y hy
  rw [hrel.2.2 v, Option.map_eq_some_iff] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  have ⟨hx_lt, hx_proj⟩ := hP'.2.2 v x hx
  exact ⟨hrel.1.1 ▸ hrel.1.2.1.1 x hx_lt, by rw [hrel.2.1 x hx_lt, hx_proj]⟩

theorem RepProj.IsRelabeling.projIn_iff {A : Finset ℕ} {P' P'' : RepProj} {σ : ℕ → ℕ}
    (hrel : P'.IsRelabeling P'' σ) : P''.ProjIn A ↔ P'.ProjIn A := by
  constructor
  · intro h x hx
    rw [← hrel.2.1 x hx]
    exact h (σ x) (hrel.1.1 ▸ hrel.1.2.1.1 x hx)
  · intro h y hy
    obtain ⟨x, hx, rfl⟩ := hrel.1.2.1.2.2 y (hrel.1.1 ▸ hy)
    rw [hrel.2.1 x hx]
    exact h x hx

theorem RepProj.IsRelabeling.rep_isSome_iff {P' P'' : RepProj} {σ : ℕ → ℕ}
    (hrel : P'.IsRelabeling P'' σ) (v : ℕ) :
    (P''.rep v).isSome ↔ (P'.rep v).isSome := by
  rw [hrel.2.2 v, Option.isSome_map]

theorem RepProj.IsRelabeling.repFun_eq_of_isSome {P' P'' : RepProj} {σ : ℕ → ℕ}
    (hrel : P'.IsRelabeling P'' σ) {v : ℕ} (hv : (P'.rep v).isSome) :
    P''.repFun v = σ (P'.repFun v) := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hv
  simp [RepProj.repFun, hrel.2.2 v, hx]

theorem RepProj.IsRelabeling.hasFullReps_iff {P' P'' : RepProj} {σ : ℕ → ℕ}
    (hrel : P'.IsRelabeling P'' σ) : P''.HasFullReps ↔ P'.HasFullReps := by
  refine forall_congr' fun v => ?_
  rw [hrel.rep_isSome_iff v]
  constructor
  · intro h
    constructor
    · rintro ⟨x, hx, hpx⟩
      exact h.1 ⟨σ x, hrel.1.1 ▸ hrel.1.2.1.1 x hx, by rw [hrel.2.1 x hx, hpx]⟩
    · intro hs
      obtain ⟨y, hy, hpy⟩ := h.2 hs
      obtain ⟨x, hx, rfl⟩ := hrel.1.2.1.2.2 y (hrel.1.1 ▸ hy)
      exact ⟨x, hx, by rwa [← hrel.2.1 x hx]⟩
  · intro h
    constructor
    · rintro ⟨y, hy, hpy⟩
      obtain ⟨x, hx, rfl⟩ := hrel.1.2.1.2.2 y (hrel.1.1 ▸ hy)
      exact h.1 ⟨x, hx, by rwa [← hrel.2.1 x hx]⟩
    · intro hs
      obtain ⟨x, hx, hpx⟩ := h.2 hs
      exact ⟨σ x, hrel.1.1 ▸ hrel.1.2.1.1 x hx, by rw [hrel.2.1 x hx, hpx]⟩

theorem RepProj.IsRelabeling.exists_symm {P' P'' : RepProj} {σ : ℕ → ℕ}
    (hrel : P'.IsRelabeling P'' σ) (hP' : P'.graph.IsValid)
    (hrep_lt : ∀ v x, P'.rep v = some x → x < P'.graph.n) :
    ∃ τ, P''.IsRelabeling P' τ ∧ (∀ x < P'.graph.n, τ (σ x) = x) ∧
      (∀ y < P''.graph.n, σ (τ y) = y) := by
  obtain ⟨τ, hτ, hleft, hright⟩ := hrel.1.2.1.exists_inv
  exact ⟨τ, hrel.symm hP' hrep_lt hτ hleft (hrel.1.1 ▸ hright), hleft, hrel.1.1 ▸ hright⟩

/-- Relabeling preserves `G.IsRepPathCover` on a `RepProj` (whose representatives cover `< G.n`). -/
theorem RepProj.IsRelabeling.isRepPathCover {G : Graph} {P' P'' : RepProj} {σ : ℕ → ℕ}
    {d lam : ℝ} (hrel : P'.IsRelabeling P'' σ) (hP' : P'.graph.IsValid)
    (hrep_some : ∀ v < G.n, (P'.rep v).isSome)
    (h : G.IsRepPathCover P'.graph P'.proj P'.repFun d lam) :
    G.IsRepPathCover P''.graph P''.proj P''.repFun d lam :=
  hrel.1.isRepPathCover hP' hrel.2.1 (fun v hv => hrel.repFun_eq_of_isSome (hrep_some v hv)) h

/-- Equivalence version of `RepProj.IsRelabeling.isRepPathCover`. -/
theorem RepProj.IsRelabeling.isRepPathCover_iff {G : Graph} {P' P'' : RepProj} {σ : ℕ → ℕ}
    {d lam : ℝ} (hrel : P'.IsRelabeling P'' σ) (hP' : P'.graph.IsValid)
    (hrep_lt : ∀ v x, P'.rep v = some x → x < P'.graph.n)
    (hrep_some : ∀ v < G.n, (P'.rep v).isSome) :
    G.IsRepPathCover P''.graph P''.proj P''.repFun d lam ↔
      G.IsRepPathCover P'.graph P'.proj P'.repFun d lam := by
  constructor
  · intro h
    obtain ⟨τ, hsymm, _, _⟩ := hrel.exists_symm hP' hrep_lt
    exact hsymm.isRepPathCover (hrel.graph_isValid hP')
      (fun v hv => (hrel.rep_isSome_iff v).2 (hrep_some v hv)) h
  · exact hrel.isRepPathCover hP' hrep_some

/-- Relabeling preserves `PathCoverCorrect G d lam A`. -/
theorem RepProj.IsRelabeling.pathCoverCorrect {G : Graph} {d lam : ℝ} {A : Finset ℕ}
    {P' P'' : RepProj} {σ : ℕ → ℕ} (hrel : P'.IsRelabeling P'' σ)
    (h : PathCoverCorrect G d lam A P') : PathCoverCorrect G d lam A P'' := by
  refine ⟨hrel.isValid h.1, hrel.projIn_iff.2 h.2.1, hrel.1.isClustered h.1.1 h.2.2.1,
    fun v => (hrel.rep_isSome_iff v).trans (h.2.2.2.1 v), fun p hp hmem hwt => ?_⟩
  refine hrel.1.coversFromRep h.1.1 hrel.2.1 ?_ (h.2.2.2.2 p hp hmem hwt)
  intro v hv
  exact hrel.repFun_eq_of_isSome ((h.2.2.2.1 v).2 (hmem v (List.mem_of_head? hv)))

/-- Equivalence version of `RepProj.IsRelabeling.pathCoverCorrect`. -/
theorem RepProj.IsRelabeling.pathCoverCorrect_iff {G : Graph} {d lam : ℝ} {A : Finset ℕ}
    {P' P'' : RepProj} {σ : ℕ → ℕ} (hrel : P'.IsRelabeling P'' σ) (hP' : P'.graph.IsValid)
    (hrep_lt : ∀ v x, P'.rep v = some x → x < P'.graph.n) :
    PathCoverCorrect G d lam A P'' ↔ PathCoverCorrect G d lam A P' := by
  constructor
  · intro h
    obtain ⟨τ, hsymm, _, _⟩ := hrel.exists_symm hP' hrep_lt
    exact hsymm.pathCoverCorrect h
  · exact hrel.pathCoverCorrect

/-! ## Congruence of `layeredProj` under per-layer relabeling -/

private theorem layeredRelabelMap_offset {Ps : List RepProj} {σs : ℕ → ℕ → ℕ} {i x : ℕ}
    (hi : i < Ps.length) (hx : x < Ps[i].graph.n) :
    layeredRelabelMap Ps σs (layerOffset Ps i + x) = layerOffset Ps i + σs i x := by
  induction Ps generalizing σs i with
  | nil => simp at hi
  | cons P rest ih =>
    cases i with
    | zero =>
      simp only [layerOffset_zero, zero_add, layeredRelabelMap]
      simp only [List.getElem_cons_zero] at hx
      simp [hx]
    | succ i =>
      simp only [layerOffset_cons_succ, layeredRelabelMap]
      have hnot : ¬ (P.graph.n + layerOffset rest i + x < P.graph.n) := by omega
      simp only [hnot, ↓reduceIte]
      have hsub : P.graph.n + layerOffset rest i + x - P.graph.n = layerOffset rest i + x := by omega
      rw [hsub, ih (by simpa using hi) (by simpa using hx)]
      omega

private theorem layerOffset_eq_of_n_eq {Ps Ps' : List RepProj}
    (hlen : Ps'.length = Ps.length)
    (hn : ∀ (i : ℕ) (hi : i < Ps.length), Ps'[i].graph.n = Ps[i].graph.n) (i : ℕ) :
    layerOffset Ps' i = layerOffset Ps i := by
  unfold layerOffset
  have htake : (Ps'.take i).map (·.graph.n) = (Ps.take i).map (·.graph.n) := by
    refine List.ext_getElem (by simp [hlen]) fun k hk₁ hk₂ => ?_
    simp only [List.getElem_map, List.getElem_take]
    have hk : k < Ps.length := by simp at hk₂; omega
    exact hn k hk
  rw [htake]

private theorem layeredN_eq_of_n_eq {Ps Ps' : List RepProj}
    (hlen : Ps'.length = Ps.length)
    (hn : ∀ (i : ℕ) (hi : i < Ps.length), Ps'[i].graph.n = Ps[i].graph.n) :
    layeredN Ps' = layeredN Ps := by
  unfold layeredN
  have hmap : Ps'.map (·.graph.n) = Ps.map (·.graph.n) := by
    refine List.ext_getElem (by simp [hlen]) fun k hk₁ hk₂ => ?_
    simp only [List.getElem_map]
    exact hn k (by simpa using hk₂)
  rw [hmap]

/-- Congruence of `layeredProj` under per-layer relabeling: if each `Ps'[i]` is a relabeling of
`Ps[i]` by `σs i`, then `layeredProj H Ps'` is a relabeling of `layeredProj H Ps` by
`layeredRelabelMap Ps σs`. -/
theorem layeredProj_isRelabeling {H : Graph} (hH : H.IsValid) {Ps Ps' : List RepProj}
    {σs : ℕ → ℕ → ℕ} (hlen : Ps'.length = Ps.length) (hPs : ∀ P ∈ Ps, P.IsValid H)
    (hrel : ∀ (i : ℕ) (hi : i < Ps.length), Ps[i].IsRelabeling (Ps'[i]'(hlen ▸ hi)) (σs i)) :
    (layeredProj H Ps).IsRelabeling (layeredProj H Ps') (layeredRelabelMap Ps σs) := by
  have hn : ∀ (i : ℕ) (hi : i < Ps.length), (Ps'[i]'(hlen ▸ hi)).graph.n = Ps[i].graph.n :=
    fun i hi => (hrel i hi).1.1
  have hN : layeredN Ps' = layeredN Ps := layeredN_eq_of_n_eq hlen hn
  have hoff : ∀ i, layerOffset Ps' i = layerOffset Ps i := layerOffset_eq_of_n_eq hlen hn
  have hPs' : ∀ P' ∈ Ps', P'.IsValid H := by
    intro P' hP'
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hP'
    have hi' : i < Ps.length := hlen ▸ hi
    exact (hrel i hi').isValid (hPs _ (List.getElem_mem hi'))
  have hV := layeredProj_valid hH hPs
  have hV' := layeredProj_valid hH hPs'
  have hbij : IsVertexBij (layeredN Ps) (layeredRelabelMap Ps σs) := by
    refine ⟨?_, ?_, ?_⟩
    · intro y hy
      obtain ⟨i, hi, x, hx, rfl⟩ := exists_layer_of_lt hy
      rw [layeredRelabelMap_offset hi hx]
      exact layerOffset_add_lt_layeredN hi ((hrel i hi).1.2.1.1 x hx)
    · intro y₁ hy₁ y₂ hy₂ heq
      obtain ⟨i, hi, x₁, hx₁, rfl⟩ := exists_layer_of_lt hy₁
      obtain ⟨j, hj, x₂, hx₂, rfl⟩ := exists_layer_of_lt hy₂
      rw [layeredRelabelMap_offset hi hx₁, layeredRelabelMap_offset hj hx₂] at heq
      have ⟨hij, hx⟩ := offset_add_inj hi hj ((hrel i hi).1.2.1.1 x₁ hx₁)
        ((hrel j hj).1.2.1.1 x₂ hx₂) heq
      subst hij
      rw [(hrel i hi).1.2.1.2.1 x₁ hx₁ x₂ hx₂ hx]
    · intro z hz
      obtain ⟨i, hi, y, hy, rfl⟩ := exists_layer_of_lt hz
      obtain ⟨x, hx, rfl⟩ := (hrel i hi).1.2.1.2.2 y hy
      exact ⟨layerOffset Ps i + x, layerOffset_add_lt_layeredN hi hx,
        layeredRelabelMap_offset hi hx⟩
  have hrep_eq : ∀ v, layeredRep Ps' v = (layeredRep Ps v).map (layeredRelabelMap Ps σs) := by
    intro v
    cases hr : layeredRep Ps v with
    | none =>
      simp only [Option.map_none]
      rw [layeredRep_eq_none_iff] at hr ⊢
      intro P' hP'
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hP'
      have hi' : i < Ps.length := hlen ▸ hi
      rw [(hrel i hi').2.2 v, hr _ (List.getElem_mem hi'), Option.map_none]
    | some y =>
      simp only [Option.map_some]
      obtain ⟨i, hi, x, hxi, hnone, rfl⟩ := layeredRep_eq_some_iff.1 hr
      have hx_lt : x < Ps[i].graph.n := ((hPs _ (List.getElem_mem hi)).2.2 v x hxi).1
      rw [layeredRelabelMap_offset hi hx_lt, layeredRep_eq_some_iff]
      refine ⟨i, hlen ▸ hi, σs i x, ?_, ?_, by rw [hoff i]⟩
      · rw [(hrel i hi).2.2 v, hxi, Option.map_some]
      · intro k hk
        have hk' : k < Ps.length := by omega
        rw [(hrel k hk').2.2 v, hnone k hk, Option.map_none]
  refine RepProj.IsRelabeling.of_mem_edges hV.1 hV'.1 hN hbij ?_ ?_ hrep_eq
  · intro u v c
    change (u, v, c) ∈ layeredIntraEdges Ps' ++ layeredInterEdges H Ps' ↔
      ∃ x y, (x, y, c) ∈ layeredIntraEdges Ps ++ layeredInterEdges H Ps ∧
        layeredRelabelMap Ps σs x = u ∧ layeredRelabelMap Ps σs y = v
    simp only [List.mem_append, mem_layeredIntraEdges_iff, mem_layeredInterEdges_iff]
    constructor
    · rintro (⟨i, hi, u', v', he', rfl, rfl⟩ | ⟨i, hi, u', w, hu', heH, hrep', hle', rfl⟩)
      · have hi' : i < Ps.length := hlen ▸ hi
        have he_map := (hrel i hi').1.2.2.subset he'
        rw [List.mem_map] at he_map
        obtain ⟨⟨x, y, c'⟩, hxy, heq⟩ := he_map
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl, rfl⟩
        have hlt := (hPs _ (List.getElem_mem hi')).1.1 (x, y, c') hxy
        refine ⟨layerOffset Ps i + x, layerOffset Ps i + y,
          Or.inl ⟨i, hi', x, y, hxy, rfl, rfl⟩, ?_, ?_⟩
        · rw [layeredRelabelMap_offset hi' hlt.1, hoff i]
        · rw [layeredRelabelMap_offset hi' hlt.2, hoff i]
      · have hi' : i < Ps.length := hlen ▸ hi
        have hu'' : u' < Ps[i].graph.n := hn i hi' ▸ hu'
        obtain ⟨x, hx, rfl⟩ := (hrel i hi').1.2.1.2.2 u' hu''
        rw [hrep_eq w, Option.map_eq_some_iff] at hrep'
        obtain ⟨y, hy_rep, rfl⟩ := hrep'
        have ⟨j, hj, z, hzj, _, hy_eq⟩ := layeredRep_eq_some_iff.1 hy_rep
        have hz_lt : z < Ps[j].graph.n := ((hPs _ (List.getElem_mem hj)).2.2 w z hzj).1
        have hle : layerOffset Ps i + Ps[i].graph.n ≤ y := by
          subst hy_eq
          rw [layeredRelabelMap_offset hj hz_lt, hoff i, hn i hi'] at hle'
          have hij : i < j := by
            by_contra hnot
            have hji : j ≤ i := by omega
            have h1 : layerOffset Ps j + σs j z < layerOffset Ps j + Ps[j].graph.n :=
              Nat.add_lt_add_left ((hrel j hj).1.2.1.1 z hz_lt) _
            have h2 : layerOffset Ps j + Ps[j].graph.n ≤ layerOffset Ps i + Ps[i].graph.n := by
              rw [← layerOffset_succ hj, ← layerOffset_succ hi']
              exact layerOffset_mono (by omega)
            omega
          exact le_trans (layerOffset_add_le_of_lt hi' hij) (Nat.le_add_right _ _)
        refine ⟨layerOffset Ps i + x, y, Or.inr ⟨i, hi', x, w, hx, ?_, hy_rep, hle, rfl⟩,
          ?_, rfl⟩
        · rwa [(hrel i hi').2.1 x hx] at heH
        · rw [layeredRelabelMap_offset hi' hx, hoff i]
    · rintro ⟨a, b, (⟨i, hi, x, y, hxy, rfl, rfl⟩ | ⟨i, hi, x, w, hx, heH, hy_rep, hle, rfl⟩),
        rfl, rfl⟩
      · have hlt := (hPs _ (List.getElem_mem hi)).1.1 (x, y, c) hxy
        refine Or.inl ⟨i, hlen ▸ hi, σs i x, σs i y, ?_, ?_, ?_⟩
        · exact ((hrel i hi).1.mem_edges_iff (hPs _ (List.getElem_mem hi)).1 hlt.1 hlt.2 c).2 hxy
        · rw [layeredRelabelMap_offset hi hlt.1, hoff i]
        · rw [layeredRelabelMap_offset hi hlt.2, hoff i]
      · have ⟨j, hj, z, hzj, _, hy_eq⟩ := layeredRep_eq_some_iff.1 hy_rep
        have hz_lt : z < Ps[j].graph.n := ((hPs _ (List.getElem_mem hj)).2.2 w z hzj).1
        have hle' : layerOffset Ps' i + (Ps'[i]'(hlen ▸ hi)).graph.n ≤
            layeredRelabelMap Ps σs b := by
          subst hy_eq
          rw [layeredRelabelMap_offset hj hz_lt, hoff i, hn i hi]
          have hij : i < j := by
            by_contra hnot
            have h1 : layerOffset Ps j + z < layerOffset Ps j + Ps[j].graph.n :=
              Nat.add_lt_add_left hz_lt _
            have h2 : layerOffset Ps j + Ps[j].graph.n ≤ layerOffset Ps i + Ps[i].graph.n := by
              rw [← layerOffset_succ hj, ← layerOffset_succ hi]
              exact layerOffset_mono (by omega)
            omega
          exact le_trans (layerOffset_add_le_of_lt hi hij) (Nat.le_add_right _ _)
        refine Or.inr ⟨i, hlen ▸ hi, σs i x, w, (hn i hi).symm ▸ (hrel i hi).1.2.1.1 x hx, ?_,
          ?_, hle', ?_⟩
        · rwa [(hrel i hi).2.1 x hx]
        · rw [hrep_eq w, hy_rep, Option.map_some]
        · rw [layeredRelabelMap_offset hi hx, hoff i]
  · intro y hy
    obtain ⟨i, hi, x, hx, rfl⟩ := exists_layer_of_lt hy
    change layeredProjMap Ps' (layeredRelabelMap Ps σs (layerOffset Ps i + x)) =
      layeredProjMap Ps (layerOffset Ps i + x)
    rw [layeredProjMap_offset hi hx, layeredRelabelMap_offset hi hx, ← hoff i,
      layeredProjMap_offset (hlen ▸ hi) ((hn i hi).symm ▸ (hrel i hi).1.2.1.1 x hx),
      (hrel i hi).2.1 x hx]

end

end NegSSSP.PathCover
