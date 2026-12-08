module

public import NegSSSP.PathCover.Defs
public import NegSSSP.Graph.Path
public import Mathlib.Data.Finset.Sort

/-!
# Projections with partial representatives and compact induced subgraphs

This file defines projections with partial representatives (`RepProj`) and compact induced
subgraphs (`compactInduce`), used as building blocks for `Layer` (Definition 4.7) and `PathCover`
(Section 4.2 of arXiv:2511.08551v1).

Main results:
* `compactInduce_valid`: `compactInduce G S repSet` is a valid projection onto `G.induce A`
  whenever `S ⊆ A` and `S ⊆ Finset.range G.n`.
* `compactInduce_lift_path`: lifting any path of `G` inside `S` into `compactInduce G S repSet`
  with the same projection and weight.
* `compactInduce_isClustered_of_card_le_one`, `compactInduce_isClustered_of_dist`: diameter
  bounds for compact induced subgraphs (used for the base case `|A| ≤ 1` and for `H^mid`).
-/

namespace NegSSSP.PathCover

open NegSSSP.Graph

/-! ## Projections with partial representatives -/

@[expose] public section

/-- A projection onto a graph together with a partial representative map.
`graph` is the projected graph, `proj` maps vertices of `graph` to vertices of the target graph,
and `rep v = some x` designates `x < graph.n` (with `proj x = v`) as the representative of `v`. -/
structure RepProj where
  /-- The projected graph `G'`. -/
  graph : Graph
  /-- The projection map `π : V(G') → V(G)`. -/
  proj : ℕ → ℕ
  /-- The partial representative map `rep : V(G) ⇀ V(G')`. -/
  rep : ℕ → Option ℕ

namespace RepProj

/-- The total representative function (defaulting to `0` when absent), matching `Graph.HasReps`. -/
def repFun (P : RepProj) (v : ℕ) : ℕ :=
  (P.rep v).getD 0

/-- `P` is a valid projection onto `G` with valid partial representatives. -/
def IsValid (G : Graph) (P : RepProj) : Prop :=
  P.graph.IsValid ∧ G.IsProjection P.graph P.proj ∧
    ∀ v x, P.rep v = some x → x < P.graph.n ∧ P.proj x = v

/-- Every vertex of `P.graph` projects into `A`. -/
def ProjIn (P : RepProj) (A : Finset ℕ) : Prop :=
  ∀ x < P.graph.n, P.proj x ∈ A

/-- Every present vertex has a representative, and only present vertices do. -/
def HasFullReps (P : RepProj) : Prop :=
  ∀ v, P.graph.IsPresent P.proj v ↔ (P.rep v).isSome

end RepProj

/-! ## Compact induced subgraphs -/

/-- The compact induced subgraph of `G` on vertex set `S`, with vertices numbered `0, …, |S| - 1`
in increasing order (`S.sort (· ≤ ·)`), and representatives restricted to `repSet ∩ S`. -/
def compactInduce (G : Graph) (S repSet : Finset ℕ) : RepProj :=
  let vs := S.sort (· ≤ ·)
  let edges := (List.range vs.length).flatMap fun i =>
    G.edges.filterMap fun e =>
      if e.1 = vs.getD i 0 ∧ e.2.1 ∈ S then some (i, vs.idxOf e.2.1, e.2.2) else none
  { graph := ⟨vs.length, edges⟩
    proj := fun x => vs.getD x 0
    rep := fun v => if v ∈ repSet ∧ v ∈ S then some (vs.idxOf v) else none }

end

/-! ## Helper lemmas -/

public section

/-- `Nodup` for `((l.filterMap f).map g)` when `l.map k` is `Nodup` and `g ∘ f` determines `k`. -/
theorem nodup_map_filterMap {α β γ δ : Type*} {l : List α} {k : α → δ}
    {f : α → Option β} {g : β → γ} (hnd : (l.map k).Nodup)
    (hinj : ∀ a ∈ l, ∀ b ∈ l, ∀ x y, f a = some x → f b = some y → g x = g y → k a = k b) :
    ((l.filterMap f).map g).Nodup := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    have ih' := ih hnd.2 fun x hx y hy =>
      hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy)
    cases hfa : f a with
    | none => simpa [List.filterMap_cons, hfa] using ih'
    | some x =>
      simp only [List.filterMap_cons, hfa, List.map_cons, List.nodup_cons]
      refine ⟨?_, ih'⟩
      simp only [List.mem_map, List.mem_filterMap]
      rintro ⟨y, ⟨b, hb, hfb⟩, hgy⟩
      have hka := hinj a (List.mem_cons_self ..) b (List.mem_cons_of_mem a hb) x y hfa hfb hgy.symm
      exact hnd.1 (hka ▸ List.mem_map_of_mem hb)

/-- If `P` is a valid projection onto `G` and every `v ∈ A` has a representative in `P`, then
`P.graph.HasReps P.proj P.repFun A`. -/
theorem RepProj.hasReps_of_isValid {G : Graph} {P : RepProj} (hP : P.IsValid G) {A : Set ℕ}
    (hrep : ∀ v ∈ A, (P.rep v).isSome) : P.graph.HasReps P.proj P.repFun A := by
  intro v hv
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (hrep v hv)
  have hvalid := hP.2.2 v x hx
  simpa [RepProj.repFun, hx] using hvalid

/-- If `P` is a valid projection onto `G.induce A`, then `P` is also a valid projection onto
`G.induce B` whenever `A ⊆ B`. -/
theorem RepProj.isValid_induce_mono {G : Graph} {P : RepProj} {A B : Finset ℕ}
    (hP : P.IsValid (G.induce A)) (hAB : A ⊆ B) : P.IsValid (G.induce B) := by
  refine ⟨hP.1, ⟨hP.2.1.1, ?_⟩, hP.2.2⟩
  intro e he
  have ⟨hadj, hwt⟩ := hP.2.1.2 e he
  have ⟨hadjG, huA, hvA⟩ := adj_induce.1 hadj
  refine ⟨adj_induce.2 ⟨hadjG, hAB huA, hAB hvA⟩, ?_⟩
  rw [wt_induce (hAB huA) (hAB hvA), ← wt_induce huA hvA]
  exact hwt

/-- If `P` is a valid projection onto `G.induce A`, then `P` is also a valid projection onto `G`. -/
theorem RepProj.isValid_of_induce {G : Graph} {P : RepProj} {A : Finset ℕ}
    (hP : P.IsValid (G.induce A)) : P.IsValid G := by
  refine ⟨hP.1, ⟨hP.2.1.1, ?_⟩, hP.2.2⟩
  intro e he
  have ⟨hadj, hwt⟩ := hP.2.1.2 e he
  have ⟨hadjG, huA, hvA⟩ := adj_induce.1 hadj
  exact ⟨hadjG, by rwa [wt_induce huA hvA] at hwt⟩

end

/-! ## Properties of `compactInduce` -/

private theorem sort_length_eq (S : Finset ℕ) : (S.sort (· ≤ ·)).length = S.card :=
  Finset.length_sort _

private theorem mem_sort_iff {S : Finset ℕ} {v : ℕ} : v ∈ S.sort (· ≤ ·) ↔ v ∈ S :=
  Finset.mem_sort _

private theorem sort_nodup (S : Finset ℕ) : (S.sort (· ≤ ·)).Nodup :=
  Finset.sort_nodup _ _

private theorem getD_sort_mem {S : Finset ℕ} {i : ℕ} (hi : i < S.card) :
    (S.sort (· ≤ ·)).getD i 0 ∈ S := by
  have hi' : i < (S.sort (· ≤ ·)).length := by rw [sort_length_eq]; exact hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
  exact mem_sort_iff.1 (List.getElem_mem hi')

private theorem idxOf_sort_lt {S : Finset ℕ} {v : ℕ} (hv : v ∈ S) :
    (S.sort (· ≤ ·)).idxOf v < S.card := by
  rw [← sort_length_eq]
  exact List.idxOf_lt_length_iff.2 (mem_sort_iff.2 hv)

private theorem getD_idxOf_sort {S : Finset ℕ} {v : ℕ} (hv : v ∈ S) :
    (S.sort (· ≤ ·)).getD ((S.sort (· ≤ ·)).idxOf v) 0 = v := by
  have hlt : (S.sort (· ≤ ·)).idxOf v < (S.sort (· ≤ ·)).length :=
    List.idxOf_lt_length_iff.2 (mem_sort_iff.2 hv)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some, List.getElem_idxOf]

private theorem idxOf_getD_sort {S : Finset ℕ} {i : ℕ} (hi : i < S.card) :
    (S.sort (· ≤ ·)).idxOf ((S.sort (· ≤ ·)).getD i 0) = i := by
  have hi' : i < (S.sort (· ≤ ·)).length := by rw [sort_length_eq]; exact hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some,
    (sort_nodup S).idxOf_getElem]

public section

/-- The vertex count of `compactInduce G S repSet` is `S.card`. -/
@[simp]
theorem compactInduce_n (G : Graph) (S repSet : Finset ℕ) :
    (compactInduce G S repSet).graph.n = S.card :=
  sort_length_eq S

/-- Every vertex of `compactInduce G S repSet` projects into `S`. -/
theorem compactInduce_projIn (G : Graph) (S repSet : Finset ℕ) :
    (compactInduce G S repSet).ProjIn S := by
  intro x hx
  rw [compactInduce_n] at hx
  exact getD_sort_mem hx

/-- Representative of `v` in `compactInduce G S repSet`. -/
theorem compactInduce_rep_of_mem (G : Graph) {S repSet : Finset ℕ} {v : ℕ}
    (hr : v ∈ repSet) (hs : v ∈ S) :
    (compactInduce G S repSet).rep v = some ((S.sort (· ≤ ·)).idxOf v) := by
  simp [compactInduce, hr, hs]

/-- Absence of representative in `compactInduce G S repSet`. -/
theorem compactInduce_rep_eq_none (G : Graph) {S repSet : Finset ℕ} {v : ℕ}
    (h : ¬ (v ∈ repSet ∧ v ∈ S)) :
    (compactInduce G S repSet).rep v = none := by
  simp [compactInduce, h]

/-- Characterization of the edges of `compactInduce G S repSet`. -/
theorem compactInduce_mem_edges_iff (G : Graph) (S repSet : Finset ℕ) (i j : ℕ) (c : ℤ) :
    (i, j, c) ∈ (compactInduce G S repSet).graph.edges ↔
      i < S.card ∧ j < S.card ∧
        ((S.sort (· ≤ ·)).getD i 0, (S.sort (· ≤ ·)).getD j 0, c) ∈ G.edges := by
  simp only [compactInduce, List.mem_flatMap, List.mem_range, List.mem_filterMap, sort_length_eq]
  constructor
  · rintro ⟨i', hi', e, he, hite⟩
    split_ifs at hite with hcond
    simp only [Option.some.injEq, Prod.mk.injEq] at hite
    rcases hite with ⟨rfl, rfl, rfl⟩
    refine ⟨hi', idxOf_sort_lt hcond.2, ?_⟩
    rw [getD_idxOf_sort hcond.2, ← hcond.1]
    exact he
  · rintro ⟨hi, hj, he⟩
    refine ⟨i, hi, ((S.sort (· ≤ ·)).getD i 0, (S.sort (· ≤ ·)).getD j 0, c), he, ?_⟩
    have hmem : (S.sort (· ≤ ·)).getD j 0 ∈ S := getD_sort_mem hj
    simp only [true_and, hmem, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, true_and, and_true]
    exact idxOf_getD_sort hj

/-- Adjacency in `compactInduce G S repSet`. -/
theorem compactInduce_adj_iff (G : Graph) (S repSet : Finset ℕ) (i j : ℕ) :
    (compactInduce G S repSet).graph.Adj i j ↔
      i < S.card ∧ j < S.card ∧
        G.Adj ((S.sort (· ≤ ·)).getD i 0) ((S.sort (· ≤ ·)).getD j 0) := by
  simp only [Graph.Adj, compactInduce_mem_edges_iff]
  constructor
  · rintro ⟨c, hi, hj, he⟩; exact ⟨hi, hj, c, he⟩
  · rintro ⟨hi, hj, c, he⟩; exact ⟨c, hi, hj, he⟩

/-- Graph validity of `compactInduce G S repSet`. -/
theorem compactInduce_graph_valid {G : Graph} (hG : G.IsValid) (S repSet : Finset ℕ) :
    (compactInduce G S repSet).graph.IsValid := by
  refine ⟨?_, ?_⟩
  · intro e he
    rcases e with ⟨i, j, c⟩
    rw [compactInduce_mem_edges_iff] at he
    exact ⟨by rw [compactInduce_n]; exact he.1, by rw [compactInduce_n]; exact he.2.1⟩
  · simp only [compactInduce, List.map_flatMap, List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro i _
      refine nodup_map_filterMap hG.2 ?_
      intro a _ b _ x y hfa hfb hxy
      split_ifs at hfa with ha
      split_ifs at hfb with hb
      simp only [Option.some.injEq] at hfa hfb
      subst hfa; subst hfb
      have hidx : (S.sort (· ≤ ·)).idxOf a.2.1 = (S.sort (· ≤ ·)).idxOf b.2.1 :=
        (Prod.mk.inj hxy).2
      have h2 : a.2.1 = b.2.1 := by
        rw [← getD_idxOf_sort ha.2, ← getD_idxOf_sort hb.2, hidx]
      exact Prod.ext (ha.1.trans hb.1.symm) h2
    · refine List.nodup_range.imp_of_mem fun {i j} _ _ hij => ?_
      simp only [Function.onFun, List.disjoint_iff_ne, List.mem_map, List.mem_filterMap]
      rintro _ ⟨_, ⟨e₁, _, h₁⟩, rfl⟩ _ ⟨_, ⟨e₂, _, h₂⟩, rfl⟩
      split_ifs at h₁; split_ifs at h₂
      simp only [Option.some.injEq] at h₁ h₂
      subst h₁; subst h₂
      intro heq
      exact hij (Prod.mk.inj heq).1

/-- `compactInduce G S repSet` is a valid projection onto `G.induce A` whenever `S ⊆ A` and
`S ⊆ Finset.range G.n`. -/
theorem compactInduce_valid {G : Graph} (hG : G.IsValid) {S repSet A : Finset ℕ}
    (hSA : S ⊆ A) (hSn : S ⊆ Finset.range G.n) :
    (compactInduce G S repSet).IsValid (G.induce A) := by
  refine ⟨compactInduce_graph_valid hG S repSet, ⟨?_, ?_⟩, ?_⟩
  · intro x hx
    rw [compactInduce_n] at hx
    exact Finset.mem_range.1 (hSn (getD_sort_mem hx))
  · intro e he
    rcases e with ⟨i, j, c⟩
    rw [compactInduce_mem_edges_iff] at he
    have hiS : (S.sort (· ≤ ·)).getD i 0 ∈ S := getD_sort_mem he.1
    have hjS : (S.sort (· ≤ ·)).getD j 0 ∈ S := getD_sort_mem he.2.1
    refine ⟨adj_induce.2 ⟨⟨c, he.2.2⟩, hSA hiS, hSA hjS⟩, ?_⟩
    simp only [compactInduce]
    rw [wt_induce (hSA hiS) (hSA hjS), hG.wt_eq_of_mem he.2.2]
  · intro v x hx
    simp only [compactInduce] at hx
    split_ifs at hx with hcond
    simp only [Option.some.injEq] at hx
    subst hx
    exact ⟨by rw [compactInduce_n]; exact idxOf_sort_lt hcond.2, getD_idxOf_sort hcond.2⟩

/-- In a valid graph, edge weights of `compactInduce G S repSet` agree with `G` on vertices `< S.card`. -/
theorem compactInduce_wt {G : Graph} (hG : G.IsValid) {S repSet : Finset ℕ}
    {i j : ℕ} (hi : i < S.card) (hj : j < S.card) :
    (compactInduce G S repSet).graph.wt i j =
      G.wt ((S.sort (· ≤ ·)).getD i 0) ((S.sort (· ≤ ·)).getD j 0) := by
  have hgv := compactInduce_graph_valid hG S repSet
  by_cases hadj : G.Adj ((S.sort (· ≤ ·)).getD i 0) ((S.sort (· ≤ ·)).getD j 0)
  · have hmem := hG.mem_edges_of_adj hadj
    have hmem' : (i, j, G.wt ((S.sort (· ≤ ·)).getD i 0) ((S.sort (· ≤ ·)).getD j 0)) ∈
        (compactInduce G S repSet).graph.edges :=
      (compactInduce_mem_edges_iff G S repSet i j _).2 ⟨hi, hj, hmem⟩
    exact hgv.wt_eq_of_mem hmem'
  · have hnot : ¬ (compactInduce G S repSet).graph.Adj i j := by
      rw [compactInduce_adj_iff]
      intro h; exact hadj h.2.2
    rw [wt_eq_zero_of_not_adj hnot, wt_eq_zero_of_not_adj hadj]

private theorem compactInduce_weight_lift {G : Graph} (hG : G.IsValid) {S repSet : Finset ℕ}
    (p : List ℕ) (hS : ∀ v ∈ p, v ∈ S) :
    (compactInduce G S repSet).graph.weight (p.map (S.sort (· ≤ ·)).idxOf) = G.weight p := by
  induction p with
  | nil => simp
  | cons a rest ih =>
    cases rest with
    | nil => simp
    | cons b rest =>
      have ha : a ∈ S := hS a (by simp)
      have hb : b ∈ S := hS b (by simp)
      have hS' : ∀ v ∈ b :: rest, v ∈ S := fun v hv => hS v (List.mem_cons_of_mem a hv)
      simp only [List.map_cons, weight_cons_cons]
      rw [compactInduce_wt hG (idxOf_sort_lt ha) (idxOf_sort_lt hb),
        getD_idxOf_sort ha, getD_idxOf_sort hb]
      exact congrArg (G.wt a b + ·) (ih hS')

/-- Lifting a path of `G` whose vertices lie in `S` into `compactInduce G S repSet`. -/
theorem compactInduce_lift_path {G : Graph} (hG : G.IsValid) {S repSet : Finset ℕ} {p : List ℕ}
    (hp : G.IsPath p) (hS : ∀ v ∈ p, v ∈ S) :
    let P := compactInduce G S repSet
    let p' := p.map (S.sort (· ≤ ·)).idxOf
    P.graph.IsPath p' ∧ p'.map P.proj = p ∧ P.graph.weight p' = G.weight p := by
  intro P p'
  have hpath : P.graph.IsPath p' := by
    refine ⟨by simp [p', hp.1], ?_, ?_⟩
    · intro x hx
      simp only [p', List.mem_map] at hx
      obtain ⟨v, hv, rfl⟩ := hx
      rw [compactInduce_n]
      exact idxOf_sort_lt (hS v hv)
    · rw [List.isChain_iff_getElem]
      intro k hk
      simp only [p', List.length_map] at hk
      simp only [p', List.getElem_map]
      have hvk : p[k] ∈ S := hS _ (List.getElem_mem _)
      have hvk1 : p[k + 1] ∈ S := hS _ (List.getElem_mem _)
      rw [compactInduce_adj_iff, getD_idxOf_sort hvk, getD_idxOf_sort hvk1]
      exact ⟨idxOf_sort_lt hvk, idxOf_sort_lt hvk1, hp.adj_getElem hk⟩
  have hmap : p'.map P.proj = p := by
    simp only [p', List.map_map]
    conv_rhs => rw [← List.map_id p]
    refine List.map_congr_left fun v hv => ?_
    exact getD_idxOf_sort (hS v hv)
  exact ⟨hpath, hmap, compactInduce_weight_lift hG p hS⟩

/-- If `S.card ≤ 1`, then `compactInduce G S repSet` is `D`-clustered for every `0 ≤ D`. -/
theorem compactInduce_isClustered_of_card_le_one {G : Graph} {S repSet : Finset ℕ}
    (hcard : S.card ≤ 1) {D : ℝ} (hD : 0 ≤ D) :
    (compactInduce G S repSet).graph.IsClustered D := by
  intro u s hs t ht
  have hs_lt : s < S.card := by
    obtain ⟨p, hp⟩ := hs.1
    have := hp.last_lt
    rwa [compactInduce_n] at this
  have ht_lt : t < S.card := by
    obtain ⟨p, hp⟩ := ht.1
    have := hp.last_lt
    rwa [compactInduce_n] at this
  have hst : s = t := by omega
  subst hst
  have hp : (compactInduce G S repSet).graph.IsPathFromTo s s [s] :=
    isPathFromTo_singleton (by rw [compactInduce_n]; exact hs_lt)
  have hmem : ∀ v ∈ [s], v ∈ (compactInduce G S repSet).graph.scc u := by
    intro v hv
    simp only [List.mem_singleton] at hv
    exact hv ▸ hs
  calc (compactInduce G S repSet).graph.distIn ((compactInduce G S repSet).graph.scc u) s s
      ≤ ((((compactInduce G S repSet).graph.weight [s] : ℤ) : ℝ) : EReal) :=
        iInf₂_le [s] ⟨hp, hmem⟩
    _ = (0 : EReal) := by simp
    _ ≤ (D : EReal) := EReal.coe_le_coe_iff.2 hD

/-- If every pair of vertices `s, t ∈ S` is connected by a path in `G` staying inside `S` of weight
at most `D`, then `compactInduce G S repSet` is `D`-clustered. -/
theorem compactInduce_isClustered_of_dist {G : Graph} (hG : G.IsValid) {S repSet : Finset ℕ}
    {D : ℝ} (hdist : ∀ s ∈ S, ∀ t ∈ S,
      ∃ p, G.IsPathFromTo s t p ∧ (∀ v ∈ p, v ∈ S) ∧ (G.weight p : ℝ) ≤ D) :
    (compactInduce G S repSet).graph.IsClustered D := by
  set P := compactInduce G S repSet
  have hreach : ∀ a < S.card, ∀ b < S.card, P.graph.Reaches a b := by
    intro a ha b hb
    obtain ⟨p, hp, hS, -⟩ := hdist _ (getD_sort_mem ha) _ (getD_sort_mem hb)
    obtain ⟨hp', -, -⟩ := compactInduce_lift_path hG hp.1 hS
    refine ⟨p.map (S.sort (· ≤ ·)).idxOf, hp', ?_, ?_⟩
    · rw [List.head?_map, hp.2.1, Option.map_some, idxOf_getD_sort ha]
    · rw [List.getLast?_map, hp.2.2, Option.map_some, idxOf_getD_sort hb]
  intro u s hs t ht
  have hu_lt : u < S.card := by
    obtain ⟨p, hp⟩ := hs.1
    have := hp.head_lt; rwa [compactInduce_n] at this
  have hs_lt : s < S.card := by
    obtain ⟨p, hp⟩ := hs.1
    have := hp.last_lt; rwa [compactInduce_n] at this
  have ht_lt : t < S.card := by
    obtain ⟨p, hp⟩ := ht.1
    have := hp.last_lt; rwa [compactInduce_n] at this
  obtain ⟨p, hp, hS, hwt⟩ := hdist _ (getD_sort_mem hs_lt) _ (getD_sort_mem ht_lt)
  obtain ⟨hp', -, hwt_eq⟩ := compactInduce_lift_path hG hp.1 hS
  have hp_ft : P.graph.IsPathFromTo s t (p.map (S.sort (· ≤ ·)).idxOf) := by
    refine ⟨hp', ?_, ?_⟩
    · rw [List.head?_map, hp.2.1, Option.map_some, idxOf_getD_sort hs_lt]
    · rw [List.getLast?_map, hp.2.2, Option.map_some, idxOf_getD_sort ht_lt]
  have hp_scc : ∀ v ∈ p.map (S.sort (· ≤ ·)).idxOf, v ∈ P.graph.scc u := by
    intro v hv
    have hv_lt : v < S.card := by
      have := hp'.lt_n hv; rwa [compactInduce_n] at this
    exact ⟨hreach u hu_lt v hv_lt, hreach v hv_lt u hu_lt⟩
  calc P.graph.distIn (P.graph.scc u) s t
      ≤ (((P.graph.weight (p.map (S.sort (· ≤ ·)).idxOf) : ℤ) : ℝ) : EReal) :=
        iInf₂_le _ ⟨hp_ft, hp_scc⟩
    _ = (((G.weight p : ℤ) : ℝ) : EReal) := by rw [hwt_eq]
    _ ≤ (D : EReal) := EReal.coe_le_coe_iff.2 hwt

end

end NegSSSP.PathCover
