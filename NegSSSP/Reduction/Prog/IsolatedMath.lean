module

public import NegSSSP.Statement.Main
public import NegSSSP.Wram.GraphLayout

import NegSSSP.Graph.Path
import NegSSSP.Graph.Dist
import NegSSSP.Graph.NegCycle
import NegSSSP.Graph.Degree
import NegSSSP.Reduction.GraphOps
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Isolated-vertex compaction: mathematics

Before running the Lemma 5.2 reduction, we remove vertices with no incident edge (other than the
source `s`) so that the reduced graph `G' = compactGraph G s` has `1 ≤ G'.n ≤ 2 * G.m + 1`,
`G'.m = G.m`, `G'.maxWeight = G.maxWeight`, and the exact same distances from `s` on active
vertices (with `+∞` on every inactive vertex) and the same negative cycles (mapped back via
`activeVerts G s`).

This eliminates the `n · polylog(n)` term on sparse graphs with many isolated vertices, keeping
the total running time within `K · n + K · m · log⁸(n + 2) · log(nW + 2)`.
-/

@[expose] public section

open NegSSSP NegSSSP.Graph NegSSSP.Wram

namespace NegSSSP.Reduction

/-! ## Definitions -/

/-- Boolean test for whether vertex `v` is active (is `s` or has an incident edge in `G`). -/
def isActiveVert (G : Graph) (s v : ℕ) : Bool :=
  decide (v = s ∨ 0 < G.outDeg v ∨ 0 < G.inDeg v)

/-- The active vertices of `G` (including `s`) in increasing order. -/
def activeVerts (G : Graph) (s : ℕ) : List ℕ :=
  (List.range G.n).filter (isActiveVert G s)

/-- Number of active vertices strictly less than `k`. -/
def activeCountBefore (G : Graph) (s k : ℕ) : ℕ :=
  ((List.range k).filter (isActiveVert G s)).length

/-- Map from old vertices `0, …, G.n - 1` to `0` (inactive) or `newIdx + 1` (active). -/
def oldToNewList (G : Graph) (s : ℕ) : List ℕ :=
  (List.range G.n).map fun v =>
    if isActiveVert G s v then activeCountBefore G s v + 1 else 0

/-- Functional form of `oldToNew`: returns `activeCountBefore G s v` for active `v`. -/
def oldToNew (G : Graph) (s v : ℕ) : ℕ :=
  activeCountBefore G s v

/-- The new source vertex in `compactGraph G s`. -/
def compactSource (G : Graph) (s : ℕ) : ℕ :=
  oldToNew G s s

/-- The compacted graph on `activeVerts G s` in CSR order: vertex `i < n'` represents
`u = (activeVerts G s).getD i 0`, and its outgoing edges map each `(v, w) ∈ outEdges G u` to
`(i, oldToNew G s v, w)`. -/
def compactGraph (G : Graph) (s : ℕ) : Graph :=
  let av := activeVerts G s
  ⟨av.length, (List.range av.length).flatMap fun i =>
    (outEdges G (av.getD i 0)).map fun vw => (i, oldToNew G s vw.1, vw.2)⟩

/-! ## Basic properties of `activeVerts`, `oldToNew`, and `compactGraph` -/

theorem activeVerts_nodup (G : Graph) (s : ℕ) : (activeVerts G s).Nodup :=
  List.nodup_range.sublist List.filter_sublist

theorem mem_activeVerts_iff (G : Graph) (s v : ℕ) :
    v ∈ activeVerts G s ↔ v < G.n ∧ isActiveVert G s v = true := by
  simp [activeVerts, List.mem_filter, List.mem_range]

theorem activeVerts_lt {G : Graph} {s i : ℕ} (hi : i < (activeVerts G s).length) :
    (activeVerts G s)[i]'hi < G.n :=
  ((mem_activeVerts_iff G s _).mp (List.getElem_mem hi)).1

theorem activeVerts_isActive {G : Graph} {s i : ℕ} (hi : i < (activeVerts G s).length) :
    isActiveVert G s ((activeVerts G s)[i]'hi) = true :=
  ((mem_activeVerts_iff G s _).mp (List.getElem_mem hi)).2

theorem activeCountBefore_succ (G : Graph) (s k : ℕ) :
    activeCountBefore G s (k + 1) =
      activeCountBefore G s k + if isActiveVert G s k then 1 else 0 := by
  simp only [activeCountBefore, List.range_succ, List.filter_append, List.length_append,
    List.filter_cons, List.filter_nil]
  cases isActiveVert G s k <;> simp

theorem activeCountBefore_n (G : Graph) (s : ℕ) :
    activeCountBefore G s G.n = (activeVerts G s).length := rfl

theorem activeVerts_length_le_n (G : Graph) (s : ℕ) : (activeVerts G s).length ≤ G.n := by
  calc (activeVerts G s).length ≤ (List.range G.n).length := List.length_filter_le _ _
    _ = G.n := List.length_range

theorem activeVerts_length_pos {G : Graph} {s : ℕ} (hs : s < G.n) :
    1 ≤ (activeVerts G s).length := by
  have hmem : s ∈ activeVerts G s := by
    rw [mem_activeVerts_iff]; exact ⟨hs, by simp [isActiveVert]⟩
  have hne : activeVerts G s ≠ [] := List.ne_nil_of_mem hmem
  cases h : activeVerts G s with
  | nil => exact absurd h hne
  | cons _ _ => simp

/-- Every vertex in `activeVerts G s` other than `s` has `G.deg v ≥ 1`, so
`(activeVerts G s).length ≤ 2 * G.m + 1`. -/
theorem activeVerts_length_le_two_m_add_one {G : Graph} (hG : G.IsValid) (s : ℕ) :
    (activeVerts G s).length ≤ 2 * G.m + 1 := by
  have hcard : (activeVerts G s).length = (activeVerts G s).toFinset.card :=
    (List.toFinset_card_of_nodup (activeVerts_nodup G s)).symm
  rw [hcard]
  set S := (activeVerts G s).toFinset
  set S' := S.erase s
  have hS_le : S.card ≤ S'.card + 1 := by
    dsimp only [S']
    by_cases hs : s ∈ S
    · rw [Finset.card_erase_of_mem hs]; have := Finset.card_pos.mpr ⟨s, hs⟩; omega
    · rw [Finset.erase_eq_of_notMem hs]; omega
  have hS'_sub : S' ⊆ Finset.range G.n := by
    intro v hv
    have hvS : v ∈ S := Finset.mem_of_mem_erase hv
    rw [List.mem_toFinset, mem_activeVerts_iff] at hvS
    exact Finset.mem_range.mpr hvS.1
  have hdeg_pos : ∀ v ∈ S', 1 ≤ G.deg v := by
    intro v hv
    have hne : v ≠ s := (Finset.mem_erase.mp hv).1
    have hvS : v ∈ S := (Finset.mem_erase.mp hv).2
    rw [List.mem_toFinset, mem_activeVerts_iff, isActiveVert, decide_eq_true_eq] at hvS
    unfold Graph.deg
    omega
  have hsum_ge : S'.card ≤ ∑ v ∈ S', G.deg v := by
    calc S'.card = ∑ _ ∈ S', 1 := by simp
      _ ≤ ∑ v ∈ S', G.deg v := Finset.sum_le_sum hdeg_pos
  have hsum_le : ∑ v ∈ S', G.deg v ≤ ∑ v ∈ Finset.range G.n, G.deg v :=
    Finset.sum_le_sum_of_subset hS'_sub
  rw [hG.sum_deg_eq_two_mul_m] at hsum_le
  omega

/-- Key bijection identity: for every active `v < G.n`,
`(activeVerts G s)[oldToNew G s v] = v`. -/
private theorem filter_range_getElem_of_pred (p : ℕ → Bool) (n v : ℕ) (hv : v < n) (hp : p v = true) :
    let idx := ((List.range v).filter p).length
    ∃ hlt : idx < ((List.range n).filter p).length,
      ((List.range n).filter p)[idx]'hlt = v := by
  intro idx
  have hsplit : List.range n = List.range v ++ v :: (List.range n).drop (v + 1) := by
    conv_lhs => rw [← List.take_append_drop v (List.range n)]
    rw [List.take_range, Nat.min_eq_left hv.le, List.drop_eq_getElem_cons (by simp; exact hv)]
    simp
  have hf : (List.range n).filter p =
      (List.range v).filter p ++ v :: ((List.range n).drop (v + 1)).filter p := by
    conv_lhs => rw [hsplit]
    rw [List.filter_append, List.filter_cons, hp]; simp
  have hlt : idx < ((List.range n).filter p).length := by
    rw [hf, List.length_append, List.length_cons]; dsimp only [idx]; omega
  refine ⟨hlt, ?_⟩
  have heq : ((List.range n).filter p)[idx]'hlt =
      ((List.range v).filter p ++ v :: ((List.range n).drop (v + 1)).filter p)[idx]'(by rw [← hf]; exact hlt) := by
    congr 1
  rw [heq, List.getElem_append_right (le_refl _)]
  simp

theorem oldToNew_lt {G : Graph} {s v : ℕ} (hv : v < G.n) (hact : isActiveVert G s v = true) :
    oldToNew G s v < (activeVerts G s).length :=
  (filter_range_getElem_of_pred (isActiveVert G s) G.n v hv hact).1

theorem activeVerts_getElem_oldToNew {G : Graph} {s v : ℕ} (hv : v < G.n)
    (hact : isActiveVert G s v = true) :
    (activeVerts G s)[oldToNew G s v]'(oldToNew_lt hv hact) = v :=
  (filter_range_getElem_of_pred (isActiveVert G s) G.n v hv hact).2

theorem activeVerts_getD_oldToNew {G : Graph} {s v : ℕ} (hv : v < G.n)
    (hact : isActiveVert G s v = true) :
    (activeVerts G s).getD (oldToNew G s v) 0 = v := by
  rw [List.getD_eq_getElem _ _ (oldToNew_lt hv hact)]
  exact activeVerts_getElem_oldToNew hv hact

theorem oldToNew_activeVerts_getElem {G : Graph} {s i : ℕ} (hi : i < (activeVerts G s).length) :
    oldToNew G s ((activeVerts G s)[i]'hi) = i := by
  have hlt := activeVerts_lt hi
  have hact := activeVerts_isActive hi
  have heq := activeVerts_getElem_oldToNew hlt hact
  exact (List.Nodup.getElem_inj_iff (activeVerts_nodup G s)).mp heq

theorem oldToNew_activeVerts_getD {G : Graph} {s i : ℕ} (hi : i < (activeVerts G s).length) :
    oldToNew G s ((activeVerts G s).getD i 0) = i := by
  rw [List.getD_eq_getElem _ _ hi]
  exact oldToNew_activeVerts_getElem hi

theorem compactSource_lt {G : Graph} {s : ℕ} (hs : s < G.n) :
    compactSource G s < (compactGraph G s).n :=
  oldToNew_lt hs (by simp [isActiveVert])

theorem activeVerts_compactSource {G : Graph} {s : ℕ} (hs : s < G.n) :
    (activeVerts G s).getD (compactSource G s) 0 = s :=
  activeVerts_getD_oldToNew hs (by simp [isActiveVert])

theorem isActive_of_adj {G : Graph} {s u v : ℕ} (h : G.Adj u v) :
    isActiveVert G s u = true ∧ isActiveVert G s v = true := by
  rcases h with ⟨c, hc⟩
  have ho : 0 < G.outDeg u := by
    unfold Graph.outDeg
    have hm : (u, v, c) ∈ G.edges.filter fun e => e.1 = u :=
      List.mem_filter.mpr ⟨hc, by simp⟩
    exact List.length_pos_of_mem hm
  have hi : 0 < G.inDeg v := by
    unfold Graph.inDeg
    have hm : (u, v, c) ∈ G.edges.filter fun e => e.2.1 = v :=
      List.mem_filter.mpr ⟨hc, by simp⟩
    exact List.length_pos_of_mem hm
  exact ⟨by simp [isActiveVert, ho], by simp [isActiveVert, hi]⟩

/-! ## CSR and graph properties of `compactGraph` -/

theorem outEdges_compactGraph (G : Graph) (s : ℕ) {i : ℕ} (hi : i < (activeVerts G s).length) :
    outEdges (compactGraph G s) i =
      (outEdges G ((activeVerts G s).getD i 0)).map fun vw => (oldToNew G s vw.1, vw.2) := by
  unfold outEdges compactGraph
  dsimp only
  rw [List.filter_flatMap]
  have hsplit : List.range (activeVerts G s).length =
      List.range i ++ i :: (List.range (activeVerts G s).length).drop (i + 1) := by
    conv_lhs => rw [← List.take_append_drop i (List.range (activeVerts G s).length)]
    rw [List.take_range, Nat.min_eq_left hi.le, List.drop_eq_getElem_cons (by simp; exact hi)]
    simp
  rw [hsplit, List.flatMap_append, List.flatMap_cons]
  have hnil1 : ((List.range i).flatMap fun j =>
      ((outEdges G ((activeVerts G s).getD j 0)).map fun vw =>
        (j, oldToNew G s vw.1, vw.2)).filter fun e => decide (e.1 = i)) = [] := by
    rw [List.flatMap_eq_nil_iff]
    intro j hj
    rw [List.filter_eq_nil_iff]
    intro e he
    rcases List.mem_map.mp he with ⟨_, _, rfl⟩
    have hjlt := List.mem_range.mp hj
    simp; omega
  have hnil2 : (((List.range (activeVerts G s).length).drop (i + 1)).flatMap fun j =>
      ((outEdges G ((activeVerts G s).getD j 0)).map fun vw =>
        (j, oldToNew G s vw.1, vw.2)).filter fun e => decide (e.1 = i)) = [] := by
    rw [List.flatMap_eq_nil_iff]
    intro j hj
    rw [List.filter_eq_nil_iff]
    intro e he
    rcases List.mem_map.mp he with ⟨_, _, rfl⟩
    obtain ⟨k, hk, heq⟩ := List.getElem_of_mem hj
    simp only [List.getElem_drop, List.getElem_range] at heq
    simp; omega
  rw [hnil1, hnil2, List.nil_append, List.append_nil]
  have hfilt : ((outEdges G ((activeVerts G s).getD i 0)).map fun vw =>
      (i, oldToNew G s vw.1, vw.2)).filter (fun e => decide (e.1 = i)) =
      (outEdges G ((activeVerts G s).getD i 0)).map fun vw => (i, oldToNew G s vw.1, vw.2) := by
    rw [List.filter_eq_self]
    intro e he
    rcases List.mem_map.mp he with ⟨_, _, rfl⟩
    simp
  rw [hfilt, List.map_map]
  rfl

theorem compactGraph_mem_edges_iff (G : Graph) (s : ℕ) (e : ℕ × ℕ × ℤ) :
    e ∈ (compactGraph G s).edges ↔
      ∃ i < (activeVerts G s).length, ∃ v w,
        ((activeVerts G s).getD i 0, v, w) ∈ G.edges ∧ e = (i, oldToNew G s v, w) := by
  simp only [compactGraph, List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨i, hi, ⟨v, w⟩, hmem, rfl⟩
    exact ⟨i, hi, v, w, mem_outEdges_iff.mp hmem, rfl⟩
  · rintro ⟨i, hi, v, w, hmem, rfl⟩
    exact ⟨i, hi, (v, w), mem_outEdges_iff.mpr hmem, rfl⟩

theorem compactGraph_isValid {G : Graph} (hG : G.IsValid) (s : ℕ) :
    (compactGraph G s).IsValid := by
  refine ⟨?_, ?_⟩
  · intro e he
    obtain ⟨i, hi, v, w, hmem, rfl⟩ := (compactGraph_mem_edges_iff G s e).mp he
    have hv_lt : v < G.n := (hG.1 _ hmem).2
    have hv_act : isActiveVert G s v = true := (isActive_of_adj ⟨w, hmem⟩).2
    exact ⟨hi, oldToNew_lt hv_lt hv_act⟩
  · unfold compactGraph
    dsimp only
    rw [List.map_flatMap, List.nodup_flatMap]
    refine ⟨fun i hi => ?_, ?_⟩
    · rw [List.map_map]
      have hnd_u : ((outEdges G ((activeVerts G s).getD i 0)).map Prod.fst).Nodup := by
        have hsub : ((G.edges.filter fun e => decide (e.1 = (activeVerts G s).getD i 0)).map
            fun e => (e.1, e.2.1)).Nodup := hG.2.sublist ((List.filter_sublist).map _)
        have hmap : ((outEdges G ((activeVerts G s).getD i 0)).map Prod.fst) =
            ((G.edges.filter fun e => decide (e.1 = (activeVerts G s).getD i 0)).map
              fun e => (e.1, e.2.1)).map Prod.snd := by
          simp [outEdges, List.map_map, Function.comp_def]
        rw [hmap]
        refine hsub.map_on ?_
        intro p hp q hq hpeq
        simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at hp hq
        rcases hp with ⟨e1, ⟨_, he1⟩, rfl⟩
        rcases hq with ⟨e2, ⟨_, he2⟩, rfl⟩
        exact Prod.ext (he1.trans he2.symm) hpeq
      have hmap2 : (outEdges G ((activeVerts G s).getD i 0)).map
            ((fun e : ℕ × ℕ × ℤ => (e.1, e.2.1)) ∘ fun vw => (i, oldToNew G s vw.1, vw.2)) =
          ((outEdges G ((activeVerts G s).getD i 0)).map Prod.fst).map
            fun v => (i, oldToNew G s v) := by
        simp [List.map_map, Function.comp_def]
      rw [hmap2]
      refine hnd_u.map_on ?_
      intro v1 hv1 v2 hv2 heq
      have h1 : oldToNew G s v1 = oldToNew G s v2 := (Prod.mk.inj heq).2
      simp only [List.mem_map] at hv1 hv2
      rcases hv1 with ⟨⟨_, w1⟩, hm1, rfl⟩
      rcases hv2 with ⟨⟨_, w2⟩, hm2, rfl⟩
      have he1 := mem_outEdges_iff.mp hm1
      have he2 := mem_outEdges_iff.mp hm2
      have ha1 := (isActive_of_adj (s := s) ⟨w1, he1⟩).2
      have ha2 := (isActive_of_adj (s := s) ⟨w2, he2⟩).2
      have hg1 := activeVerts_getD_oldToNew (hG.1 _ he1).2 ha1
      have hg2 := activeVerts_getD_oldToNew (hG.1 _ he2).2 ha2
      rw [← hg1, h1, hg2]
    · refine List.nodup_range.pairwise_of_forall_ne fun i _ j _ hij => ?_
      intro p hp1 hp2
      simp only [List.mem_map] at hp1 hp2
      rcases hp1 with ⟨_, ⟨_, _, rfl⟩, rfl⟩
      rcases hp2 with ⟨_, ⟨_, _, rfl⟩, heq⟩
      exact hij (Prod.mk.inj heq).1.symm

theorem compactGraph_m {G : Graph} (hG : G.IsValid) (s : ℕ) : (compactGraph G s).m = G.m := by
  have hperm_csr := csrEdges_perm hG.1
  have hlen : (compactGraph G s).edges.length = (csrEdges G).length := by
    unfold compactGraph csrEdges
    have hsum1 : ((List.range (activeVerts G s).length).flatMap fun i =>
        (outEdges G ((activeVerts G s).getD i 0)).map fun vw => (i, oldToNew G s vw.1, vw.2)).length =
        ((activeVerts G s).map fun u => (outEdges G u).length).sum := by
      rw [List.length_flatMap]
      have h1 : (List.range (activeVerts G s).length).map
          (fun i => ((outEdges G ((activeVerts G s).getD i 0)).map fun vw =>
            (i, oldToNew G s vw.1, vw.2)).length) =
          (activeVerts G s).map fun u => (outEdges G u).length := by
        refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
        simp only [List.getElem_map, List.getElem_range, List.length_map]
        rw [List.getD_eq_getElem _ _ (by simpa using hi2)]
      rw [h1]
    have hsum2 : ((List.range G.n).flatMap fun u =>
        (outEdges G u).map fun vw => (u, vw.1, vw.2)).length =
        ((List.range G.n).map fun u => (outEdges G u).length).sum := by
      rw [List.length_flatMap]
      congr 1; apply List.map_congr_left; intro u _; simp
    rw [hsum1, hsum2]
    -- Every inactive vertex has `outEdges G u = []`
    have haux : ∀ l : List ℕ,
        ((l.filter (isActiveVert G s)).map fun u => (outEdges G u).length).sum =
        (l.map fun u => (outEdges G u).length).sum := by
      intro l
      induction l with
      | nil => simp
      | cons u rest ih =>
        simp only [List.filter_cons, List.map_cons, List.sum_cons]
        cases hact : isActiveVert G s u
        · simp only [Bool.false_eq_true, ↓reduceIte, ih]
          have h0 : (outEdges G u).length = 0 := by
            rw [length_outEdges]
            simp only [isActiveVert, decide_eq_false_iff_not, not_or] at hact
            omega
          omega
        · simp only [↓reduceIte, List.map_cons, List.sum_cons, ih]
    exact haux (List.range G.n)
  exact hlen.trans hperm_csr.length_eq

theorem compactGraph_maxWeight {G : Graph} (hG : G.IsValid) (s : ℕ) :
    (compactGraph G s).maxWeight = G.maxWeight := by
  apply le_antisymm
  · refine Graph.maxWeight_le fun e he => ?_
    obtain ⟨_, _, _, _, hmem, rfl⟩ := (compactGraph_mem_edges_iff G s e).mp he
    simpa using Graph.natAbs_le_maxWeight hmem
  · refine Graph.maxWeight_le fun e he => ?_
    have hu_lt := (hG.1 e he).1
    have hu_act := (isActive_of_adj (s := s) ⟨e.2.2, he⟩).1
    have hmem' : (oldToNew G s e.1, oldToNew G s e.2.1, e.2.2) ∈ (compactGraph G s).edges := by
      rw [compactGraph_mem_edges_iff G s]
      exact ⟨oldToNew G s e.1, oldToNew_lt hu_lt hu_act, e.2.1, e.2.2,
        by rwa [activeVerts_getD_oldToNew hu_lt hu_act], rfl⟩
    simpa using Graph.natAbs_le_maxWeight hmem'

/-! ## Adjacency, paths, distances, and negative cycles -/

theorem compactGraph_adj_iff {G : Graph} (hG : G.IsValid) (s : ℕ) {i j : ℕ}
    (hi : i < (activeVerts G s).length) (hj : j < (activeVerts G s).length) :
    (compactGraph G s).Adj i j ↔
      G.Adj ((activeVerts G s).getD i 0) ((activeVerts G s).getD j 0) := by
  constructor
  · rintro ⟨w, hmem⟩
    obtain ⟨i', hi', v, w', hm, heq⟩ := (compactGraph_mem_edges_iff G s _).mp hmem
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl, rfl⟩
    have hv_lt := (hG.1 _ hm).2
    have hv_act := (isActive_of_adj (s := s) ⟨w, hm⟩).2
    rw [activeVerts_getD_oldToNew hv_lt hv_act]
    exact ⟨w, hm⟩
  · rintro ⟨w, hm⟩
    refine ⟨w, (compactGraph_mem_edges_iff G s _).mpr ?_⟩
    refine ⟨i, hi, (activeVerts G s).getD j 0, w, hm, ?_⟩
    rw [oldToNew_activeVerts_getD hj]

theorem compactGraph_wt {G : Graph} (hG : G.IsValid) (s : ℕ) {i j : ℕ}
    (hi : i < (activeVerts G s).length) (hj : j < (activeVerts G s).length)
    (hadj : (compactGraph G s).Adj i j) :
    (compactGraph G s).wt i j =
      G.wt ((activeVerts G s).getD i 0) ((activeVerts G s).getD j 0) := by
  have hadjG := (compactGraph_adj_iff hG s hi hj).mp hadj
  have hmemG := Graph.mem_edges_wt_of_adj hadjG
  have hmemC : (i, j, G.wt ((activeVerts G s).getD i 0) ((activeVerts G s).getD j 0)) ∈
      (compactGraph G s).edges := by
    rw [compactGraph_mem_edges_iff G s]
    exact ⟨i, hi, (activeVerts G s).getD j 0, _, hmemG, by rw [oldToNew_activeVerts_getD hj]⟩
  exact (compactGraph_isValid hG s).wt_eq_of_mem hmemC

/-- Lifting a path in `compactGraph G s` to `G` preserves validity and weight. -/
theorem compactGraph_lift_path {G : Graph} (hG : G.IsValid) (s : ℕ) {p : List ℕ}
    (hp : (compactGraph G s).IsPath p) :
    let q := p.map fun i => (activeVerts G s).getD i 0
    G.IsPath q ∧ G.weight q = (compactGraph G s).weight p := by
  rcases p with _ | ⟨a, rest⟩
  · exact absurd rfl hp.1
  · induction rest generalizing a with
    | nil =>
      have ha : a < (activeVerts G s).length := hp.2.1 a (by simp)
      have haG : (activeVerts G s).getD a 0 < G.n := by
        rw [List.getD_eq_getElem _ _ ha]; exact activeVerts_lt ha
      exact ⟨Graph.isPath_singleton haG, by simp [Graph.weight_singleton]⟩
    | cons b r ih =>
      obtain ⟨ha, hab, hbr⟩ := Graph.isPath_cons_cons.mp hp
      have hb : b < (activeVerts G s).length := hbr.2.1 b (by simp)
      obtain ⟨hq, hqw⟩ := ih b hbr
      have haG : (activeVerts G s).getD a 0 < G.n := by
        rw [List.getD_eq_getElem _ _ ha]; exact activeVerts_lt ha
      have habG := (compactGraph_adj_iff hG s ha hb).mp hab
      have hwt := compactGraph_wt hG s ha hb hab
      refine ⟨Graph.isPath_cons_cons.mpr ⟨haG, habG, hq⟩, ?_⟩
      simp only [List.map_cons] at hqw ⊢
      rw [Graph.weight_cons_cons, Graph.weight_cons_cons, hwt, hqw]

/-- Projecting a path in `G` whose vertices are active to `compactGraph G s` preserves validity
and weight. -/
theorem compactGraph_proj_path {G : Graph} (hG : G.IsValid) (s : ℕ) {q : List ℕ}
    (hq : G.IsPath q) (hact : ∀ v ∈ q, isActiveVert G s v = true) :
    let p := q.map fun v => oldToNew G s v
    (compactGraph G s).IsPath p ∧ (compactGraph G s).weight p = G.weight q := by
  rcases q with _ | ⟨u, rest⟩
  · exact absurd rfl hq.1
  · induction rest generalizing u with
    | nil =>
      have hu : u < G.n := hq.2.1 u (by simp)
      have hu_act : isActiveVert G s u = true := hact u (by simp)
      exact ⟨Graph.isPath_singleton (oldToNew_lt hu hu_act), by simp [Graph.weight_singleton]⟩
    | cons v r ih =>
      obtain ⟨hu, huv, hvr⟩ := Graph.isPath_cons_cons.mp hq
      have hv : v < G.n := hvr.2.1 v (by simp)
      have hu_act : isActiveVert G s u = true := hact u (by simp)
      have hv_act : isActiveVert G s v = true := hact v (by simp)
      obtain ⟨hp, hpw⟩ := ih v hvr (fun x hx => hact x (List.mem_cons_of_mem u hx))
      have hi := oldToNew_lt hu hu_act
      have hj := oldToNew_lt hv hv_act
      have hadjC : (compactGraph G s).Adj (oldToNew G s u) (oldToNew G s v) := by
        rw [compactGraph_adj_iff hG s hi hj, activeVerts_getD_oldToNew hu hu_act,
          activeVerts_getD_oldToNew hv hv_act]
        exact huv
      have hwt := compactGraph_wt hG s hi hj hadjC
      rw [activeVerts_getD_oldToNew hu hu_act, activeVerts_getD_oldToNew hv hv_act] at hwt
      refine ⟨Graph.isPath_cons_cons.mpr ⟨hi, hadjC, hp⟩, ?_⟩
      simp only [List.map_cons] at hpw ⊢
      rw [Graph.weight_cons_cons, Graph.weight_cons_cons, hwt, hpw]

/-- Every vertex on a path starting at `s` is active. -/
theorem path_from_s_all_active {G : Graph} {s : ℕ} {q : List ℕ}
    (hq : G.IsPath q) (hhead : q.head? = some s) :
    ∀ v ∈ q, isActiveVert G s v = true := by
  rcases q with _ | ⟨a, rest⟩
  · exact absurd rfl hq.1
  · have ha : a = s := Option.some.inj hhead
    subst ha
    cases rest with
    | nil =>
      intro v hv; simp at hv; subst hv; simp [isActiveVert]
    | cons b r =>
      intro v hv
      have hmem_pair : ∀ l : List ℕ, l.IsChain G.Adj → 2 ≤ l.length →
          ∀ x ∈ l, isActiveVert G a x = true := by
        intro l hch hlen x hx
        induction l with
        | nil => simp at hlen
        | cons u t ihl =>
          cases t with
          | nil => simp at hlen
          | cons w t' =>
            have h1 := List.isChain_cons_cons.mp hch
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact (isActive_of_adj (s := a) h1.1).1
            · cases t' with
              | nil =>
                simp at hx'; subst hx'
                exact (isActive_of_adj (s := a) h1.1).2
              | cons _ _ => exact ihl h1.2 (by simp) hx'
      exact hmem_pair (a :: b :: r) hq.2.2 (by simp) v hv

/-- On every active vertex `v < G.n`, the distance from `s` in `G` equals the distance from
`compactSource G s` to `oldToNew G s v` in `compactGraph G s`. -/
theorem compactGraph_dist_eq {G : Graph} (hG : G.IsValid) {s v : ℕ} (hs : s < G.n) (hv : v < G.n)
    (hact : isActiveVert G s v = true) :
    (compactGraph G s).dist (compactSource G s) (oldToNew G s v) = G.dist s v := by
  apply le_antisymm
  · refine le_iInf₂ fun q hq => ?_
    have hall := path_from_s_all_active hq.1 hq.2.1
    obtain ⟨hp, hpw⟩ := compactGraph_proj_path hG s hq.1 hall
    have hp_ft : (compactGraph G s).IsPathFromTo (compactSource G s) (oldToNew G s v)
        (q.map (oldToNew G s)) := by
      refine ⟨hp, ?_, ?_⟩
      · rw [List.head?_map, hq.2.1]; rfl
      · rw [List.getLast?_map, hq.2.2]; rfl
    have h1 := Graph.dist_le_weight hp_ft
    rwa [hpw] at h1
  · refine le_iInf₂ fun p hp => ?_
    obtain ⟨hq, hqw⟩ := compactGraph_lift_path hG s hp.1
    have hq_ft : G.IsPathFromTo s v (p.map fun i => (activeVerts G s).getD i 0) := by
      refine ⟨hq, ?_, ?_⟩
      · rw [List.head?_map, hp.2.1]; simp only [Option.map_some, Option.some.injEq]
        exact activeVerts_compactSource hs
      · rw [List.getLast?_map, hp.2.2]; simp only [Option.map_some, Option.some.injEq]
        exact activeVerts_getD_oldToNew hv hact
    have h1 := Graph.dist_le_weight hq_ft
    rwa [hqw] at h1

/-- Every inactive vertex is unreachable from `s`, so its distance is `+∞`. -/
theorem dist_eq_top_of_inactive {G : Graph} {s v : ℕ} (hinact : isActiveVert G s v = false) :
    G.dist s v = ⊤ := by
  rw [Graph.dist_eq_top_iff]
  rintro ⟨q, hq⟩
  have hv_mem : v ∈ q := List.mem_of_getLast? hq.2.2
  have := path_from_s_all_active hq.1 hq.2.1 v hv_mem
  rw [hinact] at this
  exact Bool.false_ne_true this

/-- Lifting a simple negative cycle of `compactGraph G s` gives a simple negative cycle of `G`. -/
theorem compactGraph_lift_isNegCycle {G : Graph} (hG : G.IsValid) (s : ℕ) {c : List ℕ}
    (hc : (compactGraph G s).IsNegCycle c) :
    G.IsNegCycle (c.map fun i => (activeVerts G s).getD i 0) := by
  obtain ⟨hnd, v, hv, hp, hneg⟩ := hc
  obtain ⟨hq, hqw⟩ := compactGraph_lift_path hG s hp
  refine ⟨?_, (activeVerts G s).getD v 0, ?_, ?_, ?_⟩
  · refine hnd.map_on ?_
    intro i hi j hj heq
    have hi_lt : i < (activeVerts G s).length := hp.2.1 i (List.mem_append_left [v] hi)
    have hj_lt : j < (activeVerts G s).length := hp.2.1 j (List.mem_append_left [v] hj)
    have h1 := oldToNew_activeVerts_getD hi_lt
    have h2 := oldToNew_activeVerts_getD hj_lt
    rw [← h1, heq, h2]
  · rw [List.head?_map, hv]; rfl
  · simpa [List.map_append] using hq
  · simpa [List.map_append] using hqw.trans_lt hneg

end NegSSSP.Reduction
