module

public import NegSSSP.PathCover.Model
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup

/-!
# Edge and vertex counting helpers for `compactInduce` and `layeredProj`

This file proves the vertex-sum and edge-count formulas for `compactInduce`
and `layeredProj` used in Section 4.4 (size and work bounds for `PathCover`):

* `compactInduce_sum_proj`, `compactInduce_m_eq_sum_outDeg`, `compactInduce_m_eq_sum_inDeg`:
  vertex sums and edge counts of `compactInduce`.
* `layeredProj_sum_proj`, `layeredProj_m_eq`, `layeredInterEdges_length_eq_sum`: vertex sums and
  edge counts of `layeredProj`.
* `layerInterCount_add_outDeg_le`, `layerInterCount_add_deg_le`, `midLayer_edges_le_outDeg_add`:
  per-layer upper bounds on the number of inter-layer edges added by Definition 4.7, both in terms
  of `outDeg` and `deg`, and the excess-degree bound for `H^mid` whose representatives are
  restricted to `M = B^out ∩ B^in`.
-/

namespace NegSSSP.PathCover

open NegSSSP.Graph

/-! ## Helper lemmas on `List` and `Graph` degrees -/

private lemma length_flatMap_eq_sum {α β : Type*} (l : List α) (f : α → List β) :
    (l.flatMap f).length = (l.map fun x => (f x).length).sum := by
  induction l with
  | nil => simp
  | cons a rest ih => simp [List.flatMap_cons, ih]

private lemma sum_map_range_eq_finset_sum (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      ih, Finset.sum_range_succ]

private lemma length_filter_le_of_imp {α : Type*} (l : List α) (p q : α → Bool)
    (h : ∀ a ∈ l, p a = true → q a = true) :
    (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    have ih' := ih fun x hx => h x (List.mem_cons_of_mem a hx)
    cases hp : p a
    · cases hq : q a <;> simp [hp, hq] <;> omega
    · have hq : q a = true := h a (List.mem_cons_self ..) hp
      simp [hp, hq]
      omega

private lemma length_filterMap_le_length_filter {α β : Type*} (l : List α)
    (f : α → Option β) (p : α → Bool)
    (h : ∀ a ∈ l, (f a).isSome → p a = true) :
    (l.filterMap f).length ≤ (l.filter p).length := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    have ih' := ih fun x hx => h x (List.mem_cons_of_mem a hx)
    cases hfa : f a with
    | none =>
      cases hpa : p a <;> simp [hfa, hpa] <;> omega
    | some b =>
      have hpa : p a = true := h a (List.mem_cons_self ..) (by simp [hfa])
      simp [hfa, hpa]
      omega

private lemma length_filterMap_eq_length_filter {α β : Type*} (l : List α)
    (f : α → Option β) (p : α → Bool)
    (h : ∀ a ∈ l, (f a).isSome ↔ p a = true) :
    (l.filterMap f).length = (l.filter p).length := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    have ih' := ih fun x hx => h x (List.mem_cons_of_mem a hx)
    have ha := h a (List.mem_cons_self ..)
    cases hfa : f a with
    | none =>
      have hpa : p a = false := by
        cases hpa' : p a
        · rfl
        · exact absurd (ha.2 hpa') (by simp [hfa])
      simp [hfa, hpa, ih']
    | some b =>
      have hpa : p a = true := ha.1 (by simp [hfa])
      simp [hfa, hpa, ih']

private lemma length_filter_split {α : Type*} (l : List α) (p q : α → Bool) :
    (l.filter fun x => p x && q x).length + (l.filter fun x => p x && !q x).length =
      (l.filter p).length := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    cases hp : p a <;> cases hq : q a <;> simp [hp, hq] <;> omega

public section

/-! ## Vertex sums and edge counts for `compactInduce` -/

/-- Summing a function of `proj x` over all vertices of `compactInduce G S repSet` equals summing
over `v ∈ S`. -/
theorem compactInduce_sum_proj (G : Graph) (S repSet : Finset ℕ) (f : ℕ → ℕ) :
    ∑ x ∈ Finset.range (compactInduce G S repSet).graph.n,
      f ((compactInduce G S repSet).proj x) = ∑ v ∈ S, f v := by
  rw [compactInduce_n]
  set vs := S.sort (· ≤ ·)
  have hlen : vs.length = S.card := Finset.length_sort _
  have hnd : vs.Nodup := Finset.sort_nodup _ _
  have hsum_list : ∑ x ∈ Finset.range S.card, f ((compactInduce G S repSet).proj x) =
      (vs.map f).sum := by
    rw [← sum_map_range_eq_finset_sum]
    have hmap : (List.range S.card).map (fun x => f ((compactInduce G S repSet).proj x)) =
        vs.map f := by
      refine List.ext_getElem (by simp [hlen]) fun i hi1 hi2 => ?_
      simp only [List.getElem_map, List.getElem_range, compactInduce]
      have hi' : i < vs.length := by simpa [hlen] using hi1
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
    rw [hmap]
  rw [hsum_list]
  have htoFinset : vs.toFinset = S := by
    ext v; rw [List.mem_toFinset]; exact Finset.mem_sort (· ≤ ·)
  rw [← htoFinset, ← List.sum_toFinset _ hnd]

/-- The edge count of `compactInduce G S repSet` equals `∑ v ∈ S, (G.induce S).outDeg v`. -/
theorem compactInduce_m_eq_sum_outDeg (G : Graph) (S repSet : Finset ℕ) :
    (compactInduce G S repSet).graph.m = ∑ v ∈ S, (G.induce S).outDeg v := by
  unfold Graph.m compactInduce
  dsimp only
  set vs := S.sort (· ≤ ·)
  rw [length_flatMap_eq_sum, sum_map_range_eq_finset_sum]
  have hlen : vs.length = S.card := Finset.length_sort _
  rw [hlen]
  have hterm : ∀ i < S.card,
      (G.edges.filterMap fun e =>
        if e.1 = vs.getD i 0 ∧ e.2.1 ∈ S then some (i, vs.idxOf e.2.1, e.2.2) else none).length =
      (G.induce S).outDeg (vs.getD i 0) := by
    intro i hi
    have hi' : i < vs.length := by rw [hlen]; exact hi
    set v := vs.getD i 0
    have hmem : v ∈ S := by
      simp only [v, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
      exact (Finset.mem_sort (· ≤ ·)).1 (List.getElem_mem hi')
    have h1 := length_filterMap_eq_length_filter G.edges
      (fun e => if e.1 = v ∧ e.2.1 ∈ S then some (i, vs.idxOf e.2.1, e.2.2) else none)
      (fun e => decide (e.1 = v) && decide (e.1 ∈ S ∧ e.2.1 ∈ S))
      (fun e _ => by
        by_cases h1 : e.1 = v <;> by_cases h2 : e.2.1 ∈ S
        · simp [h1, h2, hmem]
        · simp [h1, h2]
        · simp [h1, h2]
        · simp [h1, h2])
    rw [h1]
    unfold Graph.outDeg Graph.induce
    rw [List.filter_filter]
  have hsum_eq : ∑ i ∈ Finset.range S.card,
      (G.edges.filterMap fun e =>
        if e.1 = vs.getD i 0 ∧ e.2.1 ∈ S then some (i, vs.idxOf e.2.1, e.2.2) else none).length =
      ∑ i ∈ Finset.range S.card, (G.induce S).outDeg (vs.getD i 0) :=
    Finset.sum_congr rfl fun i hi => hterm i (Finset.mem_range.1 hi)
  rw [hsum_eq]
  have hproj := compactInduce_sum_proj G S repSet (G.induce S).outDeg
  rwa [compactInduce_n] at hproj

/-- In a valid graph, the edge count of `compactInduce G S repSet` equals `(G.induce S).m`. -/
theorem compactInduce_m_eq_m_induce {G : Graph} (hG : G.IsValid) {S : Finset ℕ}
    (hSn : S ⊆ Finset.range G.n) (repSet : Finset ℕ) :
    (compactInduce G S repSet).graph.m = (G.induce S).m := by
  rw [compactInduce_m_eq_sum_outDeg]
  have hsum := (hG.induce S).sum_outDeg_eq_m
  have h0 : ∑ v ∈ Finset.range G.n \ S, (G.induce S).outDeg v = 0 :=
    Finset.sum_eq_zero fun v hv => outDeg_induce_eq_zero_of_notMem G (Finset.mem_sdiff.1 hv).2
  have hsplit := Finset.sum_sdiff (f := (G.induce S).outDeg) hSn
  change ∑ v ∈ Finset.range G.n, (G.induce S).outDeg v = (G.induce S).m at hsum
  omega

/-- In a valid graph, the edge count of `compactInduce G S repSet` equals
`∑ v ∈ S, (G.induce S).inDeg v`. -/
theorem compactInduce_m_eq_sum_inDeg {G : Graph} (hG : G.IsValid) {S : Finset ℕ}
    (hSn : S ⊆ Finset.range G.n) (repSet : Finset ℕ) :
    (compactInduce G S repSet).graph.m = ∑ v ∈ S, (G.induce S).inDeg v := by
  rw [compactInduce_m_eq_m_induce hG hSn]
  have hsum := (hG.induce S).sum_inDeg_eq_m
  have h0 : ∑ v ∈ Finset.range G.n \ S, (G.induce S).inDeg v = 0 :=
    Finset.sum_eq_zero fun v hv => inDeg_induce_eq_zero_of_notMem G (Finset.mem_sdiff.1 hv).2
  have hsplit := Finset.sum_sdiff (f := (G.induce S).inDeg) hSn
  change ∑ v ∈ Finset.range G.n, (G.induce S).inDeg v = (G.induce S).m at hsum
  omega

/-! ## Vertex sums and edge counts for `layeredProj` -/

/-- `layeredRep Ps v` is `some` if and only if some layer in `Ps` gives `v` a representative. -/
theorem layeredRep_isSome_iff {Ps : List RepProj} {v : ℕ} :
    (layeredRep Ps v).isSome ↔ ∃ P ∈ Ps, (P.rep v).isSome := by
  rw [Option.isSome_iff_ne_none, ne_eq, layeredRep_eq_none_iff]
  push Not
  simp only [Option.isSome_iff_ne_none]

/-- Summing a function of `proj x` over all vertices of `layeredProj G Ps` equals the sum over
all layers `P ∈ Ps`. -/
theorem layeredProj_sum_proj (G : Graph) (Ps : List RepProj) (f : ℕ → ℕ) :
    ∑ x ∈ Finset.range (layeredProj G Ps).graph.n,
      f ((layeredProj G Ps).proj x) =
    (Ps.map fun P => ∑ x ∈ Finset.range P.graph.n, f (P.proj x)).sum := by
  simp only [layeredProj]
  induction Ps with
  | nil => simp [layeredN]
  | cons P rest ih =>
    have hN : layeredN (P :: rest) = P.graph.n + layeredN rest := rfl
    rw [hN, Finset.sum_range_add]
    simp only [List.map_cons, List.sum_cons]
    have h1 : ∑ x ∈ Finset.range P.graph.n, f (layeredProjMap (P :: rest) x) =
        ∑ x ∈ Finset.range P.graph.n, f (P.proj x) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hx' : x < P.graph.n := Finset.mem_range.1 hx
      simp [layeredProjMap, hx']
    have h2 : ∑ x ∈ Finset.range (layeredN rest), f (layeredProjMap (P :: rest) (P.graph.n + x)) =
        ∑ x ∈ Finset.range (layeredN rest), f (layeredProjMap rest x) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      have hnot : ¬ (P.graph.n + x < P.graph.n) := by omega
      simp [layeredProjMap, hnot]
    rw [h1, h2, ih]

/-- The intra-layer edges of `layeredProj G Ps` have length equal to the sum of `P.graph.m`. -/
theorem layeredIntraEdges_length (Ps : List RepProj) :
    (layeredIntraEdges Ps).length = (Ps.map fun P => P.graph.m).sum := by
  unfold layeredIntraEdges
  rw [length_flatMap_eq_sum]
  have heq : (List.range Ps.length).map (fun i =>
      (match Ps[i]? with
        | none => ([] : List (ℕ × ℕ × ℤ))
        | some P => P.graph.edges.map fun (e : ℕ × ℕ × ℤ) =>
            (layerOffset Ps i + e.1, layerOffset Ps i + e.2.1, e.2.2)).length) =
      Ps.map fun P => P.graph.m := by
    refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
    have hi : i < Ps.length := by simpa using hi1
    simp only [List.getElem_map, List.getElem_range]
    rw [List.getElem?_eq_getElem hi]
    simp [Graph.m]
  exact congrArg List.sum heq

/-- The edge count of `layeredProj G Ps` is the sum of layer edge counts plus the number of
inter-layer edges. -/
theorem layeredProj_m_eq (G : Graph) (Ps : List RepProj) :
    (layeredProj G Ps).graph.m =
      (Ps.map fun P => P.graph.m).sum + (layeredInterEdges G Ps).length := by
  simp only [Graph.m, layeredProj, List.length_append, layeredIntraEdges_length]

/-- The number of inter-layer edges originating from layer `i` of `layeredProj G Ps`. -/
def layerInterCount (G : Graph) (Ps : List RepProj) (i : ℕ) : ℕ :=
  match Ps[i]? with
  | none => 0
  | some P =>
    let nextOff := layerOffset Ps i + P.graph.n
    ∑ u' ∈ Finset.range P.graph.n,
      (G.edges.filterMap fun e =>
        if e.1 = P.proj u' then
          match layeredRep Ps e.2.1 with
          | some y => if nextOff ≤ y then some (layerOffset Ps i + u', y, e.2.2) else none
          | none => none
        else none).length

/-- The total number of inter-layer edges equals the sum of `layerInterCount` over all layers. -/
theorem layeredInterEdges_length_eq_sum (G : Graph) (Ps : List RepProj) :
    (layeredInterEdges G Ps).length = ∑ i ∈ Finset.range Ps.length, layerInterCount G Ps i := by
  unfold layeredInterEdges
  rw [length_flatMap_eq_sum, sum_map_range_eq_finset_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i < Ps.length := Finset.mem_range.1 hi
  unfold layerInterCount
  rw [List.getElem?_eq_getElem hi']
  dsimp only
  rw [length_flatMap_eq_sum, sum_map_range_eq_finset_sum]
  rfl

/-- If `v` has a representative in some layer `k ≤ i` (with all layers valid), then
`layeredRep Ps v` cannot be `≥ layerOffset Ps i + Ps[i].graph.n`. -/
theorem layeredRep_lt_nextOff_of_rep_le {G : Graph} {Ps : List RepProj}
    (hPs : ∀ P ∈ Ps, P.IsValid G) {i k : ℕ} (hi : i < Ps.length) (hki : k ≤ i)
    {v y : ℕ} (hrep : layeredRep Ps v = some y) (hk_some : (Ps[k].rep v).isSome) :
    y < layerOffset Ps i + Ps[i].graph.n := by
  obtain ⟨j, hj, x, hxj, hnone, rfl⟩ := layeredRep_eq_some_iff.1 hrep
  have hjk : j ≤ k := by
    by_contra hgt
    have hkj : k < j := by omega
    have h0 := hnone k hkj
    simp [h0] at hk_some
  have hvalid := (hPs Ps[j] (List.getElem_mem hj)).2.2 v x hxj
  have hji : j ≤ i := le_trans hjk hki
  calc layerOffset Ps j + x
      < layerOffset Ps j + Ps[j].graph.n := Nat.add_lt_add_left hvalid.1 _
    _ = layerOffset Ps (j + 1) := (layerOffset_succ hj).symm
    _ ≤ layerOffset Ps (i + 1) := layerOffset_mono (by omega)
    _ = layerOffset Ps i + Ps[i].graph.n := layerOffset_succ hi

/-- No inter-layer edges leave the last layer. -/
theorem layerInterCount_last {G : Graph} {Ps : List RepProj}
    (hPs : ∀ P ∈ Ps, P.IsValid G) {i : ℕ} (hlast : i + 1 = Ps.length) :
    layerInterCount G Ps i = 0 := by
  have hi : i < Ps.length := by omega
  unfold layerInterCount
  rw [List.getElem?_eq_getElem hi]
  dsimp only
  refine Finset.sum_eq_zero fun u' _ => ?_
  rw [List.length_eq_zero_iff, List.filterMap_eq_nil_iff]
  intro e _
  split_ifs with h1
  · cases hrep : layeredRep Ps e.2.1 with
    | none => rfl
    | some y =>
      have hlt : y < layeredN Ps := (layeredRep_valid hPs hrep).1
      have hoff : layerOffset Ps i + Ps[i].graph.n = layeredN Ps := by
        rw [← layerOffset_succ hi, hlast]
        simp [layerOffset, layeredN]
      have hnot : ¬ (layerOffset Ps i + Ps[i].graph.n ≤ y) := by omega
      simp [hnot]
  · rfl

/-- Per-layer bound on `layerInterCount`: if every vertex of `R` has a representative in some layer
`≤ i`, then every inter-layer edge out of layer `i` goes to a vertex outside `R`. -/
theorem layerInterCount_le_leaving {G : Graph} {Ps : List RepProj}
    (hPs : ∀ P ∈ Ps, P.IsValid G) {i : ℕ} (hi : i < Ps.length) {R : Finset ℕ}
    (hR : ∀ v ∈ R, ∃ (k : ℕ) (hk : k < Ps.length), k ≤ i ∧ (Ps[k].rep v).isSome) :
    layerInterCount G Ps i ≤
      ∑ u' ∈ Finset.range Ps[i].graph.n,
        (G.edges.filter fun e => decide (e.1 = Ps[i].proj u' ∧ e.2.1 ∉ R)).length := by
  unfold layerInterCount
  rw [List.getElem?_eq_getElem hi]
  dsimp only
  refine Finset.sum_le_sum fun u' _ => ?_
  refine length_filterMap_le_length_filter G.edges _ _ fun e _ hsome => ?_
  simp only [decide_eq_true_eq]
  split_ifs at hsome with h1
  · cases hrep : layeredRep Ps e.2.1 with
    | none => simp [hrep] at hsome
    | some y =>
      rw [hrep] at hsome
      dsimp only at hsome
      split_ifs at hsome with hle
      · refine ⟨h1, fun hvR => ?_⟩
        obtain ⟨k, _, hki, hk_some⟩ := hR e.2.1 hvR
        have hlt := layeredRep_lt_nextOff_of_rep_le hPs hi hki hrep hk_some
        omega
      · simp at hsome
  · simp at hsome

/-- For a layer `i` whose vertices project into `S ⊆ R` (where `R` has representatives in layers
`≤ i`), the sum of its internal `outDeg` and its outgoing inter-layer edges is at most its `outDeg`
in `G[A]`. -/
theorem layerInterCount_add_outDeg_le {G : Graph} {A S R : Finset ℕ}
    (hSA : S ⊆ A) (hSR : S ⊆ R) {Ps : List RepProj}
    (hPs : ∀ P ∈ Ps, P.IsValid (G.induce A)) {i : ℕ} (hi : i < Ps.length)
    (hproj : Ps[i].ProjIn S)
    (hR : ∀ v ∈ R, ∃ (k : ℕ) (hk : k < Ps.length), k ≤ i ∧ (Ps[k].rep v).isSome) :
    (∑ u' ∈ Finset.range Ps[i].graph.n, (G.induce S).outDeg (Ps[i].proj u')) +
      layerInterCount (G.induce A) Ps i ≤
    ∑ u' ∈ Finset.range Ps[i].graph.n, (G.induce A).outDeg (Ps[i].proj u') := by
  have hinter := layerInterCount_le_leaving hPs hi hR
  calc (∑ u' ∈ Finset.range Ps[i].graph.n, (G.induce S).outDeg (Ps[i].proj u')) +
        layerInterCount (G.induce A) Ps i
      ≤ (∑ u' ∈ Finset.range Ps[i].graph.n, (G.induce S).outDeg (Ps[i].proj u')) +
        ∑ u' ∈ Finset.range Ps[i].graph.n,
          ((G.induce A).edges.filter fun e => decide (e.1 = Ps[i].proj u' ∧ e.2.1 ∉ R)).length :=
        Nat.add_le_add_left hinter _
    _ = ∑ u' ∈ Finset.range Ps[i].graph.n,
        ((G.induce S).outDeg (Ps[i].proj u') +
          ((G.induce A).edges.filter fun e => decide (e.1 = Ps[i].proj u' ∧ e.2.1 ∉ R)).length) := by
        rw [Finset.sum_add_distrib]
    _ ≤ ∑ u' ∈ Finset.range Ps[i].graph.n, (G.induce A).outDeg (Ps[i].proj u') := by
        refine Finset.sum_le_sum fun u' hu' => ?_
        have huS : Ps[i].proj u' ∈ S := hproj u' (Finset.mem_range.1 hu')
        have hle_filter :
            ((G.induce A).edges.filter fun e => decide (e.1 = Ps[i].proj u' ∧ e.2.1 ∉ R)).length ≤
            ((G.induce A).edges.filter fun e => decide (e.1 = Ps[i].proj u' ∧ e.2.1 ∉ S)).length := by
          refine length_filter_le_of_imp (G.induce A).edges _ _ fun e _ h => ?_
          simp only [decide_eq_true_eq] at h ⊢
          exact ⟨h.1, fun hs => h.2 (hSR hs)⟩
        have hsplit := outDeg_induce_split G hSA huS
        omega

/-- Same as `layerInterCount_add_outDeg_le` for total degree `deg`. -/
theorem layerInterCount_add_deg_le {G : Graph} {A S R : Finset ℕ}
    (hSA : S ⊆ A) (hSR : S ⊆ R) {Ps : List RepProj}
    (hPs : ∀ P ∈ Ps, P.IsValid (G.induce A)) {i : ℕ} (hi : i < Ps.length)
    (hproj : Ps[i].ProjIn S)
    (hR : ∀ v ∈ R, ∃ (k : ℕ) (hk : k < Ps.length), k ≤ i ∧ (Ps[k].rep v).isSome) :
    (∑ u' ∈ Finset.range Ps[i].graph.n, (G.induce S).deg (Ps[i].proj u')) +
      layerInterCount (G.induce A) Ps i ≤
    ∑ u' ∈ Finset.range Ps[i].graph.n, (G.induce A).deg (Ps[i].proj u') := by
  have hout := layerInterCount_add_outDeg_le hSA hSR hPs hi hproj hR
  have hin : ∑ u' ∈ Finset.range Ps[i].graph.n, (G.induce S).inDeg (Ps[i].proj u') ≤
      ∑ u' ∈ Finset.range Ps[i].graph.n, (G.induce A).inDeg (Ps[i].proj u') :=
    Finset.sum_le_sum fun u' _ => inDeg_induce_mono G hSA _
  simp only [Graph.deg, Finset.sum_add_distrib] at hout ⊢
  omega

/-- Trivial per-layer bound: every inter-layer edge leaving layer `i` corresponds to an out-edge
in `G[A]` from `Ps[i].proj u'`. -/
theorem layerInterCount_le_sum_outDeg (G : Graph) (Ps : List RepProj) {i : ℕ} (hi : i < Ps.length) :
    layerInterCount G Ps i ≤
      ∑ u' ∈ Finset.range Ps[i].graph.n, G.outDeg (Ps[i].proj u') := by
  unfold layerInterCount
  rw [List.getElem?_eq_getElem hi]
  dsimp only
  refine Finset.sum_le_sum fun u' _ => ?_
  unfold Graph.outDeg
  refine length_filterMap_le_length_filter G.edges _ _ fun e _ hsome => ?_
  simp only [decide_eq_true_eq]
  split_ifs at hsome with h1
  · exact h1
  · simp at hsome

/-- For a compact induced layer `Hmid = compactInduce G Vmid M` at index `i` in `Ps`, if every
inter-layer edge out of layer `i` has target in `W` (for example `W = BinBar`), then
`Hmid.graph.m + layerInterCount (G.induce A) Ps i ≤ (∑ u' < Hmid.n, (G.induce A).outDeg (Hmid.proj u')) + G.degSum W`. -/
theorem midLayer_edges_le_outDeg_add {G : Graph} {A Vmid M W : Finset ℕ}
    (hVA : Vmid ⊆ A) {Ps : List RepProj} {i : ℕ} (hi : i < Ps.length)
    (hPi : Ps[i] = compactInduce G Vmid M)
    (htarget : ∀ u' < Ps[i].graph.n, ∀ e ∈ (G.induce A).edges,
      e.1 = Ps[i].proj u' →
      (match layeredRep Ps e.2.1 with
        | some y => if layerOffset Ps i + Ps[i].graph.n ≤ y then
            some (layerOffset Ps i + u', y, e.2.2) else none
        | none => none).isSome →
      e.2.1 ∈ W) :
    Ps[i].graph.m + layerInterCount (G.induce A) Ps i ≤
      (∑ u' ∈ Finset.range Ps[i].graph.n, (G.induce A).outDeg (Ps[i].proj u')) + G.degSum W := by
  have hinter : layerInterCount (G.induce A) Ps i ≤
      ∑ u' ∈ Finset.range Ps[i].graph.n,
        (((G.induce A).edges.filter fun e => decide (e.1 = Ps[i].proj u' ∧ e.2.1 ∉ Vmid)).length +
         ((G.induce A).edges.filter fun e => decide (e.1 = Ps[i].proj u' ∧ e.2.1 ∈ Vmid ∧ e.2.1 ∈ W)).length) := by
    unfold layerInterCount
    rw [List.getElem?_eq_getElem hi]
    dsimp only
    refine Finset.sum_le_sum fun u' hu' => ?_
    have hu'_lt : u' < Ps[i].graph.n := Finset.mem_range.1 hu'
    have hle1 : ((G.induce A).edges.filterMap fun e =>
          if e.1 = Ps[i].proj u' then
            match layeredRep Ps e.2.1 with
            | some y => if layerOffset Ps i + Ps[i].graph.n ≤ y then
                some (layerOffset Ps i + u', y, e.2.2) else none
            | none => none
          else none).length ≤
        ((G.induce A).edges.filter fun e => decide (e.1 = Ps[i].proj u' ∧ e.2.1 ∈ W)).length := by
      refine length_filterMap_le_length_filter (G.induce A).edges _ _ fun e he hsome => ?_
      simp only [decide_eq_true_eq]
      split_ifs at hsome with h1
      · exact ⟨h1, htarget u' hu'_lt e he h1 hsome⟩
      · simp at hsome
    have hsp := length_filter_split (G.induce A).edges
      (fun e => decide (e.1 = Ps[i].proj u' ∧ e.2.1 ∈ W)) (fun e => decide (e.2.1 ∈ Vmid))
    have hleft : ((G.induce A).edges.filter fun e =>
        decide (e.1 = Ps[i].proj u' ∧ e.2.1 ∈ W) && decide (e.2.1 ∈ Vmid)).length =
        ((G.induce A).edges.filter fun e =>
          decide (e.1 = Ps[i].proj u' ∧ e.2.1 ∈ Vmid ∧ e.2.1 ∈ W)).length := by
      congr 1; refine List.filter_congr fun e _ => ?_
      by_cases h1 : e.1 = Ps[i].proj u' <;> by_cases h2 : e.2.1 ∈ W <;> by_cases h3 : e.2.1 ∈ Vmid <;>
        simp [h1, h2, h3]
    have hright : ((G.induce A).edges.filter fun e =>
        decide (e.1 = Ps[i].proj u' ∧ e.2.1 ∈ W) && !decide (e.2.1 ∈ Vmid)).length ≤
        ((G.induce A).edges.filter fun e =>
          decide (e.1 = Ps[i].proj u' ∧ e.2.1 ∉ Vmid)).length := by
      refine length_filter_le_of_imp (G.induce A).edges _ _ fun e _ h => ?_
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not] at h ⊢
      exact ⟨h.1.1, h.2⟩
    omega
  have hm_eq : Ps[i].graph.m =
      ∑ u' ∈ Finset.range Ps[i].graph.n, (G.induce Vmid).outDeg (Ps[i].proj u') := by
    rw [hPi, compactInduce_m_eq_sum_outDeg, compactInduce_sum_proj]
  have hdouble :
      ∑ u' ∈ Finset.range Ps[i].graph.n,
        ((G.induce A).edges.filter fun e => decide (e.1 = Ps[i].proj u' ∧ e.2.1 ∈ Vmid ∧ e.2.1 ∈ W)).length ≤
      G.degSum W := by
    rw [hPi, compactInduce_sum_proj G Vmid M (fun u =>
      ((G.induce A).edges.filter fun e => decide (e.1 = u ∧ e.2.1 ∈ Vmid ∧ e.2.1 ∈ W)).length)]
    have hswap : ∀ l : List (ℕ × ℕ × ℤ),
        ∑ u ∈ Vmid, (l.filter fun e => decide (e.1 = u ∧ e.2.1 ∈ Vmid ∧ e.2.1 ∈ W)).length ≤
        ∑ w ∈ W, (l.filter fun e => decide (e.2.1 = w)).length := by
      intro l
      induction l with
      | nil => simp
      | cons e rest ih =>
        have hstepL : ∀ u, ((e :: rest).filter fun x => decide (x.1 = u ∧ x.2.1 ∈ Vmid ∧ x.2.1 ∈ W)).length =
            (if e.1 = u ∧ e.2.1 ∈ Vmid ∧ e.2.1 ∈ W then 1 else 0) +
            (rest.filter fun x => decide (x.1 = u ∧ x.2.1 ∈ Vmid ∧ x.2.1 ∈ W)).length := by
          intro u; by_cases h : e.1 = u ∧ e.2.1 ∈ Vmid ∧ e.2.1 ∈ W <;> simp [h, Nat.add_comm]
        have hstepR : ∀ w, ((e :: rest).filter fun x => decide (x.2.1 = w)).length =
            (if e.2.1 = w then 1 else 0) + (rest.filter fun x => decide (x.2.1 = w)).length := by
          intro w; by_cases h : e.2.1 = w <;> simp [h, Nat.add_comm]
        simp_rw [hstepL, hstepR, Finset.sum_add_distrib]
        have hhead : ∑ u ∈ Vmid, (if e.1 = u ∧ e.2.1 ∈ Vmid ∧ e.2.1 ∈ W then 1 else 0) ≤
            ∑ w ∈ W, (if e.2.1 = w then 1 else 0) := by
          by_cases hw : e.2.1 ∈ W
          · have hR1 : ∑ w ∈ W, (if e.2.1 = w then 1 else 0) = 1 := by
              rw [Finset.sum_eq_single e.2.1]
              · simp
              · intro w _ hne; simp [Ne.symm hne]
              · intro hnot; exact absurd hw hnot
            rw [hR1]
            by_cases hu : e.1 ∈ Vmid
            · calc ∑ u ∈ Vmid, (if e.1 = u ∧ e.2.1 ∈ Vmid ∧ e.2.1 ∈ W then 1 else 0)
                  ≤ ∑ u ∈ Vmid, (if e.1 = u then 1 else 0) :=
                    Finset.sum_le_sum fun u _ => by split_ifs <;> omega
                _ = 1 := by
                    rw [Finset.sum_eq_single e.1]
                    · simp
                    · intro u _ hne; simp [Ne.symm hne]
                    · intro hnot; exact absurd hu hnot
            · have hL0 : ∑ u ∈ Vmid, (if e.1 = u ∧ e.2.1 ∈ Vmid ∧ e.2.1 ∈ W then 1 else 0) = 0 :=
                Finset.sum_eq_zero fun u hu' => by
                  have hne : e.1 ≠ u := fun heq => hu (heq ▸ hu')
                  simp [hne]
              omega
          · have hL0 : ∑ u ∈ Vmid, (if e.1 = u ∧ e.2.1 ∈ Vmid ∧ e.2.1 ∈ W then 1 else 0) = 0 :=
              Finset.sum_eq_zero fun u _ => by simp [hw]
            omega
        omega
    calc ∑ u ∈ Vmid, ((G.induce A).edges.filter fun e => decide (e.1 = u ∧ e.2.1 ∈ Vmid ∧ e.2.1 ∈ W)).length
        ≤ ∑ w ∈ W, ((G.induce A).edges.filter fun e => decide (e.2.1 = w)).length := hswap _
      _ = ∑ w ∈ W, (G.induce A).inDeg w := rfl
      _ ≤ ∑ w ∈ W, G.inDeg w := Finset.sum_le_sum fun w _ => inDeg_induce_le G A w
      _ ≤ ∑ w ∈ W, G.deg w := Finset.sum_le_sum fun w _ => Nat.le_add_left _ _
      _ = G.degSum W := rfl
  have hsum_split :
      ∑ u' ∈ Finset.range Ps[i].graph.n,
        ((G.induce Vmid).outDeg (Ps[i].proj u') +
          ((G.induce A).edges.filter fun e => decide (e.1 = Ps[i].proj u' ∧ e.2.1 ∉ Vmid)).length) =
      ∑ u' ∈ Finset.range Ps[i].graph.n, (G.induce A).outDeg (Ps[i].proj u') := by
    refine Finset.sum_congr rfl fun u' hu' => ?_
    have huV : Ps[i].proj u' ∈ Vmid := by
      rw [hPi] at hu' ⊢
      exact compactInduce_projIn G Vmid M u' (Finset.mem_range.1 hu')
    exact outDeg_induce_split G hVA huV
  rw [hm_eq]
  rw [Finset.sum_add_distrib] at hinter hsum_split
  omega

end

end NegSSSP.PathCover
