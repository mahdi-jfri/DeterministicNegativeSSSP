module

public import NegSSSP.Graph.Path
public import Mathlib.Data.Finset.Union
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Vertex degrees and degree sums

This file proves the basic properties of `outDeg`, `inDeg`, `deg`, `degSum` and `m`:

* Handshaking identities in a valid graph: `∑_{v < n} outDeg v = m`, `∑_{v < n} inDeg v = m`,
  and `∑_{v < n} deg v = 2 * m`.
* Set-algebraic properties of `degSum`: monotonicity, additivity over disjoint unions and
  pairwise-disjoint indexed unions, and subadditivity.
* Bounds and identities under `induce`, `reverse`, `adjust` and `posPart`, in particular
  `deg_{G[A]}(v) ≤ deg_G(v)`.
-/

namespace NegSSSP.Graph

public section

/-! ## Handshaking identities -/

private lemma sum_filter_length_eq {α : Type*} (f : α → ℕ) (n : ℕ) :
    ∀ l : List α, (∀ x ∈ l, f x < n) →
      ∑ v ∈ Finset.range n, (l.filter fun x => decide (f x = v)).length = l.length
  | [], _ => by simp
  | x :: rest, hlt => by
    have hx : f x < n := hlt x (List.mem_cons_self ..)
    have hrest : ∀ y ∈ rest, f y < n := fun y hy => hlt y (List.mem_cons_of_mem x hy)
    have hstep : ∀ v, ((x :: rest).filter fun y => decide (f y = v)).length =
        (if f x = v then 1 else 0) + (rest.filter fun y => decide (f y = v)).length := by
      intro v
      by_cases h : f x = v
      · simp [h, Nat.add_comm]
      · simp [h]
    simp_rw [hstep, Finset.sum_add_distrib]
    rw [sum_filter_length_eq f n rest hrest]
    have h1 : ∑ v ∈ Finset.range n, (if f x = v then 1 else 0) = 1 := by
      rw [Finset.sum_eq_single (f x)]
      · simp
      · intro v _ hne
        simp [Ne.symm hne]
      · intro hnot
        exact absurd (Finset.mem_range.2 hx) hnot
    rw [h1]
    simp [Nat.add_comm]

/-- In a valid graph, the sum of out-degrees over all vertices equals `m`. -/
theorem IsValid.sum_outDeg_eq_m {G : Graph} (hG : G.IsValid) :
    ∑ v ∈ Finset.range G.n, G.outDeg v = G.m :=
  sum_filter_length_eq (fun e : ℕ × ℕ × ℤ => e.1) G.n G.edges (fun _ he => hG.fst_lt he)

/-- In a valid graph, the sum of in-degrees over all vertices equals `m`. -/
theorem IsValid.sum_inDeg_eq_m {G : Graph} (hG : G.IsValid) :
    ∑ v ∈ Finset.range G.n, G.inDeg v = G.m :=
  sum_filter_length_eq (fun e : ℕ × ℕ × ℤ => e.2.1) G.n G.edges (fun _ he => hG.snd_lt he)

/-- In a valid graph, the sum of degrees over all vertices equals `2 * m`. -/
theorem IsValid.sum_deg_eq_two_mul_m {G : Graph} (hG : G.IsValid) :
    ∑ v ∈ Finset.range G.n, G.deg v = 2 * G.m := by
  simp only [Graph.deg, Finset.sum_add_distrib, hG.sum_outDeg_eq_m, hG.sum_inDeg_eq_m]
  omega

/-- In a valid graph, `G.degSum (Finset.range G.n) = 2 * G.m`. -/
theorem IsValid.degSum_range {G : Graph} (hG : G.IsValid) :
    G.degSum (Finset.range G.n) = 2 * G.m :=
  hG.sum_deg_eq_two_mul_m

/-- Every vertex has `outDeg v ≤ m`. -/
theorem outDeg_le_m (G : Graph) (v : ℕ) : G.outDeg v ≤ G.m :=
  List.length_filter_le _ _

/-- Every vertex has `inDeg v ≤ m`. -/
theorem inDeg_le_m (G : Graph) (v : ℕ) : G.inDeg v ≤ G.m :=
  List.length_filter_le _ _

/-- Every vertex has `deg v ≤ 2 * m`. -/
theorem deg_le_two_mul_m (G : Graph) (v : ℕ) : G.deg v ≤ 2 * G.m := by
  have h1 := outDeg_le_m G v
  have h2 := inDeg_le_m G v
  unfold Graph.deg
  omega

/-! ## Set-algebraic properties of `degSum` -/

/-- `degSum ∅ = 0`. -/
@[simp]
theorem degSum_empty (G : Graph) : G.degSum ∅ = 0 :=
  Finset.sum_empty

/-- `degSum {v} = deg v`. -/
@[simp]
theorem degSum_singleton (G : Graph) (v : ℕ) : G.degSum {v} = G.deg v :=
  Finset.sum_singleton _ _

/-- `degSum` is monotone in the vertex set. -/
theorem degSum_mono (G : Graph) {A B : Finset ℕ} (h : A ⊆ B) : G.degSum A ≤ G.degSum B :=
  Finset.sum_le_sum_of_subset h

/-- `degSum` is additive over disjoint unions. -/
theorem degSum_union_of_disjoint (G : Graph) {A B : Finset ℕ} (h : Disjoint A B) :
    G.degSum (A ∪ B) = G.degSum A + G.degSum B :=
  Finset.sum_union h

/-- `degSum` is subadditive over arbitrary unions. -/
theorem degSum_union_le (G : Graph) (A B : Finset ℕ) :
    G.degSum (A ∪ B) ≤ G.degSum A + G.degSum B := by
  rw [← Finset.sdiff_union_self_eq_union,
    degSum_union_of_disjoint G disjoint_sdiff_self_left]
  exact Nat.add_le_add_right (degSum_mono G Finset.sdiff_subset) _

/-- `degSum (insert v A) = deg v + degSum A` when `v ∉ A`. -/
theorem degSum_insert_of_notMem (G : Graph) {v : ℕ} {A : Finset ℕ} (hv : v ∉ A) :
    G.degSum (insert v A) = G.deg v + G.degSum A :=
  Finset.sum_insert hv

/-- `degSum (B \ A) + degSum A = degSum B` when `A ⊆ B`. -/
theorem degSum_sdiff_add (G : Graph) {A B : Finset ℕ} (h : A ⊆ B) :
    G.degSum (B \ A) + G.degSum A = G.degSum B :=
  Finset.sum_sdiff h

/-- `degSum` is additive over pairwise-disjoint indexed unions. -/
theorem degSum_biUnion_of_pairwiseDisjoint {ι : Type*} [DecidableEq ι] (G : Graph)
    (s : Finset ι) (f : ι → Finset ℕ) (h : Set.PairwiseDisjoint (s : Set ι) f) :
    G.degSum (s.biUnion f) = ∑ i ∈ s, G.degSum (f i) :=
  Finset.sum_biUnion h

/-- In a valid graph, `G.degSum A ≤ 2 * G.m` for any `A ⊆ Finset.range G.n`. -/
theorem IsValid.degSum_le_two_mul_m {G : Graph} (hG : G.IsValid) {A : Finset ℕ}
    (hA : A ⊆ Finset.range G.n) : G.degSum A ≤ 2 * G.m :=
  (degSum_mono G hA).trans_eq hG.degSum_range

/-! ## Degrees under `induce`, `reverse`, `adjust` and `posPart` -/

private lemma length_filter_filter_le {α : Type*} (l : List α) (p q : α → Bool) :
    ((l.filter p).filter q).length ≤ (l.filter q).length :=
  (List.filter_sublist.filter q).length_le

/-- Out-degree in `G.induce A` is at most out-degree in `G`. -/
theorem outDeg_induce_le (G : Graph) (A : Finset ℕ) (v : ℕ) :
    (G.induce A).outDeg v ≤ G.outDeg v :=
  length_filter_filter_le G.edges _ _

/-- In-degree in `G.induce A` is at most in-degree in `G`. -/
theorem inDeg_induce_le (G : Graph) (A : Finset ℕ) (v : ℕ) :
    (G.induce A).inDeg v ≤ G.inDeg v :=
  length_filter_filter_le G.edges _ _

/-- Degree in `G.induce A` is at most degree in `G`. -/
theorem deg_induce_le (G : Graph) (A : Finset ℕ) (v : ℕ) :
    (G.induce A).deg v ≤ G.deg v :=
  Nat.add_le_add (outDeg_induce_le G A v) (inDeg_induce_le G A v)

/-- Degree sum in `G.induce A` is at most degree sum in `G`. -/
theorem degSum_induce_le (G : Graph) (A B : Finset ℕ) :
    (G.induce A).degSum B ≤ G.degSum B :=
  Finset.sum_le_sum fun v _ => deg_induce_le G A v

private lemma length_filter_le_of_imp {α : Type*} (l : List α) (p q : α → Bool)
    (h : ∀ x ∈ l, p x = true → q x = true) :
    (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    have ih' := ih fun x hx => h x (List.mem_cons_of_mem a hx)
    cases hp : p a
    · simp only [List.filter_cons, hp]
      cases hq : q a <;> simp <;> omega
    · have hq : q a = true := h a (List.mem_cons_self ..) hp
      simp only [List.filter_cons, hp, hq, ↓reduceIte, List.length_cons]
      omega

private lemma length_filter_split {α : Type*} (l : List α) (p q : α → Bool) :
    (l.filter fun x => p x && q x).length + (l.filter fun x => p x && !q x).length =
      (l.filter p).length := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    cases hp : p a <;> cases hq : q a <;> simp [hp, hq] <;> omega

/-- Out-degree in `G[B]` is at most out-degree in `G[A]` when `B ⊆ A`. -/
theorem outDeg_induce_mono (G : Graph) {B A : Finset ℕ} (hBA : B ⊆ A) (v : ℕ) :
    (G.induce B).outDeg v ≤ (G.induce A).outDeg v := by
  unfold Graph.outDeg Graph.induce
  rw [List.filter_filter, List.filter_filter]
  refine length_filter_le_of_imp G.edges _ _ fun e _ h => ?_
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  exact ⟨h.1, hBA h.2.1, hBA h.2.2⟩

/-- In-degree in `G[B]` is at most in-degree in `G[A]` when `B ⊆ A`. -/
theorem inDeg_induce_mono (G : Graph) {B A : Finset ℕ} (hBA : B ⊆ A) (v : ℕ) :
    (G.induce B).inDeg v ≤ (G.induce A).inDeg v := by
  unfold Graph.inDeg Graph.induce
  rw [List.filter_filter, List.filter_filter]
  refine length_filter_le_of_imp G.edges _ _ fun e _ h => ?_
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  exact ⟨h.1, hBA h.2.1, hBA h.2.2⟩

/-- Degree in `G[B]` is at most degree in `G[A]` when `B ⊆ A`. -/
theorem deg_induce_mono (G : Graph) {B A : Finset ℕ} (hBA : B ⊆ A) (v : ℕ) :
    (G.induce B).deg v ≤ (G.induce A).deg v :=
  Nat.add_le_add (outDeg_induce_mono G hBA v) (inDeg_induce_mono G hBA v)

/-- For `u ∈ S ⊆ A`, the edges of `G[A]` leaving `u` split into edges inside `G[S]` and edges
leaving `S`. -/
theorem outDeg_induce_split (G : Graph) {S A : Finset ℕ} (hSA : S ⊆ A) {u : ℕ} (hu : u ∈ S) :
    (G.induce S).outDeg u +
      ((G.induce A).edges.filter fun e => decide (e.1 = u ∧ e.2.1 ∉ S)).length =
    (G.induce A).outDeg u := by
  have h1 : (G.induce S).outDeg u =
      ((G.induce A).edges.filter fun e => decide (e.1 = u) && decide (e.2.1 ∈ S)).length := by
    unfold Graph.outDeg Graph.induce
    rw [List.filter_filter, List.filter_filter]
    congr 1
    refine List.filter_congr fun e _ => ?_
    by_cases he1 : e.1 = u
    · subst he1
      by_cases he2 : e.2.1 ∈ S
      · simp [hu, hSA hu, he2, hSA he2]
      · simp [hu, he2]
    · simp [he1]
  have h2 : ((G.induce A).edges.filter fun e => decide (e.1 = u ∧ e.2.1 ∉ S)).length =
      ((G.induce A).edges.filter fun e => decide (e.1 = u) && !decide (e.2.1 ∈ S)).length :=
    congrArg List.length (List.filter_congr fun e _ => by
      by_cases h1 : e.1 = u <;> by_cases h2 : e.2.1 ∈ S <;> simp [h1, h2])
  rw [h1, h2]
  exact length_filter_split (G.induce A).edges (fun e => decide (e.1 = u)) (fun e => decide (e.2.1 ∈ S))

/-- Vertices outside `A` have out-degree `0` in `G.induce A`. -/
theorem outDeg_induce_eq_zero_of_notMem (G : Graph) {A : Finset ℕ} {v : ℕ} (hv : v ∉ A) :
    (G.induce A).outDeg v = 0 := by
  unfold Graph.outDeg Graph.induce
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro e he
  simp only [List.mem_filter, decide_eq_true_eq] at he
  simp only [decide_eq_true_eq]
  intro h1
  exact hv (h1 ▸ he.2.1)

/-- Vertices outside `A` have in-degree `0` in `G.induce A`. -/
theorem inDeg_induce_eq_zero_of_notMem (G : Graph) {A : Finset ℕ} {v : ℕ} (hv : v ∉ A) :
    (G.induce A).inDeg v = 0 := by
  unfold Graph.inDeg Graph.induce
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro e he
  simp only [List.mem_filter, decide_eq_true_eq] at he
  simp only [decide_eq_true_eq]
  intro h2
  exact hv (h2 ▸ he.2.2)

/-- Vertices outside `A` have degree `0` in `G.induce A`. -/
theorem deg_induce_eq_zero_of_notMem (G : Graph) {A : Finset ℕ} {v : ℕ} (hv : v ∉ A) :
    (G.induce A).deg v = 0 := by
  simp [Graph.deg, outDeg_induce_eq_zero_of_notMem G hv, inDeg_induce_eq_zero_of_notMem G hv]

/-- `G.induce A` has at most as many edges as `G`. -/
theorem m_induce_le (G : Graph) (A : Finset ℕ) : (G.induce A).m ≤ G.m :=
  List.length_filter_le _ _

/-- In a valid graph, `2 * (G.induce A).m = (G.induce A).degSum A` for any `A ⊆ Finset.range G.n`. -/
theorem IsValid.two_mul_m_induce_eq_degSum {G : Graph} (hG : G.IsValid) {A : Finset ℕ}
    (hA : A ⊆ Finset.range G.n) :
    2 * (G.induce A).m = (G.induce A).degSum A := by
  rw [← (hG.induce A).degSum_range]
  unfold Graph.degSum
  have h1 := Finset.sum_sdiff (f := (G.induce A).deg) hA
  have h0 : ∑ v ∈ Finset.range G.n \ A, (G.induce A).deg v = 0 :=
    Finset.sum_eq_zero fun v hv =>
      deg_induce_eq_zero_of_notMem G (Finset.mem_sdiff.1 hv).2
  change ∑ v ∈ Finset.range G.n, (G.induce A).deg v = ∑ v ∈ A, (G.induce A).deg v
  omega

/-- In a valid graph, `2 * (G.induce A).m ≤ G.degSum A` for any `A ⊆ Finset.range G.n`. -/
theorem IsValid.two_mul_m_induce_le_degSum {G : Graph} (hG : G.IsValid) {A : Finset ℕ}
    (hA : A ⊆ Finset.range G.n) :
    2 * (G.induce A).m ≤ G.degSum A := by
  rw [hG.two_mul_m_induce_eq_degSum hA]
  exact degSum_induce_le G A A

/-- Reversing a graph swaps out-degrees and in-degrees. -/
theorem outDeg_reverse (G : Graph) (v : ℕ) : G.reverse.outDeg v = G.inDeg v := by
  simp only [Graph.outDeg, Graph.inDeg, Graph.reverse, List.filter_map, List.length_map]
  rfl

/-- Reversing a graph swaps in-degrees and out-degrees. -/
theorem inDeg_reverse (G : Graph) (v : ℕ) : G.reverse.inDeg v = G.outDeg v := by
  simp only [Graph.outDeg, Graph.inDeg, Graph.reverse, List.filter_map, List.length_map]
  rfl

/-- Reversing a graph preserves total degree. -/
theorem deg_reverse (G : Graph) (v : ℕ) : G.reverse.deg v = G.deg v := by
  simp [Graph.deg, outDeg_reverse, inDeg_reverse, Nat.add_comm]

/-- Reversing a graph preserves `degSum`. -/
theorem degSum_reverse (G : Graph) (A : Finset ℕ) : G.reverse.degSum A = G.degSum A := by
  simp [Graph.degSum, deg_reverse]

/-- Reversing a graph preserves the number of edges. -/
theorem m_reverse (G : Graph) : G.reverse.m = G.m := by
  simp [Graph.m, Graph.reverse]

/-- Potential adjustment preserves out-degrees. -/
theorem outDeg_adjust (G : Graph) (φ : ℕ → ℤ) (v : ℕ) : (G.adjust φ).outDeg v = G.outDeg v := by
  simp only [Graph.outDeg, Graph.adjust, List.filter_map, List.length_map]
  rfl

/-- Potential adjustment preserves in-degrees. -/
theorem inDeg_adjust (G : Graph) (φ : ℕ → ℤ) (v : ℕ) : (G.adjust φ).inDeg v = G.inDeg v := by
  simp only [Graph.inDeg, Graph.adjust, List.filter_map, List.length_map]
  rfl

/-- Potential adjustment preserves degrees. -/
theorem deg_adjust (G : Graph) (φ : ℕ → ℤ) (v : ℕ) : (G.adjust φ).deg v = G.deg v := by
  simp [Graph.deg, outDeg_adjust, inDeg_adjust]

/-- Potential adjustment preserves `degSum`. -/
theorem degSum_adjust (G : Graph) (φ : ℕ → ℤ) (A : Finset ℕ) :
    (G.adjust φ).degSum A = G.degSum A := by
  simp [Graph.degSum, deg_adjust]

/-- Potential adjustment preserves the number of edges. -/
theorem m_adjust (G : Graph) (φ : ℕ → ℤ) : (G.adjust φ).m = G.m := by
  simp [Graph.m, Graph.adjust]

/-- Truncating weights at `0` preserves out-degrees. -/
theorem outDeg_posPart (G : Graph) (v : ℕ) : G.posPart.outDeg v = G.outDeg v := by
  simp only [Graph.outDeg, Graph.posPart, List.filter_map, List.length_map]
  rfl

/-- Truncating weights at `0` preserves in-degrees. -/
theorem inDeg_posPart (G : Graph) (v : ℕ) : G.posPart.inDeg v = G.inDeg v := by
  simp only [Graph.inDeg, Graph.posPart, List.filter_map, List.length_map]
  rfl

/-- Truncating weights at `0` preserves degrees. -/
theorem deg_posPart (G : Graph) (v : ℕ) : G.posPart.deg v = G.deg v := by
  simp [Graph.deg, outDeg_posPart, inDeg_posPart]

/-- Truncating weights at `0` preserves `degSum`. -/
theorem degSum_posPart (G : Graph) (A : Finset ℕ) : G.posPart.degSum A = G.degSum A := by
  simp [Graph.degSum, deg_posPart]

/-- Truncating weights at `0` preserves the number of edges. -/
theorem m_posPart (G : Graph) : G.posPart.m = G.m := by
  simp [Graph.m, Graph.posPart]

end

end NegSSSP.Graph
