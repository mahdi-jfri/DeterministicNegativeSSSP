module

public import NegSSSP.Graph.Dist
import Mathlib.Data.Finset.Card

/-!
# Cycles, negative cycles and finiteness of distances

This file proves the relationship between cycles, simple negative cycles and distances:

* Splitting a closed path at a repeated vertex extracts a simple negative cycle (`IsNegCycle`)
  from any negative cycle (`IsCycle`).
* Shortening a path at repeated vertices produces either a simple path of no greater weight or a
  simple negative cycle contained in the path.
* When no negative cycle is reachable from `s` (in particular, when `G` has no negative cycle),
  every reached vertex has a simple shortest path, so `dist s t` is an integer and not `⊥`, and
  `dist s s = 0`.
* Conversely, `dist s t = ⊥` if and only if some negative cycle is reachable from `s` and reaches
  `t`; and `∃ t, dist s t = ⊥` if and only if some negative cycle is reachable from `s`.
-/

namespace NegSSSP.Graph

public section

/-! ## Basic cycle lemmas -/

/-- Characterization of `IsCycle` via the head vertex. -/
theorem isCycle_iff {G : Graph} {c : List ℕ} :
    G.IsCycle c ↔ ∃ v, c.head? = some v ∧ G.IsPath (c ++ [v]) := by
  constructor
  · rintro ⟨hne, hp⟩
    cases c with
    | nil => exact absurd rfl hne
    | cons v rest => exact ⟨v, rfl, hp⟩
  · rintro ⟨v, hv, hp⟩
    cases c with
    | nil => simp at hv
    | cons u rest =>
      simp only [List.head?_cons, Option.some.injEq] at hv
      subst hv
      exact ⟨List.cons_ne_nil _ _, hp⟩

/-- `cycleWeight c` equals `G.weight (c ++ [v])` where `v` is the head of `c`. -/
theorem cycleWeight_eq {G : Graph} {c : List ℕ} {v : ℕ} (hv : c.head? = some v) :
    G.cycleWeight c = G.weight (c ++ [v]) := by
  cases c with
  | nil => simp at hv
  | cons u rest =>
    simp only [List.head?_cons, Option.some.injEq] at hv
    subst hv
    rfl

/-- Characterization of `IsNegCycle` in terms of `IsCycle`, `Nodup` and `cycleWeight`. -/
theorem isNegCycle_iff {G : Graph} {c : List ℕ} :
    G.IsNegCycle c ↔ G.IsCycle c ∧ c.Nodup ∧ G.cycleWeight c < 0 := by
  constructor
  · rintro ⟨hnd, v, hv, hp, hw⟩
    refine ⟨isCycle_iff.2 ⟨v, hv, hp⟩, hnd, ?_⟩
    rwa [cycleWeight_eq hv]
  · rintro ⟨hc, hnd, hw⟩
    obtain ⟨v, hv, hp⟩ := isCycle_iff.1 hc
    refine ⟨hnd, v, hv, hp, ?_⟩
    rwa [← cycleWeight_eq hv]

/-- Every vertex of a cycle reaches every other vertex of the cycle. -/
theorem IsCycle.reaches {G : Graph} {c : List ℕ} (hc : G.IsCycle c) {u v : ℕ}
    (hu : u ∈ c) (hv : v ∈ c) : G.Reaches u v := by
  obtain ⟨h, hh, hp⟩ := isCycle_iff.1 hc
  have hpft : G.IsPathFromTo h h (c ++ [h]) :=
    ⟨hp, by rw [List.head?_append_of_ne_nil _ hc.1]; exact hh, by simp⟩
  have hreach_to_h : ∀ x ∈ c, G.Reaches x h := by
    intro x hx
    obtain ⟨a, b, rfl⟩ := List.append_of_mem hx
    have heq : (a ++ x :: b) ++ [h] = a ++ [x] ++ (b ++ [h]) := by simp
    rw [heq] at hpft
    exact ⟨x :: (b ++ [h]), (isPathFromTo_split_at hpft).2⟩
  have hreach_from_h : ∀ x ∈ c, G.Reaches h x := by
    intro x hx
    obtain ⟨a, b, rfl⟩ := List.append_of_mem hx
    have heq : (a ++ x :: b) ++ [h] = a ++ [x] ++ (b ++ [h]) := by simp
    rw [heq] at hpft
    exact ⟨a ++ [x], (isPathFromTo_split_at hpft).1⟩
  exact (hreach_to_h u hu).trans (hreach_from_h v hv)

/-- Every vertex of a simple negative cycle reaches every other vertex of the cycle. -/
theorem IsNegCycle.reaches {G : Graph} {c : List ℕ} (hc : G.IsNegCycle c) {u v : ℕ}
    (hu : u ∈ c) (hv : v ∈ c) : G.Reaches u v :=
  (isNegCycle_iff.1 hc).1.reaches hu hv

/-- Every vertex of a cycle is `< G.n`. -/
theorem IsCycle.lt_n {G : Graph} {c : List ℕ} (hc : G.IsCycle c) {v : ℕ} (hv : v ∈ c) :
    v < G.n := by
  obtain ⟨h, _, hp⟩ := isCycle_iff.1 hc
  exact hp.lt_n (List.mem_append_left _ hv)

/-! ## Extracting a simple negative cycle -/

private lemma exists_dup_split {l : List ℕ} (h : ¬ l.Nodup) :
    ∃ a x b d, l = a ++ [x] ++ b ++ [x] ++ d := by
  induction l with
  | nil => exact absurd List.nodup_nil h
  | cons u rest ih =>
    rw [List.nodup_cons] at h
    by_cases hu : u ∈ rest
    · obtain ⟨b, d, rfl⟩ := List.append_of_mem hu
      exact ⟨[], u, b, d, by simp⟩
    · have hrest : ¬ rest.Nodup := fun hr => h ⟨hu, hr⟩
      obtain ⟨a, x, b, d, rfl⟩ := ih hrest
      exact ⟨u :: a, x, b, d, by simp⟩

/-- Every cycle of negative weight contains a simple negative cycle on a subset of its vertices. -/
theorem exists_isNegCycle_of_isCycle {G : Graph} {c : List ℕ}
    (hc : G.IsCycle c) (hw : G.cycleWeight c < 0) :
    ∃ c', G.IsNegCycle c' ∧ ∀ v ∈ c', v ∈ c := by
  suffices ∀ n (c : List ℕ), c.length ≤ n → G.IsCycle c → G.cycleWeight c < 0 →
      ∃ c', G.IsNegCycle c' ∧ ∀ v ∈ c', v ∈ c from this c.length c le_rfl hc hw
  intro n
  induction n with
  | zero =>
    intro c hlen hc _
    have : c = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    exact absurd this hc.1
  | succ n ih =>
    intro c hlen hc hw
    by_cases hnd : c.Nodup
    · exact ⟨c, isNegCycle_iff.2 ⟨hc, hnd, hw⟩, fun _ hv => hv⟩
    · obtain ⟨a, x, b, d, rfl⟩ := exists_dup_split hnd
      obtain ⟨v, hv, hp⟩ := isCycle_iff.1 hc
      -- First sub-cycle: `c₁ = x :: b`
      let c₁ : List ℕ := x :: b
      have hc₁_path : G.IsPath (c₁ ++ [x]) := by
        have hinf : c₁ ++ [x] <:+: (a ++ [x] ++ b ++ [x] ++ d) ++ [v] :=
          ⟨a, d ++ [v], by simp [c₁]⟩
        exact hp.of_infix hinf (by simp [c₁])
      have hc₁ : G.IsCycle c₁ := isCycle_iff.2 ⟨x, rfl, hc₁_path⟩
      -- Second sub-cycle: `c₂ = a ++ [x] ++ d`
      let c₂ : List ℕ := a ++ [x] ++ d
      have hc₂_head : c₂.head? = some v := by
        cases a with
        | nil =>
          simp only [List.nil_append, List.cons_append, List.head?_cons] at hv ⊢
          exact hv
        | cons u a' =>
          simp only [List.cons_append, List.head?_cons] at hv ⊢
          exact hv
      have hc₂_path : G.IsPath (c₂ ++ [v]) := by
        have hpre : G.IsPath (a ++ [x]) :=
          hp.of_prefix ⟨b ++ [x] ++ d ++ [v], by simp⟩ (by simp)
        have hsuf : G.IsPath (x :: (d ++ [v])) :=
          hp.of_suffix ⟨a ++ [x] ++ b, by simp⟩ (List.cons_ne_nil _ _)
        have hjoin := isPath_join hpre hsuf (by simp) rfl
        simpa [c₂] using hjoin
      have hc₂ : G.IsCycle c₂ := isCycle_iff.2 ⟨v, hc₂_head, hc₂_path⟩
      -- Weight splits: `cycleWeight c = cycleWeight c₁ + cycleWeight c₂`
      have hwt : G.cycleWeight (a ++ [x] ++ b ++ [x] ++ d) =
          G.cycleWeight c₁ + G.cycleWeight c₂ := by
        rw [cycleWeight_eq hv, cycleWeight_eq (v := x) rfl, cycleWeight_eq hc₂_head]
        have heq1 : (a ++ [x] ++ b ++ [x] ++ d) ++ [v] =
            a ++ [x] ++ (b ++ [x] ++ (d ++ [v])) := by simp
        have heq2 : x :: (b ++ [x] ++ (d ++ [v])) =
            (x :: b) ++ [x] ++ (d ++ [v]) := by simp
        have heq3 : c₂ ++ [v] = a ++ [x] ++ (d ++ [v]) := by simp [c₂]
        rw [heq1, weight_split_at, heq2, weight_split_at, heq3, weight_split_at]
        simp only [c₁]
        omega
      have hlen1 : c₁.length ≤ n := by simp [c₁] at *; omega
      have hlen2 : c₂.length ≤ n := by simp [c₂] at *; omega
      by_cases hw1 : G.cycleWeight c₁ < 0
      · obtain ⟨c', hc', hsub⟩ := ih c₁ hlen1 hc₁ hw1
        exact ⟨c', hc', fun y hy => by
          have := hsub y hy
          simp only [c₁, List.mem_cons, List.mem_append] at this ⊢
          tauto⟩
      · have hw2 : G.cycleWeight c₂ < 0 := by omega
        obtain ⟨c', hc', hsub⟩ := ih c₂ hlen2 hc₂ hw2
        exact ⟨c', hc', fun y hy => by
          have := hsub y hy
          simp only [c₂, List.mem_append, List.mem_singleton] at this ⊢
          tauto⟩

/-! ## Shortening paths and bounding simple path weights -/

/-- Every path from `s` to `t` either shortens to a simple path from `s` to `t` of no greater
weight (using a subset of its vertices), or contains a simple negative cycle. -/
theorem exists_simple_or_negCycle {G : Graph} {s t : ℕ} {p : List ℕ}
    (hp : G.IsPathFromTo s t p) :
    (∃ q, G.IsPathFromTo s t q ∧ q.Nodup ∧ G.weight q ≤ G.weight p ∧ ∀ v ∈ q, v ∈ p) ∨
      (∃ c, G.IsNegCycle c ∧ ∀ v ∈ c, v ∈ p) := by
  suffices ∀ n (p : List ℕ), p.length ≤ n → G.IsPathFromTo s t p →
      (∃ q, G.IsPathFromTo s t q ∧ q.Nodup ∧ G.weight q ≤ G.weight p ∧ ∀ v ∈ q, v ∈ p) ∨
        (∃ c, G.IsNegCycle c ∧ ∀ v ∈ c, v ∈ p) from this p.length p le_rfl hp
  intro n
  induction n with
  | zero =>
    intro p hlen hp
    have : p = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    exact absurd this hp.1.1
  | succ n ih =>
    intro p hlen hp
    by_cases hnd : p.Nodup
    · exact Or.inl ⟨p, hp, hnd, le_rfl, fun _ hv => hv⟩
    · obtain ⟨a, x, b, d, rfl⟩ := exists_dup_split hnd
      let c : List ℕ := x :: b
      have hc_path : G.IsPath (c ++ [x]) :=
        hp.1.of_infix ⟨a, d, by simp [c]⟩ (by simp [c])
      have hc : G.IsCycle c := isCycle_iff.2 ⟨x, rfl, hc_path⟩
      by_cases hwc : G.cycleWeight c < 0
      · obtain ⟨c', hc', hsub⟩ := exists_isNegCycle_of_isCycle hc hwc
        refine Or.inr ⟨c', hc', fun y hy => ?_⟩
        have := hsub y hy
        simp only [c, List.mem_cons, List.mem_append] at this ⊢
        tauto
      · let p' : List ℕ := a ++ [x] ++ d
        have hpre : G.IsPathFromTo s x (a ++ [x]) := by
          have heq : a ++ [x] ++ b ++ [x] ++ d = a ++ [x] ++ (b ++ [x] ++ d) := by simp
          rw [heq] at hp
          exact (isPathFromTo_split_at hp).1
        have hsuf : G.IsPathFromTo x t (x :: d) := by
          have heq : a ++ [x] ++ b ++ [x] ++ d = (a ++ [x] ++ b) ++ [x] ++ d := by simp
          rw [heq] at hp
          exact (isPathFromTo_split_at hp).2
        have hp' : G.IsPathFromTo s t p' := by
          simpa [p'] using isPathFromTo_join hpre hsuf
        have hwt : G.weight (a ++ [x] ++ b ++ [x] ++ d) = G.weight p' + G.cycleWeight c := by
          rw [cycleWeight_eq (v := x) rfl]
          have heq1 : a ++ [x] ++ b ++ [x] ++ d = a ++ [x] ++ (b ++ [x] ++ d) := by simp
          have heq2 : x :: (b ++ [x] ++ d) = (x :: b) ++ [x] ++ d := by simp
          rw [heq1, weight_split_at, heq2, weight_split_at]
          have heq3 : G.weight p' = G.weight (a ++ [x]) + G.weight (x :: d) :=
            weight_split_at G a d x
          simp only [c]
          omega
        have hlen' : p'.length ≤ n := by simp [p'] at *; omega
        rcases ih p' hlen' hp' with ⟨q, hq, hqnd, hqw, hqsub⟩ | ⟨c', hc', hc'sub⟩
        · refine Or.inl ⟨q, hq, hqnd, by omega, fun y hy => ?_⟩
          have := hqsub y hy
          simp only [p', List.mem_append, List.mem_singleton] at this ⊢
          tauto
        · refine Or.inr ⟨c', hc', fun y hy => ?_⟩
          have := hc'sub y hy
          simp only [p', List.mem_append, List.mem_singleton] at this ⊢
          tauto

/-- A simple path has length at most `G.n`. -/
theorem IsPath.length_le_of_nodup {G : Graph} {p : List ℕ} (hp : G.IsPath p) (hnd : p.Nodup) :
    p.length ≤ G.n := by
  have hsub : p.toFinset ⊆ Finset.range G.n := by
    intro v hv
    rw [Finset.mem_range]
    exact hp.lt_n (List.mem_toFinset.1 hv)
  calc p.length = p.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ (Finset.range G.n).card := Finset.card_le_card hsub
    _ = G.n := Finset.card_range G.n

/-- A simple cycle has length at most `G.n`. -/
theorem IsCycle.length_le_of_nodup {G : Graph} {c : List ℕ} (hc : G.IsCycle c) (hnd : c.Nodup) :
    c.length ≤ G.n := by
  obtain ⟨v, _, hp⟩ := isCycle_iff.1 hc
  exact (isPath_of_append hp hc.1 (List.cons_ne_nil v [])).1.length_le_of_nodup hnd

private lemma foldr_max_le_iff {l : List ℕ} {B : ℕ} :
    l.foldr max 0 ≤ B ↔ ∀ x ∈ l, x ≤ B := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldr_cons, max_le_iff, List.mem_cons, forall_eq_or_imp, ih]

/-- `G.maxWeight ≤ B` if and only if every edge weight of `G` has `natAbs ≤ B`. -/
theorem maxWeight_le_iff {G : Graph} {B : ℕ} :
    G.maxWeight ≤ B ↔ ∀ e ∈ G.edges, e.2.2.natAbs ≤ B := by
  unfold Graph.maxWeight
  rw [foldr_max_le_iff]
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

/-- If every edge weight of `G` has `natAbs ≤ B`, then `G.maxWeight ≤ B`. -/
theorem maxWeight_le {G : Graph} {B : ℕ} (h : ∀ e ∈ G.edges, e.2.2.natAbs ≤ B) :
    G.maxWeight ≤ B :=
  maxWeight_le_iff.2 h

/-- The absolute value of any edge in `G.edges` is at most `G.maxWeight`. -/
theorem natAbs_le_maxWeight {G : Graph} {e : ℕ × ℕ × ℤ} (he : e ∈ G.edges) :
    e.2.2.natAbs ≤ G.maxWeight :=
  maxWeight_le_iff.1 le_rfl e he

/-- The absolute value of every edge weight is at most `G.maxWeight`. -/
theorem natAbs_wt_le_maxWeight (G : Graph) (u v : ℕ) : (G.wt u v).natAbs ≤ G.maxWeight := by
  by_cases hadj : G.Adj u v
  · exact natAbs_le_maxWeight (mem_edges_wt_of_adj hadj)
  · rw [wt_eq_zero_of_not_adj hadj]
    exact Nat.zero_le _

/-- Truncating negative weights to `0` does not increase `maxWeight`. -/
theorem maxWeight_posPart_le (G : Graph) : G.posPart.maxWeight ≤ G.maxWeight := by
  rw [maxWeight_le_iff]
  intro e he
  rcases List.mem_map.1 he with ⟨e₀, he₀, rfl⟩
  have h := natAbs_le_maxWeight he₀
  dsimp only
  omega

/-- Inducing on a vertex set does not increase `maxWeight`. -/
theorem maxWeight_induce_le (G : Graph) (A : Finset ℕ) : (G.induce A).maxWeight ≤ G.maxWeight :=
  maxWeight_le fun _ he => natAbs_le_maxWeight (List.mem_filter.1 he).1

/-- Every list `p` has weight at most `(p.length - 1) * G.maxWeight`. -/
theorem weight_le_length_sub_one_mul_maxWeight (G : Graph) (p : List ℕ) :
    G.weight p ≤ ((p.length - 1 : ℕ) : ℤ) * (G.maxWeight : ℤ) := by
  induction p with
  | nil => simp
  | cons u rest ih =>
    cases rest with
    | nil => simp
    | cons v rest =>
      rw [weight_cons_cons]
      have hwt : G.wt u v ≤ (G.maxWeight : ℤ) := by
        have h := natAbs_wt_le_maxWeight G u v
        omega
      have hlen : (((u :: v :: rest).length - 1 : ℕ) : ℤ) =
          1 + (((v :: rest).length - 1 : ℕ) : ℤ) := by
        simp; omega
      rw [hlen]
      nlinarith

/-- Every simple path of `G` has weight at most `(G.n - 1) * G.maxWeight`. -/
theorem weight_le_of_simple_path {G : Graph} {p : List ℕ}
    (hp : G.IsPath p) (hnd : p.Nodup) :
    G.weight p ≤ ((G.n - 1 : ℕ) : ℤ) * (G.maxWeight : ℤ) := by
  have h1 := weight_le_length_sub_one_mul_maxWeight G p
  have hlen : p.length ≤ G.n := hp.length_le_of_nodup hnd
  have h2 : ((p.length - 1 : ℕ) : ℤ) ≤ ((G.n - 1 : ℕ) : ℤ) := by omega
  have h3 : (0 : ℤ) ≤ (G.maxWeight : ℤ) := Int.natCast_nonneg _
  nlinarith

/-- Every list `p` has weight at most `p.length * G.maxWeight`. -/
theorem weight_le_length_mul_maxWeight (G : Graph) (p : List ℕ) :
    G.weight p ≤ (p.length : ℤ) * (G.maxWeight : ℤ) := by
  induction p with
  | nil => simp
  | cons u rest ih =>
    cases rest with
    | nil =>
      simp only [weight_singleton, List.length_singleton, Nat.cast_one, one_mul]
      exact Int.natCast_nonneg _
    | cons v rest =>
      rw [weight_cons_cons]
      have hwt : G.wt u v ≤ (G.maxWeight : ℤ) := by
        have h := natAbs_wt_le_maxWeight G u v
        omega
      have hlen : ((u :: v :: rest).length : ℤ) = 1 + ((v :: rest).length : ℤ) := by
        simp; omega
      rw [hlen]
      nlinarith

/-- Every list `p` has weight at least `-p.length * G.maxWeight`. -/
theorem weight_ge_neg_length_mul_maxWeight (G : Graph) (p : List ℕ) :
    -(p.length : ℤ) * (G.maxWeight : ℤ) ≤ G.weight p := by
  induction p with
  | nil => simp
  | cons u rest ih =>
    cases rest with
    | nil =>
      simp only [weight_singleton, List.length_singleton, Nat.cast_one, neg_mul, one_mul,
        Left.neg_nonpos_iff]
      exact Int.natCast_nonneg _
    | cons v rest =>
      rw [weight_cons_cons]
      have hwt : -(G.maxWeight : ℤ) ≤ G.wt u v := by
        have h := natAbs_wt_le_maxWeight G u v
        omega
      have hlen : ((u :: v :: rest).length : ℤ) = 1 + ((v :: rest).length : ℤ) := by
        simp; omega
      rw [hlen]
      nlinarith

/-- Every simple path of `G` has weight at least `-G.n * G.maxWeight`. -/
theorem weight_ge_neg_n_mul_maxWeight {G : Graph} {p : List ℕ}
    (hp : G.IsPath p) (hnd : p.Nodup) :
    -(G.n : ℤ) * (G.maxWeight : ℤ) ≤ G.weight p := by
  have h1 := weight_ge_neg_length_mul_maxWeight G p
  have h2 : (p.length : ℤ) ≤ (G.n : ℤ) := by exact_mod_cast hp.length_le_of_nodup hnd
  have h3 : (0 : ℤ) ≤ (G.maxWeight : ℤ) := Int.natCast_nonneg _
  nlinarith

/-! ## Existence of simple shortest paths and characterization of `dist = ⊥` -/

/-- If `s` reaches `t` and no simple negative cycle is reachable from `s` and able to reach `t`,
then `dist s t` is achieved by a simple path from `s` to `t`. -/
theorem exists_simple_shortest_of_no_negCycle_between {G : Graph} {s t : ℕ}
    (hreach : G.Reaches s t)
    (hno : ∀ c, G.IsNegCycle c → ∀ v ∈ c, ¬ (G.Reaches s v ∧ G.Reaches v t)) :
    ∃ p, G.IsPathFromTo s t p ∧ p.Nodup ∧ ((G.weight p : ℝ) : EReal) = G.dist s t := by
  -- Every path from `s` to `t` shortens to a simple path of no greater weight.
  have hshorten : ∀ p, G.IsPathFromTo s t p →
      ∃ q, G.IsPathFromTo s t q ∧ q.Nodup ∧ G.weight q ≤ G.weight p := by
    intro p hp
    rcases exists_simple_or_negCycle hp with ⟨q, hq, hqnd, hqw, -⟩ | ⟨c, hc, hsub⟩
    · exact ⟨q, hq, hqnd, hqw⟩
    · exfalso
      obtain ⟨v, hv, -⟩ := (isNegCycle_iff.1 hc).1 |> isCycle_iff.1
      have hv_in_c : v ∈ c := List.mem_of_head? hv
      have hv_in_p : v ∈ p := hsub v hv_in_c
      obtain ⟨a, b, rfl⟩ := List.append_of_mem hv_in_p
      have heq : a ++ v :: b = a ++ [v] ++ b := by simp
      rw [heq] at hp
      have ⟨h1, h2⟩ := isPathFromTo_split_at hp
      exact hno c hc v hv_in_c ⟨⟨a ++ [v], h1⟩, ⟨v :: b, h2⟩⟩
  let B : ℤ := (G.n : ℤ) * (G.maxWeight : ℤ)
  have hex : ∃ k : ℕ, ∃ q, G.IsPathFromTo s t q ∧ q.Nodup ∧ G.weight q + B = (k : ℤ) := by
    obtain ⟨p, hp⟩ := hreach
    obtain ⟨q, hq, hqnd, -⟩ := hshorten p hp
    have hge : -B ≤ G.weight q := by
      simpa only [B, neg_mul] using weight_ge_neg_n_mul_maxWeight hq.1 hqnd
    exact ⟨(G.weight q + B).toNat, q, hq, hqnd, by omega⟩
  classical
  let k₀ := Nat.find hex
  obtain ⟨p₀, hp₀, hp₀nd, hp₀w⟩ := Nat.find_spec hex
  refine ⟨p₀, hp₀, hp₀nd, le_antisymm ?_ (dist_le_weight hp₀)⟩
  refine le_dist_iff.2 fun p hp => ?_
  obtain ⟨q, hq, hqnd, hqw⟩ := hshorten p hp
  have hge : -B ≤ G.weight q := by
    simpa only [B, neg_mul] using weight_ge_neg_n_mul_maxWeight hq.1 hqnd
  have hk' : k₀ ≤ (G.weight q + B).toNat :=
    Nat.find_min' hex ⟨q, hq, hqnd, by omega⟩
  have hle : G.weight p₀ ≤ G.weight p := by
    change G.weight p₀ + B = (k₀ : ℤ) at hp₀w
    omega
  exact_mod_cast hle

/-- If `G` has no negative cycle and `s` reaches `t`, then `dist s t` is achieved by a simple
path. -/
theorem exists_simple_shortest_of_no_negCycle {G : Graph} {s t : ℕ}
    (hno : ∀ c, ¬ G.IsNegCycle c) (hreach : G.Reaches s t) :
    ∃ p, G.IsPathFromTo s t p ∧ p.Nodup ∧ ((G.weight p : ℝ) : EReal) = G.dist s t :=
  exists_simple_shortest_of_no_negCycle_between hreach (fun c hc => absurd hc (hno c))

/-- If `G` has no negative cycle and `s` reaches `t`, then `dist s t` is an integer. -/
theorem exists_int_dist_of_no_negCycle {G : Graph} {s t : ℕ}
    (hno : ∀ c, ¬ G.IsNegCycle c) (hreach : G.Reaches s t) :
    ∃ z : ℤ, G.dist s t = ((z : ℝ) : EReal) := by
  obtain ⟨p, -, -, hp⟩ := exists_simple_shortest_of_no_negCycle hno hreach
  exact ⟨G.weight p, hp.symm⟩

/-- Any finite distance in a graph without negative cycles has absolute value at most
`G.n * G.maxWeight`. -/
theorem dist_natAbs_le_of_no_negCycle {G : Graph} (hno : ∀ c, ¬ G.IsNegCycle c)
    {s v : ℕ} {z : ℤ} (hz : G.dist s v = ((z : ℝ) : EReal)) :
    z.natAbs ≤ G.n * G.maxWeight := by
  have hr : G.Reaches s v := dist_ne_top_iff.mp (by rw [hz]; exact EReal.coe_ne_top _)
  obtain ⟨p, hp_ft, hnd, hp_dist⟩ := exists_simple_shortest_of_no_negCycle hno hr
  have hlen : p.length ≤ G.n := hp_ft.1.length_le_of_nodup hnd
  have hzeq : G.weight p = z := by
    have hcoe : ((G.weight p : ℝ) : EReal) = ((z : ℝ) : EReal) := hp_dist.trans hz
    have hreal : (G.weight p : ℝ) = (z : ℝ) := EReal.coe_eq_coe_iff.mp hcoe
    exact_mod_cast hreal
  have hhi : G.weight p ≤ (G.n : ℤ) * (G.maxWeight : ℤ) :=
    le_trans (weight_le_length_mul_maxWeight G p)
      (mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hlen) (Int.natCast_nonneg _))
  have hlo : -((G.n : ℤ) * (G.maxWeight : ℤ)) ≤ G.weight p := by
    have h1 := weight_ge_neg_n_mul_maxWeight hp_ft.1 hnd
    rwa [neg_mul] at h1
  rw [hzeq] at hhi hlo
  have habs_z : (z.natAbs : ℤ) ≤ ((G.n * G.maxWeight : ℕ) : ℤ) := by
    rw [Int.natCast_natAbs, Nat.cast_mul]
    exact abs_le.mpr ⟨hlo, hhi⟩
  exact Int.ofNat_le.mp habs_z

/-- If `G` has no negative cycle, then `dist s t ≠ ⊥` for all `s, t`. -/
theorem dist_ne_bot_of_no_negCycle {G : Graph} (hno : ∀ c, ¬ G.IsNegCycle c) (s t : ℕ) :
    G.dist s t ≠ ⊥ := by
  by_cases hreach : G.Reaches s t
  · obtain ⟨z, hz⟩ := exists_int_dist_of_no_negCycle hno hreach
    rw [hz]
    exact EReal.coe_ne_bot _
  · rw [dist_eq_top_iff.2 hreach]
    exact top_ne_bot

/-- If `G` has no negative cycle, the triangle inequality holds unconditionally. -/
theorem dist_triangle_of_no_negCycle {G : Graph} (hno : ∀ c, ¬ G.IsNegCycle c) (s u v : ℕ) :
    G.dist s v ≤ G.dist s u + G.dist u v :=
  dist_triangle_of_ne_bot (dist_ne_bot_of_no_negCycle hno s u) (dist_ne_bot_of_no_negCycle hno u v)

/-- If no simple negative cycle is reachable from `s` and able to reach `s`, then `dist s s = 0`
for every vertex `s < G.n`. -/
theorem dist_self_eq_zero_of_no_negCycle_between {G : Graph} {s : ℕ} (hs : s < G.n)
    (hno : ∀ c, G.IsNegCycle c → ∀ v ∈ c, ¬ (G.Reaches s v ∧ G.Reaches v s)) :
    G.dist s s = 0 := by
  obtain ⟨p, hp, hnd, hpw⟩ := exists_simple_shortest_of_no_negCycle_between (reaches_refl hs) hno
  cases p with
  | nil => exact absurd rfl hp.1.1
  | cons a rest =>
    have ha : a = s := Option.some.inj hp.2.1
    subst ha
    cases rest with
    | nil => simpa using hpw.symm
    | cons b rest =>
      have hs_mem : a ∈ b :: rest := by
        have hlast := hp.2.2
        simp only [List.getLast?_cons_cons] at hlast
        exact List.mem_of_getLast? hlast
      exact absurd hs_mem (List.nodup_cons.1 hnd).1

/-- If `G` has no negative cycle, then `dist s s = 0` for every vertex `s < G.n`. -/
theorem dist_self_eq_zero_of_no_negCycle {G : Graph} (hno : ∀ c, ¬ G.IsNegCycle c)
    {s : ℕ} (hs : s < G.n) : G.dist s s = 0 :=
  dist_self_eq_zero_of_no_negCycle_between hs (fun c hc => absurd hc (hno c))

/-- A graph with nonnegative edge weights has no negative cycle. -/
theorem no_negCycle_of_isNonneg {G : Graph} (hG : G.IsNonneg) (c : List ℕ) :
    ¬ G.IsNegCycle c := by
  intro hc
  have hw := (isNegCycle_iff.1 hc).2.2
  have hge := weight_nonneg_of_isNonneg hG (c ++ c.take 1)
  exact not_lt.2 hge hw

/-! ## Repeating a negative cycle gives `dist = ⊥` -/

private lemma exists_cycle_repeat_path {G : Graph} {c : List ℕ} {v : ℕ}
    (hv : c.head? = some v) (hp : G.IsPath (c ++ [v])) (k : ℕ) :
    ∃ p, G.IsPathFromTo v v p ∧ G.weight p = (k : ℤ) * G.cycleWeight c := by
  have hc_ne : c ≠ [] := by intro h; simp [h] at hv
  have hstep : G.IsPathFromTo v v (c ++ [v]) :=
    ⟨hp, by rw [List.head?_append_of_ne_nil _ hc_ne]; exact hv, by simp⟩
  have hv_lt : v < G.n := hstep.head_lt
  induction k with
  | zero => exact ⟨[v], isPathFromTo_singleton hv_lt, by simp⟩
  | succ k ih =>
    obtain ⟨p, hp_k, hw_k⟩ := ih
    refine ⟨(c ++ [v]) ++ p.tail, isPathFromTo_join hstep hp_k, ?_⟩
    rw [weight_join hstep.2.2 hp_k.2.1, ← cycleWeight_eq hv, hw_k]
    push_cast
    ring

/-- If `c` is a cycle of negative weight containing `v`, then `dist v v = ⊥`. -/
theorem dist_self_eq_bot_of_isCycle {G : Graph} {c : List ℕ} {v : ℕ}
    (hc : G.IsCycle c) (hw : G.cycleWeight c < 0) (hv : v ∈ c) : G.dist v v = ⊥ := by
  obtain ⟨h, hh, hp⟩ := isCycle_iff.1 hc
  have hhh : G.dist h h = ⊥ := by
    refine (EReal.eq_bot_iff_forall_lt _).2 fun y => ?_
    obtain ⟨k, hk⟩ := exists_nat_gt (-y)
    obtain ⟨p, hp_k, hw_k⟩ := exists_cycle_repeat_path hh hp k
    refine lt_of_le_of_lt (dist_le_weight hp_k) ?_
    rw [hw_k, EReal.coe_lt_coe_iff]
    have hc_le : (G.cycleWeight c : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hw
    push_cast
    nlinarith
  have hv_to_h : G.Reaches v h := hc.reaches hv (List.mem_of_head? hh)
  have hh_to_v : G.Reaches h v := hc.reaches (List.mem_of_head? hh) hv
  exact dist_eq_bot_of_left (dist_eq_bot_of_right hv_to_h hhh) hh_to_v

/-- If a negative cycle `c` contains a vertex `v` with `s` reaching `v` and `v` reaching `t`, then
`dist s t = ⊥`. -/
theorem dist_eq_bot_of_isCycle {G : Graph} {c : List ℕ} {s v t : ℕ}
    (hc : G.IsCycle c) (hw : G.cycleWeight c < 0) (hv : v ∈ c)
    (hsv : G.Reaches s v) (hvt : G.Reaches v t) : G.dist s t = ⊥ :=
  dist_eq_bot_of_left (dist_eq_bot_of_right hsv (dist_self_eq_bot_of_isCycle hc hw hv)) hvt

/-- If a simple negative cycle `c` contains `v` with `s` reaching `v` and `v` reaching `t`, then
`dist s t = ⊥`. -/
theorem dist_eq_bot_of_negCycle {G : Graph} {c : List ℕ} {s v t : ℕ}
    (hc : G.IsNegCycle c) (hv : v ∈ c)
    (hsv : G.Reaches s v) (hvt : G.Reaches v t) : G.dist s t = ⊥ :=
  dist_eq_bot_of_isCycle (isNegCycle_iff.1 hc).1 (isNegCycle_iff.1 hc).2.2 hv hsv hvt

/-- If a simple negative cycle `c` contains a vertex `v` reached from `s`, then `dist s v = ⊥`. -/
theorem dist_eq_bot_of_reachable_negCycle {G : Graph} {c : List ℕ} {s v : ℕ}
    (hc : G.IsNegCycle c) (hv : v ∈ c) (hsv : G.Reaches s v) : G.dist s v = ⊥ :=
  dist_eq_bot_of_negCycle hc hv hsv (reaches_refl hsv.right_lt)

/-- Exact characterization of `dist s t = ⊥`: some simple negative cycle is reachable from `s` and
reaches `t`. -/
theorem dist_eq_bot_iff {G : Graph} {s t : ℕ} :
    G.dist s t = ⊥ ↔ ∃ c, G.IsNegCycle c ∧ ∃ v ∈ c, G.Reaches s v ∧ G.Reaches v t := by
  constructor
  · intro hbot
    by_contra hno
    push Not at hno
    have hreach : G.Reaches s t := dist_ne_top_iff.1 (by rw [hbot]; exact bot_ne_top)
    obtain ⟨p, -, -, hpw⟩ := exists_simple_shortest_of_no_negCycle_between hreach
      (fun c hc v hv ⟨hsv, hvt⟩ => hno c hc v hv hsv hvt)
    rw [hbot] at hpw
    exact EReal.coe_ne_bot _ hpw
  · rintro ⟨c, hc, v, hv, hsv, hvt⟩
    exact dist_eq_bot_of_negCycle hc hv hsv hvt

/-- Some vertex `t` has `dist s t = ⊥` if and only if some simple negative cycle is reachable from
`s`. -/
theorem exists_dist_eq_bot_iff {G : Graph} {s : ℕ} :
    (∃ t, G.dist s t = ⊥) ↔ ∃ c, G.IsNegCycle c ∧ ∃ v ∈ c, G.Reaches s v := by
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨c, hc, v, hv, hsv, -⟩ := dist_eq_bot_iff.1 ht
    exact ⟨c, hc, v, hv, hsv⟩
  · rintro ⟨c, hc, v, hv, hsv⟩
    exact ⟨v, dist_eq_bot_of_reachable_negCycle hc hv hsv⟩

/-- If no simple negative cycle is reachable from `s`, then for every vertex `t` reached from `s`,
`dist s t` is an integer (and in particular not `⊥`). -/
theorem exists_int_dist_of_no_reachable_negCycle {G : Graph} {s t : ℕ}
    (hno : ∀ c, G.IsNegCycle c → ∀ v ∈ c, ¬ G.Reaches s v) (hreach : G.Reaches s t) :
    ∃ z : ℤ, G.dist s t = ((z : ℝ) : EReal) := by
  obtain ⟨p, -, -, hpw⟩ := exists_simple_shortest_of_no_negCycle_between hreach
    (fun c hc v hv ⟨hsv, _⟩ => hno c hc v hv hsv)
  exact ⟨G.weight p, hpw.symm⟩

end

end NegSSSP.Graph
