module

public import NegSSSP.Graph.Defs

/-!
# Paths and edge weights

This file proves the basic facts about edges, weights, paths and the graph transformations
(`reverse`, `adjust`, `posPart`, `induce`) on `NegSSSP.Graph`:

* Validity of edges and uniqueness of edge weights (`IsValid.wt_eq_of_mem`).
* Constructing and splitting paths: singletons, pairs, `cons`, concatenation (`++`), joining at a
  shared vertex (`p₁ ++ p₂.tail`), prefixes, suffixes and infixes, with the corresponding weight
  identities.
* Preservation of validity, adjacency, edge weights, paths and path weights under `reverse`,
  `adjust`, `posPart` and `induce`.
-/

namespace NegSSSP.Graph

public section

/-! ## Edges, adjacency and weights -/

/-- In a valid graph, the tail of every edge is a vertex. -/
theorem IsValid.fst_lt {G : Graph} (hG : G.IsValid) {e : ℕ × ℕ × ℤ} (he : e ∈ G.edges) :
    e.1 < G.n :=
  (hG.1 e he).1

/-- In a valid graph, the head of every edge is a vertex. -/
theorem IsValid.snd_lt {G : Graph} (hG : G.IsValid) {e : ℕ × ℕ × ℤ} (he : e ∈ G.edges) :
    e.2.1 < G.n :=
  (hG.1 e he).2

/-- In a valid graph, adjacent vertices are both `< G.n`. -/
theorem IsValid.adj_lt {G : Graph} (hG : G.IsValid) {u v : ℕ} (h : G.Adj u v) :
    u < G.n ∧ v < G.n := by
  obtain ⟨c, hc⟩ := h
  exact hG.1 (u, v, c) hc

/-- In a valid graph, two edges with the same tail and head have the same weight. -/
theorem IsValid.eq_of_mem_edges {G : Graph} (hG : G.IsValid) {u v : ℕ} {c₁ c₂ : ℤ}
    (h₁ : (u, v, c₁) ∈ G.edges) (h₂ : (u, v, c₂) ∈ G.edges) : c₁ = c₂ := by
  have hnd : (G.edges.map fun e => (e.1, e.2.1)).Nodup := hG.2
  have hinj := (List.nodup_map_iff_inj_on (hnd.of_map)).1 hnd
  have heq := hinj (u, v, c₁) h₁ (u, v, c₂) h₂ rfl
  exact (Prod.mk.inj (Prod.mk.inj heq).2).2

/-- In a valid graph, an edge `(u, v, c) ∈ G.edges` has weight `G.wt u v = c`. -/
theorem IsValid.wt_eq_of_mem {G : Graph} (hG : G.IsValid) {u v : ℕ} {c : ℤ}
    (h : (u, v, c) ∈ G.edges) : G.wt u v = c := by
  unfold Graph.wt
  cases hfind : G.edges.find? (fun e => decide (e.1 = u ∧ e.2.1 = v)) with
  | none =>
    have hnone := List.find?_eq_none.1 hfind (u, v, c) h
    simp at hnone
  | some e =>
    have hmem := List.mem_of_find?_eq_some hfind
    have hpred := List.find?_some hfind
    simp only [decide_eq_true_eq] at hpred
    rcases e with ⟨u', v', c'⟩
    simp only at hpred
    rcases hpred with ⟨rfl, rfl⟩
    simp only [Option.map_some, Option.getD_some]
    exact hG.eq_of_mem_edges hmem h

/-- In a valid graph, `G.Adj u v` implies `(u, v, G.wt u v) ∈ G.edges`. -/
theorem IsValid.mem_edges_of_adj {G : Graph} (hG : G.IsValid) {u v : ℕ} (h : G.Adj u v) :
    (u, v, G.wt u v) ∈ G.edges := by
  obtain ⟨c, hc⟩ := h
  rwa [hG.wt_eq_of_mem hc]

/-- If `(u, v)` is an edge of `G`, then `(u, v, G.wt u v) ∈ G.edges` (even without `IsValid`). -/
theorem mem_edges_wt_of_adj {G : Graph} {u v : ℕ} (h : G.Adj u v) :
    (u, v, G.wt u v) ∈ G.edges := by
  obtain ⟨c, hc⟩ := h
  unfold Graph.wt
  cases hfind : G.edges.find? (fun e => decide (e.1 = u ∧ e.2.1 = v)) with
  | none =>
    have hnone := List.find?_eq_none.1 hfind (u, v, c) hc
    simp at hnone
  | some e =>
    have hmem := List.mem_of_find?_eq_some hfind
    have hpred := List.find?_some hfind
    simp only [decide_eq_true_eq] at hpred
    rcases e with ⟨u', v', c'⟩
    simp only at hpred
    rcases hpred with ⟨rfl, rfl⟩
    simpa using hmem

/-- If `(u, v)` is not an edge of `G`, then `G.wt u v = 0`. -/
theorem wt_eq_zero_of_not_adj {G : Graph} {u v : ℕ} (h : ¬ G.Adj u v) : G.wt u v = 0 := by
  unfold Graph.wt
  have hnone : G.edges.find? (fun e => decide (e.1 = u ∧ e.2.1 = v)) = none := by
    rw [List.find?_eq_none]
    intro e he
    simp only [decide_eq_true_eq, not_and]
    intro h1 h2
    exact h ⟨e.2.2, by rcases e with ⟨a, b, c⟩; simp only at h1 h2; subst h1; subst h2; exact he⟩
  rw [hnone]
  rfl

/-- In a graph with nonnegative edge weights, `0 ≤ G.wt u v` for all `u, v`. -/
theorem wt_nonneg_of_isNonneg {G : Graph} (hG : G.IsNonneg) (u v : ℕ) : 0 ≤ G.wt u v := by
  by_cases hadj : G.Adj u v
  · exact hG (u, v, G.wt u v) (mem_edges_wt_of_adj hadj)
  · rw [wt_eq_zero_of_not_adj hadj]

/-! ## Basic path and weight lemmas -/

/-- The empty list has weight `0`. -/
@[simp]
theorem weight_nil (G : Graph) : G.weight [] = 0 := rfl

/-- A single-vertex list has weight `0`. -/
@[simp]
theorem weight_singleton (G : Graph) (v : ℕ) : G.weight [v] = 0 := rfl

/-- Unfolding `weight` on a list of at least two vertices. -/
@[simp]
theorem weight_cons_cons (G : Graph) (u v : ℕ) (p : List ℕ) :
    G.weight (u :: v :: p) = G.wt u v + G.weight (v :: p) := by
  simp [Graph.weight]

/-- The weight of a two-vertex list `[u, v]` is `G.wt u v`. -/
theorem weight_pair (G : Graph) (u v : ℕ) : G.weight [u, v] = G.wt u v := by
  simp

/-- A single vertex `v < G.n` forms a path `[v]`. -/
theorem isPath_singleton {G : Graph} {v : ℕ} (hv : v < G.n) : G.IsPath [v] :=
  ⟨List.cons_ne_nil _ _, by simpa using hv, List.isChain_singleton _⟩

/-- A single vertex `v < G.n` forms a path from `v` to `v`. -/
theorem isPathFromTo_singleton {G : Graph} {v : ℕ} (hv : v < G.n) :
    G.IsPathFromTo v v [v] :=
  ⟨isPath_singleton hv, rfl, rfl⟩

/-- Two vertices `u, v < G.n` with `G.Adj u v` form a path `[u, v]`. -/
theorem isPath_pair {G : Graph} {u v : ℕ} (hu : u < G.n) (hv : v < G.n) (h : G.Adj u v) :
    G.IsPath [u, v] :=
  ⟨List.cons_ne_nil _ _, by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> assumption,
    List.isChain_pair.2 h⟩

/-- Two vertices `u, v < G.n` with `G.Adj u v` form a path from `u` to `v`. -/
theorem isPathFromTo_pair {G : Graph} {u v : ℕ} (hu : u < G.n) (hv : v < G.n) (h : G.Adj u v) :
    G.IsPathFromTo u v [u, v] :=
  ⟨isPath_pair hu hv h, rfl, rfl⟩

/-- In a valid graph, an edge `(u, v)` forms a path `[u, v]` from `u` to `v`. -/
theorem IsValid.isPathFromTo_pair {G : Graph} (hG : G.IsValid) {u v : ℕ} (h : G.Adj u v) :
    G.IsPathFromTo u v [u, v] :=
  Graph.isPathFromTo_pair (hG.adj_lt h).1 (hG.adj_lt h).2 h

/-- Unfolding `IsPath` on `u :: v :: p`. -/
theorem isPath_cons_cons {G : Graph} {u v : ℕ} {p : List ℕ} :
    G.IsPath (u :: v :: p) ↔ u < G.n ∧ G.Adj u v ∧ G.IsPath (v :: p) := by
  simp only [Graph.IsPath, ne_eq, List.cons_ne_nil, not_false_eq_true, true_and,
    List.forall_mem_cons, List.isChain_cons_cons]
  tauto

/-- Every path is nonempty. -/
theorem IsPath.ne_nil {G : Graph} {p : List ℕ} (hp : G.IsPath p) : p ≠ [] := hp.1

/-- Every vertex of a path is `< G.n`. -/
theorem IsPath.lt_n {G : Graph} {p : List ℕ} (hp : G.IsPath p) {v : ℕ} (hv : v ∈ p) : v < G.n :=
  hp.2.1 v hv

/-- Consecutive vertices of a path are adjacent. -/
theorem IsPath.adj_getElem {G : Graph} {p : List ℕ} (hp : G.IsPath p) {i : ℕ}
    (hi : i + 1 < p.length) : G.Adj p[i] p[i + 1] :=
  List.isChain_iff_getElem.1 hp.2.2 i hi

/-- The start of a path from `s` to `t` belongs to the path. -/
theorem IsPathFromTo.head_mem {G : Graph} {s t : ℕ} {p : List ℕ} (hp : G.IsPathFromTo s t p) :
    s ∈ p :=
  List.mem_of_head? hp.2.1

/-- The end of a path from `s` to `t` belongs to the path. -/
theorem IsPathFromTo.last_mem {G : Graph} {s t : ℕ} {p : List ℕ} (hp : G.IsPathFromTo s t p) :
    t ∈ p :=
  List.mem_of_getLast? hp.2.2

/-- The start of a path from `s` to `t` is `< G.n`. -/
theorem IsPathFromTo.head_lt {G : Graph} {s t : ℕ} {p : List ℕ} (hp : G.IsPathFromTo s t p) :
    s < G.n :=
  hp.1.lt_n hp.head_mem

/-- The end of a path from `s` to `t` is `< G.n`. -/
theorem IsPathFromTo.last_lt {G : Graph} {s t : ℕ} {p : List ℕ} (hp : G.IsPathFromTo s t p) :
    t < G.n :=
  hp.1.lt_n hp.last_mem

/-- If `G` has nonnegative weights, every list has nonnegative weight. -/
theorem weight_nonneg_of_isNonneg {G : Graph} (hG : G.IsNonneg) (p : List ℕ) :
    0 ≤ G.weight p := by
  induction p with
  | nil => simp
  | cons u p ih =>
    cases p with
    | nil => simp
    | cons v p =>
      rw [weight_cons_cons]
      exact add_nonneg (wt_nonneg_of_isNonneg hG u v) ih

/-- In a nonnegative graph, the weight of any consecutive pair on a list is at most the weight of
the list. -/
theorem wt_le_weight_of_isNonneg {G : Graph} (hnn : G.IsNonneg)
    {p : List ℕ} {e : ℕ × ℕ} (he : e ∈ p.zip p.tail) :
    G.wt e.1 e.2 ≤ G.weight p := by
  rcases p with _ | ⟨a, rest⟩
  · simp at he
  · induction rest generalizing a with
    | nil => simp at he
    | cons b r ih =>
      have hab_nn : 0 ≤ G.wt a b := wt_nonneg_of_isNonneg hnn a b
      have hsub_nn : 0 ≤ G.weight (b :: r) := weight_nonneg_of_isNonneg hnn (b :: r)
      rw [weight_cons_cons]
      simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons] at he
      rcases he with rfl | he'
      · dsimp only; omega
      · have hih := ih b he'
        omega

/-- A singleton path has zero negative edges. -/
@[simp] theorem negCount_singleton (G : Graph) (a : ℕ) : G.negCount [a] = 0 := by
  simp [Graph.negCount]

/-- Unfolding `negCount` on a path of length at least `2`. -/
theorem negCount_cons_cons (G : Graph) (a b : ℕ) (rest : List ℕ) :
    G.negCount (a :: b :: rest) =
      (if G.wt a b < 0 then 1 else 0) + G.negCount (b :: rest) := by
  unfold Graph.negCount
  simp only [List.tail_cons, List.zip_cons_cons, List.filter_cons]
  by_cases h : G.wt a b < 0
  · simp [h]; omega
  · simp [h]

/-- Every list `p` has at most `p.length - 1` negative edges. -/
theorem negCount_le_length_sub_one (G : Graph) (p : List ℕ) : G.negCount p ≤ p.length - 1 := by
  have h1 : G.negCount p ≤ (p.zip p.tail).length := List.length_filter_le _ _
  simp only [List.length_zip, List.length_tail] at h1
  omega

/-! ## Concatenation, joining and splitting paths -/

/-- Concatenation `p₁ ++ p₂` is a path when both are paths and the last vertex of `p₁` has an edge
to the first vertex of `p₂`. -/
theorem isPath_append {G : Graph} {p₁ p₂ : List ℕ} {u v : ℕ}
    (h₁ : G.IsPath p₁) (h₂ : G.IsPath p₂)
    (hu : p₁.getLast? = some u) (hv : p₂.head? = some v) (hadj : G.Adj u v) :
    G.IsPath (p₁ ++ p₂) := by
  refine ⟨List.append_ne_nil_of_left_ne_nil h₁.1 _, ?_, ?_⟩
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact h₁.2.1 x hx
    · exact h₂.2.1 x hx
  · rw [List.isChain_append]
    refine ⟨h₁.2.2, h₂.2.2, ?_⟩
    intro a ha b hb
    rw [hu] at ha; rw [hv] at hb
    cases ha; cases hb
    exact hadj

/-- Concatenation of a path from `s` to `u` and a path from `v` to `t` across an edge `(u, v)`. -/
theorem isPathFromTo_append {G : Graph} {s u v t : ℕ} {p₁ p₂ : List ℕ}
    (h₁ : G.IsPathFromTo s u p₁) (h₂ : G.IsPathFromTo v t p₂) (hadj : G.Adj u v) :
    G.IsPathFromTo s t (p₁ ++ p₂) := by
  refine ⟨isPath_append h₁.1 h₂.1 h₁.2.2 h₂.2.1 hadj, ?_, ?_⟩
  · rw [List.head?_append_of_ne_nil _ h₁.1.1]
    exact h₁.2.1
  · rw [List.getLast?_append_of_ne_nil _ h₂.1.1]
    exact h₂.2.2

/-- The weight of a concatenation `p₁ ++ p₂` splits as `w(p₁) + w(last p₁, first p₂) + w(p₂)`. -/
theorem weight_append {G : Graph} {p₁ p₂ : List ℕ} {u v : ℕ}
    (hu : p₁.getLast? = some u) (hv : p₂.head? = some v) :
    G.weight (p₁ ++ p₂) = G.weight p₁ + G.wt u v + G.weight p₂ := by
  induction p₁ with
  | nil => simp at hu
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hu
      subst hu
      cases p₂ with
      | nil => simp at hv
      | cons b rest₂ =>
        simp only [List.head?_cons, Option.some.injEq] at hv
        subst hv
        simp
    | cons b rest =>
      simp only [List.getLast?_cons_cons] at hu
      rw [List.cons_append, List.cons_append, weight_cons_cons, weight_cons_cons, ← List.cons_append,
        ih hu]
      omega

/-- Splitting a concatenated path `p₁ ++ p₂` (with both nonempty) yields two paths connected by an
edge from the last vertex of `p₁` to the first vertex of `p₂`. -/
theorem isPath_of_append {G : Graph} {p₁ p₂ : List ℕ} (h : G.IsPath (p₁ ++ p₂))
    (h₁ : p₁ ≠ []) (h₂ : p₂ ≠ []) :
    G.IsPath p₁ ∧ G.IsPath p₂ ∧ G.Adj (p₁.getLast h₁) (p₂.head h₂) := by
  have hc := List.isChain_append.1 h.2.2
  refine ⟨⟨h₁, fun x hx => h.2.1 x (List.mem_append_left _ hx), hc.1⟩,
    ⟨h₂, fun x hx => h.2.1 x (List.mem_append_right _ hx), hc.2.1⟩, ?_⟩
  exact hc.2.2 (p₁.getLast h₁) (List.getLast?_eq_some_getLast h₁)
    (p₂.head h₂) (List.head?_eq_some_head h₂)

/-- Every nonempty prefix of a path is a path. -/
theorem IsPath.of_prefix {G : Graph} {p₁ p : List ℕ} (hp : G.IsPath p)
    (hpre : p₁ <+: p) (hne : p₁ ≠ []) : G.IsPath p₁ := by
  obtain ⟨p₂, rfl⟩ := hpre
  cases p₂ with
  | nil => simpa using hp
  | cons a rest => exact (isPath_of_append hp hne (List.cons_ne_nil _ _)).1

/-- Every nonempty suffix of a path is a path. -/
theorem IsPath.of_suffix {G : Graph} {p₂ p : List ℕ} (hp : G.IsPath p)
    (hsuf : p₂ <:+ p) (hne : p₂ ≠ []) : G.IsPath p₂ := by
  obtain ⟨p₁, rfl⟩ := hsuf
  cases p₁ with
  | nil => simpa using hp
  | cons a rest => exact (isPath_of_append hp (List.cons_ne_nil _ _) hne).2.1

/-- Every nonempty infix of a path is a path. -/
theorem IsPath.of_infix {G : Graph} {q p : List ℕ} (hp : G.IsPath p)
    (hinf : q <:+: p) (hne : q ≠ []) : G.IsPath q := by
  obtain ⟨p₁, p₂, rfl⟩ := hinf
  have h1 : G.IsPath (p₁ ++ q) := hp.of_prefix ⟨p₂, rfl⟩ (List.append_ne_nil_of_right_ne_nil _ hne)
  exact h1.of_suffix ⟨p₁, rfl⟩ hne

/-- Joining two paths `p₁` (ending at `u`) and `p₂` (starting at `u`) at their shared vertex `u`
gives a path `p₁ ++ p₂.tail`. -/
theorem isPath_join {G : Graph} {p₁ p₂ : List ℕ} {u : ℕ}
    (h₁ : G.IsPath p₁) (h₂ : G.IsPath p₂)
    (hu₁ : p₁.getLast? = some u) (hu₂ : p₂.head? = some u) :
    G.IsPath (p₁ ++ p₂.tail) := by
  cases p₂ with
  | nil => simp at hu₂
  | cons a rest =>
    simp only [List.head?_cons, Option.some.injEq] at hu₂
    subst hu₂
    cases rest with
    | nil => simpa using h₁
    | cons b rest =>
      have ⟨_, hadj, hrest⟩ := isPath_cons_cons.1 h₂
      exact isPath_append h₁ hrest hu₁ rfl hadj

/-- Joining a path from `s` to `u` and a path from `u` to `t` at `u` gives a path from `s` to `t`. -/
theorem isPathFromTo_join {G : Graph} {s u t : ℕ} {p₁ p₂ : List ℕ}
    (h₁ : G.IsPathFromTo s u p₁) (h₂ : G.IsPathFromTo u t p₂) :
    G.IsPathFromTo s t (p₁ ++ p₂.tail) := by
  refine ⟨isPath_join h₁.1 h₂.1 h₁.2.2 h₂.2.1, ?_, ?_⟩
  · rw [List.head?_append_of_ne_nil _ h₁.1.1]
    exact h₁.2.1
  · cases p₂ with
    | nil => exact absurd rfl h₂.1.1
    | cons a rest =>
      have ha : a = u := Option.some.inj h₂.2.1
      subst ha
      cases rest with
      | nil =>
        have ht : a = t := Option.some.inj h₂.2.2
        subst ht
        simpa using h₁.2.2
      | cons b rest =>
        simp only [List.tail_cons]
        rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
        simpa using h₂.2.2

/-- The weight of the join `p₁ ++ p₂.tail` at a shared vertex `u` is `w(p₁) + w(p₂)`. -/
theorem weight_join {G : Graph} {p₁ p₂ : List ℕ} {u : ℕ}
    (hu₁ : p₁.getLast? = some u) (hu₂ : p₂.head? = some u) :
    G.weight (p₁ ++ p₂.tail) = G.weight p₁ + G.weight p₂ := by
  cases p₂ with
  | nil => simp at hu₂
  | cons a rest =>
    simp only [List.head?_cons, Option.some.injEq] at hu₂
    subst hu₂
    cases rest with
    | nil => simp
    | cons b rest =>
      simp only [List.tail_cons]
      rw [weight_append hu₁ rfl, weight_cons_cons]
      omega

/-- The vertices of the join `p₁ ++ p₂.tail` at a shared vertex `u` are the union of the vertices of
`p₁` and `p₂`. -/
theorem mem_join_iff {p₁ p₂ : List ℕ} {u x : ℕ}
    (hu₁ : p₁.getLast? = some u) (hu₂ : p₂.head? = some u) :
    x ∈ p₁ ++ p₂.tail ↔ x ∈ p₁ ∨ x ∈ p₂ := by
  cases p₂ with
  | nil => simp at hu₂
  | cons a rest =>
    simp only [List.head?_cons, Option.some.injEq] at hu₂
    subst hu₂
    simp only [List.tail_cons, List.mem_append, List.mem_cons]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    · rintro (h | rfl | h)
      · exact Or.inl h
      · exact Or.inl (List.mem_of_getLast? hu₁)
      · exact Or.inr h

/-- Splitting a path `p₁ ++ [v] ++ p₂` at an intermediate vertex `v` gives a path `p₁ ++ [v]` and a
path `v :: p₂`. -/
theorem isPath_split_at {G : Graph} {p₁ p₂ : List ℕ} {v : ℕ}
    (h : G.IsPath (p₁ ++ [v] ++ p₂)) :
    G.IsPath (p₁ ++ [v]) ∧ G.IsPath (v :: p₂) := by
  refine ⟨h.of_prefix ⟨p₂, rfl⟩ (by simp), ?_⟩
  have heq : p₁ ++ [v] ++ p₂ = p₁ ++ (v :: p₂) := by simp
  rw [heq] at h
  exact h.of_suffix ⟨p₁, rfl⟩ (List.cons_ne_nil _ _)

/-- Splitting the weight of `p₁ ++ [v] ++ p₂` at `v`. -/
theorem weight_split_at (G : Graph) (p₁ p₂ : List ℕ) (v : ℕ) :
    G.weight (p₁ ++ [v] ++ p₂) = G.weight (p₁ ++ [v]) + G.weight (v :: p₂) := by
  have heq : p₁ ++ [v] ++ p₂ = (p₁ ++ [v]) ++ (v :: p₂).tail := by simp
  rw [heq]
  exact weight_join (by simp) rfl

/-- Splitting a path from `s` to `t` at an occurrence of `v`: `p₁ ++ [v]` is a path from `s` to `v`
and `v :: p₂` is a path from `v` to `t`. -/
theorem isPathFromTo_split_at {G : Graph} {s t v : ℕ} {p₁ p₂ : List ℕ}
    (h : G.IsPathFromTo s t (p₁ ++ [v] ++ p₂)) :
    G.IsPathFromTo s v (p₁ ++ [v]) ∧ G.IsPathFromTo v t (v :: p₂) := by
  have ⟨h1, h2⟩ := isPath_split_at h.1
  refine ⟨⟨h1, ?_, by simp⟩, ⟨h2, rfl, ?_⟩⟩
  · have := h.2.1
    rw [List.head?_append_of_ne_nil _ (by simp)] at this
    exact this
  · have := h.2.2
    have heq : p₁ ++ [v] ++ p₂ = p₁ ++ (v :: p₂) := by simp
    rw [heq, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at this
    exact this

/-- Adding a single vertex `v` to the end of a path `p` ending at `u` across an edge `(u, v)`. -/
theorem isPath_append_singleton {G : Graph} {p : List ℕ} {u v : ℕ}
    (hp : G.IsPath p) (hu : p.getLast? = some u) (hv : v < G.n) (hadj : G.Adj u v) :
    G.IsPath (p ++ [v]) :=
  isPath_append hp (isPath_singleton hv) hu rfl hadj

/-- Adding a single vertex `v` to the end of a path from `s` to `u` across an edge `(u, v)`. -/
theorem isPathFromTo_append_singleton {G : Graph} {s u v : ℕ} {p : List ℕ}
    (hp : G.IsPathFromTo s u p) (hadj : G.Adj u v) (hv : v < G.n) :
    G.IsPathFromTo s v (p ++ [v]) :=
  ⟨isPath_append_singleton hp.1 hp.2.2 hv hadj,
    by rw [List.head?_append_of_ne_nil _ hp.1.1]; exact hp.2.1, by simp⟩

/-- Weight of `p ++ [v]` when `p` ends at `u`. -/
theorem weight_append_singleton {G : Graph} {p : List ℕ} {u v : ℕ}
    (hu : p.getLast? = some u) :
    G.weight (p ++ [v]) = G.weight p + G.wt u v := by
  rw [weight_append hu rfl, weight_singleton, add_zero]

/-! ## Reversed graph `G.reverse` -/

/-- Reversing a valid graph preserves validity. -/
theorem IsValid.reverse {G : Graph} (hG : G.IsValid) : G.reverse.IsValid := by
  refine ⟨?_, ?_⟩
  · intro e he
    simp only [Graph.reverse, List.mem_map] at he
    obtain ⟨e', he', rfl⟩ := he
    exact ⟨(hG.1 e' he').2, (hG.1 e' he').1⟩
  · simp only [Graph.reverse, List.map_map]
    have heq : ((fun e : ℕ × ℕ × ℤ => (e.1, e.2.1)) ∘ fun e : ℕ × ℕ × ℤ => (e.2.1, e.1, e.2.2)) =
        (fun p : ℕ × ℕ => (p.2, p.1)) ∘ fun e : ℕ × ℕ × ℤ => (e.1, e.2.1) := rfl
    rw [heq, ← List.map_map]
    exact hG.2.map fun _ _ h => Prod.swap_injective h

/-- Adjacency in `G.reverse` is reversed adjacency in `G`. -/
theorem adj_reverse {G : Graph} {u v : ℕ} : G.reverse.Adj u v ↔ G.Adj v u := by
  simp only [Graph.Adj, Graph.reverse, List.mem_map]
  constructor
  · rintro ⟨c, ⟨a, b, c'⟩, hmem, heq⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl, rfl⟩
    exact ⟨c', hmem⟩
  · rintro ⟨c, hmem⟩
    exact ⟨c, (v, u, c), hmem, rfl⟩

/-- In a valid graph, the weight of `(u, v)` in `G.reverse` equals `G.wt v u`. -/
theorem IsValid.wt_reverse {G : Graph} (hG : G.IsValid) (u v : ℕ) :
    G.reverse.wt u v = G.wt v u := by
  by_cases hadj : G.Adj v u
  · obtain ⟨c, hc⟩ := hadj
    have hrev : (u, v, c) ∈ G.reverse.edges := by
      simp only [Graph.reverse, List.mem_map]
      exact ⟨(v, u, c), hc, rfl⟩
    rw [hG.reverse.wt_eq_of_mem hrev, hG.wt_eq_of_mem hc]
  · rw [wt_eq_zero_of_not_adj (by rwa [adj_reverse]), wt_eq_zero_of_not_adj hadj]

/-- Paths of `G.reverse` are the reversed paths of `G`. -/
theorem isPath_reverse {G : Graph} {p : List ℕ} :
    G.reverse.IsPath p ↔ G.IsPath p.reverse := by
  have hn : G.reverse.n = G.n := rfl
  have hchain : p.IsChain G.reverse.Adj ↔ p.reverse.IsChain G.Adj := by
    rw [List.isChain_reverse]
    exact List.isChain_iff_getElem.trans (by
      rw [List.isChain_iff_getElem]
      exact ⟨fun h i hi => adj_reverse.1 (h i hi), fun h i hi => adj_reverse.2 (h i hi)⟩)
  simp only [Graph.IsPath, hn, ne_eq, List.reverse_eq_nil_iff, List.mem_reverse, hchain]

/-- Paths from `s` to `t` in `G.reverse` are the reversed paths from `t` to `s` in `G`. -/
theorem isPathFromTo_reverse {G : Graph} {s t : ℕ} {p : List ℕ} :
    G.reverse.IsPathFromTo s t p ↔ G.IsPathFromTo t s p.reverse := by
  simp only [Graph.IsPathFromTo, isPath_reverse, List.head?_reverse, List.getLast?_reverse]
  tauto

/-- In a valid graph, the weight of a path in `G.reverse` equals the weight of the reversed path in
`G`. -/
theorem IsValid.weight_reverse {G : Graph} (hG : G.IsValid) (p : List ℕ) :
    G.reverse.weight p = G.weight p.reverse := by
  induction p with
  | nil => simp
  | cons a rest ih =>
    cases rest with
    | nil => simp
    | cons b rest =>
      rw [weight_cons_cons, ih, hG.wt_reverse]
      have hrev : (a :: b :: rest).reverse = (b :: rest).reverse ++ [a] := List.reverse_cons
      have hlast : (b :: rest).reverse.getLast? = some b := by simp
      rw [hrev, weight_append_singleton hlast]
      omega

/-- In a valid graph, `G.reverse.weight p.reverse = G.weight p`. -/
theorem IsValid.weight_reverse_reverse {G : Graph} (hG : G.IsValid) (p : List ℕ) :
    G.reverse.weight p.reverse = G.weight p := by
  rw [hG.weight_reverse, List.reverse_reverse]

/-! ## Adjusted graph `G.adjust φ` -/

/-- Potential adjustment preserves validity. -/
theorem IsValid.adjust {G : Graph} (hG : G.IsValid) (φ : ℕ → ℤ) : (G.adjust φ).IsValid := by
  refine ⟨?_, ?_⟩
  · intro e he
    simp only [Graph.adjust, List.mem_map] at he
    obtain ⟨e', he', rfl⟩ := he
    exact hG.1 e' he'
  · simp only [Graph.adjust, List.map_map]
    exact hG.2

/-- Potential adjustment preserves adjacency. -/
theorem adj_adjust {G : Graph} (φ : ℕ → ℤ) {u v : ℕ} :
    (G.adjust φ).Adj u v ↔ G.Adj u v := by
  simp only [Graph.Adj, Graph.adjust, List.mem_map]
  constructor
  · rintro ⟨c, ⟨a, b, c'⟩, hmem, heq⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl, -⟩
    exact ⟨c', hmem⟩
  · rintro ⟨c, hmem⟩
    exact ⟨c + φ u - φ v, (u, v, c), hmem, rfl⟩

/-- On any edge `(u, v)` of `G`, the adjusted weight is `G.wt u v + φ u - φ v`. -/
theorem wt_adjust_of_adj {G : Graph} (φ : ℕ → ℤ) {u v : ℕ} (h : G.Adj u v) :
    (G.adjust φ).wt u v = G.wt u v + φ u - φ v := by
  unfold Graph.wt Graph.adjust
  rw [List.find?_map]
  have hpred : ((fun e : ℕ × ℕ × ℤ => decide (e.1 = u ∧ e.2.1 = v)) ∘
      fun e : ℕ × ℕ × ℤ => (e.1, e.2.1, e.2.2 + φ e.1 - φ e.2.1)) =
      (fun e : ℕ × ℕ × ℤ => decide (e.1 = u ∧ e.2.1 = v)) := rfl
  rw [hpred]
  cases hfind : G.edges.find? (fun e => decide (e.1 = u ∧ e.2.1 = v)) with
  | none =>
    obtain ⟨c, hc⟩ := h
    have hnone := List.find?_eq_none.1 hfind (u, v, c) hc
    simp at hnone
  | some e =>
    have hps := List.find?_some hfind
    simp only [decide_eq_true_eq] at hps
    rcases e with ⟨a, b, c⟩
    simp only at hps
    rcases hps with ⟨rfl, rfl⟩
    simp

/-- Paths of `G.adjust φ` are the paths of `G`. -/
theorem isPath_adjust {G : Graph} (φ : ℕ → ℤ) {p : List ℕ} :
    (G.adjust φ).IsPath p ↔ G.IsPath p := by
  have hn : (G.adjust φ).n = G.n := rfl
  have hadj : (G.adjust φ).Adj = G.Adj := funext₂ fun _ _ => propext (adj_adjust φ)
  simp only [Graph.IsPath, hn, hadj]

/-- Paths from `s` to `t` in `G.adjust φ` are those in `G`. -/
theorem isPathFromTo_adjust {G : Graph} (φ : ℕ → ℤ) {s t : ℕ} {p : List ℕ} :
    (G.adjust φ).IsPathFromTo s t p ↔ G.IsPathFromTo s t p := by
  simp [Graph.IsPathFromTo, isPath_adjust]

/-! ## Nonnegative truncation `G.posPart` -/

/-- Truncating weights at `0` preserves validity. -/
theorem IsValid.posPart {G : Graph} (hG : G.IsValid) : G.posPart.IsValid := by
  refine ⟨?_, ?_⟩
  · intro e he
    simp only [Graph.posPart, List.mem_map] at he
    obtain ⟨e', he', rfl⟩ := he
    exact hG.1 e' he'
  · simp only [Graph.posPart, List.map_map]
    exact hG.2

/-- `G.posPart` has nonnegative edge weights. -/
theorem isNonneg_posPart (G : Graph) : G.posPart.IsNonneg := by
  intro e he
  simp only [Graph.posPart, List.mem_map] at he
  obtain ⟨e', -, rfl⟩ := he
  exact le_max_left 0 e'.2.2

/-- `G.posPart` preserves adjacency. -/
theorem adj_posPart {G : Graph} {u v : ℕ} : G.posPart.Adj u v ↔ G.Adj u v := by
  simp only [Graph.Adj, Graph.posPart, List.mem_map]
  constructor
  · rintro ⟨c, ⟨a, b, c'⟩, hmem, heq⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl, -⟩
    exact ⟨c', hmem⟩
  · rintro ⟨c, hmem⟩
    exact ⟨max 0 c, (u, v, c), hmem, rfl⟩

/-- The weight of `(u, v)` in `G.posPart` is `max 0 (G.wt u v)`. -/
theorem wt_posPart (G : Graph) (u v : ℕ) : G.posPart.wt u v = max 0 (G.wt u v) := by
  unfold Graph.wt Graph.posPart
  rw [List.find?_map]
  have hpred : ((fun e : ℕ × ℕ × ℤ => decide (e.1 = u ∧ e.2.1 = v)) ∘
      fun e : ℕ × ℕ × ℤ => (e.1, e.2.1, max 0 e.2.2)) =
      (fun e : ℕ × ℕ × ℤ => decide (e.1 = u ∧ e.2.1 = v)) := rfl
  rw [hpred]
  cases G.edges.find? (fun e => decide (e.1 = u ∧ e.2.1 = v)) <;> simp

/-- Paths of `G.posPart` are the paths of `G`. -/
theorem isPath_posPart {G : Graph} {p : List ℕ} : G.posPart.IsPath p ↔ G.IsPath p := by
  have hn : G.posPart.n = G.n := rfl
  have hadj : G.posPart.Adj = G.Adj := funext₂ fun _ _ => propext adj_posPart
  simp only [Graph.IsPath, hn, hadj]

/-- Paths from `s` to `t` in `G.posPart` are those in `G`. -/
theorem isPathFromTo_posPart {G : Graph} {s t : ℕ} {p : List ℕ} :
    G.posPart.IsPathFromTo s t p ↔ G.IsPathFromTo s t p := by
  simp [Graph.IsPathFromTo, isPath_posPart]

/-- Every list weighs at least as much in `G.posPart` as in `G`. -/
theorem weight_le_posPart (G : Graph) (p : List ℕ) : G.weight p ≤ G.posPart.weight p := by
  induction p with
  | nil => simp
  | cons u rest ih =>
    cases rest with
    | nil => simp
    | cons v rest =>
      rw [weight_cons_cons, weight_cons_cons, wt_posPart]
      exact add_le_add (le_max_right 0 (G.wt u v)) ih

/-! ## Induced subgraph `G.induce A` -/

/-- Inducing on a vertex set preserves validity. -/
theorem IsValid.induce {G : Graph} (hG : G.IsValid) (A : Finset ℕ) : (G.induce A).IsValid := by
  refine ⟨?_, ?_⟩
  · intro e he
    simp only [Graph.induce, List.mem_filter] at he
    exact hG.1 e he.1
  · exact hG.2.sublist ((List.filter_sublist).map _)

/-- Adjacency in `G.induce A`: an edge of `G` with both endpoints in `A`. -/
theorem adj_induce {G : Graph} {A : Finset ℕ} {u v : ℕ} :
    (G.induce A).Adj u v ↔ G.Adj u v ∧ u ∈ A ∧ v ∈ A := by
  simp only [Graph.Adj, Graph.induce, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨c, hmem, hu, hv⟩
    exact ⟨⟨c, hmem⟩, hu, hv⟩
  · rintro ⟨⟨c, hmem⟩, hu, hv⟩
    exact ⟨c, hmem, hu, hv⟩

/-- For vertices `u, v ∈ A`, edge weights in `G.induce A` agree with `G`. -/
theorem wt_induce {G : Graph} {A : Finset ℕ} {u v : ℕ} (hu : u ∈ A) (hv : v ∈ A) :
    (G.induce A).wt u v = G.wt u v := by
  unfold Graph.wt Graph.induce
  rw [List.find?_filter]
  congr 3
  funext e
  by_cases h : e.1 = u ∧ e.2.1 = v
  · rcases h with ⟨h1, h2⟩
    simp [h1, h2, hu, hv]
  · simp [h]

/-- Any path of `G` whose vertices lie in `A` is a path of `G.induce A`. -/
theorem isPath_induce_of_mem {G : Graph} {A : Finset ℕ} {p : List ℕ}
    (hp : G.IsPath p) (hA : ∀ v ∈ p, v ∈ A) : (G.induce A).IsPath p := by
  refine ⟨hp.1, hp.2.1, ?_⟩
  rw [List.isChain_iff_getElem]
  intro i hi
  rw [adj_induce]
  exact ⟨hp.adj_getElem hi, hA _ (List.getElem_mem _), hA _ (List.getElem_mem _)⟩

/-- Every path of `G.induce A` is a path of `G`. -/
theorem isPath_of_induce {G : Graph} {A : Finset ℕ} {p : List ℕ}
    (hp : (G.induce A).IsPath p) : G.IsPath p := by
  refine ⟨hp.1, hp.2.1, ?_⟩
  exact hp.2.2.imp fun _ _ h => (adj_induce.1 h).1

/-- A path of `G.induce A` with at least one edge (`2 ≤ p.length`) lies entirely inside `A`. -/
theorem mem_of_isPath_induce {G : Graph} {A : Finset ℕ} {p : List ℕ}
    (hp : (G.induce A).IsPath p) (hlen : 2 ≤ p.length) : ∀ v ∈ p, v ∈ A := by
  intro v hv
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
  by_cases hlast : i + 1 < p.length
  · exact (adj_induce.1 (hp.adj_getElem hlast)).2.1
  · have hi0 : 0 < i := by omega
    have hprev : (i - 1) + 1 < p.length := by omega
    have heq : (i - 1) + 1 = i := by omega
    have hadj := (adj_induce.1 (hp.adj_getElem hprev)).2.2
    simpa [heq] using hadj

/-- Paths of `G.induce A` with at least one edge (`2 ≤ p.length`) are precisely the paths of `G`
inside `A`. -/
theorem isPath_induce_iff_of_two_le_length {G : Graph} {A : Finset ℕ} {p : List ℕ}
    (hlen : 2 ≤ p.length) :
    (G.induce A).IsPath p ↔ G.IsPath p ∧ ∀ v ∈ p, v ∈ A :=
  ⟨fun h => ⟨isPath_of_induce h, mem_of_isPath_induce h hlen⟩,
    fun ⟨h1, h2⟩ => isPath_induce_of_mem h1 h2⟩

/-- For `s ∈ A`, paths from `s` to `t` in `G.induce A` are precisely the paths from `s` to `t` in
`G` whose vertices lie in `A`. -/
theorem isPathFromTo_induce_iff {G : Graph} {A : Finset ℕ} {s t : ℕ} {p : List ℕ} (hs : s ∈ A) :
    (G.induce A).IsPathFromTo s t p ↔ G.IsPathFromTo s t p ∧ ∀ v ∈ p, v ∈ A := by
  constructor
  · intro h
    refine ⟨⟨isPath_of_induce h.1, h.2⟩, ?_⟩
    cases p with
    | nil => exact absurd rfl h.1.1
    | cons a rest =>
      have ha : a = s := Option.some.inj h.2.1
      subst ha
      cases rest with
      | nil =>
        intro v hv
        simp only [List.mem_singleton] at hv
        exact hv ▸ hs
      | cons b rest =>
        exact mem_of_isPath_induce h.1 (by simp)
  · rintro ⟨h, hA⟩
    exact ⟨isPath_induce_of_mem h.1 hA, h.2⟩

/-- Any list of vertices inside `A` has the same weight in `G.induce A` as in `G`. -/
theorem weight_induce {G : Graph} {A : Finset ℕ} {p : List ℕ} (hA : ∀ v ∈ p, v ∈ A) :
    (G.induce A).weight p = G.weight p := by
  induction p with
  | nil => simp
  | cons u rest ih =>
    cases rest with
    | nil => simp
    | cons v rest =>
      rw [weight_cons_cons, weight_cons_cons,
        wt_induce (hA u (by simp)) (hA v (by simp)),
        ih (fun x hx => hA x (List.mem_cons_of_mem u hx))]

/-- Inducing on a vertex set preserves nonnegativity of edge weights. -/
theorem isNonneg_induce {G : Graph} (hnn : G.IsNonneg) (A : Finset ℕ) : (G.induce A).IsNonneg := by
  intro e he
  simp only [Graph.induce, List.mem_filter] at he
  exact hnn e he.1

/-- Reversing a graph preserves nonnegativity of edge weights. -/
theorem isNonneg_reverse {G : Graph} (hnn : G.IsNonneg) : G.reverse.IsNonneg := by
  intro e he
  simp only [Graph.reverse, List.mem_map] at he
  obtain ⟨e', he', rfl⟩ := he
  exact hnn e' he'

/-- Reversing and inducing commute. -/
theorem reverse_induce (G : Graph) (A : Finset ℕ) :
    G.reverse.induce A = (G.induce A).reverse := by
  simp only [Graph.reverse, Graph.induce, List.filter_map, Function.comp_def]
  congr 1
  rw [List.filter_congr]
  intro e _
  simp [and_comm]

/-- Inducing a valid graph on all its vertices `Finset.range G.n` leaves it unchanged. -/
theorem induce_range_eq {G : Graph} (hG : G.IsValid) : G.induce (Finset.range G.n) = G := by
  cases G with
  | mk n edges =>
    simp only [Graph.induce, Graph.mk.injEq, true_and]
    rw [List.filter_eq_self]
    intro e he
    have ⟨h1, h2⟩ := hG.1 e he
    simp [Finset.mem_range, h1, h2]

/-- A path in `G.induce A` whose vertices all lie in `B` is a path in `G.induce B` of the same
weight. -/
theorem isPath_induce_of_mem_of_induce {G : Graph} {A B : Finset ℕ} {p : List ℕ}
    (hp : (G.induce A).IsPath p) (hB : ∀ v ∈ p, v ∈ B) :
    (G.induce B).IsPath p ∧ (G.induce B).weight p = (G.induce A).weight p := by
  refine ⟨isPath_induce_of_mem (isPath_of_induce hp) hB, ?_⟩
  rw [weight_induce hB]
  cases p with
  | nil => simp
  | cons a rest =>
    cases rest with
    | nil => simp
    | cons b rest =>
      rw [weight_induce (mem_of_isPath_induce hp (by simp))]

/-- Every path in `G.induce A` is a path in `G.induce B` of the same weight when `A ⊆ B`. -/
theorem isPath_induce_of_subset {G : Graph} {A B : Finset ℕ} (hsub : A ⊆ B) {p : List ℕ}
    (hp : (G.induce A).IsPath p) :
    (G.induce B).IsPath p ∧ (G.induce B).weight p = (G.induce A).weight p := by
  cases p with
  | nil => exact absurd rfl hp.1
  | cons a rest =>
    cases rest with
    | nil => exact ⟨isPath_singleton (hp.2.1 a (by simp)), by simp⟩
    | cons b rest =>
      exact isPath_induce_of_mem_of_induce hp fun v hv => hsub (mem_of_isPath_induce hp (by simp) v hv)

end

end NegSSSP.Graph
