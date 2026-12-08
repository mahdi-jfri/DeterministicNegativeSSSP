module

public import WordRAM.Std.Adjacency
public import NegSSSP.Graph.Defs
public import NegSSSP.Wram.SignedInt

/-!
# Weighted graph CSR layout and graph constructions

This file defines the word-RAM memory layout of a weighted directed graph `G : NegSSSP.Graph` and
the pure graph operations whose word-RAM implementations are proved in the other files of
`NegSSSP/Wram/`.

## Memory layout
Out-edges of `G` on vertices `0, …, G.n - 1` are stored in compressed sparse row (CSR) format:
* `offsets G.n (outAdj G)` of length `G.n + 1` at address `o` and `targets G.n (outAdj G)` of
  length `G.m` at address `b`, owned by `Assn.adj o b G.n (outAdj G)` (`WordRAM/Std/Adjacency.lean`);
* a third array of length `G.m` at address `wt`, aligned with `targets`:
  * `wadj o b wt G` stores signed weights using zigzag encoding `encInt` (`wTargets G`),
  * `wadjNat o b wt G` stores nonnegative weights directly as `ℕ` (`wTargetsNat G`).
* `wadjIn o b wt G` is `wadj o b wt G.reverse`, the in-edges in the same CSR layout.

## Equivalence up to edge order
`Graph.SameGraph G₁ G₂` states `G₁.n = G₂.n ∧ G₁.edges.Perm G₂.edges`. Every graph notion of
`NegSSSP/Statement/Graph.lean` and `NegSSSP/Graph/Defs.lean` is invariant under `SameGraph` on
valid graphs; this bridges `G.csrReverse` (built by reversing CSR out-edges) to `G.reverse`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace NegSSSP.Wram

/-! ### Edge validity and CSR lists -/

/-- All edge endpoints are valid vertices `< G.n`. (Weaker than `G.IsValid`, which also asks for
no parallel edges.) -/
def EdgesValid (G : Graph) : Prop :=
  ∀ e ∈ G.edges, e.1 < G.n ∧ e.2.1 < G.n

theorem EdgesValid.of_isValid {G : Graph} (h : G.IsValid) : EdgesValid G := h.1

/-- Outgoing `(head, weight)` pairs of vertex `u` in the order of `G.edges`. -/
def outEdges (G : Graph) (u : ℕ) : List (ℕ × ℤ) :=
  (G.edges.filter fun e => e.1 = u).map fun e => (e.2.1, e.2.2)

/-- Outgoing neighbor list of vertex `u`, matching `WordRAM.Std.adjOf`. -/
def outAdj (G : Graph) (u : ℕ) : List ℕ :=
  (outEdges G u).map Prod.fst

/-- Outgoing integer weight list of vertex `u`, aligned with `outAdj G u`. -/
def outWts (G : Graph) (u : ℕ) : List ℤ :=
  (outEdges G u).map Prod.snd

/-- All zigzag-encoded edge weights in CSR order, aligned with `targets G.n (outAdj G)`. -/
def wTargets (G : Graph) : List ℕ :=
  ((List.range G.n).flatMap (outWts G)).map encInt

/-- All nonnegative edge weights (as `ℕ`) in CSR order, aligned with `targets G.n (outAdj G)`. -/
def wTargetsNat (G : Graph) : List ℕ :=
  ((List.range G.n).flatMap (outWts G)).map Int.toNat

/-- Unweighted edge pair list of `G`, for `WordRAM.Std.adjOf` and `adjBuild`. -/
def unweightedEdges (G : Graph) : List (ℕ × ℕ) :=
  G.edges.map fun e => (e.1, e.2.1)

theorem outAdj_eq_adjOf (G : Graph) : outAdj G = adjOf (unweightedEdges G) := by
  funext u
  simp only [outAdj, outEdges, adjOf, unweightedEdges, List.map_map, List.filter_map]
  rfl

@[simp] theorem length_outEdges (G : Graph) (u : ℕ) : (outEdges G u).length = G.outDeg u := by
  simp [outEdges, Graph.outDeg]

@[simp] theorem length_outAdj (G : Graph) (u : ℕ) : (outAdj G u).length = G.outDeg u := by
  simp [outAdj]

@[simp] theorem length_outWts (G : Graph) (u : ℕ) : (outWts G u).length = G.outDeg u := by
  simp [outWts]

theorem start_outAdj_n {G : Graph} (hG : EdgesValid G) : start (outAdj G) G.n = G.m := by
  rw [outAdj_eq_adjOf, start_adjOf_eq]
  · simp [unweightedEdges, Graph.m]
  · intro x hx
    simp only [unweightedEdges, List.mem_map] at hx
    rcases hx with ⟨e, he, rfl⟩
    exact (hG e he).1

@[simp, sep_len] theorem length_offsets_outAdj (G : Graph) :
    (offsets G.n (outAdj G)).length = G.n + 1 :=
  length_offsets G.n (outAdj G)

theorem length_targets_outAdj {G : Graph} (hG : EdgesValid G) :
    (targets G.n (outAdj G)).length = G.m := by
  rw [length_targets, start_outAdj_n hG]

private theorem length_flatMap_outWts (G : Graph) (k : ℕ) :
    ((List.range k).flatMap (outWts G)).length = start (outAdj G) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih, start_succ]
    simp [length_outWts, length_outAdj]

@[simp, sep_len] theorem length_wTargets (G : Graph) :
    (wTargets G).length = start (outAdj G) G.n := by
  rw [wTargets, List.length_map, length_flatMap_outWts]

theorem length_wTargets_eq {G : Graph} (hG : EdgesValid G) : (wTargets G).length = G.m := by
  rw [length_wTargets, start_outAdj_n hG]

@[simp, sep_len] theorem length_wTargetsNat (G : Graph) :
    (wTargetsNat G).length = start (outAdj G) G.n := by
  rw [wTargetsNat, List.length_map, length_flatMap_outWts]

theorem length_wTargetsNat_eq {G : Graph} (hG : EdgesValid G) : (wTargetsNat G).length = G.m := by
  rw [length_wTargetsNat, start_outAdj_n hG]

theorem mem_outEdges_iff {G : Graph} {u v : ℕ} {c : ℤ} :
    (v, c) ∈ outEdges G u ↔ (u, v, c) ∈ G.edges := by
  simp only [outEdges, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a, b, w⟩, ⟨he, rfl⟩, h⟩
    cases h; exact he
  · intro he
    exact ⟨(u, v, c), ⟨he, rfl⟩, rfl⟩

theorem mem_outAdj_iff {G : Graph} {u v : ℕ} : v ∈ outAdj G u ↔ G.Adj u v := by
  simp only [outAdj, List.mem_map, Graph.Adj]
  constructor
  · rintro ⟨⟨b, c⟩, hmem, rfl⟩
    exact ⟨c, mem_outEdges_iff.mp hmem⟩
  · rintro ⟨c, he⟩
    exact ⟨(v, c), mem_outEdges_iff.mpr he, rfl⟩

theorem outAdj_lt {G : Graph} (hG : EdgesValid G) {u v : ℕ} (hv : v ∈ outAdj G u) : v < G.n := by
  obtain ⟨c, he⟩ := mem_outAdj_iff.mp hv
  exact (hG _ he).2

theorem targets_outAdj_lt {G : Graph} (hG : EdgesValid G) {v : ℕ}
    (hv : v ∈ targets G.n (outAdj G)) : v < G.n := by
  simp only [targets, List.mem_flatMap, List.mem_range] at hv
  rcases hv with ⟨_, _, hmem⟩
  exact outAdj_lt hG hmem

theorem flatMap_outWts_getD {G : Graph} {k u r : ℕ} (hu : u < k) (hr : r < (outEdges G u).length) :
    ((List.range k).flatMap (outWts G)).getD (start (outAdj G) u + r) 0 =
      ((outEdges G u).getD r (0, 0)).2 := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hu | rfl
    · have hlt : start (outAdj G) u + r < ((List.range k).flatMap (outWts G)).length := by
        rw [length_flatMap_outWts]
        have h1 := start_mono (outAdj G) (show u + 1 ≤ k by omega)
        rw [start_succ, length_outAdj] at h1
        rw [length_outEdges] at hr; omega
      rw [List.getD_append _ _ _ _ hlt, ih hu]
    · rw [List.getD_append_right _ _ _ _ (by rw [length_flatMap_outWts]; omega),
        length_flatMap_outWts, Nat.add_sub_cancel_left]
      have hr' : r < (outWts G u).length := by simpa [outWts] using hr
      rw [List.getD_eq_getElem _ _ hr', List.getD_eq_getElem _ _ hr]
      simp [outWts]

theorem wTargets_getD {G : Graph} {u r : ℕ} (hu : u < G.n) (hr : r < (outEdges G u).length) :
    (wTargets G).getD (start (outAdj G) u + r) 0 = encInt ((outEdges G u).getD r (0, 0)).2 := by
  have hlt : start (outAdj G) u + r < ((List.range G.n).flatMap (outWts G)).length := by
    rw [length_flatMap_outWts]
    have h1 := start_mono (outAdj G) (show u + 1 ≤ G.n by omega)
    rw [start_succ, length_outAdj] at h1
    rw [length_outEdges] at hr; omega
  rw [wTargets, List.getD_eq_getElem _ _ (by simpa using hlt), List.getElem_map,
    ← List.getD_eq_getElem _ 0 hlt, flatMap_outWts_getD hu hr]

theorem wTargetsNat_getD {G : Graph} {u r : ℕ} (hu : u < G.n) (hr : r < (outEdges G u).length) :
    (wTargetsNat G).getD (start (outAdj G) u + r) 0 =
      ((outEdges G u).getD r (0, 0)).2.toNat := by
  have hlt : start (outAdj G) u + r < ((List.range G.n).flatMap (outWts G)).length := by
    rw [length_flatMap_outWts]
    have h1 := start_mono (outAdj G) (show u + 1 ≤ G.n by omega)
    rw [start_succ, length_outAdj] at h1
    rw [length_outEdges] at hr; omega
  rw [wTargetsNat, List.getD_eq_getElem _ _ (by simpa using hlt), List.getElem_map,
    ← List.getD_eq_getElem _ 0 hlt, flatMap_outWts_getD hu hr]

theorem targets_outAdj_getD {G : Graph} {u r : ℕ} (hu : u < G.n) (hr : r < (outEdges G u).length) :
    (targets G.n (outAdj G)).getD (start (outAdj G) u + r) 0 =
      ((outEdges G u).getD r (0, 0)).1 := by
  have hr' : r < (outAdj G u).length := by simpa [outAdj] using hr
  rw [targets_getD hu hr', List.getD_eq_getElem _ _ hr', List.getD_eq_getElem _ _ hr]
  simp [outAdj]

theorem mem_wTargets_iff {G : Graph} (hG : EdgesValid G) {x : ℕ} :
    x ∈ wTargets G ↔ ∃ e ∈ G.edges, x = encInt e.2.2 := by
  simp only [wTargets, List.mem_map, List.mem_flatMap, List.mem_range, outWts]
  constructor
  · rintro ⟨w, ⟨u, _, ⟨v, c⟩, hmem, rfl⟩, rfl⟩
    exact ⟨(u, v, c), mem_outEdges_iff.mp hmem, rfl⟩
  · rintro ⟨⟨u, v, c⟩, he, rfl⟩
    exact ⟨c, ⟨u, (hG _ he).1, (v, c), mem_outEdges_iff.mpr he, rfl⟩, rfl⟩

/-! ### Separation-logic assertions for weighted graphs -/

/-- Weighted out-adjacency arrays of `G` with zigzag-encoded signed weights:
offsets at `o`, targets at `b`, and encoded weights at `wt`. -/
def wadj (o b wt : ℕ) (G : Graph) : Assn :=
  Assn.adj o b G.n (outAdj G) * Assn.list wt (wTargets G)

/-- Weighted out-adjacency arrays of a nonnegative graph `G` with plain `ℕ` weights:
offsets at `o`, targets at `b`, and `ℕ` weights at `wt`. -/
def wadjNat (o b wt : ℕ) (G : Graph) : Assn :=
  Assn.adj o b G.n (outAdj G) * Assn.list wt (wTargetsNat G)

/-- Weighted in-adjacency arrays of `G` (the out-adjacency arrays of `G.reverse`). -/
def wadjIn (o b wt : ℕ) (G : Graph) : Assn :=
  wadj o b wt G.reverse

theorem wadj_eq (o b wt : ℕ) (G : Graph) :
    wadj o b wt G =
      Assn.list o (offsets G.n (outAdj G)) * Assn.list b (targets G.n (outAdj G)) *
        Assn.list wt (wTargets G) := rfl

theorem wadjNat_eq (o b wt : ℕ) (G : Graph) :
    wadjNat o b wt G =
      Assn.list o (offsets G.n (outAdj G)) * Assn.list b (targets G.n (outAdj G)) *
        Assn.list wt (wTargetsNat G) := rfl

instance instAffine_wadj (o b wt : ℕ) (G : Graph) : Affine (wadj o b wt G) := by
  unfold wadj Assn.adj; infer_instance

instance instAffine_wadjNat (o b wt : ℕ) (G : Graph) : Affine (wadjNat o b wt G) := by
  unfold wadjNat Assn.adj; infer_instance

instance instAffine_wadjIn (o b wt : ℕ) (G : Graph) : Affine (wadjIn o b wt G) := by
  unfold wadjIn; infer_instance

/-! ### Graph equivalence up to edge-list permutation (`SameGraph`) -/

/-- Two graphs have the same vertex count and the same edge multiset (up to list order). -/
def SameGraph (G₁ G₂ : Graph) : Prop :=
  G₁.n = G₂.n ∧ G₁.edges.Perm G₂.edges

theorem SameGraph.refl (G : Graph) : SameGraph G G := ⟨rfl, .refl _⟩

theorem SameGraph.symm {G₁ G₂ : Graph} (h : SameGraph G₁ G₂) : SameGraph G₂ G₁ :=
  ⟨h.1.symm, h.2.symm⟩

theorem SameGraph.trans {G₁ G₂ G₃ : Graph} (h₁ : SameGraph G₁ G₂) (h₂ : SameGraph G₂ G₃) :
    SameGraph G₁ G₃ :=
  ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩

theorem SameGraph.m {G₁ G₂ : Graph} (h : SameGraph G₁ G₂) : G₁.m = G₂.m :=
  h.2.length_eq

theorem SameGraph.edgesValid {G₁ G₂ : Graph} (h : SameGraph G₁ G₂) :
    EdgesValid G₁ ↔ EdgesValid G₂ := by
  simp only [EdgesValid, h.1]
  exact ⟨fun h1 e he => h1 e (h.2.mem_iff.mpr he), fun h2 e he => h2 e (h.2.mem_iff.mp he)⟩

theorem SameGraph.isValid {G₁ G₂ : Graph} (h : SameGraph G₁ G₂) : G₁.IsValid ↔ G₂.IsValid := by
  simp only [Graph.IsValid]
  have hp := h.2.map (fun e : ℕ × ℕ × ℤ => (e.1, e.2.1))
  exact ⟨fun ⟨h1, h2⟩ => ⟨h.edgesValid.mp h1, hp.nodup_iff.mp h2⟩,
    fun ⟨h1, h2⟩ => ⟨h.edgesValid.mpr h1, hp.nodup_iff.mpr h2⟩⟩

theorem SameGraph.adj {G₁ G₂ : Graph} (h : SameGraph G₁ G₂) (u v : ℕ) :
    G₁.Adj u v ↔ G₂.Adj u v := by
  simp only [Graph.Adj, h.2.mem_iff]

theorem SameGraph.wt {G₁ G₂ : Graph} (h : SameGraph G₁ G₂) (hv : G₁.IsValid) (u v : ℕ) :
    G₁.wt u v = G₂.wt u v := by
  have hv₂ : G₂.IsValid := h.isValid.mp hv
  by_cases hadj : G₁.Adj u v
  · obtain ⟨c, hc₁⟩ := hadj
    have hc₂ : (u, v, c) ∈ G₂.edges := h.2.mem_iff.mp hc₁
    have huniq : ∀ G : Graph, G.IsValid → (u, v, c) ∈ G.edges → G.wt u v = c := by
      intro G hG hmem
      unfold Graph.wt
      cases hf : G.edges.find? (fun e => e.1 = u ∧ e.2.1 = v) with
      | none =>
        have := List.find?_eq_none.mp hf (u, v, c) hmem
        simp at this
      | some e =>
        have he_mem := List.mem_of_find?_eq_some hf
        have he_p := List.find?_some hf
        simp only [decide_eq_true_eq] at he_p
        obtain ⟨i, hi, hi_eq⟩ := List.getElem_of_mem hmem
        obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem he_mem
        have hij : i = j := by
          have hnd := List.pairwise_iff_getElem.mp hG.2
          by_contra hne
          rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
          · exact hnd i j (by simpa using hi) (by simpa using hj) hlt
              (by simp [hi_eq, hj_eq, he_p.1, he_p.2])
          · exact hnd j i (by simpa using hj) (by simpa using hi) hlt
              (by simp [hi_eq, hj_eq, he_p.1, he_p.2])
        subst hij
        have heq : (u, v, c) = e := hi_eq.symm.trans hj_eq
        simp [← heq]
    rw [huniq G₁ hv hc₁, huniq G₂ hv₂ hc₂]
  · have hadj₂ : ¬ G₂.Adj u v := fun h2 => hadj ((h.adj u v).mpr h2)
    have hnone : ∀ G : Graph, ¬ G.Adj u v → G.wt u v = 0 := by
      intro G hna
      unfold Graph.wt
      have : G.edges.find? (fun e => e.1 = u ∧ e.2.1 = v) = none := by
        rw [List.find?_eq_none]
        intro e he
        simp only [decide_eq_true_eq, not_and]
        intro h1 h2
        exact hna ⟨e.2.2, by rwa [← h1, ← h2]⟩
      rw [this]; rfl
    rw [hnone G₁ hadj, hnone G₂ hadj₂]

theorem SameGraph.isPath {G₁ G₂ : Graph} (h : SameGraph G₁ G₂) (p : List ℕ) :
    G₁.IsPath p ↔ G₂.IsPath p := by
  have hadj : G₁.Adj = G₂.Adj := funext fun u => funext fun v => propext (h.adj u v)
  simp [Graph.IsPath, h.1, hadj]

theorem SameGraph.isPathFromTo {G₁ G₂ : Graph} (h : SameGraph G₁ G₂) (s t : ℕ) (p : List ℕ) :
    G₁.IsPathFromTo s t p ↔ G₂.IsPathFromTo s t p := by
  simp [Graph.IsPathFromTo, h.isPath]

theorem SameGraph.reaches {G₁ G₂ : Graph} (h : SameGraph G₁ G₂) (u v : ℕ) :
    G₁.Reaches u v ↔ G₂.Reaches u v := by
  simp [Graph.Reaches, h.isPathFromTo]

theorem SameGraph.scc {G₁ G₂ : Graph} (h : SameGraph G₁ G₂) (u : ℕ) : G₁.scc u = G₂.scc u := by
  ext v; simp [Graph.scc, h.reaches]

theorem SameGraph.weight {G₁ G₂ : Graph} (h : SameGraph G₁ G₂) (hv : G₁.IsValid) (p : List ℕ) :
    G₁.weight p = G₂.weight p := by
  simp only [Graph.weight]
  congr 1
  exact List.map_congr_left fun e _ => h.wt hv e.1 e.2

theorem SameGraph.dist {G₁ G₂ : Graph} (h : SameGraph G₁ G₂) (hv : G₁.IsValid) (s t : ℕ) :
    G₁.dist s t = G₂.dist s t := by
  simp only [Graph.dist]
  congr 1; funext p
  simp only [h.isPathFromTo, h.weight hv]

theorem SameGraph.isNonneg {G₁ G₂ : Graph} (h : SameGraph G₁ G₂) :
    G₁.IsNonneg ↔ G₂.IsNonneg := by
  simp only [Graph.IsNonneg, h.2.mem_iff]

theorem SameGraph.outDeg {G₁ G₂ : Graph} (h : SameGraph G₁ G₂) (v : ℕ) :
    G₁.outDeg v = G₂.outDeg v :=
  (h.2.filter _).length_eq

theorem SameGraph.inDeg {G₁ G₂ : Graph} (h : SameGraph G₁ G₂) (v : ℕ) :
    G₁.inDeg v = G₂.inDeg v :=
  (h.2.filter _).length_eq

theorem SameGraph.deg {G₁ G₂ : Graph} (h : SameGraph G₁ G₂) (v : ℕ) :
    G₁.deg v = G₂.deg v := by
  simp [Graph.deg, h.outDeg, h.inDeg]

theorem SameGraph.isCycle {G₁ G₂ : Graph} (h : SameGraph G₁ G₂) (c : List ℕ) :
    G₁.IsCycle c ↔ G₂.IsCycle c := by
  simp [Graph.IsCycle, h.isPath]

theorem SameGraph.cycleWeight {G₁ G₂ : Graph} (h : SameGraph G₁ G₂) (hv : G₁.IsValid)
    (c : List ℕ) : G₁.cycleWeight c = G₂.cycleWeight c :=
  h.weight hv _

theorem SameGraph.isSPT {G₁ G₂ : Graph} (h : SameGraph G₁ G₂) (hv : G₁.IsValid)
    (s : ℕ) (par : ℕ → ℕ) : G₁.IsSPT s par ↔ G₂.IsSPT s par := by
  simp only [Graph.IsSPT, h.reaches, h.isPathFromTo, h.weight hv, h.dist hv]

theorem SameGraph.isRestricted {G₁ G₂ : Graph} (h : SameGraph G₁ G₂) (hv : G₁.IsValid) (s : ℕ) :
    G₁.IsRestricted s ↔ G₂.IsRestricted s := by
  simp only [Graph.IsRestricted, h.1, h.2.mem_iff, h.isCycle, h.cycleWeight hv]

private theorem perm_foldr_max {l₁ l₂ : List ℕ} (h : l₁.Perm l₂) :
    l₁.foldr max 0 = l₂.foldr max 0 := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l => simp [max_left_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem SameGraph.maxWeight {G₁ G₂ : Graph} (h : SameGraph G₁ G₂) :
    G₁.maxWeight = G₂.maxWeight :=
  perm_foldr_max (h.2.map _)

/-- The edges of `G` enumerated in CSR order (grouped by tail `0, …, G.n - 1`). -/
def csrEdges (G : Graph) : List (ℕ × ℕ × ℤ) :=
  (List.range G.n).flatMap fun u => (outEdges G u).map fun vw => (u, vw.1, vw.2)

/-- `G` with its edges ordered in CSR order. -/
def csrGraph (G : Graph) : Graph :=
  ⟨G.n, csrEdges G⟩

/-- The reversed graph of `G.csrGraph`, built when reversing a graph from its CSR arrays. -/
def csrReverse (G : Graph) : Graph :=
  (csrGraph G).reverse

private theorem perm_filter_append_not {α : Type*} (p : α → Bool) (l : List α) :
    (l.filter p ++ l.filter fun x => !p x).Perm l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases hp : p a
    · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      exact List.perm_middle.trans (ih.cons a)
    · simp only [List.filter_cons, hp, ↓reduceIte, Bool.not_true, Bool.false_eq_true,
        List.cons_append]
      exact ih.cons a

private theorem flatMap_filter_tail_perm (E : List (ℕ × ℕ × ℤ)) (n : ℕ)
    (hE : ∀ e ∈ E, e.1 < n) :
    ((List.range n).flatMap fun u => E.filter fun e => e.1 = u).Perm E := by
  induction n generalizing E with
  | zero =>
    have hnil : E = [] := List.eq_nil_iff_forall_not_mem.mpr fun e he => Nat.not_lt_zero _ (hE e he)
    subst hnil; simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have hsplit : (E.filter fun e => e.1 < n) ++ (E.filter fun e => e.1 = n) |>.Perm E := by
      have hp := perm_filter_append_not (fun e : ℕ × ℕ × ℤ => decide (e.1 < n)) E
      refine List.Perm.trans ?_ hp
      apply List.Perm.append_left
      have heq : (E.filter fun e => decide (e.1 = n)) = (E.filter fun e => !decide (e.1 < n)) := by
        apply List.filter_congr
        intro e he
        have := hE e he
        by_cases hlt : e.1 < n
        · simp [hlt, show e.1 ≠ n by omega]
        · simp [show e.1 = n by omega]
      rw [heq]
    have hsub : ∀ u < n, (E.filter fun e => e.1 = u) =
        ((E.filter fun e => e.1 < n).filter fun e => e.1 = u) := by
      intro u hu
      rw [List.filter_filter]
      apply List.filter_congr
      intro e _
      by_cases h1 : e.1 = u
      · subst h1; simp [hu]
      · simp [h1]
    have hmap : ((List.range n).flatMap fun u => E.filter fun e => e.1 = u) =
        ((List.range n).flatMap fun u => (E.filter fun e => e.1 < n).filter fun e => e.1 = u) := by
      apply List.flatMap_congr
      intro u hu
      exact hsub u (List.mem_range.mp hu)
    rw [hmap]
    refine (List.Perm.append_right _ (ih (E.filter fun e => e.1 < n) ?_)).trans hsplit
    intro e he
    exact of_decide_eq_true (List.mem_filter.mp he).2

theorem csrEdges_perm {G : Graph} (hG : EdgesValid G) : (csrEdges G).Perm G.edges := by
  have heq : csrEdges G = (List.range G.n).flatMap fun u => G.edges.filter fun e => e.1 = u := by
    unfold csrEdges outEdges
    apply List.flatMap_congr
    intro u _
    rw [List.map_map]
    conv_rhs => rw [← List.map_id (G.edges.filter fun e => decide (e.1 = u))]
    apply List.map_congr_left
    intro e he
    have h1 : e.1 = u := of_decide_eq_true (List.mem_filter.mp he).2
    rcases e with ⟨a, b, c⟩
    simp only [Function.comp_apply, id_eq] at h1 ⊢
    subst h1; rfl
  rw [heq]
  exact flatMap_filter_tail_perm G.edges G.n fun e he => (hG e he).1

theorem sameGraph_csrGraph {G : Graph} (hG : EdgesValid G) : SameGraph (csrGraph G) G :=
  ⟨rfl, csrEdges_perm hG⟩

theorem sameGraph_csrReverse {G : Graph} (hG : EdgesValid G) :
    SameGraph (csrReverse G) G.reverse :=
  ⟨rfl, (csrEdges_perm hG).map _⟩

/-! ### Graph constructions and CSR identities -/

/-- Filter edges of `G` by a Boolean predicate `P u v w`. -/
def filterEdges (G : Graph) (P : ℕ → ℕ → ℤ → Bool) : Graph :=
  ⟨G.n, G.edges.filter fun e => P e.1 e.2.1 e.2.2⟩

/-- Delete all edges whose endpoints have different component numbers (Section 5.1). -/
def delInterSCC (G : Graph) (comp : ℕ → ℕ) : Graph :=
  filterEdges G fun u v _ => decide (comp u = comp v)

/-- Subgraph of nonnegative-weight edges (`w ≥ 0`, Lemma 5.5). -/
def nonnegEdges (G : Graph) : Graph :=
  filterEdges G fun _ _ w => decide (0 ≤ w)

/-- Subgraph of negative-weight edges (`w < 0`, Lemma 5.5). -/
def negEdges (G : Graph) : Graph :=
  filterEdges G fun _ _ w => decide (w < 0)

/-- Subgraph of edges with weight at most `B` (Footnote 5 of Definition 5.1). -/
def filterWeightLe (G : Graph) (B : ℤ) : Graph :=
  filterEdges G fun _ _ w => decide (w ≤ B)

/-- Add a new super-source `G.n` with `0`-weight edges to every vertex `v < G.n` with `S v = true`. -/
def addSourceSubset (G : Graph) (S : ℕ → Bool) : Graph :=
  ⟨G.n + 1, G.edges ++ ((List.range G.n).filter S).map fun v => (G.n, v, 0)⟩

/-- Add a new super-source `G.n` with `0`-weight edges to every vertex `0, …, G.n - 1`
(Section 5.1 `G^C` and Lemma 5.2). -/
def addSource (G : Graph) : Graph :=
  ⟨G.n + 1, G.edges ++ (List.range G.n).map fun v => (G.n, v, 0)⟩

/-- `G^C` of Section 5.1: delete inter-SCC edges according to `comp` and add a super-source
`G.n` with `0`-weight edges to all vertices of `G`. -/
def graphGC (G : Graph) (comp : ℕ → ℕ) : Graph :=
  addSource (delInterSCC G comp)

/-- Induced subgraph on a list `verts` of distinct vertices, renumbered `0, …, verts.length - 1`
in the order of `verts`. -/
def induceRenumber (G : Graph) (verts : List ℕ) : Graph :=
  ⟨verts.length, (List.range verts.length).flatMap fun i =>
    (outEdges G (verts.getD i 0)).filterMap fun vw =>
      if vw.1 ∈ verts then some (i, verts.idxOf vw.1, vw.2) else none⟩

/-- Projected inter-layer graph on `n'` vertices from `H`, projection `π`, and representatives
`rep` (step 2 of `G''` in Section 5.1): for each `u' < n'` and `(π u', v, w) ∈ E(H)`, add edge
`(u', rep v, w)`. -/
def liftEdges (n' : ℕ) (H : Graph) (π rep : ℕ → ℕ) : Graph :=
  ⟨n', (List.range n').flatMap fun u' =>
    (outEdges H (π u')).map fun vw => (u', rep vw.1, vw.2)⟩

/-- `x`-layer graph built from `G_intra` (copied in each layer `0 ≤ i < x`) and `G_inter`
(edges from layer `i` to layer `i + 1` for `i + 1 < x`), on `x * G_intra.n` vertices with vertex
`u` in layer `i` numbered `i * G_intra.n + u` (Lemma 5.5 and Section 5.1 `G''`). -/
def layerGraph (G_intra G_inter : Graph) (x : ℕ) : Graph :=
  let n := G_intra.n
  ⟨x * n, (List.range x).flatMap fun i =>
    (List.range n).flatMap fun u =>
      ((outEdges G_intra u).map fun vw => (i * n + u, i * n + vw.1, vw.2)) ++
      (if i + 1 < x then
        (outEdges G_inter u).map fun vw => (i * n + u, (i + 1) * n + vw.1, vw.2)
       else [])⟩

/-! ### CSR identities for the constructions -/

theorem outEdges_posPart (G : Graph) (u : ℕ) :
    outEdges G.posPart u = (outEdges G u).map fun vw => (vw.1, max 0 vw.2) := by
  simp only [outEdges, Graph.posPart, List.filter_map, List.map_map]
  rfl

theorem outAdj_posPart (G : Graph) : outAdj G.posPart = outAdj G := by
  funext u
  simp only [outAdj, outEdges_posPart, List.map_map]
  rfl

theorem wTargets_posPart (G : Graph) :
    wTargets G.posPart = (wTargets G).map fun x => if x % 2 = 0 then x else 0 := by
  simp only [wTargets, outWts, outEdges_posPart, List.map_map, List.map_flatMap]
  apply List.flatMap_congr; intro u _
  apply List.map_congr_left; intro vw _
  simp only [Function.comp_apply]
  unfold encInt; split_ifs <;> omega

theorem wTargetsNat_posPart (G : Graph) :
    wTargetsNat G.posPart = (wTargets G).map fun x => if x % 2 = 0 then x / 2 else 0 := by
  simp only [wTargetsNat, wTargets, outWts, outEdges_posPart, List.map_map, List.map_flatMap]
  apply List.flatMap_congr; intro u _
  apply List.map_congr_left; intro vw _
  simp only [Function.comp_apply]
  unfold encInt; split_ifs <;> omega

theorem outEdges_adjust (G : Graph) (φ : ℕ → ℤ) (u : ℕ) :
    outEdges (G.adjust φ) u = (outEdges G u).map fun vw => (vw.1, vw.2 + φ u - φ vw.1) := by
  simp only [outEdges, Graph.adjust, List.filter_map, List.map_map]
  have h : (G.edges.filter fun e => decide (e.1 = u)).map
      (fun e => (e.2.1, e.2.2 + φ e.1 - φ e.2.1)) =
      (G.edges.filter fun e => decide (e.1 = u)).map
        (fun e => (e.2.1, e.2.2 + φ u - φ e.2.1)) := by
    apply List.map_congr_left; intro e he
    have h1 : e.1 = u := of_decide_eq_true (List.mem_filter.mp he).2
    simp [h1]
  exact h

theorem outAdj_adjust (G : Graph) (φ : ℕ → ℤ) : outAdj (G.adjust φ) = outAdj G := by
  funext u
  simp only [outAdj, outEdges_adjust, List.map_map]
  rfl

theorem outEdges_filterEdges (G : Graph) (P : ℕ → ℕ → ℤ → Bool) (u : ℕ) :
    outEdges (filterEdges G P) u = (outEdges G u).filter fun vw => P u vw.1 vw.2 := by
  simp only [outEdges, filterEdges, List.filter_map, List.filter_filter]
  congr 1
  apply List.filter_congr; intro e _
  simp only [Function.comp_apply]
  by_cases h : e.1 = u
  · subst h; simp
  · simp [h]

theorem induce_eq_filterEdges (G : Graph) (A : Finset ℕ) :
    G.induce A = filterEdges G fun u v _ => decide (u ∈ A ∧ v ∈ A) := rfl

theorem addSource_eq_addSourceSubset (G : Graph) :
    addSource G = addSourceSubset G (fun _ => true) := by
  simp [addSource, addSourceSubset]

theorem outEdges_addSourceSubset_lt (G : Graph) (S : ℕ → Bool)
    {u : ℕ} (hu : u < G.n) :
    outEdges (addSourceSubset G S) u = outEdges G u := by
  simp only [outEdges, addSourceSubset, List.filter_append, List.map_append]
  have hnil : (((List.range G.n).filter S).map fun v => (G.n, v, (0 : ℤ))).filter
      (fun e => decide (e.1 = u)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro e he
    simp only [List.mem_map] at he
    rcases he with ⟨_, _, rfl⟩
    simp; omega
  rw [hnil, List.map_nil, List.append_nil]

theorem outEdges_addSourceSubset_n {G : Graph} (hG : EdgesValid G) (S : ℕ → Bool) :
    outEdges (addSourceSubset G S) G.n = ((List.range G.n).filter S).map fun v => (v, 0) := by
  simp only [outEdges, addSourceSubset, List.filter_append, List.map_append]
  have hnil : G.edges.filter (fun e => decide (e.1 = G.n)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro e he
    have := (hG e he).1
    simp; omega
  rw [hnil, List.map_nil, List.nil_append, List.filter_map, List.map_map]
  simp

theorem edgesValid_filterEdges {G : Graph} (hG : EdgesValid G) (P : ℕ → ℕ → ℤ → Bool) :
    EdgesValid (filterEdges G P) := fun e he => hG e (List.mem_filter.mp he).1

theorem edgesValid_addSourceSubset {G : Graph} (hG : EdgesValid G) (S : ℕ → Bool) :
    EdgesValid (addSourceSubset G S) := by
  intro e he
  simp only [addSourceSubset, List.mem_append, List.mem_map, List.mem_filter, List.mem_range] at he
  simp only [addSourceSubset]
  rcases he with he | ⟨v, ⟨hv, _⟩, rfl⟩
  · have := hG e he; exact ⟨by omega, by omega⟩
  · exact ⟨by simp, by simp; omega⟩

theorem edgesValid_liftEdges {n' : ℕ} {H : Graph} {π rep : ℕ → ℕ}
    (hH : EdgesValid H) (hrep : ∀ v < H.n, rep v < n') :
    EdgesValid (liftEdges n' H π rep) := by
  intro e he
  simp only [liftEdges, List.mem_flatMap, List.mem_range, List.mem_map] at he
  rcases he with ⟨u', hu', ⟨v, w⟩, hmem, rfl⟩
  have hv := (hH _ (mem_outEdges_iff.mp hmem)).2
  exact ⟨hu', hrep v hv⟩

theorem edgesValid_layerGraph {G_intra G_inter : Graph} {x : ℕ}
    (h1 : EdgesValid G_intra) (h2 : EdgesValid G_inter) (hn : G_inter.n = G_intra.n) :
    EdgesValid (layerGraph G_intra G_inter x) := by
  intro e he
  simp only [layerGraph, List.mem_flatMap, List.mem_range, List.mem_append, List.mem_map] at he
  rcases he with ⟨i, hi, u, hu, ⟨⟨v, w⟩, hmem, rfl⟩ | hright⟩
  · have hv : v < G_intra.n := (h1 _ (mem_outEdges_iff.mp hmem)).2
    have hlt1 : i * G_intra.n + u < x * G_intra.n := by
      have : (i + 1) * G_intra.n ≤ x * G_intra.n := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    have hlt2 : i * G_intra.n + v < x * G_intra.n := by
      have : (i + 1) * G_intra.n ≤ x * G_intra.n := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    exact ⟨hlt1, hlt2⟩
  · split_ifs at hright with hix
    · simp only [List.mem_map] at hright
      rcases hright with ⟨⟨v, w⟩, hmem, rfl⟩
      have hv : v < G_intra.n := hn ▸ (h2 _ (mem_outEdges_iff.mp hmem)).2
      have hlt1 : i * G_intra.n + u < x * G_intra.n := by
        have : (i + 1) * G_intra.n ≤ x * G_intra.n := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, Nat.one_mul] at this; omega
      have hlt2 : (i + 1) * G_intra.n + v < x * G_intra.n := by
        have : (i + 1 + 1) * G_intra.n ≤ x * G_intra.n := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, Nat.one_mul] at this; omega
      exact ⟨hlt1, hlt2⟩
    · simp at hright

end NegSSSP.Wram
