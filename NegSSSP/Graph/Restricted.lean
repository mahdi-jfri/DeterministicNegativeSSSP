module

public import NegSSSP.Graph.SPT

/-!
# Restricted graphs (Definition 5.1)

This file proves the basic properties of restricted SSSP instances (`Graph.IsRestricted`,
Definition 5.1 of the paper):

* Every cycle has strictly positive weight (`cycleWeight_pos`), so `G` has no negative cycle
  (`no_negCycle`).
* The source `s` reaches every vertex `v < G.n` (`reaches`), and in a valid graph `dist s v ≤ 0`
  for every `v < G.n` (`dist_le_zero`).
* Every shortest path in `G` is simple (`isShortestPath_nodup`).
* For every vertex `v < G.n`, `dist s v` is an integer (`exists_int_dist`), bounded below by
  `-G.n` (and above by `0` when `G` is valid), and `G` admits a shortest-path tree from `s`.
-/

namespace NegSSSP.Graph

public section

/-- In a restricted graph `(G, s)`, the source satisfies `s < G.n`. -/
theorem IsRestricted.source_lt {G : Graph} {s : ℕ} (hR : G.IsRestricted s) : s < G.n :=
  hR.2.2.1

/-- In a restricted graph, every edge weight lies in `[-1, G.n]`. -/
theorem IsRestricted.edge_weight_bounds {G : Graph} {s : ℕ} (hR : G.IsRestricted s)
    {e : ℕ × ℕ × ℤ} (he : e ∈ G.edges) : -1 ≤ e.2.2 ∧ e.2.2 ≤ G.n :=
  hR.1 e he

/-- In a restricted graph, `G.wt u v` lies in `[-1, G.n]` for all `u, v`. -/
theorem IsRestricted.wt_bounds {G : Graph} {s : ℕ} (hR : G.IsRestricted s) (u v : ℕ) :
    -1 ≤ G.wt u v ∧ G.wt u v ≤ G.n := by
  by_cases hadj : G.Adj u v
  · exact hR.1 (u, v, G.wt u v) (mem_edges_wt_of_adj hadj)
  · rw [wt_eq_zero_of_not_adj hadj]
    exact ⟨by omega, Int.natCast_nonneg _⟩

/-- In a restricted graph, every cycle has strictly positive weight (`0 < G.cycleWeight c`). -/
theorem IsRestricted.cycleWeight_pos {G : Graph} {s : ℕ} (hR : G.IsRestricted s)
    {c : List ℕ} (hc : G.IsCycle c) : 0 < G.cycleWeight c := by
  have hlen : 0 < c.length := List.length_pos_of_ne_nil hc.1
  have hge := hR.2.1 c hc
  omega

/-- A restricted graph has no negative cycle. -/
theorem IsRestricted.no_negCycle {G : Graph} {s : ℕ} (hR : G.IsRestricted s) (c : List ℕ) :
    ¬ G.IsNegCycle c := by
  intro hc
  have hpos := hR.cycleWeight_pos (isNegCycle_iff.1 hc).1
  have hneg := (isNegCycle_iff.1 hc).2.2
  omega

/-- In a restricted graph `(G, s)`, `s` reaches every vertex `v < G.n`. -/
theorem IsRestricted.reaches {G : Graph} {s : ℕ} (hR : G.IsRestricted s)
    {v : ℕ} (hv : v < G.n) : G.Reaches s v := by
  by_cases hvs : v = s
  · subst hvs
    exact reaches_refl hR.source_lt
  · exact reaches_of_adj hR.source_lt hv ⟨0, hR.2.2.2 v hv hvs⟩

/-- In a valid restricted graph `(G, s)`, `dist s v ≤ 0` for every vertex `v < G.n`. -/
theorem IsRestricted.dist_le_zero {G : Graph} {s : ℕ} (hG : G.IsValid) (hR : G.IsRestricted s)
    {v : ℕ} (hv : v < G.n) : G.dist s v ≤ 0 := by
  by_cases hvs : v = s
  · subst hvs
    exact dist_self_le_zero hR.source_lt
  · have hedge : (s, v, 0) ∈ G.edges := hR.2.2.2 v hv hvs
    have hwt : G.wt s v = 0 := hG.wt_eq_of_mem hedge
    have hp : G.IsPathFromTo s v [s, v] := isPathFromTo_pair hR.source_lt hv ⟨0, hedge⟩
    have hle := dist_le_weight hp
    simpa [weight_pair, hwt] using hle

/-- In a restricted graph, every shortest path (between any two vertices) is simple (`p.Nodup`). -/
theorem IsRestricted.isShortestPath_nodup {G : Graph} {s u v : ℕ} {p : List ℕ}
    (hR : G.IsRestricted s) (hsp : G.IsShortestPath u v p) : p.Nodup := by
  by_contra hnd
  -- Split `p` at a repeated vertex to extract a cycle of positive weight.
  have hdup : ∃ a x b d, p = a ++ [x] ++ b ++ [x] ++ d := by
    -- Direct induction on `p`
    clear hsp
    induction p with
    | nil => exact absurd List.nodup_nil hnd
    | cons y rest ih =>
      rw [List.nodup_cons] at hnd
      by_cases hy : y ∈ rest
      · obtain ⟨b, d, rfl⟩ := List.append_of_mem hy
        exact ⟨[], y, b, d, by simp⟩
      · have hrest : ¬ rest.Nodup := fun hr => hnd ⟨hy, hr⟩
        obtain ⟨a, x, b, d, rfl⟩ := ih hrest
        exact ⟨y :: a, x, b, d, by simp⟩
  obtain ⟨a, x, b, d, hp_eq⟩ := hdup
  let c : List ℕ := x :: b
  have hc_path : G.IsPath (c ++ [x]) :=
    (hp_eq ▸ hsp.1.1).of_infix ⟨a, d, by simp [c]⟩ (by simp [c])
  have hc : G.IsCycle c := isCycle_iff.2 ⟨x, rfl, hc_path⟩
  have hpos : 0 < G.cycleWeight c := hR.cycleWeight_pos hc
  -- Shorter path `p' = a ++ [x] ++ d` from `u` to `v`
  let p' : List ℕ := a ++ [x] ++ d
  have hp_ft : G.IsPathFromTo u v (a ++ [x] ++ b ++ [x] ++ d) := hp_eq ▸ hsp.1
  have hpre : G.IsPathFromTo u x (a ++ [x]) := by
    have heq : a ++ [x] ++ b ++ [x] ++ d = a ++ [x] ++ (b ++ [x] ++ d) := by simp
    rw [heq] at hp_ft
    exact (isPathFromTo_split_at hp_ft).1
  have hsuf : G.IsPathFromTo x v (x :: d) := by
    have heq : a ++ [x] ++ b ++ [x] ++ d = (a ++ [x] ++ b) ++ [x] ++ d := by simp
    rw [heq] at hp_ft
    exact (isPathFromTo_split_at hp_ft).2
  have hp' : G.IsPathFromTo u v p' := by
    simpa [p'] using isPathFromTo_join hpre hsuf
  have hwt : G.weight p = G.weight p' + G.cycleWeight c := by
    rw [hp_eq, cycleWeight_eq (v := x) rfl]
    have heq1 : a ++ [x] ++ b ++ [x] ++ d = a ++ [x] ++ (b ++ [x] ++ d) := by simp
    have heq2 : x :: (b ++ [x] ++ d) = (x :: b) ++ [x] ++ d := by simp
    rw [heq1, weight_split_at, heq2, weight_split_at]
    have heq3 : G.weight p' = G.weight (a ++ [x]) + G.weight (x :: d) :=
      weight_split_at G a d x
    simp only [c]
    omega
  have hle : G.dist u v ≤ ((G.weight p' : ℝ) : EReal) := dist_le_weight hp'
  rw [← hsp.2, EReal.coe_le_coe_iff] at hle
  have hle_int : G.weight p ≤ G.weight p' := by exact_mod_cast hle
  omega

/-- In a restricted graph, every shortest path is a simple path (`IsSimplePath`). -/
theorem IsRestricted.isShortestPath_isSimplePath {G : Graph} {s u v : ℕ} {p : List ℕ}
    (hR : G.IsRestricted s) (hsp : G.IsShortestPath u v p) : G.IsSimplePath p :=
  ⟨hsp.1.1, hR.isShortestPath_nodup hsp⟩

/-- In a restricted graph `(G, s)`, `dist s v` is an integer for every vertex `v < G.n`. -/
theorem IsRestricted.exists_int_dist {G : Graph} {s : ℕ} (hR : G.IsRestricted s)
    {v : ℕ} (hv : v < G.n) : ∃ z : ℤ, G.dist s v = ((z : ℝ) : EReal) :=
  exists_int_dist_of_no_negCycle hR.no_negCycle (hR.reaches hv)

/-- In a restricted graph `(G, s)`, `dist s s = 0`. -/
theorem IsRestricted.dist_self {G : Graph} {s : ℕ} (hR : G.IsRestricted s) :
    G.dist s s = 0 :=
  dist_self_eq_zero_of_no_negCycle hR.no_negCycle hR.source_lt

/-- In a restricted graph `(G, s)`, every vertex `v < G.n` has `dist s v ≠ ⊥` and
`dist s v ≠ ⊤`. -/
theorem IsRestricted.dist_ne_bot_and_ne_top {G : Graph} {s : ℕ} (hR : G.IsRestricted s)
    {v : ℕ} (hv : v < G.n) : G.dist s v ≠ ⊥ ∧ G.dist s v ≠ ⊤ := by
  obtain ⟨z, hz⟩ := hR.exists_int_dist hv
  rw [hz]
  exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩

/-- In a restricted graph `(G, s)`, every simple path has weight at least `-G.n`. -/
theorem IsRestricted.weight_ge_neg_n {G : Graph} {s : ℕ} (hR : G.IsRestricted s)
    {p : List ℕ} (hp : G.IsPath p) (hnd : p.Nodup) : -(G.n : ℤ) ≤ G.weight p := by
  have hlen : p.length ≤ G.n := hp.length_le_of_nodup hnd
  have hstep : ∀ q : List ℕ, -(q.length : ℤ) ≤ G.weight q := by
    intro q
    induction q with
    | nil => simp
    | cons a rest ih =>
      cases rest with
      | nil => simp
      | cons b rest =>
        rw [weight_cons_cons]
        have h1 := (hR.wt_bounds a b).1
        simp only [List.length_cons] at ih ⊢
        omega
  have := hstep p
  omega

/-- In a valid restricted graph `(G, s)`, for every vertex `v < G.n`, `dist s v` is an integer in
`[-G.n, 0]`. -/
theorem IsRestricted.exists_int_dist_bounds {G : Graph} {s : ℕ} (hG : G.IsValid)
    (hR : G.IsRestricted s) {v : ℕ} (hv : v < G.n) :
    ∃ z : ℤ, G.dist s v = ((z : ℝ) : EReal) ∧ -(G.n : ℤ) ≤ z ∧ z ≤ 0 := by
  obtain ⟨p, hp, hnd, hpw⟩ := exists_simple_shortest_of_no_negCycle hR.no_negCycle (hR.reaches hv)
  refine ⟨G.weight p, hpw.symm, hR.weight_ge_neg_n hp.1 hnd, ?_⟩
  have hle := hR.dist_le_zero hG hv
  rw [← hpw] at hle
  have : (G.weight p : ℝ) ≤ 0 := EReal.coe_le_coe_iff.1 hle
  exact_mod_cast this

/-- In a restricted graph, every shortest path uses at most `G.n - 1` negative edges. -/
theorem IsRestricted.negCount_le_of_isShortestPath {G : Graph} {s u v : ℕ} {p : List ℕ}
    (hR : G.IsRestricted s) (hsp : G.IsShortestPath u v p) : G.negCount p ≤ G.n - 1 := by
  have h1 : G.negCount p ≤ (p.zip p.tail).length := List.length_filter_le _ _
  have h2 : (p.zip p.tail).length = p.length - 1 := by simp [List.length_zip, List.length_tail]
  have h3 : p.length ≤ G.n := hsp.1.1.length_le_of_nodup (hR.isShortestPath_nodup hsp)
  omega

/-- Every restricted graph admits a shortest-path tree from `s`. -/
theorem IsRestricted.exists_isSPT {G : Graph} {s : ℕ} (hR : G.IsRestricted s) :
    ∃ par, G.IsSPT s par :=
  exists_isSPT_of_no_negCycle hR.no_negCycle s

/-- In a restricted graph with at least two vertices, every vertex `v < G.n` has positive degree. -/
theorem IsRestricted.deg_pos {G : Graph} {s : ℕ} (hR : G.IsRestricted s)
    (hn : 2 ≤ G.n) {v : ℕ} (hv : v < G.n) : 1 ≤ G.deg v := by
  unfold Graph.deg
  by_cases hvs : v = s
  · subst hvs
    have ⟨u, hu, hus⟩ : ∃ u < G.n, u ≠ v := by
      by_cases h0 : v = 0
      · exact ⟨1, by omega, by omega⟩
      · exact ⟨0, by omega, Ne.symm h0⟩
    have hedge : (v, u, 0) ∈ G.edges := hR.2.2.2 u hu hus
    have hmem : (v, u, 0) ∈ G.edges.filter (fun e => decide (e.1 = v)) := by
      rw [List.mem_filter]
      exact ⟨hedge, by simp⟩
    have hpos : 0 < G.outDeg v := List.length_pos_of_mem hmem
    omega
  · have hedge : (s, v, 0) ∈ G.edges := hR.2.2.2 v hv hvs
    have hmem : (s, v, 0) ∈ G.edges.filter (fun e => decide (e.2.1 = v)) := by
      rw [List.mem_filter]
      exact ⟨hedge, by simp⟩
    have hpos : 0 < G.inDeg v := List.length_pos_of_mem hmem
    omega

end

end NegSSSP.Graph
