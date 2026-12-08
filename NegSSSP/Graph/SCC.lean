module

public import NegSSSP.Graph.NegCycle
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Max

/-!
# Strongly connected components

This file proves the basic properties of strongly connected components (`Graph.scc`) and
topological component numberings:

* `v ∈ G.scc u` is an equivalence relation on the vertices `{0, …, G.n - 1}` (reflexive for
  `u < G.n`, symmetric, transitive), and distinct SCCs are disjoint.
* Every cycle lies inside a single SCC (`IsCycle.mem_scc`), and every path starting and ending in
  the same SCC stays inside that SCC (`mem_scc_of_path`).
* For an edge `(u, v)`, `u` and `v` lie in the same SCC if and only if `v` reaches `u`.
* `reverse`, `adjust` and `posPart` preserve SCCs.
* Given a topological SCC numbering `comp` (same number on an SCC, strictly increasing along edges
  between distinct SCCs), every path visits vertices in nondecreasing order of `comp`.
-/

namespace NegSSSP.Graph

public section

/-! ## Equivalence properties of `scc` -/

/-- Membership characterization of `G.scc u`. -/
theorem mem_scc_iff {G : Graph} {u v : ℕ} : v ∈ G.scc u ↔ G.Reaches u v ∧ G.Reaches v u :=
  Iff.rfl

/-- Every vertex `< G.n` belongs to its own SCC. -/
theorem mem_scc_self {G : Graph} {u : ℕ} (hu : u < G.n) : u ∈ G.scc u :=
  ⟨reaches_refl hu, reaches_refl hu⟩

/-- Membership in `G.scc` is symmetric. -/
theorem mem_scc_symm {G : Graph} {u v : ℕ} (h : v ∈ G.scc u) : u ∈ G.scc v :=
  ⟨h.2, h.1⟩

/-- Membership in `G.scc` is transitive. -/
theorem mem_scc_trans {G : Graph} {u v w : ℕ} (h₁ : v ∈ G.scc u) (h₂ : w ∈ G.scc v) :
    w ∈ G.scc u :=
  ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩

/-- If `v ∈ G.scc u`, then both `u` and `v` are `< G.n`. -/
theorem mem_scc_lt {G : Graph} {u v : ℕ} (h : v ∈ G.scc u) : u < G.n ∧ v < G.n :=
  ⟨h.1.left_lt, h.1.right_lt⟩

/-- For `u ≥ G.n`, `G.scc u` is empty. -/
theorem scc_eq_empty_of_le {G : Graph} {u : ℕ} (hu : G.n ≤ u) : G.scc u = ∅ := by
  ext v
  simp only [Set.mem_empty_iff_false, iff_false]
  intro h
  exact Nat.not_lt.2 hu h.1.left_lt

/-- Two vertices in the same SCC have the same SCC set. -/
theorem scc_eq_of_mem {G : Graph} {u v : ℕ} (h : v ∈ G.scc u) : G.scc v = G.scc u := by
  ext w
  exact ⟨fun hw => mem_scc_trans h hw, fun hw => mem_scc_trans (mem_scc_symm h) hw⟩

/-- SCCs of vertices not in the same SCC are disjoint. -/
theorem scc_disjoint_of_not_mem {G : Graph} {u v : ℕ} (h : v ∉ G.scc u) :
    Disjoint (G.scc u) (G.scc v) := by
  rw [Set.disjoint_left]
  intro w hwu hwv
  exact h (mem_scc_trans hwu (mem_scc_symm hwv))

/-! ## Cycles, edges and paths in SCCs -/

/-- Every cycle lies inside a single SCC. -/
theorem IsCycle.mem_scc {G : Graph} {c : List ℕ} (hc : G.IsCycle c) {u v : ℕ}
    (hu : u ∈ c) (hv : v ∈ c) : v ∈ G.scc u :=
  ⟨hc.reaches hu hv, hc.reaches hv hu⟩

/-- Every simple negative cycle lies inside a single SCC. -/
theorem IsNegCycle.mem_scc {G : Graph} {c : List ℕ} (hc : G.IsNegCycle c) {u v : ℕ}
    (hu : u ∈ c) (hv : v ∈ c) : v ∈ G.scc u :=
  (isNegCycle_iff.1 hc).1.mem_scc hu hv

/-- For an edge `(u, v)` between vertices `< G.n`, `u` and `v` are in the same SCC if and only if
`v` reaches `u`. -/
theorem mem_scc_of_adj_iff {G : Graph} {u v : ℕ} (hu : u < G.n) (hv : v < G.n)
    (hadj : G.Adj u v) : v ∈ G.scc u ↔ G.Reaches v u :=
  ⟨fun h => h.2, fun hvu => ⟨reaches_of_adj hu hv hadj, hvu⟩⟩

/-- In a valid graph, for an edge `(u, v)`, `u` and `v` are in the same SCC if and only if `v`
reaches `u`. -/
theorem IsValid.mem_scc_of_adj_iff {G : Graph} (hG : G.IsValid) {u v : ℕ} (hadj : G.Adj u v) :
    v ∈ G.scc u ↔ G.Reaches v u :=
  Graph.mem_scc_of_adj_iff (hG.adj_lt hadj).1 (hG.adj_lt hadj).2 hadj

/-- Every vertex on a path whose endpoints lie in the same SCC also lies in that SCC. -/
theorem mem_scc_of_path {G : Graph} {s t v : ℕ} {p : List ℕ}
    (hp : G.IsPathFromTo s t p) (hst : t ∈ G.scc s) (hv : v ∈ p) : v ∈ G.scc s := by
  obtain ⟨a, b, rfl⟩ := List.append_of_mem hv
  have heq : a ++ v :: b = a ++ [v] ++ b := by simp
  rw [heq] at hp
  have ⟨h1, h2⟩ := isPathFromTo_split_at hp
  exact ⟨⟨a ++ [v], h1⟩, Reaches.trans ⟨v :: b, h2⟩ hst.2⟩

/-- `G.reverse` has the same SCCs as `G`. -/
theorem scc_reverse (G : Graph) (u : ℕ) : G.reverse.scc u = G.scc u := by
  ext v
  simp only [mem_scc_iff, reaches_reverse]
  exact and_comm

/-- `G.adjust φ` has the same SCCs as `G`. -/
theorem scc_adjust (G : Graph) (φ : ℕ → ℤ) (u : ℕ) : (G.adjust φ).scc u = G.scc u := by
  ext v
  simp only [mem_scc_iff, reaches_adjust]

/-- `G.posPart` has the same SCCs as `G`. -/
theorem scc_posPart (G : Graph) (u : ℕ) : G.posPart.scc u = G.scc u := by
  ext v
  simp only [mem_scc_iff, reaches_posPart]

/-! ## Topological SCC numbering -/

/-- A topological numbering of the strongly connected components of `G`: vertices `u, v < G.n`
receive the same number if and only if they lie in the same SCC, and every edge `(u, v)` between
distinct SCCs goes strictly upward (`comp u < comp v`). -/
@[expose] def IsTopoSCC (G : Graph) (comp : ℕ → ℕ) : Prop :=
  (∀ u < G.n, ∀ v < G.n, comp u = comp v ↔ v ∈ G.scc u) ∧
    (∀ u < G.n, ∀ v < G.n, G.Adj u v → v ∉ G.scc u → comp u < comp v)

/-- Under a topological SCC numbering `comp`, every edge `(u, v)` satisfies `comp u ≤ comp v`. -/
theorem IsTopoSCC.le_of_adj {G : Graph} {comp : ℕ → ℕ} (h : G.IsTopoSCC comp)
    {u v : ℕ} (hu : u < G.n) (hv : v < G.n) (hadj : G.Adj u v) :
    comp u ≤ comp v := by
  by_cases hscc : v ∈ G.scc u
  · exact le_of_eq ((h.1 u hu v hv).2 hscc)
  · exact le_of_lt (h.2 u hu v hv hadj hscc)

/-- Every graph admits a topological SCC numbering `comp` with values in `{0, …, G.n - 1}`. -/
theorem exists_isTopoSCC (G : Graph) :
    ∃ comp : ℕ → ℕ, G.IsTopoSCC comp ∧ ∀ v < G.n, comp v < G.n := by
  classical
  let reachSet (u : ℕ) : Finset ℕ := (Finset.range G.n).filter fun w => G.Reaches u w
  let sccSet (u : ℕ) : Finset ℕ := (Finset.range G.n).filter fun w => w ∈ G.scc u
  let minScc (u : ℕ) : ℕ :=
    if h : (sccSet u).Nonempty then (sccSet u).min' h else 0
  let key (u : ℕ) : ℕ := (G.n - (reachSet u).card) * G.n + minScc u
  let keys : Finset ℕ := (Finset.range G.n).image key
  let comp (u : ℕ) : ℕ := (keys.filter fun k => k < key u).card
  have hsccSet_nonempty : ∀ u < G.n, (sccSet u).Nonempty := fun u hu =>
    ⟨u, Finset.mem_filter.2 ⟨Finset.mem_range.2 hu, mem_scc_self hu⟩⟩
  have hminScc_lt : ∀ u < G.n, minScc u < G.n := by
    intro u hu
    have hne := hsccSet_nonempty u hu
    have hmem := Finset.min'_mem (sccSet u) hne
    have : minScc u = (sccSet u).min' hne := by simp [minScc, hne]
    rw [this]
    exact Finset.mem_range.1 (Finset.mem_filter.1 hmem).1
  have hsccSet_eq : ∀ u v, v ∈ G.scc u → sccSet u = sccSet v := by
    intro u v huv
    ext w
    simp only [sccSet, Finset.mem_filter]
    exact and_congr_right fun _ =>
      ⟨fun hw => mem_scc_trans (mem_scc_symm huv) hw, fun hw => mem_scc_trans huv hw⟩
  have hreach_sub : ∀ {u v}, G.Reaches u v → reachSet v ⊆ reachSet u := by
    intro u v huv w hw
    rw [Finset.mem_filter] at hw ⊢
    exact ⟨hw.1, huv.trans hw.2⟩
  have hreach_eq : ∀ {u v}, v ∈ G.scc u → reachSet u = reachSet v :=
    fun huv => Finset.Subset.antisymm (hreach_sub huv.2) (hreach_sub huv.1)
  have hkey_eq_iff : ∀ u < G.n, ∀ v < G.n, key u = key v ↔ v ∈ G.scc u := by
    intro u hu v hv
    constructor
    · intro hEq
      have hmu : minScc u < G.n := hminScc_lt u hu
      have hmv : minScc v < G.n := hminScc_lt v hv
      have hmod : minScc u = minScc v := by
        have h1 : key u % G.n = minScc u := by
          dsimp only [key]
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hmu]
        have h2 : key v % G.n = minScc v := by
          dsimp only [key]
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hmv]
        rw [← h1, ← h2, hEq]
      have hneu := hsccSet_nonempty u hu
      have hnev := hsccSet_nonempty v hv
      have hmem_u : minScc u ∈ sccSet u := by
        simpa [minScc, hneu] using Finset.min'_mem (sccSet u) hneu
      have hmem_v : minScc v ∈ sccSet v := by
        simpa [minScc, hnev] using Finset.min'_mem (sccSet v) hnev
      rw [← hmod] at hmem_v
      exact mem_scc_trans (Finset.mem_filter.1 hmem_u).2
        (mem_scc_symm (Finset.mem_filter.1 hmem_v).2)
    · intro huv
      have hr := hreach_eq huv
      have hs := hsccSet_eq u v huv
      dsimp only [key, minScc]
      simp only [hr, hs]
  have hkey_lt_of_adj : ∀ u < G.n, ∀ v < G.n, G.Adj u v → v ∉ G.scc u → key u < key v := by
    intro u hu v hv hadj hnot
    have hreach : G.Reaches u v := reaches_of_adj hu hv hadj
    have hsub : reachSet v ⊆ reachSet u := hreach_sub hreach
    have hu_in : u ∈ reachSet u :=
      Finset.mem_filter.2 ⟨Finset.mem_range.2 hu, reaches_refl hu⟩
    have hu_notin : u ∉ reachSet v := by
      intro hmem
      exact hnot ⟨hreach, (Finset.mem_filter.1 hmem).2⟩
    have hssub : reachSet v ⊂ reachSet u :=
      Finset.ssubset_iff_subset_ne.2 ⟨hsub, fun h => hu_notin (h ▸ hu_in)⟩
    have hcard_lt : (reachSet v).card < (reachSet u).card :=
      Finset.card_lt_card hssub
    have hcard_le : (reachSet u).card ≤ G.n :=
      (Finset.card_filter_le _ _).trans (by simp)
    have hdiff_lt : G.n - (reachSet u).card < G.n - (reachSet v).card := by omega
    have hmu : minScc u < G.n := hminScc_lt u hu
    dsimp only [key]
    have hstep : (G.n - (reachSet u).card + 1) * G.n ≤ (G.n - (reachSet v).card) * G.n :=
      Nat.mul_le_mul_right G.n hdiff_lt
    have hadd : (G.n - (reachSet u).card) * G.n + minScc u <
        (G.n - (reachSet u).card + 1) * G.n := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    omega
  have hcomp_lt_iff : ∀ u < G.n, ∀ v < G.n, key u < key v → comp u < comp v := by
    intro u hu v _ hlt
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.2 ⟨?_, ?_⟩
    · intro k hk
      rw [Finset.mem_filter] at hk ⊢
      exact ⟨hk.1, lt_trans hk.2 hlt⟩
    · intro heq
      have hmem : key u ∈ keys.filter (fun k => k < key v) :=
        Finset.mem_filter.2 ⟨Finset.mem_image_of_mem key (Finset.mem_range.2 hu), hlt⟩
      rw [← heq, Finset.mem_filter] at hmem
      exact lt_irrefl _ hmem.2
  refine ⟨comp, ⟨?_, ?_⟩, ?_⟩
  · intro u hu v hv
    constructor
    · intro heq
      by_cases hlt : key u < key v
      · exact absurd heq (Nat.ne_of_lt (hcomp_lt_iff u hu v hv hlt))
      · by_cases hgt : key v < key u
        · exact absurd heq.symm (Nat.ne_of_lt (hcomp_lt_iff v hv u hu hgt))
        · exact (hkey_eq_iff u hu v hv).1 (by omega)
    · intro huv
      have hkeq := (hkey_eq_iff u hu v hv).2 huv
      simp [comp, hkeq]
  · intro u hu v hv hadj hnot
    exact hcomp_lt_iff u hu v hv (hkey_lt_of_adj u hu v hv hadj hnot)
  · intro v hv
    have hmem : key v ∈ keys := Finset.mem_image_of_mem key (Finset.mem_range.2 hv)
    have hssub : keys.filter (fun k => k < key v) ⊂ keys :=
      Finset.ssubset_iff_subset_ne.2 ⟨Finset.filter_subset _ _, fun h => by
        have := h ▸ hmem
        exact lt_irrefl _ (Finset.mem_filter.1 this).2⟩
    calc comp v < keys.card := Finset.card_lt_card hssub
      _ ≤ (Finset.range G.n).card := Finset.card_image_le
      _ = G.n := Finset.card_range G.n

/-- Under a topological SCC numbering `comp`, every edge `(u, v)` satisfies `comp u ≤ comp v`. -/
theorem comp_le_of_adj {G : Graph} {comp : ℕ → ℕ}
    (heq : ∀ u < G.n, ∀ v < G.n, comp u = comp v ↔ v ∈ G.scc u)
    (hlt : ∀ u v, G.Adj u v → u < G.n → v < G.n → v ∉ G.scc u → comp u < comp v)
    {u v : ℕ} (hu : u < G.n) (hv : v < G.n) (hadj : G.Adj u v) :
    comp u ≤ comp v := by
  by_cases hscc : v ∈ G.scc u
  · exact le_of_eq ((heq u hu v hv).2 hscc)
  · exact le_of_lt (hlt u v hadj hu hv hscc)

/-- Under a topological SCC numbering `comp`, every path visits vertices in nondecreasing order of
`comp` (chain form). -/
theorem comp_isChain_le_of_isPath {G : Graph} {comp : ℕ → ℕ}
    (heq : ∀ u < G.n, ∀ v < G.n, comp u = comp v ↔ v ∈ G.scc u)
    (hlt : ∀ u v, G.Adj u v → u < G.n → v < G.n → v ∉ G.scc u → comp u < comp v)
    {p : List ℕ} (hp : G.IsPath p) :
    (p.map comp).IsChain (· ≤ ·) := by
  rw [List.isChain_iff_getElem]
  intro i hi
  simp only [List.length_map] at hi
  simp only [List.getElem_map]
  exact comp_le_of_adj heq hlt (hp.lt_n (List.getElem_mem _)) (hp.lt_n (List.getElem_mem _))
    (hp.adj_getElem hi)

/-- Under a topological SCC numbering `comp`, every path visits vertices in nondecreasing order of
`comp` (index form). -/
theorem comp_mono_of_isPath {G : Graph} {comp : ℕ → ℕ}
    (heq : ∀ u < G.n, ∀ v < G.n, comp u = comp v ↔ v ∈ G.scc u)
    (hlt : ∀ u v, G.Adj u v → u < G.n → v < G.n → v ∉ G.scc u → comp u < comp v)
    {p : List ℕ} (hp : G.IsPath p)
    {i j : ℕ} (hi : i < p.length) (hj : j < p.length) (hij : i ≤ j) :
    comp p[i] ≤ comp p[j] := by
  induction j with
  | zero =>
    have : i = 0 := Nat.eq_zero_of_le_zero hij
    subst this
    exact le_rfl
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt_ij
    · exact le_rfl
    · have hj_lt : j < p.length := Nat.lt_of_succ_lt hj
      have h1 := ih hj_lt (Nat.le_of_lt_succ hlt_ij)
      have h2 := comp_le_of_adj heq hlt (hp.lt_n (List.getElem_mem _))
        (hp.lt_n (List.getElem_mem _)) (hp.adj_getElem hj)
      exact le_trans h1 h2

/-- Under a topological SCC numbering `comp`, `G.Reaches u v` implies `comp u ≤ comp v`. -/
theorem comp_le_of_reaches {G : Graph} {comp : ℕ → ℕ}
    (heq : ∀ u < G.n, ∀ v < G.n, comp u = comp v ↔ v ∈ G.scc u)
    (hlt : ∀ u v, G.Adj u v → u < G.n → v < G.n → v ∉ G.scc u → comp u < comp v)
    {u v : ℕ} (h : G.Reaches u v) :
    comp u ≤ comp v := by
  obtain ⟨p, hp⟩ := h
  have hpos : 0 < p.length := List.length_pos_of_ne_nil hp.1.1
  have hhead : p[0] = u := by
    have := hp.2.1
    rw [List.head?_eq_getElem?] at this
    simpa [List.getElem?_eq_getElem hpos] using this
  have hlast : p[p.length - 1] = v := by
    have := hp.2.2
    rw [List.getLast?_eq_getElem?] at this
    simpa [List.getElem?_eq_getElem (Nat.sub_lt hpos Nat.one_pos)] using this
  have hmono := comp_mono_of_isPath heq hlt hp.1 hpos (Nat.sub_lt hpos Nat.one_pos) (Nat.zero_le _)
  rwa [hhead, hlast] at hmono

/-- Under a topological SCC numbering `comp`, every vertex on a path whose endpoints have the same
`comp` value also has that `comp` value. -/
theorem comp_eq_of_isPath_same_comp {G : Graph} {comp : ℕ → ℕ}
    (heq : ∀ u < G.n, ∀ v < G.n, comp u = comp v ↔ v ∈ G.scc u)
    {s t v : ℕ} {p : List ℕ}
    (hp : G.IsPathFromTo s t p) (hst : comp s = comp t) (hv : v ∈ p) :
    comp v = comp s := by
  have hscc : t ∈ G.scc s := (heq s hp.head_lt t hp.last_lt).1 hst
  have hvscc : v ∈ G.scc s := mem_scc_of_path hp hscc hv
  exact ((heq s hp.head_lt v (hp.1.lt_n hv)).2 hvscc).symm

end

end NegSSSP.Graph
