module

public import NegSSSP.Dijkstra.GraphFacts
public import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Abstract stepwise Dijkstra's algorithm

Abstract stepwise Dijkstra's algorithm using an indexed-heap state with explicit settlement order,
parent pointers, and local edge-access accounting for `NegSSSP.Graph`.

A run of Dijkstra on `G[A]` from source `u ∈ A` maintains a state `DijCore`:
* `tent v : Option ℕ` — tentative/final distance (`none` if unseen),
* `sett : List ℕ` — settled vertices in settlement order (`sett.Nodup`),
* `par : ℕ → ℕ` — parent pointers forming a shortest-path tree of `G[sett]` (and of `G[A]` at end),
* `L : ℕ` — distance of the most recently settled vertex (`0` if `sett = []`),
* `scanning : Bool`, `cur : ℕ`, `edgePos : ℕ`, `extraRem : ℕ` — progress of scanning the
  `(W cur).length + extraDeg cur` incident edges of `cur`,
* `accesses : ℕ` — total number of edge accesses performed so far.

When `extraDeg = G.inDeg` (forward growing) or on `G.reverse` with `extraDeg = G.outDeg`
(backward growing), each settled vertex `v` performs `deg_G(v)` edge accesses while relaxing only
the edges inside `A` in its direction, as required by Section 4.2 and Lemma 4.10 of the paper.
When `extraDeg = fun _ => 0` and `A = Finset.range G.n`, this gives a standard full Dijkstra run.

Main theorems:
* `dijInv_init`, `DijInv.pop`, `DijInv.relax`, `DijInv.extra`, `DijInv.finishScan` — invariant
  preservation across all atomic transitions.
* `DijInv.path_lower_bound` — every path in `G[A]` from `u` to a settled vertex `v` has weight at
  least `tent v`, and to an unsettled vertex has weight at least any lower bound `K` on the heap.
* `DijInv.dist_of_settled`, `DijInv.settled_eq_ballOut`, `DijInv.settled_eq_ballIn` — exact
  distances and balls when `scanning = false` and the heap minimum exceeds `r` (or is empty).
* `DijInv.isSPT_settled`, `DijInv.isSPT_induce_of_empty`, `DijInv.isSPT_full_of_empty` — parent
  pointers form a simple shortest-path tree even in the presence of zero-weight cycles.
* `DijInv.degSum_eq`, `DijInv.deg_pos_of_ne_src` — exact `deg_G` access accounting.
-/

@[expose] public section

namespace NegSSSP.Dijkstra

open NegSSSP

/-! ### Abstract state and atomic transitions -/

/-- The abstract state of a stepwise Dijkstra run. -/
structure DijCore where
  /-- Tentative (or final, if settled) distance; `none` means unseen (`+∞`). -/
  tent : ℕ → Option ℕ
  /-- Settled vertices in settlement order. -/
  sett : List ℕ
  /-- Parent vertex on the discovered shortest path. -/
  par : ℕ → ℕ
  /-- Distance of the last settled vertex (`0` when `sett = []`). -/
  L : ℕ
  /-- Whether a settled vertex `cur` is currently being scanned. -/
  scanning : Bool
  /-- The vertex currently being scanned (valid when `scanning = true`). -/
  cur : ℕ
  /-- Number of primary edges of `cur` already relaxed. -/
  edgePos : ℕ
  /-- Remaining secondary (extra) edge accesses of `cur`. -/
  extraRem : ℕ
  /-- Total edge accesses performed so far. -/
  accesses : ℕ

/-- The initial state at source `u`: only `u` is seen, at distance `0`, unsettled. -/
def dijCoreInit (u : ℕ) : DijCore where
  tent := fun x => if x = u then some 0 else none
  sett := []
  par := fun _ => 0
  L := 0
  scanning := false
  cur := 0
  edgePos := 0
  extraRem := 0
  accesses := 0

/-- Whether the heap (unsettled seen vertices) is empty. -/
def DijCore.heapEmpty (st : DijCore) : Prop :=
  ∀ v, v ∉ st.sett → st.tent v = none

/-- `v` is a minimum-key vertex in the heap, with key `dv`. -/
def DijCore.IsMinUnsettled (st : DijCore) (v dv : ℕ) : Prop :=
  v ∉ st.sett ∧ st.tent v = some dv ∧ ∀ w dw, w ∉ st.sett → st.tent w = some dw → dv ≤ dw

/-- Whether `cur` still has edge accesses left to perform. -/
def DijCore.hasWork (W : ℕ → List (ℕ × ℕ)) (st : DijCore) : Prop :=
  st.edgePos < (W st.cur).length ∨ 0 < st.extraRem

/-- Transition 1: pop `v` (at distance `dv`) from the heap and start scanning it. -/
def dijCorePop (extraDeg : ℕ → ℕ) (st : DijCore) (v dv : ℕ) : DijCore :=
  { st with
    sett := st.sett ++ [v]
    L := dv
    scanning := true
    cur := v
    edgePos := 0
    extraRem := extraDeg v }

/-- Whether relaxing `(cur, v)` of weight `w` improves `tent v`. -/
def DijCore.shouldRelax (A : Finset ℕ) (st : DijCore) (v w : ℕ) : Prop :=
  v ∈ A ∧ v ∉ st.sett ∧
    match st.tent v with
    | none => True
    | some dv => st.L + w < dv

/-- Transition 2 (improving case): relax primary edge `(v, w)` and update `tent v`, `par v`. -/
def dijCoreRelaxImprove (st : DijCore) (v w : ℕ) : DijCore :=
  { st with
    tent := Function.update st.tent v (some (st.L + w))
    par := Function.update st.par v st.cur
    edgePos := st.edgePos + 1
    accesses := st.accesses + 1 }

/-- Transition 2 (no-improvement case): advance `edgePos` and `accesses`. -/
def dijCoreRelaxSkip (st : DijCore) : DijCore :=
  { st with
    edgePos := st.edgePos + 1
    accesses := st.accesses + 1 }

/-- Transition 2 (combined): relax primary edge `(v, w)` at `edgePos` of `cur`. -/
noncomputable def dijCoreRelax (A : Finset ℕ) (st : DijCore) (v w : ℕ) : DijCore :=
  open Classical in
  if st.shouldRelax A v w then dijCoreRelaxImprove st v w else dijCoreRelaxSkip st

/-- Transition 3: perform one secondary (extra) edge access of `cur`. -/
def dijCoreExtra (st : DijCore) : DijCore :=
  { st with
    extraRem := st.extraRem - 1
    accesses := st.accesses + 1 }

/-- Transition 4: finish scanning `cur` once all primary and secondary accesses are done. -/
def dijCoreFinish (st : DijCore) : DijCore :=
  { st with scanning := false }

/-! ### The invariant -/

/-- The invariant of stepwise Dijkstra on `G[A]` from `u`, with primary adjacency lists `W` and
secondary degree counts `extraDeg`. -/
structure DijInv (G : Graph) (W : ℕ → List (ℕ × ℕ)) (extraDeg : ℕ → ℕ)
    (A : Finset ℕ) (u : ℕ) (st : DijCore) : Prop where
  /-- Graph validity and nonnegativity. -/
  valid : G.IsValid
  nonneg : G.IsNonneg
  rep : RepresentsGraph G W
  src_lt : u < G.n
  src_mem : u ∈ A
  /-- Settled vertices are distinct vertices in `A`. -/
  sett_nodup : st.sett.Nodup
  sett_lt : ∀ v ∈ st.sett, v < G.n
  sett_mem : ∀ v ∈ st.sett, v ∈ A
  /-- Seen vertices are valid vertices in `A`. -/
  seen_lt : ∀ v d, st.tent v = some d → v < G.n ∧ v ∈ A
  /-- Source has distance `0`. -/
  src_tent : st.tent u = some 0
  /-- `L` fits in the simple-path distance bound. -/
  L_bound : st.L ≤ (G.n - 1) * G.maxWeight
  /-- Every settled vertex has a tentative distance at most `L` and at most `(G.n - 1) * maxWeight`. -/
  sett_tent : ∀ v ∈ st.sett, ∃ d, st.tent v = some d ∧ d ≤ st.L ∧
    d ≤ (G.n - 1) * G.maxWeight
  /-- Every seen vertex has distance at most `G.n * maxWeight`. -/
  tent_bound : ∀ v d, st.tent v = some d → d ≤ G.n * G.maxWeight
  /-- Every unsettled seen vertex has key at least `L`. -/
  unsettled_ge : ∀ v d, v ∉ st.sett → st.tent v = some d → st.L ≤ d
  /-- Scanning state consistency. -/
  scan_spec : st.scanning = true →
    st.cur ∈ st.sett ∧ st.sett.getLast? = some st.cur ∧
    st.tent st.cur = some st.L ∧ st.edgePos ≤ (W st.cur).length ∧
    st.extraRem ≤ extraDeg st.cur
  /-- Relaxation invariant: every relaxed edge out of a settled vertex into `A` satisfies the
  triangle inequality. -/
  relaxed : ∀ x dx, x ∈ st.sett → st.tent x = some dx →
    ∀ k (hk : k < (W x).length),
      (st.scanning = true ∧ x = st.cur → k < st.edgePos) →
      ((W x)[k]).1 ∈ A →
      ∃ dy, st.tent ((W x)[k]).1 = some dy ∧ dy ≤ dx + ((W x)[k]).2
  /-- Every seen vertex `v` is reachable from `u` in `G[A]` at cost `tent v`. -/
  reach : ∀ v d, st.tent v = some d →
    ∃ p, (G.induce A).IsPathFromTo u v p ∧ (G.induce A).weight p = (d : ℤ)
  /-- Parent invariant: every seen vertex `v ≠ u` has a settled parent `par v` with an edge
  `(par v, v)` in `G[A]` achieving `tent v`, and if `v` is settled then `par v` was settled
  strictly earlier. -/
  par_inv : ∀ v d, v ≠ u → st.tent v = some d →
    ∃ dp, st.par v ∈ st.sett ∧ st.tent (st.par v) = some dp ∧
      (st.par v, v, ((d - dp : ℕ) : ℤ)) ∈ (G.induce A).edges ∧ dp ≤ d ∧
      (v ∈ st.sett → st.sett.idxOf (st.par v) < st.sett.idxOf v)
  /-- Exact edge-access accounting. -/
  accesses_eq :
    if st.scanning then
      st.accesses + ((W st.cur).length - st.edgePos) + st.extraRem =
        ∑ v ∈ st.sett.toFinset, ((W v).length + extraDeg v)
    else
      st.accesses = ∑ v ∈ st.sett.toFinset, ((W v).length + extraDeg v)
  /-- Number of seen vertices is at most `1 + accesses`. -/
  seen_card : ((Finset.range G.n).filter fun v => st.tent v ≠ none).card ≤ 1 + st.accesses

/-! ### Initial state -/

theorem dijInv_init {G : Graph} {W : ℕ → List (ℕ × ℕ)} (extraDeg : ℕ → ℕ)
    {A : Finset ℕ} {u : ℕ} (hv : G.IsValid) (hn : G.IsNonneg) (hrep : RepresentsGraph G W)
    (hu : u < G.n) (huA : u ∈ A) :
    DijInv G W extraDeg A u (dijCoreInit u) := by
  refine ⟨hv, hn, hrep, hu, huA, List.nodup_nil, by simp [dijCoreInit], by simp [dijCoreInit],
    ?_, by simp [dijCoreInit], Nat.zero_le _, by simp [dijCoreInit], ?_, ?_, by simp [dijCoreInit],
    by simp [dijCoreInit], ?_, ?_, by simp [dijCoreInit], ?_⟩
  · intro v d htd
    simp only [dijCoreInit] at htd
    split_ifs at htd with hvu
    subst hvu; exact ⟨hu, huA⟩
  · intro v d htd
    simp only [dijCoreInit] at htd
    split_ifs at htd with hvu
    cases htd; exact Nat.zero_le _
  · intro v d _ htd
    simp only [dijCoreInit] at htd ⊢
    exact Nat.zero_le _
  · intro v d htd
    simp only [dijCoreInit] at htd
    split_ifs at htd with hvu
    subst hvu; cases htd
    exact ⟨[v], Graph.isPathFromTo_singleton hu, by simp [Graph.weight_singleton]⟩
  · intro v d hvu htd
    simp only [dijCoreInit, hvu, ↓reduceIte] at htd
    simp at htd
  · have hsub : ((Finset.range G.n).filter fun v => (dijCoreInit u).tent v ≠ none) ⊆ {u} := by
      intro v hv'
      rw [Finset.mem_filter] at hv'
      rw [Finset.mem_singleton]
      by_contra hne
      have : (dijCoreInit u).tent v = none := by simp [dijCoreInit, hne]
      exact hv'.2 this
    calc ((Finset.range G.n).filter fun v => (dijCoreInit u).tent v ≠ none).card
        ≤ ({u} : Finset ℕ).card := Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton u
      _ = 1 + (dijCoreInit u).accesses := rfl

/-! ### Path lower bound when not scanning -/

/-- **Main Dijkstra lower bound.** When `scanning = false`, let `K` be at least `L` and at most
every unsettled key in the heap. Then every path in `G[A]` from `u` to a settled vertex `v` has
weight at least `tent v`, and every path to an unsettled vertex has weight at least `K`. -/
theorem DijInv.path_lower_bound {G : Graph} {W : ℕ → List (ℕ × ℕ)} {extraDeg : ℕ → ℕ}
    {A : Finset ℕ} {u : ℕ} {st : DijCore} (h : DijInv G W extraDeg A u st)
    (hns : st.scanning = false) {K : ℕ} (hLK : st.L ≤ K)
    (hQ : ∀ w dw, w ∉ st.sett → st.tent w = some dw → K ≤ dw)
    {v : ℕ} {p : List ℕ} (hp : (G.induce A).IsPathFromTo u v p) :
    (∀ dv, v ∈ st.sett → st.tent v = some dv → (dv : ℤ) ≤ (G.induce A).weight p) ∧
    (v ∉ st.sett → (K : ℤ) ≤ (G.induce A).weight p) := by
  -- Induct on the path `p` reversed (by strong induction on `p.length`)
  suffices ∀ len (p : List ℕ) (v : ℕ), p.length = len → (G.induce A).IsPathFromTo u v p →
      (∀ dv, v ∈ st.sett → st.tent v = some dv → (dv : ℤ) ≤ (G.induce A).weight p) ∧
      (v ∉ st.sett → (K : ℤ) ≤ (G.induce A).weight p) from
    this p.length p v rfl hp
  intro len
  induction len using Nat.strong_induction_on with
  | ind len ih =>
    intro p v hlen hp
    cases hp_nil : p with
    | nil => exact absurd hp_nil hp.1.1
    | cons a rest =>
      cases rest with
      | nil =>
        -- Length 1: `p = [u]`, `v = u`
        have ha : a = u := by simpa [hp_nil] using hp.2.1
        have hv : a = v := by simpa [hp_nil] using hp.2.2
        subst ha; subst hv
        rw [Graph.weight_singleton]
        constructor
        · intro dv _ htd
          rw [h.src_tent] at htd; cases htd; exact le_rfl
        · intro hnu
          have := hQ a 0 hnu h.src_tent
          omega
      | cons b rest' =>
        -- Decompose `p = init ++ [v]` where `init` ends at some `x` with edge `(x, v)` in `G[A]`
        have hpne : (a :: b :: rest') ≠ [] := by simp
        let init := (a :: b :: rest').dropLast
        have hinit_ne : init ≠ [] := by
          simp [init]
        have hpeq : (a :: b :: rest') = init ++ [v] := by
          have hlast := hp.2.2
          rw [hp_nil] at hlast
          have hgl := List.getLast?_eq_some_getLast hpne
          rw [hgl, Option.some.injEq] at hlast
          rw [← hlast]
          exact (List.dropLast_append_getLast hpne).symm
        obtain ⟨x, hxlast⟩ : ∃ x, init.getLast? = some x :=
          ⟨init.getLast hinit_ne, List.getLast?_eq_some_getLast hinit_ne⟩
        -- Prove `init` is a path from `u` to `x`, and `(x, v)` is an edge of `G[A]`
        have hsplit_end : ∀ (q : List ℕ) (x v : ℕ),
            (G.induce A).IsPath (q ++ [v]) → q.getLast? = some x →
            (G.induce A).IsPath q ∧ (G.induce A).Adj x v := by
          intro q x v hqv hql
          induction q with
          | nil => simp at hql
          | cons y ys ihq =>
            cases ys with
            | nil =>
              simp only [List.getLast?_singleton, Option.some.injEq] at hql
              subst hql
              simp only [List.cons_append, List.nil_append] at hqv
              exact ⟨Graph.isPath_singleton (hqv.2.1 y (by simp)), List.isChain_pair.mp hqv.2.2⟩
            | cons z zs =>
              have hql' : (z :: zs).getLast? = some x := by simpa using hql
              simp only [List.cons_append] at hqv
              obtain ⟨hyz, hch⟩ := List.isChain_cons_cons.mp hqv.2.2
              have hsub : (G.induce A).IsPath ((z :: zs) ++ [v]) :=
                ⟨by simp, fun w hw => hqv.2.1 w (List.mem_cons_of_mem y hw), hch⟩
              obtain ⟨hp', hadj⟩ := ihq hsub hql'
              exact ⟨Graph.isPath_cons_cons.mpr ⟨hqv.2.1 y (by simp), hyz, hp'⟩, hadj⟩
        have hp_app : (G.induce A).IsPath (init ++ [v]) := by
          rw [← hpeq, ← hp_nil]; exact hp.1
        obtain ⟨hinit_path, hxv_adj⟩ := hsplit_end init x v hp_app hxlast
        have hinit_head : init.head? = some u := by
          have hhd := hp.2.1
          rw [hp_nil, hpeq] at hhd
          cases hinit_cases : init with
          | nil => exact absurd hinit_cases hinit_ne
          | cons y ys => simpa [hinit_cases] using hhd
        have hinit_from : (G.induce A).IsPathFromTo u x init := ⟨hinit_path, hinit_head, hxlast⟩
        have hinit_len : init.length < len := by
          have : p.length = init.length + 1 := by rw [hp_nil, hpeq, List.length_append]; simp
          omega
        have hih := ih init.length hinit_len init x rfl hinit_from
        have hw_eq : (G.induce A).weight (a :: b :: rest') =
            (G.induce A).weight init + (G.induce A).wt x v := by
          rw [hpeq, Graph.weight_append_singleton hxlast]
        have hwt_nn : 0 ≤ (G.induce A).wt x v :=
          Graph.wt_nonneg_of_isNonneg (Graph.isNonneg_induce h.nonneg A) x v
        rw [hw_eq]
        by_cases hxsett : x ∈ st.sett
        · -- `x` is settled, so its edge `(x, v)` was relaxed!
          obtain ⟨dx, hdx, -, -⟩ := h.sett_tent x hxsett
          have hx_le := hih.1 dx hxsett hdx
          -- Find `(v, c)` in `W x`
          have hx_lt : x < G.n := h.sett_lt x hxsett
          have hxv_mem : (x, v, (G.induce A).wt x v) ∈ (G.induce A).edges :=
            (h.valid.induce A).mem_edges_of_adj hxv_adj
          simp only [Graph.induce, List.mem_filter, decide_eq_true_eq] at hxv_mem
          obtain ⟨hxv_G, -, hvA⟩ := hxv_mem
          let c : ℕ := ((G.induce A).wt x v).toNat
          have hc_eq : (c : ℤ) = (G.induce A).wt x v := Int.toNat_of_nonneg hwt_nn
          have hxv_Gc : (x, v, (c : ℤ)) ∈ G.edges := hc_eq ▸ hxv_G
          have hmemW : (v, c) ∈ W x := (h.rep.2.1 x hx_lt v c).mpr hxv_Gc
          obtain ⟨k, hk, hWk⟩ := List.getElem_of_mem hmemW
          have hrel := h.relaxed x dx hxsett hdx k hk (by simp [hns]) (by rw [hWk]; exact hvA)
          rw [hWk] at hrel
          obtain ⟨dy, hdy, hdy_le⟩ := hrel
          constructor
          · intro dv _ htdv
            rw [htdv] at hdy; cases hdy
            omega
          · intro hnv
            have hKdy := hQ v dy hnv hdy
            omega
        · -- `x` is NOT settled, so `weight init ≥ K`
          have hxK := hih.2 hxsett
          constructor
          · intro dv hvsett htdv
            obtain ⟨dv', hdv', hdvL, -⟩ := h.sett_tent v hvsett
            rw [htdv] at hdv'; cases hdv'
            omega
          · intro _
            omega

/-! ### Preservation of `DijInv` across transitions -/

theorem DijInv.pop {G : Graph} {W : ℕ → List (ℕ × ℕ)} {extraDeg : ℕ → ℕ}
    {A : Finset ℕ} {u : ℕ} {st : DijCore} (h : DijInv G W extraDeg A u st)
    (hns : st.scanning = false) {v dv : ℕ} (hmin : st.IsMinUnsettled v dv) :
    DijInv G W extraDeg A u (dijCorePop extraDeg st v dv) := by
  obtain ⟨hv_ns, htv, hmin_all⟩ := hmin
  have ⟨hv_lt, hv_A⟩ := h.seen_lt v dv htv
  have hL_le_dv : st.L ≤ dv := h.unsettled_ge v dv hv_ns htv
  -- Prove `dv ≤ (G.n - 1) * G.maxWeight` via `path_lower_bound` + `exists_simple_or_negCycle`
  have hdv_bound : dv ≤ (G.n - 1) * G.maxWeight := by
    obtain ⟨p, hp, hwp⟩ := h.reach v dv htv
    obtain ⟨q, hq, hqnd, hqw, -⟩ :
        ∃ q, (G.induce A).IsPathFromTo u v q ∧ q.Nodup ∧ (G.induce A).weight q ≤ (G.induce A).weight p ∧
          ∀ x ∈ q, x ∈ p := by
      rcases Graph.exists_simple_or_negCycle hp with hsimp | ⟨c, hc, _⟩
      · exact hsimp
      · exact absurd hc (Graph.no_negCycle_of_isNonneg (Graph.isNonneg_induce h.nonneg A) c)
    have hlb := (h.path_lower_bound hns hL_le_dv hmin_all hq).2 hv_ns
    have hub := Graph.weight_le_of_simple_path hq.1 hqnd
    have hmw : (G.induce A).maxWeight ≤ G.maxWeight := Graph.maxWeight_induce_le G A
    have hq_le : (dv : ℤ) ≤ ((G.n - 1 : ℕ) : ℤ) * (G.maxWeight : ℤ) := by
      calc (dv : ℤ) ≤ (G.induce A).weight q := hlb
        _ ≤ ((G.n - 1 : ℕ) : ℤ) * ((G.induce A).maxWeight : ℤ) := hub
        _ ≤ ((G.n - 1 : ℕ) : ℤ) * (G.maxWeight : ℤ) := by
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast hmw) (Int.natCast_nonneg _)
    exact_mod_cast hq_le
  have hnodup' : (st.sett ++ [v]).Nodup := by
    rw [List.nodup_append]
    refine ⟨h.sett_nodup, List.nodup_singleton v, ?_⟩
    intro a ha b hb
    simp only [List.mem_singleton] at hb; subst hb
    exact fun heq => hv_ns (heq ▸ ha)
  refine ⟨h.valid, h.nonneg, h.rep, h.src_lt, h.src_mem, hnodup', ?_, ?_, h.seen_lt, h.src_tent,
    hdv_bound, ?_, h.tent_bound, ?_, ?_, ?_, h.reach, ?_, ?_, h.seen_card⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact h.sett_lt x hx
    · simp only [List.mem_singleton] at hx; subst hx; exact hv_lt
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact h.sett_mem x hx
    · simp only [List.mem_singleton] at hx; subst hx; exact hv_A
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨d, hd, hdL, hdb⟩ := h.sett_tent x hx
      exact ⟨d, hd, le_trans hdL hL_le_dv, hdb⟩
    · simp only [List.mem_singleton] at hx; subst hx
      exact ⟨dv, htv, le_rfl, hdv_bound⟩
  · intro w dw hnw htw
    simp only [dijCorePop, List.mem_append, List.mem_singleton, not_or] at hnw
    exact hmin_all w dw hnw.1 htw
  · intro _
    exact ⟨by simp [dijCorePop], by simp [dijCorePop], htv, Nat.zero_le _, le_rfl⟩
  · intro x dx hx htdx k hk hcond hmemA
    simp only [dijCorePop, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact h.relaxed x dx hx htdx k hk (by simp [hns]) hmemA
    · exfalso
      have := hcond ⟨rfl, rfl⟩
      simp [dijCorePop] at this
  · intro x dx hxu htdx
    obtain ⟨dp, hps, htp, hedge, hle, hidx⟩ := h.par_inv x dx hxu htdx
    refine ⟨dp, List.mem_append_left _ hps, htp, hedge, hle, ?_⟩
    intro hx'
    simp only [dijCorePop, List.mem_append, List.mem_singleton] at hx' ⊢
    have hidx_p : (st.sett ++ [v]).idxOf (st.par x) = st.sett.idxOf (st.par x) :=
      List.idxOf_append_of_mem hps
    rw [hidx_p]
    rcases hx' with hx | rfl
    · rw [List.idxOf_append_of_mem hx]
      exact hidx hx
    · have hlt : st.sett.idxOf (st.par x) < st.sett.length := List.idxOf_lt_length_of_mem hps
      have hidx_v : (st.sett ++ [x]).idxOf x = st.sett.length := by
        rw [List.idxOf_append_of_notMem hv_ns, List.idxOf_cons_self, Nat.add_zero]
      rw [hidx_v]; exact hlt
  · simp only [dijCorePop, ↓reduceIte, Nat.sub_zero]
    have hacc := h.accesses_eq
    simp only [hns, Bool.false_eq_true, ↓reduceIte] at hacc
    have hfin : (st.sett ++ [v]).toFinset = insert v st.sett.toFinset := by
      ext x; simp
    rw [hacc, hfin]
    have hv_not_fin : v ∉ st.sett.toFinset := by simpa using hv_ns
    rw [Finset.sum_insert hv_not_fin]
    omega

theorem DijInv.relax {G : Graph} {W : ℕ → List (ℕ × ℕ)} {extraDeg : ℕ → ℕ}
    {A : Finset ℕ} {u : ℕ} {st : DijCore} (h : DijInv G W extraDeg A u st)
    (hscan : st.scanning = true) (hk : st.edgePos < (W st.cur).length) :
    DijInv G W extraDeg A u
      (dijCoreRelax A st ((W st.cur)[st.edgePos]).1 ((W st.cur)[st.edgePos]).2) := by
  obtain ⟨hcur_sett, hcur_last, hcur_tent, hedge_le, hextra_le⟩ := h.scan_spec hscan
  have hcur_lt : st.cur < G.n := h.sett_lt st.cur hcur_sett
  have hcur_A : st.cur ∈ A := h.sett_mem st.cur hcur_sett
  set e := (W st.cur)[st.edgePos]
  set v := e.1
  set w := e.2
  have he_mem : (v, w) ∈ W st.cur := List.getElem_mem hk
  have hv_lt : v < G.n := h.rep.1 st.cur hcur_lt (v, w) he_mem
  have hedge_G : (st.cur, v, (w : ℤ)) ∈ G.edges := (h.rep.2.1 st.cur hcur_lt v w).mp he_mem
  have hw_le_mw : w ≤ G.maxWeight := by
    have hwt := h.valid.wt_eq_of_mem hedge_G
    have habs := Graph.natAbs_wt_le_maxWeight G st.cur v
    rw [hwt] at habs
    simpa using habs
  have hnd_bound : st.L + w ≤ G.n * G.maxWeight := by
    have h1 := h.L_bound
    have hn_pos : 1 ≤ G.n := by omega
    calc st.L + w ≤ (G.n - 1) * G.maxWeight + G.maxWeight := Nat.add_le_add h1 hw_le_mw
      _ = G.n * G.maxWeight := by
        cases hgn : G.n with
        | zero => omega
        | succ m => simp [Nat.succ_mul]
  unfold dijCoreRelax
  open Classical in
  split_ifs with himp
  · -- Improving case
    obtain ⟨hvA, hv_ns, hlt_opt⟩ := himp
    have hv_ne_cur : v ≠ st.cur := fun heq => hv_ns (heq ▸ hcur_sett)
    have hv_ne_u : v ≠ u := by
      intro hvu
      subst hvu
      rw [h.src_tent] at hlt_opt
      simp at hlt_opt
    have hedge_ind : (st.cur, v, (w : ℤ)) ∈ (G.induce A).edges := by
      simp only [Graph.induce, List.mem_filter, decide_eq_true_eq]
      exact ⟨hedge_G, hcur_A, hvA⟩
    have hcur_idx_lt : ∀ y, y ∈ st.sett → y ≠ v := fun y hy heq => hv_ns (heq ▸ hy)
    refine ⟨h.valid, h.nonneg, h.rep, h.src_lt, h.src_mem, h.sett_nodup, h.sett_lt, h.sett_mem,
      ?_, ?_, h.L_bound, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- seen_lt
      intro x dx htd
      simp only [dijCoreRelaxImprove] at htd
      by_cases hxv : x = v
      · subst hxv; exact ⟨hv_lt, hvA⟩
      · rw [Function.update_of_ne hxv] at htd
        exact h.seen_lt x dx htd
    · -- src_tent
      simp only [dijCoreRelaxImprove]
      rw [Function.update_of_ne (Ne.symm hv_ne_u)]
      exact h.src_tent
    · -- sett_tent
      intro x hx
      simp only [dijCoreRelaxImprove]
      rw [Function.update_of_ne (hcur_idx_lt x hx)]
      exact h.sett_tent x hx
    · -- tent_bound
      intro x dx htd
      simp only [dijCoreRelaxImprove] at htd
      by_cases hxv : x = v
      · subst hxv; rw [Function.update_self] at htd; cases htd; exact hnd_bound
      · rw [Function.update_of_ne hxv] at htd; exact h.tent_bound x dx htd
    · -- unsettled_ge
      intro x dx hnx htd
      simp only [dijCoreRelaxImprove] at htd ⊢
      by_cases hxv : x = v
      · subst hxv; rw [Function.update_self] at htd; cases htd; omega
      · rw [Function.update_of_ne hxv] at htd; exact h.unsettled_ge x dx hnx htd
    · -- scan_spec
      intro _
      simp only [dijCoreRelaxImprove]
      refine ⟨hcur_sett, hcur_last, ?_, by omega, hextra_le⟩
      rw [Function.update_of_ne (Ne.symm hv_ne_cur)]
      exact hcur_tent
    · -- relaxed
      intro x dx hx htdx j hj hcond hmemA
      simp only [dijCoreRelaxImprove] at hx htdx hcond ⊢
      have hx_ne_v : x ≠ v := hcur_idx_lt x hx
      rw [Function.update_of_ne hx_ne_v] at htdx
      by_cases hcur_j : x = st.cur ∧ j = st.edgePos
      · obtain ⟨rfl, rfl⟩ := hcur_j
        rw [hcur_tent] at htdx; cases htdx
        refine ⟨st.L + w, ?_, le_rfl⟩
        change Function.update st.tent v (some (st.L + w)) v = some (st.L + w)
        rw [Function.update_self]
      · have hcond_old : st.scanning = true ∧ x = st.cur → j < st.edgePos := by
          rintro ⟨_, rfl⟩
          have := hcond ⟨hscan, rfl⟩
          have : j ≠ st.edgePos := fun hj' => hcur_j ⟨rfl, hj'⟩
          omega
        obtain ⟨dy, hdy, hdy_le⟩ := h.relaxed x dx hx htdx j hj hcond_old hmemA
        by_cases hjv : ((W x)[j]).1 = v
        · rw [hjv] at hdy ⊢
          rw [Function.update_self]
          rw [hdy] at hlt_opt
          exact ⟨st.L + w, rfl, by omega⟩
        · rw [Function.update_of_ne hjv]
          exact ⟨dy, hdy, hdy_le⟩
    · -- reach
      intro x dx htd
      simp only [dijCoreRelaxImprove] at htd
      by_cases hxv : x = v
      · subst hxv
        rw [Function.update_self] at htd; cases htd
        obtain ⟨p, hp, hwp⟩ := h.reach st.cur st.L hcur_tent
        have hadj : (G.induce A).Adj st.cur v := ⟨(w : ℤ), hedge_ind⟩
        refine ⟨p ++ [v], Graph.isPathFromTo_append_singleton hp hadj hv_lt, ?_⟩
        rw [Graph.weight_append_singleton hp.2.2, hwp, (h.valid.induce A).wt_eq_of_mem hedge_ind]
        omega
      · rw [Function.update_of_ne hxv] at htd
        exact h.reach x dx htd
    · -- par_inv
      intro x dx hxu htd
      simp only [dijCoreRelaxImprove] at htd ⊢
      by_cases hxv : x = v
      · subst hxv
        rw [Function.update_self] at htd; cases htd
        rw [Function.update_self, Function.update_of_ne (Ne.symm hv_ne_cur)]
        refine ⟨st.L, hcur_sett, hcur_tent, ?_, by omega, fun hv' => absurd hv' hv_ns⟩
        simpa [Nat.add_sub_cancel_left] using hedge_ind
      · rw [Function.update_of_ne hxv] at htd ⊢
        obtain ⟨dp, hps, htp, hedge, hle, hidx⟩ := h.par_inv x dx hxu htd
        rw [Function.update_of_ne (hcur_idx_lt (st.par x) hps)]
        exact ⟨dp, hps, htp, hedge, hle, hidx⟩
    · -- accesses_eq
      have hacc := h.accesses_eq
      simp only [hscan, ↓reduceIte] at hacc
      simp only [dijCoreRelaxImprove, hscan, ↓reduceIte]
      omega
    · -- seen_card
      simp only [dijCoreRelaxImprove]
      have hsub : ((Finset.range G.n).filter fun x => Function.update st.tent v (some (st.L + w)) x ≠ none) ⊆
          insert v ((Finset.range G.n).filter fun x => st.tent x ≠ none) := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_range, ne_eq] at hx
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_range, ne_eq]
        by_cases hxv : x = v
        · left; exact hxv
        · right; rw [Function.update_of_ne hxv] at hx; exact hx
      calc ((Finset.range G.n).filter fun x => Function.update st.tent v (some (st.L + w)) x ≠ none).card
          ≤ (insert v ((Finset.range G.n).filter fun x => st.tent x ≠ none)).card :=
            Finset.card_le_card hsub
        _ ≤ ((Finset.range G.n).filter fun x => st.tent x ≠ none).card + 1 :=
            Finset.card_insert_le _ _
        _ ≤ (1 + st.accesses) + 1 := Nat.add_le_add_right h.seen_card 1
        _ = 1 + (st.accesses + 1) := by omega
  · -- Non-improving case
    refine ⟨h.valid, h.nonneg, h.rep, h.src_lt, h.src_mem, h.sett_nodup, h.sett_lt, h.sett_mem,
      h.seen_lt, h.src_tent, h.L_bound, h.sett_tent, h.tent_bound, h.unsettled_ge, ?_, ?_,
      h.reach, h.par_inv, ?_, ?_⟩
    · intro _
      simp only [dijCoreRelaxSkip]
      exact ⟨hcur_sett, hcur_last, hcur_tent, by omega, hextra_le⟩
    · intro x dx hx htdx j hj hcond hmemA
      simp only [dijCoreRelaxSkip] at hx htdx hcond ⊢
      by_cases hcur_j : x = st.cur ∧ j = st.edgePos
      · obtain ⟨rfl, rfl⟩ := hcur_j
        rw [hcur_tent] at htdx; cases htdx
        -- `¬ shouldRelax` while `v ∈ A`
        change v ∈ A at hmemA
        by_cases hvs : v ∈ st.sett
        · obtain ⟨dv, hdv, hdvL, -⟩ := h.sett_tent v hvs
          exact ⟨dv, hdv, by omega⟩
        · cases htv : st.tent v with
          | none =>
            exfalso; apply himp
            exact ⟨hmemA, hvs, by simp [htv]⟩
          | some dv =>
            have hge : dv ≤ st.L + w := by
              by_contra hlt
              apply himp
              exact ⟨hmemA, hvs, by simp [htv]; omega⟩
            exact ⟨dv, rfl, hge⟩
      · have hcond_old : st.scanning = true ∧ x = st.cur → j < st.edgePos := by
          rintro ⟨_, rfl⟩
          have := hcond ⟨hscan, rfl⟩
          have : j ≠ st.edgePos := fun hj' => hcur_j ⟨rfl, hj'⟩
          omega
        exact h.relaxed x dx hx htdx j hj hcond_old hmemA
    · have hacc := h.accesses_eq
      simp only [hscan, ↓reduceIte] at hacc
      simp only [dijCoreRelaxSkip, hscan, ↓reduceIte]
      omega
    · change ((Finset.range G.n).filter fun v => st.tent v ≠ none).card ≤ 1 + (st.accesses + 1)
      exact Nat.le_trans h.seen_card (by omega)

theorem DijInv.extra {G : Graph} {W : ℕ → List (ℕ × ℕ)} {extraDeg : ℕ → ℕ}
    {A : Finset ℕ} {u : ℕ} {st : DijCore} (h : DijInv G W extraDeg A u st)
    (hscan : st.scanning = true) (hrem : 0 < st.extraRem) :
    DijInv G W extraDeg A u (dijCoreExtra st) := by
  obtain ⟨hcur_sett, hcur_last, hcur_tent, hedge_le, hextra_le⟩ := h.scan_spec hscan
  refine ⟨h.valid, h.nonneg, h.rep, h.src_lt, h.src_mem, h.sett_nodup, h.sett_lt, h.sett_mem,
    h.seen_lt, h.src_tent, h.L_bound, h.sett_tent, h.tent_bound, h.unsettled_ge, ?_, h.relaxed,
    h.reach, h.par_inv, ?_, ?_⟩
  · intro _
    simp only [dijCoreExtra]
    exact ⟨hcur_sett, hcur_last, hcur_tent, hedge_le, by omega⟩
  · have hacc := h.accesses_eq
    simp only [hscan, ↓reduceIte] at hacc
    simp only [dijCoreExtra, hscan, ↓reduceIte]
    omega
  · change ((Finset.range G.n).filter fun v => st.tent v ≠ none).card ≤ 1 + (st.accesses + 1)
    exact Nat.le_trans h.seen_card (by omega)

theorem DijInv.finishScan {G : Graph} {W : ℕ → List (ℕ × ℕ)} {extraDeg : ℕ → ℕ}
    {A : Finset ℕ} {u : ℕ} {st : DijCore} (h : DijInv G W extraDeg A u st)
    (hscan : st.scanning = true) (he : st.edgePos = (W st.cur).length) (hr : st.extraRem = 0) :
    DijInv G W extraDeg A u (dijCoreFinish st) := by
  refine ⟨h.valid, h.nonneg, h.rep, h.src_lt, h.src_mem, h.sett_nodup, h.sett_lt, h.sett_mem,
    h.seen_lt, h.src_tent, h.L_bound, h.sett_tent, h.tent_bound, h.unsettled_ge,
    by simp [dijCoreFinish], ?_, h.reach, h.par_inv, ?_, h.seen_card⟩
  · intro x dx hx htdx k hk _ hmemA
    exact h.relaxed x dx hx htdx k hk (fun ⟨_, hxc⟩ => by subst hxc; omega) hmemA
  · have hacc := h.accesses_eq
    simp only [hscan, ↓reduceIte, he, Nat.sub_self, hr, Nat.add_zero] at hacc
    simpa [dijCoreFinish] using hacc

/-! ### Exact distances, balls, shortest-path trees, and degree accounting -/

/-- When `scanning = false`, every settled vertex has exact distance `tent v` in `G[A]`. -/
theorem DijInv.dist_of_settled {G : Graph} {W : ℕ → List (ℕ × ℕ)} {extraDeg : ℕ → ℕ}
    {A : Finset ℕ} {u : ℕ} {st : DijCore} (h : DijInv G W extraDeg A u st)
    (hns : st.scanning = false) {v dv : ℕ} (hv : v ∈ st.sett) (htv : st.tent v = some dv) :
    (G.induce A).dist u v = ((dv : ℝ) : EReal) := by
  apply le_antisymm
  · obtain ⟨p, hp, hwp⟩ := h.reach v dv htv
    have hle := Graph.dist_le_weight hp
    rw [hwp] at hle
    exact_mod_cast hle
  · refine Graph.le_dist_iff.2 fun p hp => ?_
    have h1 := (h.path_lower_bound hns le_rfl h.unsettled_ge hp).1 dv hv htv
    exact_mod_cast h1

/-- When `scanning = false`, any lower bound `K ≥ L` on the heap lower-bounds the distance of
every unsettled vertex. -/
theorem DijInv.dist_of_unsettled {G : Graph} {W : ℕ → List (ℕ × ℕ)} {extraDeg : ℕ → ℕ}
    {A : Finset ℕ} {u : ℕ} {st : DijCore} (h : DijInv G W extraDeg A u st)
    (hns : st.scanning = false) {K : ℕ} (hLK : st.L ≤ K)
    (hQ : ∀ w dw, w ∉ st.sett → st.tent w = some dw → K ≤ dw) {v : ℕ} (hv : v ∉ st.sett) :
    ((K : ℝ) : EReal) ≤ (G.induce A).dist u v := by
  refine Graph.le_dist_iff.2 fun p hp => ?_
  have h1 := (h.path_lower_bound hns hLK hQ hp).2 hv
  have h2 : (K : ℝ) ≤ ((G.induce A).weight p : ℝ) := by exact_mod_cast h1
  exact EReal.coe_le_coe_iff.mpr h2

/-- When `scanning = false` and the heap is empty, no unsettled vertex is reachable from `u` in `G[A]`. -/
theorem DijInv.not_reaches_of_empty {G : Graph} {W : ℕ → List (ℕ × ℕ)} {extraDeg : ℕ → ℕ}
    {A : Finset ℕ} {u : ℕ} {st : DijCore} (h : DijInv G W extraDeg A u st)
    (hns : st.scanning = false) (hemp : st.heapEmpty) {v : ℕ} (hv : v ∉ st.sett) :
    ¬ (G.induce A).Reaches u v := by
  rintro ⟨p, hp⟩
  let K := max st.L ((G.induce A).weight p).toNat + 1
  have hQ : ∀ w dw, w ∉ st.sett → st.tent w = some dw → K ≤ dw := by
    intro w dw hnw htw
    rw [hemp w hnw] at htw; simp at htw
  have h1 := (h.path_lower_bound hns (by omega) hQ hp).2 hv
  have hnn := Graph.weight_nonneg_of_isNonneg (Graph.isNonneg_induce h.nonneg A) p
  omega

theorem DijInv.dist_eq_top_of_empty {G : Graph} {W : ℕ → List (ℕ × ℕ)} {extraDeg : ℕ → ℕ}
    {A : Finset ℕ} {u : ℕ} {st : DijCore} (h : DijInv G W extraDeg A u st)
    (hns : st.scanning = false) (hemp : st.heapEmpty) {v : ℕ} (hv : v ∉ st.sett) :
    (G.induce A).dist u v = ⊤ :=
  Graph.dist_eq_top_iff.2 (h.not_reaches_of_empty hns hemp hv)

/-- **Out-ball characterization.** When `scanning = false`, `L ≤ r`, and either the heap is empty
or every heap key exceeds `r`, the settled vertices are exactly `ballOut (G.induce A) u r`. -/
theorem DijInv.settled_eq_ballOut {G : Graph} {W : ℕ → List (ℕ × ℕ)} {extraDeg : ℕ → ℕ}
    {A : Finset ℕ} {u : ℕ} {st : DijCore} (h : DijInv G W extraDeg A u st)
    (hns : st.scanning = false) {r : ℕ} (hLr : st.L ≤ r)
    (hstop : st.heapEmpty ∨ ∀ w dw, w ∉ st.sett → st.tent w = some dw → r < dw) :
    st.sett.toFinset = (G.induce A).ballOut u (r : ℝ) := by
  ext v
  rw [List.mem_toFinset, Graph.ballOut, Finset.mem_filter, Finset.mem_range]
  change v ∈ st.sett ↔ v < G.n ∧ (G.induce A).dist u v ≤ ((r : ℝ) : EReal)
  constructor
  · intro hv
    obtain ⟨dv, hdv, hdvL, -⟩ := h.sett_tent v hv
    refine ⟨h.sett_lt v hv, ?_⟩
    rw [h.dist_of_settled hns hv hdv]
    exact EReal.coe_le_coe_iff.mpr (by exact_mod_cast le_trans hdvL hLr)
  · rintro ⟨_, hdist⟩
    by_contra hnv
    rcases hstop with hemp | hgt
    · rw [h.dist_eq_top_of_empty hns hemp hnv] at hdist
      exact not_le_of_gt (EReal.coe_lt_top (r : ℝ)) hdist
    · have hK : ∀ w dw, w ∉ st.sett → st.tent w = some dw → r + 1 ≤ dw :=
        fun w dw hnw htw => hgt w dw hnw htw
      have hlb := h.dist_of_unsettled hns (by omega) hK hnv
      have hle : (((r + 1 : ℕ) : ℝ) : EReal) ≤ ((r : ℝ) : EReal) := le_trans hlb hdist
      rw [EReal.coe_le_coe_iff] at hle
      have : (r + 1 : ℕ) ≤ r := by exact_mod_cast hle
      omega

/-- **In-ball characterization** (for backward growing on `G.reverse`). -/
theorem DijInv.settled_eq_ballIn {G : Graph} {W : ℕ → List (ℕ × ℕ)} {extraDeg : ℕ → ℕ}
    {A : Finset ℕ} {u : ℕ} {st : DijCore} (h : DijInv G.reverse W extraDeg A u st)
    (hns : st.scanning = false) {r : ℕ} (hLr : st.L ≤ r)
    (hstop : st.heapEmpty ∨ ∀ w dw, w ∉ st.sett → st.tent w = some dw → r < dw) :
    st.sett.toFinset = (G.induce A).ballIn u (r : ℝ) := by
  have hvalidG : G.IsValid := by
    have hrr : G.reverse.reverse = G := by
      cases G; simp [Graph.reverse, List.map_map, Function.comp_def]
    rw [← hrr]; exact h.valid.reverse
  rw [h.settled_eq_ballOut hns hLr hstop, Graph.reverse_induce,
    (hvalidG.induce A).ballIn_eq_ballOut_reverse]

/-- **Parent path inside `G[sett]`.** Every settled vertex `v` has a simple path from `u` to `v`
inside `G[sett]` following `st.par` whose weight equals `tent v`. -/
theorem DijInv.parent_path_in_settled {G : Graph} {W : ℕ → List (ℕ × ℕ)} {extraDeg : ℕ → ℕ}
    {A : Finset ℕ} {u : ℕ} {st : DijCore} (h : DijInv G W extraDeg A u st)
    {v dv : ℕ} (hv : v ∈ st.sett) (htv : st.tent v = some dv) :
    ∃ p, (G.induce st.sett.toFinset).IsPathFromTo u v p ∧ p.Nodup ∧
      (∀ x ∈ p, x ∈ st.sett ∧ st.sett.idxOf x ≤ st.sett.idxOf v) ∧
      (G.induce st.sett.toFinset).weight p = (dv : ℤ) ∧
      (∀ (i : ℕ) (hi : i + 1 < p.length), st.par p[i + 1] = p[i]) := by
  -- Strong induction on `st.sett.idxOf v`
  suffices ∀ k v dv, st.sett.idxOf v = k → v ∈ st.sett → st.tent v = some dv →
      ∃ p, (G.induce st.sett.toFinset).IsPathFromTo u v p ∧ p.Nodup ∧
        (∀ x ∈ p, x ∈ st.sett ∧ st.sett.idxOf x ≤ st.sett.idxOf v) ∧
        (G.induce st.sett.toFinset).weight p = (dv : ℤ) ∧
        (∀ (i : ℕ) (hi : i + 1 < p.length), st.par p[i + 1] = p[i]) from
    this (st.sett.idxOf v) v dv rfl hv htv
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro v dv hk hv htv
    by_cases hvu : v = u
    · subst hvu
      rw [h.src_tent] at htv; cases htv
      refine ⟨[v], Graph.isPathFromTo_singleton (h.sett_lt v hv), List.nodup_singleton v, ?_,
        by simp [Graph.weight_singleton], by intro i hi; simp at hi⟩
      intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact ⟨hv, le_rfl⟩
    · obtain ⟨dp, hps, htp, hedge, hle, hidx⟩ := h.par_inv v dv hvu htv
      have hidx_lt : st.sett.idxOf (st.par v) < k := hk ▸ hidx hv
      obtain ⟨q, hq, hqnd, hqmem, hqw, hqpar⟩ :=
        ih (st.sett.idxOf (st.par v)) hidx_lt (st.par v) dp rfl hps htp
      -- Edge `(par v, v)` lies in `G.induce st.sett.toFinset`
      simp only [Graph.induce, List.mem_filter, decide_eq_true_eq] at hedge
      have hedge_s : (st.par v, v, ((dv - dp : ℕ) : ℤ)) ∈ (G.induce st.sett.toFinset).edges := by
        simp only [Graph.induce, List.mem_filter, decide_eq_true_eq, List.mem_toFinset]
        exact ⟨hedge.1, hps, hv⟩
      have hadj_s : (G.induce st.sett.toFinset).Adj (st.par v) v := ⟨_, hedge_s⟩
      have hv_not_q : v ∉ q := by
        intro hvq
        have := (hqmem v hvq).2
        omega
      have hnd' : (q ++ [v]).Nodup := by
        rw [List.nodup_append]
        refine ⟨hqnd, List.nodup_singleton v, ?_⟩
        intro a ha b hb
        simp only [List.mem_singleton] at hb; subst hb
        exact fun heq => hv_not_q (heq ▸ ha)
      refine ⟨q ++ [v], Graph.isPathFromTo_append_singleton hq hadj_s (h.sett_lt v hv), hnd', ?_, ?_, ?_⟩
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · obtain ⟨h1, h2⟩ := hqmem x hx
          exact ⟨h1, le_trans h2 (by omega)⟩
        · simp only [List.mem_singleton] at hx; subst hx; exact ⟨hv, le_rfl⟩
      · rw [Graph.weight_append_singleton hq.2.2, hqw,
          (h.valid.induce st.sett.toFinset).wt_eq_of_mem hedge_s]
        omega
      · intro i hi
        simp only [List.length_append, List.length_singleton] at hi
        by_cases hlt : i + 1 < q.length
        · rw [List.getElem_append_left hlt, List.getElem_append_left (by omega)]
          exact hqpar i hlt
        · have heq : i + 1 = q.length := by omega
          have hi_lt : i < q.length := by omega
          rw [List.getElem_append_right (by omega), List.getElem_append_left hi_lt]
          simp only [show i + 1 - q.length = 0 by omega, List.getElem_singleton]
          have hlast := hq.2.2
          rw [List.getLast?_eq_getElem?] at hlast
          have hqne : 0 < q.length := by omega
          rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at hlast
          have : i = q.length - 1 := by omega
          subst this
          exact hlast.symm

/-- **Shortest-path tree on `G[sett]`.** Whenever `scanning = false`, `st.par` is a shortest-path
tree of `G[sett]` rooted at `u`, and distances in `G[sett]` agree with distances in `G[A]`. -/
theorem DijInv.isSPT_settled {G : Graph} {W : ℕ → List (ℕ × ℕ)} {extraDeg : ℕ → ℕ}
    {A : Finset ℕ} {u : ℕ} {st : DijCore} (h : DijInv G W extraDeg A u st)
    (hns : st.scanning = false) (hu_sett : u ∈ st.sett) :
    (G.induce st.sett.toFinset).IsSPT u st.par ∧
    ∀ v ∈ st.sett, (G.induce st.sett.toFinset).dist u v = (G.induce A).dist u v := by
  have hsub : st.sett.toFinset ⊆ A := by
    intro x hx; exact h.sett_mem x (List.mem_toFinset.mp hx)
  have hdist_eq : ∀ v ∈ st.sett,
      (G.induce st.sett.toFinset).dist u v = (G.induce A).dist u v := by
    intro v hv
    obtain ⟨dv, hdv, -, -⟩ := h.sett_tent v hv
    rw [h.dist_of_settled hns hv hdv]
    apply le_antisymm
    · obtain ⟨p, hp, -, -, hwp, -⟩ := h.parent_path_in_settled hv hdv
      have hle := Graph.dist_le_weight hp
      rw [hwp] at hle
      exact_mod_cast hle
    · refine Graph.le_dist_iff.2 fun p hp => ?_
      obtain ⟨hpA, hwA⟩ := Graph.isPath_induce_of_subset hsub hp.1
      have h1 := (h.path_lower_bound hns le_rfl h.unsettled_ge ⟨hpA, hp.2.1, hp.2.2⟩).1 dv hv hdv
      rw [hwA] at h1
      exact_mod_cast h1
  refine ⟨?_, hdist_eq⟩
  intro v ⟨p, hp⟩
  -- Every vertex reachable from `u` in `G[sett]` belongs to `st.sett`
  have hv_sett : v ∈ st.sett := by
    cases hpe : p with
    | nil => exact absurd hpe hp.1.1
    | cons a rest =>
      cases rest with
      | nil =>
        have ha : a = u := by simpa [hpe] using hp.2.1
        have hv' : a = v := by simpa [hpe] using hp.2.2
        subst ha; subst hv'; exact hu_sett
      | cons b rest' =>
        have hpne : (a :: b :: rest') ≠ [] := by simp
        have hpeq : (a :: b :: rest') = (a :: b :: rest').dropLast ++ [v] := by
          have hlast := hp.2.2; rw [hpe] at hlast
          have hgl := List.getLast?_eq_some_getLast hpne
          rw [hgl, Option.some.injEq] at hlast
          rw [← hlast]; exact (List.dropLast_append_getLast hpne).symm
        have hch := hp.1.2.2
        rw [hpe, hpeq] at hch
        have hdl_ne : (a :: b :: rest').dropLast ≠ [] := by simp
        have hadj : ∃ x, (G.induce st.sett.toFinset).Adj x v := by
          have : ∀ (q : List ℕ), q ≠ [] → (q ++ [v]).IsChain (G.induce st.sett.toFinset).Adj →
              ∃ x, (G.induce st.sett.toFinset).Adj x v := by
            intro q hq hc
            induction q with
            | nil => exact absurd rfl hq
            | cons y ys ihq =>
              cases ys with
              | nil => exact ⟨y, List.isChain_pair.mp hc⟩
              | cons z zs => exact ihq (by simp) (List.isChain_cons_cons.mp hc).2
          exact this _ hdl_ne hch
        obtain ⟨x, hadj⟩ := hadj
        rw [Graph.adj_induce] at hadj
        exact List.mem_toFinset.mp hadj.2.2
  obtain ⟨dv, hdv, -, -⟩ := h.sett_tent v hv_sett
  obtain ⟨q, hq, hqnd, -, hqw, hqpar⟩ := h.parent_path_in_settled hv_sett hdv
  refine ⟨q, hq, hqnd, ?_, hqpar⟩
  rw [hqw, hdist_eq v hv_sett, h.dist_of_settled hns hv_sett hdv]
  simp

/-- **Shortest-path tree on `G[A]`** when the heap is empty. -/
theorem DijInv.isSPT_induce_of_empty {G : Graph} {W : ℕ → List (ℕ × ℕ)} {extraDeg : ℕ → ℕ}
    {A : Finset ℕ} {u : ℕ} {st : DijCore} (h : DijInv G W extraDeg A u st)
    (hns : st.scanning = false) (hemp : st.heapEmpty) :
    (G.induce A).IsSPT u st.par := by
  have hsub : st.sett.toFinset ⊆ A := fun x hx => h.sett_mem x (List.mem_toFinset.mp hx)
  intro v hv_reach
  have hv_sett : v ∈ st.sett := by
    by_contra hnv
    exact h.not_reaches_of_empty hns hemp hnv hv_reach
  obtain ⟨dv, hdv, -, -⟩ := h.sett_tent v hv_sett
  obtain ⟨q, hq, hqnd, -, hqw, hqpar⟩ := h.parent_path_in_settled hv_sett hdv
  obtain ⟨hqA, hqwA⟩ := Graph.isPath_induce_of_subset hsub hq.1
  refine ⟨q, ⟨hqA, hq.2.1, hq.2.2⟩, hqnd, ?_, hqpar⟩
  rw [hqwA, hqw, h.dist_of_settled hns hv_sett hdv]
  simp

/-- **Full-graph correctness** when `A = Finset.range G.n` and the heap is empty. -/
theorem DijInv.isSPT_full_of_empty {G : Graph} {W : ℕ → List (ℕ × ℕ)} {extraDeg : ℕ → ℕ}
    {u : ℕ} {st : DijCore} (h : DijInv G W extraDeg (Finset.range G.n) u st)
    (hns : st.scanning = false) (hemp : st.heapEmpty) :
    G.IsSPT u st.par ∧
    (∀ v < G.n, v ∈ st.sett ↔ G.Reaches u v) ∧
    (∀ v dv, v ∈ st.sett → st.tent v = some dv → G.dist u v = ((dv : ℝ) : EReal)) ∧
    (∀ v, v ∉ st.sett → G.dist u v = ⊤) := by
  have hind : G.induce (Finset.range G.n) = G := Graph.induce_range_eq h.valid
  have hspt := h.isSPT_induce_of_empty hns hemp
  rw [hind] at hspt
  refine ⟨hspt, ?_, ?_, ?_⟩
  · intro v _
    constructor
    · intro hv
      obtain ⟨dv, hdv, -, -⟩ := h.sett_tent v hv
      obtain ⟨p, hp, -⟩ := h.reach v dv hdv
      rw [hind] at hp
      exact ⟨p, hp⟩
    · intro hreach
      by_contra hnv
      have := h.not_reaches_of_empty hns hemp hnv
      rw [hind] at this
      exact this hreach
  · intro v dv hv htv
    have := h.dist_of_settled hns hv htv
    rwa [hind] at this
  · intro v hnv
    have := h.dist_eq_top_of_empty hns hemp hnv
    rwa [hind] at this

/-! ### Degree accounting for Section 4.2 and Lemma 4.10 -/

/-- When `extraDeg = G.inDeg`, the sum over `sett` is `G.degSum st.sett.toFinset`. -/
theorem DijInv.degSum_eq {G : Graph} {W : ℕ → List (ℕ × ℕ)} {A : Finset ℕ} {u : ℕ}
    {st : DijCore} (h : DijInv G W G.inDeg A u st) :
    (st.scanning = false → st.accesses = G.degSum st.sett.toFinset) ∧
    st.accesses ≤ G.degSum st.sett.toFinset := by
  have hsum : ∑ v ∈ st.sett.toFinset, ((W v).length + G.inDeg v) = G.degSum st.sett.toFinset := by
    unfold Graph.degSum Graph.deg
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [h.rep.2.2 v (h.sett_lt v (List.mem_toFinset.mp hv))]
  have hacc := h.accesses_eq
  rw [hsum] at hacc
  constructor
  · intro hns; simpa [hns] using hacc
  · cases hsc : st.scanning <;> simp only [hsc, Bool.false_eq_true, ↓reduceIte] at hacc <;> omega

/-- Every seen vertex other than `u` has at least one incoming edge in `G`, hence `deg_G(v) ≥ 1`. -/
theorem DijInv.deg_pos_of_ne_src {G : Graph} {W : ℕ → List (ℕ × ℕ)} {A : Finset ℕ} {u : ℕ}
    {st : DijCore} (h : DijInv G W G.inDeg A u st) {v d : ℕ}
    (hne : v ≠ u) (htv : st.tent v = some d) :
    0 < (W v).length + G.inDeg v := by
  obtain ⟨dp, -, -, hedge, -, -⟩ := h.par_inv v d hne htv
  simp only [Graph.induce, List.mem_filter, decide_eq_true_eq] at hedge
  have hin : 0 < G.inDeg v := by
    unfold Graph.inDeg
    rw [List.length_pos_iff_exists_mem]
    exact ⟨(st.par v, v, ((d - dp : ℕ) : ℤ)), List.mem_filter.mpr ⟨hedge.1, by simp⟩⟩
  omega

end NegSSSP.Dijkstra
