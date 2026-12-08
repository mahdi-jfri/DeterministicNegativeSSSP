module

public import NegSSSP.Dijkstra.Abstract
public import NegSSSP.Dijkstra.Heap
public import WordRAM.Std.Adjacency

/-!
# Word-RAM memory layout for weighted graphs and Dijkstra's state

This file defines the separation-logic memory layouts shared across all Dijkstra procedures:

* `Assn.wadj o b wt n W`: weighted adjacency arrays of a nonnegative-weight graph — `Assn.adj`
  (`WordRAM/Std/Adjacency.lean`) for offsets and targets, plus a third array at `wt` holding the
  nonnegative weights in the same order as the targets.
* `dijStateSize n := 7 * n + 10`: contiguous scratch-block size for a stepwise Dijkstra run.
  The block at `st` holds seven arrays of length `n` (`dist`, `par`, `state`, `arr`, `pos`,
  `settled`, `touched`) followed by a 10-word header `dijHdr`.
* `DijRaw`, `DijRep`, `Assn.dijRaw`, `Assn.dijState`: single-existential representation of an
  abstract `DijCore` in memory, together with bridge lemmas (`DijRep.heapEmpty_iff`,
  `DijRep.isMinUnsettled_root`, `DijRep.nTouched_eq_seen_card`) and block splitting/joining lemmas
  for `dijStart` and `dijCleanup`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace NegSSSP.Dijkstra

open NegSSSP

/-! ### Weighted adjacency arrays -/

theorem length_adjOfW (W : ℕ → List (ℕ × ℕ)) (u : ℕ) : (adjOfW W u).length = (W u).length := by
  simp [adjOfW]

theorem length_wtOfW (W : ℕ → List (ℕ × ℕ)) (u : ℕ) : (wtOfW W u).length = (W u).length := by
  simp [wtOfW]

theorem start_wtOfW (W : ℕ → List (ℕ × ℕ)) (u : ℕ) :
    start (wtOfW W) u = start (adjOfW W) u := by
  simp [start, length_adjOfW, length_wtOfW]

theorem length_targets_wtOfW (n : ℕ) (W : ℕ → List (ℕ × ℕ)) :
    (targets n (wtOfW W)).length = start (adjOfW W) n := by
  rw [length_targets, start_wtOfW]

theorem targets_adjOfW_getD {n : ℕ} {W : ℕ → List (ℕ × ℕ)} {u r : ℕ}
    (hu : u < n) (hr : r < (W u).length) :
    (targets n (adjOfW W)).getD (start (adjOfW W) u + r) 0 = ((W u)[r]).1 := by
  rw [targets_getD hu (by rw [length_adjOfW]; exact hr)]
  simp [adjOfW, List.getElem?_eq_getElem hr]

theorem targets_wtOfW_getD {n : ℕ} {W : ℕ → List (ℕ × ℕ)} {u r : ℕ}
    (hu : u < n) (hr : r < (W u).length) :
    (targets n (wtOfW W)).getD (start (adjOfW W) u + r) 0 = ((W u)[r]).2 := by
  rw [← start_wtOfW, targets_getD hu (by rw [length_wtOfW]; exact hr)]
  simp [wtOfW, List.getElem?_eq_getElem hr]

theorem start_adjOfW_eq_m {G : Graph} {W : ℕ → List (ℕ × ℕ)}
    (hv : G.IsValid) (hrep : RepresentsGraph G W) :
    start (adjOfW W) G.n = G.m := by
  have hsum : start (adjOfW W) G.n = ∑ u ∈ Finset.range G.n, G.outDeg u := by
    rw [start, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [length_adjOfW, hrep.2.2 u (Finset.mem_range.mp hu)]
  rw [hsum]
  -- `∑ u < n, outDeg u = G.edges.length`
  have haux : ∀ (l : List (ℕ × ℕ × ℤ)), (∀ e ∈ l, e.1 < G.n) →
      ∑ u ∈ Finset.range G.n, (l.filter fun e => e.1 = u).length = l.length := by
    intro l hl
    induction l with
    | nil => simp
    | cons e es ih =>
      have he : e.1 < G.n := hl e (by simp)
      have hes : ∀ x ∈ es, x.1 < G.n := fun x hx => hl x (List.mem_cons_of_mem e hx)
      have hstep : ∑ u ∈ Finset.range G.n, ((e :: es).filter fun x => x.1 = u).length =
          (∑ u ∈ Finset.range G.n, (es.filter fun x => x.1 = u).length) + 1 := by
        have hsplit : ∀ u, ((e :: es).filter fun x => x.1 = u).length =
            (es.filter fun x => x.1 = u).length + if e.1 = u then 1 else 0 := by
          intro u; simp only [List.filter_cons, decide_eq_true_eq]
          split_ifs <;> simp
        simp_rw [hsplit, Finset.sum_add_distrib]
        congr 1
        simp [Finset.sum_ite_eq, Finset.mem_range.mpr he]
      rw [hstep, ih hes, List.length_cons]
  exact haux G.edges (fun e he => (hv.1 e he).1)

/-- Weighted adjacency arrays of a nonnegative-weight graph: `Assn.adj` for offsets and targets,
plus the weights array at `wt` in the same order as the targets. -/
def wadj (o b wt n : ℕ) (W : ℕ → List (ℕ × ℕ)) : Assn :=
  Assn.adj o b n (adjOfW W) * Assn.list wt (targets n (wtOfW W))

theorem wadj_eq (o b wt n : ℕ) (W : ℕ → List (ℕ × ℕ)) :
    wadj o b wt n W =
      Assn.list o (offsets n (adjOfW W)) * Assn.list b (targets n (adjOfW W)) *
        Assn.list wt (targets n (wtOfW W)) := rfl

theorem noDebt_wadj (o b wt n : ℕ) (W : ℕ → List (ℕ × ℕ)) : Assn.NoDebt (wadj o b wt n W) :=
  ((Assn.noDebt_list _ _).mul (Assn.noDebt_list _ _)).mul (Assn.noDebt_list _ _)

instance affine_wadj {o b wt n : ℕ} {W : ℕ → List (ℕ × ℕ)} : Affine (wadj o b wt n W) :=
  ⟨noDebt_wadj o b wt n W⟩

/-! ### Secondary offset list and vertex marks -/

/-- A valid secondary offset array of length `n + 1` (non-decreasing), whose difference
`off2[v + 1] - off2[v]` gives `extraDeg v`. -/
def ValidOff2 (n : ℕ) (off2 : List ℕ) (extraDeg : ℕ → ℕ) : Prop :=
  off2.length = n + 1 ∧ ∀ v < n, off2.getD v 0 ≤ off2.getD (v + 1) 0 ∧
    off2.getD (v + 1) 0 - off2.getD v 0 = extraDeg v

theorem validOff2_offsets (n : ℕ) (W2 : ℕ → List (ℕ × ℕ)) :
    ValidOff2 n (offsets n (adjOfW W2)) (fun v => (W2 v).length) := by
  refine ⟨length_offsets n _, fun v hv => ?_⟩
  rw [offsets_getD _ (by omega), offsets_getD _ (by omega), start_succ, length_adjOfW]
  dsimp only
  exact ⟨by omega, by omega⟩

theorem validOff2_zero (n : ℕ) :
    ValidOff2 n (List.replicate (n + 1) 0) (fun _ => 0) := by
  refine ⟨by simp, fun v hv => ?_⟩
  simp [List.getD_eq_getElem?_getD, hv, show v < n + 1 by omega]

/-- A vertex-set mark array `marks` of length `n` representing `A : Finset ℕ`:
`marks[v] = 1` if `v ∈ A` and `0` otherwise. -/
def ValidMarks (n : ℕ) (A : Finset ℕ) (marks : List ℕ) : Prop :=
  marks.length = n ∧ ∀ v < n, marks.getD v 0 = if v ∈ A then 1 else 0

theorem validMarks_all (n : ℕ) :
    ValidMarks n (Finset.range n) (List.replicate n 1) := by
  refine ⟨by simp, fun v hv => ?_⟩
  simp [List.getD_eq_getElem?_getD, hv, Finset.mem_range.mpr hv]

/-! ### Concrete Dijkstra state in memory -/

/-- Total word size of a contiguous Dijkstra state block for `n` vertices:
seven arrays of length `n` (`dist`, `par`, `state`, `arr`, `pos`, `settled`, `touched`) plus a
10-word header. -/
def dijStateSize (n : ℕ) : ℕ := 7 * n + 10

/-- Concrete array contents of a Dijkstra state in memory (bundled to keep `dijState` a single
`iSup`). -/
structure DijRaw where
  dist : List ℕ
  par : List ℕ
  state : List ℕ
  arr : List ℕ
  pos : List ℕ
  settled : List ℕ
  touched : List ℕ
  sz : ℕ
  nTouched : ℕ
  hdrEdgePos : ℕ
  hdrEdgeEnd : ℕ

/-- The 10-word header stored at `st + 7 * n`. -/
def dijHdr (core : DijCore) (raw : DijRaw) : List ℕ :=
  [raw.sz, core.sett.length, raw.nTouched, if core.scanning then 1 else 0,
   core.cur, raw.hdrEdgePos, raw.hdrEdgeEnd, core.extraRem, core.accesses, core.L]

@[simp, sep_len]
theorem length_dijHdr (core : DijCore) (raw : DijRaw) : (dijHdr core raw).length = 10 := rfl

/-- Representation invariant tying a concrete `DijRaw` in memory to an abstract `DijCore`. -/
structure DijRep (n : ℕ) (W : ℕ → List (ℕ × ℕ)) (core : DijCore) (raw : DijRaw) : Prop where
  dist_len : raw.dist.length = n
  par_len : raw.par.length = n
  state_len : raw.state.length = n
  settled_len : raw.settled.length = n
  touched_len : raw.touched.length = n
  heap_bij : HeapBij n raw.sz raw.arr raw.pos
  heap_ord : HeapOrd raw.sz raw.arr raw.dist
  unseen_spec : ∀ v < n, core.tent v = none →
    raw.state.getD v 0 = 0 ∧ raw.dist.getD v 0 = 0 ∧ raw.par.getD v 0 = 0 ∧ raw.pos.getD v 0 = 0
  queued_spec : ∀ v < n, ∀ d, core.tent v = some d → v ∉ core.sett →
    raw.state.getD v 0 = 1 ∧ raw.dist.getD v 0 = d ∧ raw.par.getD v 0 = core.par v ∧
      raw.pos.getD v 0 ≠ 0
  settled_spec : ∀ v < n, ∀ d, core.tent v = some d → v ∈ core.sett →
    raw.state.getD v 0 = 2 ∧ raw.dist.getD v 0 = d ∧ raw.par.getD v 0 = core.par v ∧
      raw.pos.getD v 0 = 0
  sett_le : core.sett.length ≤ n
  sett_vals : ∀ i < core.sett.length, raw.settled.getD i 0 = core.sett.getD i 0
  sett_tail : ∀ i, core.sett.length ≤ i → i < n → raw.settled.getD i 0 = 0
  touched_le : raw.nTouched ≤ n
  touched_nodup : (raw.touched.take raw.nTouched).Nodup
  touched_lt : ∀ i < raw.nTouched,
    raw.touched.getD i 0 < n ∧ core.tent (raw.touched.getD i 0) ≠ none
  touched_complete : ∀ v < n, core.tent v ≠ none →
    ∃ i < raw.nTouched, raw.touched.getD i 0 = v
  touched_tail : ∀ i, raw.nTouched ≤ i → i < n → raw.touched.getD i 0 = 0
  hdr_scan : core.scanning = true →
    raw.hdrEdgePos = start (adjOfW W) core.cur + core.edgePos ∧
    raw.hdrEdgeEnd = start (adjOfW W) (core.cur + 1)

/-- Owned memory of a concrete `DijRaw` at base address `st`. -/
def dijRawAssn (st n : ℕ) (core : DijCore) (raw : DijRaw) : Assn :=
  Assn.list st raw.dist *
  Assn.list (st + n) raw.par *
  Assn.list (st + 2 * n) raw.state *
  Assn.list (st + 3 * n) raw.arr *
  Assn.list (st + 4 * n) raw.pos *
  Assn.list (st + 5 * n) raw.settled *
  Assn.list (st + 6 * n) raw.touched *
  Assn.list (st + 7 * n) (dijHdr core raw)

/-- Owned memory of an abstract Dijkstra state `core` at base address `st`. -/
def dijState (st n : ℕ) (W : ℕ → List (ℕ × ℕ)) (core : DijCore) : Assn :=
  ⨆ (raw : DijRaw), ⌜DijRep n W core raw⌝ * dijRawAssn st n core raw

theorem noDebt_dijRawAssn (st n : ℕ) (core : DijCore) (raw : DijRaw) :
    Assn.NoDebt (dijRawAssn st n core raw) :=
  (((((((Assn.noDebt_list _ _).mul (Assn.noDebt_list _ _)).mul (Assn.noDebt_list _ _)).mul
    (Assn.noDebt_list _ _)).mul (Assn.noDebt_list _ _)).mul (Assn.noDebt_list _ _)).mul
    (Assn.noDebt_list _ _)).mul (Assn.noDebt_list _ _)

theorem noDebt_dijState (st n : ℕ) (W : ℕ → List (ℕ × ℕ)) (core : DijCore) :
    Assn.NoDebt (dijState st n W core) :=
  Assn.noDebt_iSup fun _ => (Assn.noDebt_pure _).mul (noDebt_dijRawAssn _ _ _ _)

instance affine_dijRawAssn {st n : ℕ} {core : DijCore} {raw : DijRaw} :
    Affine (dijRawAssn st n core raw) := ⟨noDebt_dijRawAssn st n core raw⟩

instance affine_dijState {st n : ℕ} {W : ℕ → List (ℕ × ℕ)} {core : DijCore} :
    Affine (dijState st n W core) := ⟨noDebt_dijState st n W core⟩

/-! ### Key consequences of `DijRep` -/

theorem DijRep.heapEmpty_iff {n : ℕ} {W : ℕ → List (ℕ × ℕ)} {core : DijCore} {raw : DijRaw}
    (hr : DijRep n W core raw) (hseen : ∀ v d, core.tent v = some d → v < n) :
    raw.sz = 0 ↔ core.heapEmpty := by
  constructor
  · intro hsz0 v hnv
    cases htv : core.tent v with
    | none => rfl
    | some d =>
      exfalso
      have hv : v < n := hseen v d htv
      have hpos := (hr.queued_spec v hv d htv hnv).2.2.2
      have hle := hr.heap_bij.pos_le_sz hv
      omega
  · intro hemp
    by_contra hne
    have hpos : 0 < raw.sz := Nat.pos_of_ne_zero hne
    set v := raw.arr.getD 0 0
    have hv : v < n := hr.heap_bij.arr_lt 0 hpos
    have hpv : raw.pos.getD v 0 = 1 := hr.heap_bij.pos_arr 0 hpos
    cases htv : core.tent v with
    | none =>
      have := (hr.unseen_spec v hv htv).2.2.2; omega
    | some d =>
      by_cases hvs : v ∈ core.sett
      · have := (hr.settled_spec v hv d htv hvs).2.2.2; omega
      · rw [hemp v hvs] at htv; simp at htv

theorem DijRep.isMinUnsettled_root {n : ℕ} {W : ℕ → List (ℕ × ℕ)} {core : DijCore} {raw : DijRaw}
    (hr : DijRep n W core raw) (hseen : ∀ v d, core.tent v = some d → v < n)
    (hsz : 0 < raw.sz) :
    core.IsMinUnsettled (raw.arr.getD 0 0) (raw.dist.getD (raw.arr.getD 0 0) 0) := by
  set root := raw.arr.getD 0 0
  have hroot : root < n := hr.heap_bij.arr_lt 0 hsz
  have hproot : raw.pos.getD root 0 = 1 := hr.heap_bij.pos_arr 0 hsz
  have hroot_ns : root ∉ core.sett := by
    intro hs
    cases htv : core.tent root with
    | none => have := (hr.unseen_spec root hroot htv).2.2.2; omega
    | some d => have := (hr.settled_spec root hroot d htv hs).2.2.2; omega
  have hroot_tent : core.tent root = some (raw.dist.getD root 0) := by
    cases htv : core.tent root with
    | none => exfalso; have := (hr.unseen_spec root hroot htv).2.2.2; omega
    | some d => rw [(hr.queued_spec root hroot d htv hroot_ns).2.1]
  refine ⟨hroot_ns, hroot_tent, ?_⟩
  intro w dw hnw htw
  have hw : w < n := hseen w dw htw
  have hqw := hr.queued_spec w hw dw htw hnw
  obtain ⟨i, hi, harri⟩ := (hr.heap_bij.pos_ne_zero_iff hw).mp hqw.2.2.2
  have hmin := hr.heap_ord.root_min hi
  rw [harri, hqw.2.1] at hmin
  exact hmin

theorem DijRep.nTouched_eq_seen_card {n : ℕ} {W : ℕ → List (ℕ × ℕ)} {core : DijCore}
    {raw : DijRaw} (hr : DijRep n W core raw) :
    raw.nTouched = ((Finset.range n).filter fun v => core.tent v ≠ none).card := by
  have hlen : (raw.touched.take raw.nTouched).length = raw.nTouched := by
    rw [List.length_take, hr.touched_len, Nat.min_eq_left hr.touched_le]
  rw [← hlen, ← List.toFinset_card_of_nodup hr.touched_nodup]
  congr 1
  ext v
  simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_range]
  constructor
  · intro hv
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hv
    rw [List.length_take, hr.touched_len, Nat.min_eq_left hr.touched_le] at hi
    rw [List.getElem_take] at hget
    have htle := hr.touched_le
    have heq : raw.touched.getD i 0 = v := by
      rw [List.getD_eq_getElem _ _ (by rw [hr.touched_len]; omega)]; exact hget
    rw [← heq]
    exact hr.touched_lt i hi
  · rintro ⟨hv, hne⟩
    have htle := hr.touched_le
    obtain ⟨i, hi, hget⟩ := hr.touched_complete v hv hne
    rw [List.getD_eq_getElem _ _ (by rw [hr.touched_len]; omega)] at hget
    have hmem : (raw.touched.take raw.nTouched)[i]'(by
        rw [List.length_take, hr.touched_len, Nat.min_eq_left hr.touched_le]; exact hi) = v := by
      rw [List.getElem_take]; exact hget
    rw [← hmem]
    exact List.getElem_mem _

/-! ### Splitting and joining a zeroed `dijStateSize n` block -/

/-- Split `7 * n + 10` zero cells at `st` into the 8 blocks of `dijRawAssn`. -/
theorem zeroBlock_split (st n : ℕ) :
    Assn.list st (List.replicate (dijStateSize n) 0) =
      Assn.list st (List.replicate n 0) *
      Assn.list (st + n) (List.replicate n 0) *
      Assn.list (st + 2 * n) (List.replicate n 0) *
      Assn.list (st + 3 * n) (List.replicate n 0) *
      Assn.list (st + 4 * n) (List.replicate n 0) *
      Assn.list (st + 5 * n) (List.replicate n 0) *
      Assn.list (st + 6 * n) (List.replicate n 0) *
      Assn.list (st + 7 * n) (List.replicate 10 0) := by
  unfold dijStateSize
  rw [list_replicate_split st (7 * n) 10]
  have h1 : Assn.list st (List.replicate (7 * n) 0) =
      Assn.list st (List.replicate (6 * n) 0) * Assn.list (st + 6 * n) (List.replicate n 0) := by
    rw [show 7 * n = 6 * n + n by omega, list_replicate_split]
  have h2 : Assn.list st (List.replicate (6 * n) 0) =
      Assn.list st (List.replicate (5 * n) 0) * Assn.list (st + 5 * n) (List.replicate n 0) := by
    rw [show 6 * n = 5 * n + n by omega, list_replicate_split]
  have h3 : Assn.list st (List.replicate (5 * n) 0) =
      Assn.list st (List.replicate (4 * n) 0) * Assn.list (st + 4 * n) (List.replicate n 0) := by
    rw [show 5 * n = 4 * n + n by omega, list_replicate_split]
  have h4 : Assn.list st (List.replicate (4 * n) 0) =
      Assn.list st (List.replicate (3 * n) 0) * Assn.list (st + 3 * n) (List.replicate n 0) := by
    rw [show 4 * n = 3 * n + n by omega, list_replicate_split]
  have h5 : Assn.list st (List.replicate (3 * n) 0) =
      Assn.list st (List.replicate (2 * n) 0) * Assn.list (st + 2 * n) (List.replicate n 0) := by
    rw [show 3 * n = 2 * n + n by omega, list_replicate_split]
  have h6 : Assn.list st (List.replicate (2 * n) 0) =
      Assn.list st (List.replicate n 0) * Assn.list (st + n) (List.replicate n 0) := by
    rw [show 2 * n = n + n by omega, list_replicate_split]
  rw [h1, h2, h3, h4, h5, h6]

theorem dijRawAssn_eq (st n : ℕ) (core : DijCore) (raw : DijRaw) :
    dijRawAssn st n core raw =
      Assn.list st raw.dist *
      Assn.list (st + n) raw.par *
      Assn.list (st + 2 * n) raw.state *
      Assn.list (st + 3 * n) raw.arr *
      Assn.list (st + 4 * n) raw.pos *
      Assn.list (st + 5 * n) raw.settled *
      Assn.list (st + 6 * n) raw.touched *
      Assn.list (st + 7 * n) (dijHdr core raw) := rfl

theorem dijRawAssn_le_dijState {st n : ℕ} {W : ℕ → List (ℕ × ℕ)} {core : DijCore} {raw : DijRaw}
    (hr : DijRep n W core raw) :
    dijRawAssn st n core raw ≤ dijState st n W core := by
  refine le_trans ?_ (Assn.le_iSup_of raw le_rfl)
  rw [Assn.pure_of_holds hr, one_mul]

end NegSSSP.Dijkstra
