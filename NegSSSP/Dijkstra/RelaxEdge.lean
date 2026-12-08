module

public import NegSSSP.Dijkstra.HeapOps
public import NegSSSP.Dijkstra.Cleanup

/-!
# Relaxing one primary edge (`dijRelaxEdge`)

`dijRelaxEdge (unseenP, decKeyP) (tgt1, wt1, mark, st, n)` reads edge `edgePos` of `cur` from
`tgt1` and `wt1`, advances `edgePos` and `accesses`, and if the head `v` is marked (`mark[v] = 1`,
i.e., `v ∈ A`):
* if `v` is unseen (`state[v] = 0`): delegates to `dijRelaxUnseen`, which records `state[v] := 1`,
  `dist[v] := L + w`, `par[v] := cur`, appends `v` to `touched`, and inserts `v` into the binary
  min-heap via `heapPush`;
* if `v` is in the heap (`state[v] = 1`) and `L + w < dist[v]`: delegates to `dijRelaxDecKey`,
  which updates `dist[v]` and `par[v]` and restores heap order via `heapSiftUp`;
* otherwise leaves the heap and distances unchanged.

It transitions `dijState st n W core` to `dijState st n W (dijCoreRelax A core v w)` in
`O(log₂ n + 1)` steps.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace NegSSSP.Dijkstra

/-- Helper procedure handling the unseen-vertex insertion branch of `dijRelaxEdge`. -/
wram_def dijRelaxUnseen (pushP : ℕ) (st, n, v, w) {
  a1 := st + n
  a2 := a1 + n
  a3 := a2 + n
  a4 := a3 + n
  a6 := a4 + n + n
  hdr := a6 + n
  cur := mem[hdr + 4]
  nd := mem[hdr + 9] + w
  mem[a2 + v] := 1
  mem[st + v] := nd
  mem[a1 + v] := cur
  nt := mem[hdr + 2]
  mem[a6 + nt] := v
  mem[hdr + 2] := nt + 1
  sz := mem[hdr + 0]
  sz := pushP(a3, a4, st, sz, v)
  mem[hdr + 0] := sz
  return 0
}

/-- Helper procedure handling the in-heap decrease-key branch of `dijRelaxEdge`. -/
wram_def dijRelaxDecKey (siftUpP : ℕ) (st, n, v, w) {
  a1 := st + n
  a2 := a1 + n
  a3 := a2 + n
  a4 := a3 + n
  a6 := a4 + n + n
  hdr := a6 + n
  cur := mem[hdr + 4]
  nd := mem[hdr + 9] + w
  mem[st + v] := nd
  mem[a1 + v] := cur
  pv := mem[a4 + v] - 1
  r := siftUpP(a3, a4, st, pv)
  return 0
}

/-- Relax the current primary edge `hdr[5]` of `cur`, checking `mark[v]`. -/
wram_def dijRelaxEdge (unseenP decKeyP : ℕ) (tgt1, wt1, mark, st, n) {
  a1 := st + n
  a2 := a1 + n
  a3 := a2 + n
  a4 := a3 + n
  a6 := a4 + n + n
  hdr := a6 + n
  ePos := mem[hdr + 5]
  v := mem[tgt1 + ePos]
  w := mem[wt1 + ePos]
  mem[hdr + 5] := ePos + 1
  mem[hdr + 8] := mem[hdr + 8] + 1
  if mem[mark + v] {
    stv := mem[a2 + v]
    if stv == 0 {
      r := unseenP(st, n, v, w)
    } else {
      if stv == 1 {
        nd := mem[hdr + 9] + w
        dv := mem[st + v]
        if nd < dv {
          r := decKeyP(st, n, v, w)
        }
      }
    }
  }
  return 0
}

/-! ### Pure `DijRep` transition lemmas -/

theorem DijRep.nTouched_lt_of_unseen {n : ℕ} {W : ℕ → List (ℕ × ℕ)} {core : DijCore} {raw : DijRaw}
    (hr : DijRep n W core raw) {v : ℕ} (hv : v < n) (hnone : core.tent v = none) :
    raw.nTouched < n := by
  rw [hr.nTouched_eq_seen_card]
  have hsub : ((Finset.range n).filter fun x => core.tent x ≠ none) ⊂ Finset.range n := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.filter_subset _ _, ?_⟩
    intro heq
    have hmem : v ∈ (Finset.range n).filter fun x => core.tent x ≠ none := by
      rw [heq]; exact Finset.mem_range.mpr hv
    rw [Finset.mem_filter] at hmem
    exact hmem.2 hnone
  calc ((Finset.range n).filter fun x => core.tent x ≠ none).card
      < (Finset.range n).card := Finset.card_lt_card hsub
    _ = n := Finset.card_range n

theorem dijRep_relax_skip {n : ℕ} {W : ℕ → List (ℕ × ℕ)} {core : DijCore} {raw : DijRaw}
    (hr : DijRep n W core raw) (hscan : core.scanning = true) :
    DijRep n W (dijCoreRelaxSkip core)
      { raw with hdrEdgePos := raw.hdrEdgePos + 1 } := by
  obtain ⟨hpos, hend⟩ := hr.hdr_scan hscan
  refine ⟨hr.dist_len, hr.par_len, hr.state_len, hr.settled_len, hr.touched_len,
    hr.heap_bij, hr.heap_ord, hr.unseen_spec, hr.queued_spec, hr.settled_spec,
    hr.sett_le, hr.sett_vals, hr.sett_tail, hr.touched_le, hr.touched_nodup,
    hr.touched_lt, hr.touched_complete, hr.touched_tail, ?_⟩
  intro _
  simp [dijCoreRelaxSkip, hpos, hend]
  omega

/-- Pure update of `core` for setting `tent v := some (core.L + w)` and `par v := core.cur`
without touching `edgePos` or `accesses` (which `dijRelaxEdge` already incremented). -/
def dijCoreUpdate (core : DijCore) (v w : ℕ) : DijCore :=
  { core with
    tent := Function.update core.tent v (some (core.L + w))
    par := Function.update core.par v core.cur }

theorem dijCoreUpdate_skip (core : DijCore) (v w : ℕ) :
    dijCoreUpdate (dijCoreRelaxSkip core) v w = dijCoreRelaxImprove core v w := rfl

theorem dijRep_insert_unseen {n : ℕ} {W : ℕ → List (ℕ × ℕ)} {core : DijCore} {raw : DijRaw}
    (hr : DijRep n W core raw)
    {v w : ℕ} (hv : v < n) (hnone : core.tent v = none) (hv_ns : v ∉ core.sett)
    {arr' pos' : List ℕ}
    (hbij' : HeapBij n (raw.sz + 1) arr' pos')
    (hord' : HeapOrd (raw.sz + 1) arr' (raw.dist.set v (core.L + w)))
    (hmem' : ∀ x, pos'.getD x 0 = 0 ↔ x ≠ v ∧ raw.pos.getD x 0 = 0) :
    DijRep n W (dijCoreUpdate core v w)
      { dist := raw.dist.set v (core.L + w)
        par := raw.par.set v core.cur
        state := raw.state.set v 1
        arr := arr'
        pos := pos'
        settled := raw.settled
        touched := raw.touched.set raw.nTouched v
        sz := raw.sz + 1
        nTouched := raw.nTouched + 1
        hdrEdgePos := raw.hdrEdgePos
        hdrEdgeEnd := raw.hdrEdgeEnd } := by
  have hnt_lt : raw.nTouched < n := hr.nTouched_lt_of_unseen hv hnone
  have hdl := hr.dist_len
  have hpl := hr.par_len
  have hsl := hr.state_len
  have htl := hr.touched_len
  refine ⟨by simp [hdl], by simp [hpl], by simp [hsl], hr.settled_len, by simp [htl],
    hbij', hord', ?_, ?_, ?_, hr.sett_le, hr.sett_vals, hr.sett_tail, by dsimp only; omega, ?_, ?_, ?_, ?_, ?_⟩
  · -- unseen_spec
    intro x hx hxn
    simp only [dijCoreUpdate] at hxn
    have hxv : x ≠ v := by intro hc; subst hc; simp [Function.update_self] at hxn
    rw [Function.update_of_ne hxv] at hxn
    obtain ⟨h1, h2, h3, h4⟩ := hr.unseen_spec x hx hxn
    dsimp only
    rw [getD_set_ne' hxv, getD_set_ne' hxv, getD_set_ne' hxv]
    exact ⟨h1, h2, h3, (hmem' x).mpr ⟨hxv, h4⟩⟩
  · -- queued_spec
    intro x hx d htd hnx
    simp only [dijCoreUpdate] at htd hnx ⊢
    by_cases hxv : x = v
    · subst hxv
      rw [Function.update_self] at htd; cases htd
      rw [Function.update_self, getD_set_self' (by omega), getD_set_self' (by omega),
        getD_set_self' (by omega)]
      refine ⟨rfl, rfl, rfl, fun h0 => ((hmem' x).mp h0).1 rfl⟩
    · rw [Function.update_of_ne hxv] at htd
      rw [Function.update_of_ne hxv, getD_set_ne' hxv, getD_set_ne' hxv, getD_set_ne' hxv]
      obtain ⟨h1, h2, h3, h4⟩ := hr.queued_spec x hx d htd hnx
      refine ⟨h1, h2, h3, fun h0 => h4 ((hmem' x).mp h0).2⟩
  · -- settled_spec
    intro x hx d htd hxs
    simp only [dijCoreUpdate] at htd hxs ⊢
    have hxv : x ≠ v := fun hc => hv_ns (hc ▸ hxs)
    rw [Function.update_of_ne hxv] at htd
    rw [Function.update_of_ne hxv, getD_set_ne' hxv, getD_set_ne' hxv, getD_set_ne' hxv]
    obtain ⟨h1, h2, h3, h4⟩ := hr.settled_spec x hx d htd hxs
    exact ⟨h1, h2, h3, (hmem' x).mpr ⟨hxv, h4⟩⟩
  · -- touched_nodup
    have htake : (raw.touched.set raw.nTouched v).take (raw.nTouched + 1) =
        raw.touched.take raw.nTouched ++ [v] := by
      refine List.ext_getElem (by simp [htl]; omega) fun j hj1 hj2 => ?_
      simp only [List.length_take, List.length_set, htl] at hj1
      rw [List.getElem_take]
      by_cases hlt : j < raw.nTouched
      · rw [List.getElem_set_ne (by omega), List.getElem_append_left (by simp [htl]; omega),
          List.getElem_take]
      · have hj : j = raw.nTouched := by omega
        subst hj
        rw [List.getElem_set_self, List.getElem_append_right (by simp [htl])]
        simp [htl, Nat.min_eq_left hr.touched_le]
    dsimp only
    rw [htake, List.nodup_append]
    refine ⟨hr.touched_nodup, List.nodup_singleton v, ?_⟩
    intro a ha b hb
    simp only [List.mem_singleton] at hb; subst hb
    intro rfl
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem ha
    rw [List.length_take, htl, Nat.min_eq_left hr.touched_le] at hi
    rw [List.getElem_take] at hget
    have heq : raw.touched.getD i 0 = a := by
      rw [List.getD_eq_getElem _ _ (by omega)]; exact hget
    exact (hr.touched_lt i hi).2 (heq.symm ▸ hnone)
  · -- touched_lt
    intro i hi
    dsimp only at hi
    simp only [dijCoreUpdate]
    by_cases hlt : i < raw.nTouched
    · rw [getD_set_ne' (by omega)]
      obtain ⟨h1, h2⟩ := hr.touched_lt i hlt
      refine ⟨h1, ?_⟩
      by_cases hxv : raw.touched.getD i 0 = v
      · rw [hxv, Function.update_self]; simp
      · rw [Function.update_of_ne hxv]; exact h2
    · have hi' : i = raw.nTouched := by omega
      subst hi'
      rw [getD_set_self' (by omega), Function.update_self]
      exact ⟨hv, by simp⟩
  · -- touched_complete
    intro x hx hne
    simp only [dijCoreUpdate] at hne
    dsimp only
    by_cases hxv : x = v
    · subst hxv
      exact ⟨raw.nTouched, by omega, getD_set_self' (by omega)⟩
    · rw [Function.update_of_ne hxv] at hne
      obtain ⟨i, hi, hget⟩ := hr.touched_complete x hx hne
      exact ⟨i, by omega, by rw [getD_set_ne' (by omega)]; exact hget⟩
  · -- touched_tail
    intro i hge hi
    dsimp only at hge ⊢
    rw [getD_set_ne' (by omega)]
    exact hr.touched_tail i (by omega) hi
  · -- hdr_scan
    exact hr.hdr_scan

theorem dijRep_decKey {n : ℕ} {W : ℕ → List (ℕ × ℕ)} {core : DijCore} {raw : DijRaw}
    (hr : DijRep n W core raw)
    {v w dv : ℕ} (hv : v < n) (htv : core.tent v = some dv) (hv_ns : v ∉ core.sett)
    {arr' pos' : List ℕ}
    (hbij' : HeapBij n raw.sz arr' pos')
    (hord' : HeapOrd raw.sz arr' (raw.dist.set v (core.L + w)))
    (hmem' : ∀ x, pos'.getD x 0 = 0 ↔ raw.pos.getD x 0 = 0) :
    DijRep n W (dijCoreUpdate core v w)
      { dist := raw.dist.set v (core.L + w)
        par := raw.par.set v core.cur
        state := raw.state
        arr := arr'
        pos := pos'
        settled := raw.settled
        touched := raw.touched
        sz := raw.sz
        nTouched := raw.nTouched
        hdrEdgePos := raw.hdrEdgePos
        hdrEdgeEnd := raw.hdrEdgeEnd } := by
  have hdl := hr.dist_len
  have hpl := hr.par_len
  refine ⟨by simp [hdl], by simp [hpl], hr.state_len, hr.settled_len, hr.touched_len,
    hbij', hord', ?_, ?_, ?_, hr.sett_le, hr.sett_vals, hr.sett_tail, hr.touched_le,
    hr.touched_nodup, ?_, ?_, hr.touched_tail, hr.hdr_scan⟩
  · -- unseen_spec
    intro x hx hxn
    simp only [dijCoreUpdate] at hxn
    have hxv : x ≠ v := by intro hc; subst hc; simp [Function.update_self] at hxn
    rw [Function.update_of_ne hxv] at hxn
    obtain ⟨h1, h2, h3, h4⟩ := hr.unseen_spec x hx hxn
    dsimp only
    rw [getD_set_ne' hxv, getD_set_ne' hxv]
    exact ⟨h1, h2, h3, (hmem' x).mpr h4⟩
  · -- queued_spec
    intro x hx d htd hnx
    simp only [dijCoreUpdate] at htd hnx ⊢
    by_cases hxv : x = v
    · subst hxv
      rw [Function.update_self] at htd; cases htd
      rw [Function.update_self, getD_set_self' (by omega), getD_set_self' (by omega)]
      obtain ⟨h1, -, -, h4⟩ := hr.queued_spec x hx dv htv hv_ns
      exact ⟨h1, rfl, rfl, fun h0 => h4 ((hmem' x).mp h0)⟩
    · rw [Function.update_of_ne hxv] at htd
      rw [Function.update_of_ne hxv, getD_set_ne' hxv, getD_set_ne' hxv]
      obtain ⟨h1, h2, h3, h4⟩ := hr.queued_spec x hx d htd hnx
      exact ⟨h1, h2, h3, fun h0 => h4 ((hmem' x).mp h0)⟩
  · -- settled_spec
    intro x hx d htd hxs
    simp only [dijCoreUpdate] at htd hxs ⊢
    have hxv : x ≠ v := fun hc => hv_ns (hc ▸ hxs)
    rw [Function.update_of_ne hxv] at htd
    rw [Function.update_of_ne hxv, getD_set_ne' hxv, getD_set_ne' hxv]
    obtain ⟨h1, h2, h3, h4⟩ := hr.settled_spec x hx d htd hxs
    exact ⟨h1, h2, h3, (hmem' x).mpr h4⟩
  · -- touched_lt
    intro i hi
    obtain ⟨h1, h2⟩ := hr.touched_lt i hi
    refine ⟨h1, ?_⟩
    simp only [dijCoreUpdate]
    by_cases hxv : raw.touched.getD i 0 = v
    · rw [hxv, Function.update_self]; simp
    · rw [Function.update_of_ne hxv]; exact h2
  · -- touched_complete
    intro x hx hne
    simp only [dijCoreUpdate] at hne
    by_cases hxv : x = v
    · subst hxv; exact hr.touched_complete x hx (by simp [htv])
    · rw [Function.update_of_ne hxv] at hne
      exact hr.touched_complete x hx hne

/-- `HeapOrd` is unchanged when updating `dist` at a vertex not currently in the heap (`pos[v] = 0`). -/
theorem heapOrd_set_unseen {n sz v nd : ℕ} {arr pos dist : List ℕ}
    (hb : HeapBij n sz arr pos) (ho : HeapOrd sz arr dist)
    (hpos0 : pos.getD v 0 = 0) :
    HeapOrd sz arr (dist.set v nd) := by
  have hne : ∀ k < sz, arr.getD k 0 ≠ v := by
    intro k hk heq
    have := hb.pos_arr k hk
    rw [heq, hpos0] at this; omega
  intro i hipos hi
  rw [getD_set_ne' (hne _ (by omega)), getD_set_ne' (hne i hi)]
  exact ho i hipos hi

/-! ### Specification and proof of `dijRelaxUnseen` -/

/-- Specification of `dijRelaxUnseen`. -/
def dijRelaxUnseenSpec (w : ℕ) :
    Spec (ℕ × (ℕ → List (ℕ × ℕ)) × DijCore × ℕ × ℕ) where
  pre := fun (n, W, core, v, w0) args =>
    ⨆ (st : ℕ),
      ⌜args = [st, n, v, w0] ∧ st + dijStateSize n < 2 ^ w ∧
        v < n ∧ core.tent v = none ∧ v ∉ core.sett ∧ core.L + w0 < 2 ^ w⌝ *
      dijState st n W core
  post := fun (n, W, core, v, w0) args ret =>
    ⨆ (st : ℕ),
      ⌜args = [st, n, v, w0] ∧ ret = 0⌝ *
      dijState st n W (dijCoreUpdate core v w0)

/-- Explicit step bound for `dijRelaxUnseen`. -/
def dijRelaxUnseenCost (Tpush : ℕ → ℕ) (n : ℕ) : ℕ := Tpush n + 140

theorem dijRelaxUnseen_meets {w : ℕ} {p : Program} {f pushP : ℕ} {Tpush : ℕ → ℕ}
    (hp : p.procs[f]? = some (dijRelaxUnseen pushP))
    (hpush : Meets w p pushP ((heapPushSpec w).withCost fun x _ => Tpush x.1)) :
    Meets w p f ((dijRelaxUnseenSpec w).withCost fun x _ => dijRelaxUnseenCost Tpush x.1) := by
  refine meets_of_dijRaw_only (nOf := fun x => x.1) (WOf := fun x => x.2.1)
    (coreOf := fun x => x.2.2.1)
    (P := fun x args st =>
      args = [st, x.1, x.2.2.2.1, x.2.2.2.2] ∧ st + dijStateSize x.1 < 2 ^ w ∧
      x.2.2.2.1 < x.1 ∧ x.2.2.1.tent x.2.2.2.1 = none ∧
      x.2.2.2.1 ∉ x.2.2.1.sett ∧ x.2.2.1.L + x.2.2.2.2 < 2 ^ w)
    (fun ⟨n, W, core, v, w0⟩ args => rfl) ?_
  sep_enter ⟨n, W, core, v, w0⟩ with hfit hv_lt hnone hv_ns hnd hrep
  have hfit' : st + 7 * n + 10 < 2 ^ w := by unfold dijStateSize at hfit; wr_omega
  have hdl := hrep.dist_len
  have hpl := hrep.par_len
  have hsl := hrep.state_len
  have htl := hrep.touched_len
  have hbij := hrep.heap_bij
  have hord := hrep.heap_ord
  have hposl := hbij.pos_len
  have harrl := hbij.arr_len
  have hpos0 : raw.pos.getD v 0 = 0 := (hrep.unseen_spec v hv_lt hnone).2.2.2
  have hnt_lt : raw.nTouched < n := hrep.nTouched_lt_of_unseen hv_lt hnone
  have hsz_lt : raw.sz < n := lt_of_le_of_lt hrep.sz_le_nTouched hnt_lt
  have hord_set : HeapOrd raw.sz raw.arr (raw.dist.set v (core.L + w0)) :=
    heapOrd_set_unseen hbij hord hpos0
  sep_apply dijRawAssn_eq st n core raw
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  have hhdr_L : (dijHdr core raw)[a6 + n + 9 - (st + 7 * n)]'(by simp [dijHdr]; wr_omega) = core.L := by
    have h9 : a6 + n + 9 - (st + 7 * n) = 9 := by wr_omega
    simp [h9, dijHdr]
  have hhdr_L_lt : (dijHdr core raw)[a6 + n + 9 - (st + 7 * n)]'(by simp [dijHdr]; wr_omega) + w0 < 2 ^ w := by
    rw [hhdr_L]; exact hnd
  sep_step; sep_step
  have hcur_eq : cur = core.cur := by
    have h4 : a6 + n + 4 - (st + 7 * n) = 4 := by wr_omega
    simp [hcur, h4, dijHdr]
  have hnd_eq : nd = core.L + w0 := by
    rw [hnd_1, hhdr_L]
  subst hcur_eq hnd_eq
  sep_step; sep_step; sep_step; sep_step
  have hnt_eq : nt = raw.nTouched := by
    have h2 : a6 + n + 2 - (st + 7 * n) = 2 := by wr_omega
    simp [hnt, h2, dijHdr]
  subst hnt_eq
  sep_step; sep_step; sep_step
  have hsz_eq : sz = raw.sz := by
    have h2 : a6 + n + 2 - (st + 7 * n) = 2 := by wr_omega
    simp [hsz, h2, dijHdr]
  subst hsz_eq
  sep_step from (n, raw.sz, raw.arr, raw.pos, raw.dist.set v (core.L + w0), v)
    with hbij' hord' hmem' hret
  have hrep' := dijRep_insert_unseen hrep hv_lt hnone hv_ns hbij' hord' hmem'
  sep_run
  have hi2 : a2 + v - (st + 2 * n) = v := by wr_omega
  have hi6 : a6 + raw.nTouched - (st + 6 * n) = raw.nTouched := by wr_omega
  have ha3_eq : a2 + n = st + 3 * n := by wr_omega
  have ha4_eq : a4 = st + 4 * n := by wr_omega
  have hh2 : a6 + n + 2 - (st + 7 * n) = 2 := by wr_omega
  rw [hi2, hi6, ha3_eq, ha4_eq, hh2, hret]
  have hhdr_eq :
      ((dijHdr core raw).set 2 (raw.nTouched + 1)).set 0 (raw.sz + 1) =
      dijHdr (dijCoreUpdate core v w0)
        { dist := raw.dist.set v (core.L + w0), par := raw.par.set v core.cur,
          state := raw.state.set v 1, arr := arr', pos := pos',
          settled := raw.settled, touched := raw.touched.set raw.nTouched v,
          sz := raw.sz + 1, nTouched := raw.nTouched + 1,
          hdrEdgePos := raw.hdrEdgePos, hdrEdgeEnd := raw.hdrEdgeEnd } := by
    simp only [dijHdr, dijCoreUpdate]; rfl
  rw [hhdr_eq]
  sep_apply (dijRawAssn_eq st n (dijCoreUpdate core v w0)
    { dist := raw.dist.set v (core.L + w0), par := raw.par.set v core.cur,
      state := raw.state.set v 1, arr := arr', pos := pos',
      settled := raw.settled, touched := raw.touched.set raw.nTouched v,
      sz := raw.sz + 1, nTouched := raw.nTouched + 1,
      hdrEdgePos := raw.hdrEdgePos, hdrEdgeEnd := raw.hdrEdgeEnd }).symm
  sep_apply dijRawAssn_le_dijState hrep'
  sep_entail
  simp only [dijRelaxUnseenCost]; push_cast; wr_omega

/-! ### Specification and proof of `dijRelaxDecKey` -/

/-- Specification of `dijRelaxDecKey`. -/
def dijRelaxDecKeySpec (w : ℕ) :
    Spec (ℕ × (ℕ → List (ℕ × ℕ)) × DijCore × ℕ × ℕ × ℕ) where
  pre := fun (n, W, core, v, w0, dv) args =>
    ⨆ (st : ℕ),
      ⌜args = [st, n, v, w0] ∧ st + dijStateSize n < 2 ^ w ∧
        v < n ∧ core.tent v = some dv ∧ v ∉ core.sett ∧
        core.L + w0 < dv ∧ core.L + w0 < 2 ^ w⌝ *
      dijState st n W core
  post := fun (n, W, core, v, w0, _) args ret =>
    ⨆ (st : ℕ),
      ⌜args = [st, n, v, w0] ∧ ret = 0⌝ *
      dijState st n W (dijCoreUpdate core v w0)

/-- Explicit step bound for `dijRelaxDecKey`. -/
def dijRelaxDecKeyCost (Tsift : ℕ → ℕ) (n : ℕ) : ℕ := Tsift n + 110

theorem dijRelaxDecKey_meets {w : ℕ} {p : Program} {f siftUpP : ℕ} {Tsift : ℕ → ℕ}
    (hp : p.procs[f]? = some (dijRelaxDecKey siftUpP))
    (hsift : Meets w p siftUpP ((heapSiftUpSpec w).withCost fun x _ => Tsift x.1)) :
    Meets w p f ((dijRelaxDecKeySpec w).withCost fun x _ => dijRelaxDecKeyCost Tsift x.1) := by
  refine meets_of_dijRaw_only (nOf := fun x => x.1) (WOf := fun x => x.2.1)
    (coreOf := fun x => x.2.2.1)
    (P := fun x args st =>
      args = [st, x.1, x.2.2.2.1, x.2.2.2.2.1] ∧ st + dijStateSize x.1 < 2 ^ w ∧
      x.2.2.2.1 < x.1 ∧ x.2.2.1.tent x.2.2.2.1 = some x.2.2.2.2.2 ∧
      x.2.2.2.1 ∉ x.2.2.1.sett ∧
      x.2.2.1.L + x.2.2.2.2.1 < x.2.2.2.2.2 ∧ x.2.2.1.L + x.2.2.2.2.1 < 2 ^ w)
    (fun ⟨n, W, core, v, w0, dv⟩ args => rfl) ?_
  sep_enter ⟨n, W, core, v, w0, dv⟩ with hfit hv_lt hdv hv_ns hlt hnd hrep
  have hfit' : st + 7 * n + 10 < 2 ^ w := by unfold dijStateSize at hfit; wr_omega
  have hdl := hrep.dist_len
  have hpl := hrep.par_len
  have hbij := hrep.heap_bij
  have hord := hrep.heap_ord
  have hposl := hbij.pos_len
  have harrl := hbij.arr_len
  obtain ⟨-, hdist_v, -, hpos_ne⟩ := hrep.queued_spec v hv_lt dv hdv hv_ns
  have hord_dec : HeapOrdExceptUp raw.sz raw.arr (raw.dist.set v (core.L + w0))
      (raw.pos.getD v 0 - 1) :=
    heapDecKey_pre hbij hord hdl hv_lt hpos_ne (by rw [hdist_v]; wr_omega)
  have hpos_le : raw.pos.getD v 0 ≤ raw.sz := hbij.pos_le_sz hv_lt
  sep_apply dijRawAssn_eq st n core raw
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  have hhdr_L : (dijHdr core raw)[a6 + n + 9 - (st + 7 * n)]'(by simp [dijHdr]; wr_omega) = core.L := by
    have h9 : a6 + n + 9 - (st + 7 * n) = 9 := by wr_omega
    simp [h9, dijHdr]
  have hhdr_L_lt : (dijHdr core raw)[a6 + n + 9 - (st + 7 * n)]'(by simp [dijHdr]; wr_omega) + w0 < 2 ^ w := by
    rw [hhdr_L]; exact hnd
  sep_step; sep_step
  have hcur_eq : cur = core.cur := by
    have h4 : a6 + n + 4 - (st + 7 * n) = 4 := by wr_omega
    simp [hcur, h4, dijHdr]
  have hnd_eq : nd = core.L + w0 := by
    rw [hnd_1, hhdr_L]
  subst hcur_eq hnd_eq
  sep_step; sep_step; sep_step
  have hpv_eq : pv = raw.pos.getD v 0 - 1 := by
    have hi4 : a4 + v - (st + 4 * n) = v := by wr_omega
    rw [hpv, List.getD_eq_getElem _ _ (by wr_omega)]; congr 2
  subst hpv_eq
  sep_step from (n, raw.sz, raw.arr, raw.pos, raw.dist.set v (core.L + w0),
    raw.pos.getD v 0 - 1) with hbij' hord' hmem'
  have hrep' := dijRep_decKey hrep hv_lt hdv hv_ns hbij' hord' hmem'
  sep_run
  have ha3_eq : a2 + n = st + 3 * n := by wr_omega
  have ha4_eq : a4 = st + 4 * n := by wr_omega
  rw [ha3_eq, ha4_eq]
  have hhdr_eq :
      dijHdr core raw =
      dijHdr (dijCoreUpdate core v w0)
        { dist := raw.dist.set v (core.L + w0), par := raw.par.set v core.cur,
          state := raw.state, arr := arr', pos := pos',
          settled := raw.settled, touched := raw.touched,
          sz := raw.sz, nTouched := raw.nTouched,
          hdrEdgePos := raw.hdrEdgePos, hdrEdgeEnd := raw.hdrEdgeEnd } := by
    simp only [dijHdr, dijCoreUpdate]; rfl
  rw [hhdr_eq]
  sep_apply (dijRawAssn_eq st n (dijCoreUpdate core v w0)
    { dist := raw.dist.set v (core.L + w0), par := raw.par.set v core.cur,
      state := raw.state, arr := arr', pos := pos',
      settled := raw.settled, touched := raw.touched,
      sz := raw.sz, nTouched := raw.nTouched,
      hdrEdgePos := raw.hdrEdgePos, hdrEdgeEnd := raw.hdrEdgeEnd }).symm
  sep_apply dijRawAssn_le_dijState hrep'
  sep_entail
  simp only [dijRelaxDecKeyCost]; push_cast; wr_omega

/-! ### Specification and proof of `dijRelaxEdge` -/

/-- Precondition facts for `dijRelaxEdge`. -/
def DijRelaxEdgePre (w n : ℕ) (W : ℕ → List (ℕ × ℕ)) (A : Finset ℕ) (marks : List ℕ)
    (core : DijCore) (tgt1 wt1 mark st : ℕ) (args : List ℕ) : Prop :=
  args = [tgt1, wt1, mark, st, n] ∧ st + dijStateSize n < 2 ^ w ∧
  ValidMarks n A marks ∧ core.scanning = true ∧ core.cur < n ∧
  core.edgePos < (W core.cur).length ∧
  (∀ e ∈ W core.cur, e.1 < n) ∧
  (∀ x ∈ core.sett, core.tent x ≠ none) ∧
  start (adjOfW W) n < 2 ^ w ∧
  core.accesses + 1 < 2 ^ w ∧
  core.L + ((W core.cur).getD core.edgePos (0, 0)).2 < 2 ^ w

/-- Specification of `dijRelaxEdge`. -/
def dijRelaxEdgeSpec (w : ℕ) :
    Spec (ℕ × (ℕ → List (ℕ × ℕ)) × Finset ℕ × List ℕ × DijCore) where
  pre := fun (n, W, A, marks, core) args =>
    ⨆ (tgt1 : ℕ) (wt1 : ℕ) (mark : ℕ) (st : ℕ),
      ⌜DijRelaxEdgePre w n W A marks core tgt1 wt1 mark st args⌝ *
      Assn.list tgt1 (targets n (adjOfW W)) *
      Assn.list wt1 (targets n (wtOfW W)) *
      Assn.list mark marks *
      dijState st n W core
  post := fun (n, W, A, marks, core) args ret =>
    ⨆ (tgt1 : ℕ) (wt1 : ℕ) (mark : ℕ) (st : ℕ),
      ⌜args = [tgt1, wt1, mark, st, n] ∧ ret = 0⌝ *
      Assn.list tgt1 (targets n (adjOfW W)) *
      Assn.list wt1 (targets n (wtOfW W)) *
      Assn.list mark marks *
      dijState st n W
        (dijCoreRelax A core ((W core.cur).getD core.edgePos (0, 0)).1
          ((W core.cur).getD core.edgePos (0, 0)).2)

/-- Explicit step bound for `dijRelaxEdge`. -/
def dijRelaxEdgeCost (Tunseen Tdec : ℕ → ℕ) (n : ℕ) : ℕ :=
  max (Tunseen n) (Tdec n) + 180

private theorem dijRelaxEdge_meets_raw {w : ℕ} {p : Program} {f unseenP decKeyP : ℕ}
    {Tunseen Tdec : ℕ → ℕ}
    (hp : p.procs[f]? = some (dijRelaxEdge unseenP decKeyP))
    (hunseen : Meets w p unseenP ((dijRelaxUnseenSpec w).withCost fun x _ => Tunseen x.1))
    (hdec : Meets w p decKeyP ((dijRelaxDecKeySpec w).withCost fun x _ => Tdec x.1)) :
    Meets w p f
      { pre := fun (n, W, A, marks, core) args =>
          ⨆ (tgt1 : ℕ) (wt1 : ℕ) (mark : ℕ) (st : ℕ) (raw : DijRaw),
            ⌜args = [tgt1, wt1, mark, st, n] ∧ st + dijStateSize n < 2 ^ w ∧
              ValidMarks n A marks ∧ core.scanning = true ∧ core.cur < n ∧
              core.edgePos < (W core.cur).length ∧
              (∀ e ∈ W core.cur, e.1 < n) ∧
              (∀ x ∈ core.sett, core.tent x ≠ none) ∧
              start (adjOfW W) n < 2 ^ w ∧
              core.accesses + 1 < 2 ^ w ∧
              core.L + ((W core.cur).getD core.edgePos (0, 0)).2 < 2 ^ w ∧
              DijRep n W core raw⌝ *
            Assn.list tgt1 (targets n (adjOfW W)) *
            Assn.list wt1 (targets n (wtOfW W)) *
            Assn.list mark marks *
            dijRawAssn st n core raw * $ (dijRelaxEdgeCost Tunseen Tdec n : ℤ)
        post := (dijRelaxEdgeSpec w).post } := by
  sep_enter ⟨n, W, A, marks, core⟩ with hfit hmk hscan hcur hepos hWlt hstent hstart hacc hnd hrep
  have hfit' : st + 7 * n + 10 < 2 ^ w := by unfold dijStateSize at hfit; wr_omega
  obtain ⟨hhdr_pos, hhdr_end⟩ := hrep.hdr_scan hscan
  have hlt_tgt : (targets n (adjOfW W)).length = start (adjOfW W) n := length_targets n _
  have hlt_wt : (targets n (wtOfW W)).length = start (adjOfW W) n := length_targets_wtOfW n W
  have hepos_lt_m : start (adjOfW W) core.cur + core.edgePos < start (adjOfW W) n := by
    have h1 := start_mono (adjOfW W) (show core.cur + 1 ≤ n by wr_omega)
    rw [start_succ, length_adjOfW] at h1; wr_omega
  have he_eq : (W core.cur).getD core.edgePos (0, 0) = (W core.cur)[core.edgePos] :=
    List.getD_eq_getElem _ _ hepos
  have hv_tgt : (targets n (adjOfW W))[raw.hdrEdgePos]'(by wr_omega) =
      ((W core.cur).getD core.edgePos (0, 0)).1 := by
    rw [← List.getD_eq_getElem _ 0, hhdr_pos, targets_adjOfW_getD hcur hepos, he_eq]
  have hw_wt : (targets n (wtOfW W))[raw.hdrEdgePos]'(by wr_omega) =
      ((W core.cur).getD core.edgePos (0, 0)).2 := by
    rw [← List.getD_eq_getElem _ 0, hhdr_pos, targets_wtOfW_getD hcur hepos, he_eq]
  have hv_lt : ((W core.cur).getD core.edgePos (0, 0)).1 < n := by
    rw [he_eq]; exact hWlt _ (List.getElem_mem hepos)
  have hml := hmk.1
  have hdl := hrep.dist_len
  have hsl := hrep.state_len
  sep_apply dijRawAssn_eq st n core raw
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  have hePos_eq : ePos = raw.hdrEdgePos := by
    have h5 : a6 + n + 5 - (st + 7 * n) = 5 := by wr_omega
    simp only [hePos, h5, dijHdr]; rfl
  subst hePos_eq
  sep_step; sep_step
  have hv_eq : v = ((W core.cur).getD core.edgePos (0, 0)).1 := by rw [hv, hv_tgt]
  have hw_eq : w_1 = ((W core.cur).getD core.edgePos (0, 0)).2 := by rw [hw_1, hw_wt]
  subst hv_eq hw_eq
  sep_step
  have hh5 : a6 + n + 5 - (st + 7 * n) = 5 := by wr_omega
  have hh8 : a6 + n + 8 - (st + 7 * n) = 8 := by wr_omega
  have hhdr_acc :
      ((dijHdr core raw).set (a6 + n + 5 - (st + 7 * n)) (raw.hdrEdgePos + 1))[a6 + n + 8 - (st + 7 * n)]'(by simp [dijHdr]; wr_omega) =
      core.accesses := by
    simp [hh5, hh8, dijHdr]
  have hhdr_acc_lt :
      ((dijHdr core raw).set (a6 + n + 5 - (st + 7 * n)) (raw.hdrEdgePos + 1))[a6 + n + 8 - (st + 7 * n)]'(by simp [dijHdr]; wr_omega) + 1 < 2 ^ w := by
    rw [hhdr_acc]; exact hacc
  sep_step
  have hhdr1 :
      ((dijHdr core raw).set (a6 + n + 5 - (st + 7 * n)) (raw.hdrEdgePos + 1)).set
        (a6 + n + 8 - (st + 7 * n))
        (((dijHdr core raw).set (a6 + n + 5 - (st + 7 * n)) (raw.hdrEdgePos + 1))[a6 + n + 8 - (st + 7 * n)]'(by simp [dijHdr]; wr_omega) + 1) =
      dijHdr (dijCoreRelaxSkip core) { raw with hdrEdgePos := raw.hdrEdgePos + 1 } := by
    rw [hhdr_acc]; simp only [hh5, hh8, dijHdr, dijCoreRelaxSkip]; rfl
  rw [hhdr1]
  set v0 := ((W core.cur).getD core.edgePos (0, 0)).1
  set w0 := ((W core.cur).getD core.edgePos (0, 0)).2
  have hmv_eq : marks[v0]'(by wr_omega) = if v0 ∈ A then 1 else 0 := by
    rw [← List.getD_eq_getElem _ 0, hmk.2 v0 hv_lt]
  have hhdr_L :
      (dijHdr (dijCoreRelaxSkip core) { raw with hdrEdgePos := raw.hdrEdgePos + 1 })[a6 + n + 9 - (st + 7 * n)]'(by simp [dijHdr]; wr_omega) =
      core.L := by
    have h9 : a6 + n + 9 - (st + 7 * n) = 9 := by wr_omega
    simp [h9, dijHdr, dijCoreRelaxSkip]
  have hhdr_L_lt :
      (dijHdr (dijCoreRelaxSkip core) { raw with hdrEdgePos := raw.hdrEdgePos + 1 })[a6 + n + 9 - (st + 7 * n)]'(by simp [dijHdr]; wr_omega) + w0 < 2 ^ w := by
    rw [hhdr_L]; exact hnd
  have hrep_skip := dijRep_relax_skip hrep hscan
  sep_step
  · -- `mark[v] ≠ 0`, i.e., `v0 ∈ A`
    have hvA : v0 ∈ A := by
      by_contra h
      rw [hmv_eq] at hcond; simp [h] at hcond
    sep_step; sep_step
    have hstv_eq : raw.state.getD v0 0 = stv := by
      rw [hstv, List.getD_eq_getElem _ _ (by wr_omega)]; congr 1; wr_omega
    sep_step
    · -- `stv = 0`: unseen -> call `unseenP`
      have hstv0 : raw.state.getD v0 0 = 0 := by rw [hstv_eq]; wr_omega
      have hnone : core.tent v0 = none := by
        cases htv : core.tent v0 with
        | none => rfl
        | some d =>
          exfalso
          by_cases hvs : v0 ∈ core.sett
          · have := (hrep.settled_spec v0 hv_lt d htv hvs).1; wr_omega
          · have := (hrep.queued_spec v0 hv_lt d htv hvs).1; wr_omega
      have hv_ns : v0 ∉ core.sett := fun hs => hstent v0 hs hnone
      have hsr : core.shouldRelax A v0 w0 := ⟨hvA, hv_ns, by simp [hnone]⟩
      have hrel_eq : dijCoreRelax A core v0 w0 = dijCoreRelaxImprove core v0 w0 := by
        simp [dijCoreRelax, hsr]
      have hnone_skip : (dijCoreRelaxSkip core).tent v0 = none := hnone
      have hv_ns_skip : v0 ∉ (dijCoreRelaxSkip core).sett := hv_ns
      have hnd_skip : (dijCoreRelaxSkip core).L + w0 < 2 ^ w := hnd
      sep_apply (dijRawAssn_eq st n (dijCoreRelaxSkip core)
        { raw with hdrEdgePos := raw.hdrEdgePos + 1 }).symm
      sep_apply dijRawAssn_le_dijState hrep_skip
      sep_step from (n, W, dijCoreRelaxSkip core, v0, w0)
      rw [dijCoreUpdate_skip, ← hrel_eq]
      sep_run
      simp only [dijRelaxEdgeCost]; have := le_max_left (Tunseen n) (Tdec n); push_cast; wr_omega
    · -- `stv ≠ 0`
      have hstv_ne0 : raw.state.getD v0 0 ≠ 0 := by rw [hstv_eq]; wr_omega
      obtain ⟨dv, hdv⟩ : ∃ dv, core.tent v0 = some dv := by
        cases htv : core.tent v0 with
        | none => exact absurd (hrep.unseen_spec v0 hv_lt htv).1 hstv_ne0
        | some d => exact ⟨d, rfl⟩
      sep_step
      · -- `stv = 1`: in heap (`v0 ∉ core.sett`)
        have hstv1 : raw.state.getD v0 0 = 1 := by rw [hstv_eq]; wr_omega
        have hv_ns : v0 ∉ core.sett := fun hs => by
          have := (hrep.settled_spec v0 hv_lt dv hdv hs).1; wr_omega
        obtain ⟨-, hdist_v, -, -⟩ := hrep.queued_spec v0 hv_lt dv hdv hv_ns
        sep_step; sep_step; sep_step; sep_step
        have hnd_eq : nd = core.L + w0 := by rw [hnd_1, hhdr_L]
        have hdv_eq : dv_1 = dv := by
          rw [hdv_1, ← List.getD_eq_getElem _ 0 (by wr_omega), hdist_v]
        subst hnd_eq hdv_eq
        sep_step
        · -- `nd < dv`: call `decKeyP`
          have hsr : core.shouldRelax A v0 w0 := ⟨hvA, hv_ns, by simp [hdv]; wr_omega⟩
          have hrel_eq : dijCoreRelax A core v0 w0 = dijCoreRelaxImprove core v0 w0 := by
            simp [dijCoreRelax, hsr]
          have hdv_skip : (dijCoreRelaxSkip core).tent v0 = some dv_1 := hdv
          have hv_ns_skip : v0 ∉ (dijCoreRelaxSkip core).sett := hv_ns
          have hlt_skip : (dijCoreRelaxSkip core).L + w0 < dv_1 := hcond_3
          have hnd_skip : (dijCoreRelaxSkip core).L + w0 < 2 ^ w := hnd
          sep_apply (dijRawAssn_eq st n (dijCoreRelaxSkip core)
            { raw with hdrEdgePos := raw.hdrEdgePos + 1 }).symm
          sep_apply dijRawAssn_le_dijState hrep_skip
          sep_step from (n, W, dijCoreRelaxSkip core, v0, w0, dv_1)
          rw [dijCoreUpdate_skip, ← hrel_eq]
          sep_run
          simp only [dijRelaxEdgeCost]; have := le_max_right (Tunseen n) (Tdec n); push_cast; wr_omega
        · -- `dv ≤ nd`: skip
          have hnsr : ¬ core.shouldRelax A v0 w0 := by
            rintro ⟨-, -, hlt⟩; simp [hdv] at hlt; wr_omega
          have hrel_eq : dijCoreRelax A core v0 w0 = dijCoreRelaxSkip core := by
            simp [dijCoreRelax, hnsr]
          sep_run
          rw [hrel_eq]
          sep_apply (dijRawAssn_eq st n (dijCoreRelaxSkip core)
            { raw with hdrEdgePos := raw.hdrEdgePos + 1 }).symm
          sep_apply dijRawAssn_le_dijState hrep_skip
          sep_entail
          simp only [dijRelaxEdgeCost]; push_cast; wr_omega
      · -- `stv ≠ 1` (hence `stv = 2`, settled): skip
        have hstv_ne1 : raw.state.getD v0 0 ≠ 1 := by rw [hstv_eq]; wr_omega
        have hv_sett : v0 ∈ core.sett := by
          by_contra hns
          exact hstv_ne1 (hrep.queued_spec v0 hv_lt dv hdv hns).1
        have hnsr : ¬ core.shouldRelax A v0 w0 := fun h => h.2.1 hv_sett
        have hrel_eq : dijCoreRelax A core v0 w0 = dijCoreRelaxSkip core := by
          simp [dijCoreRelax, hnsr]
        sep_run
        rw [hrel_eq]
        sep_apply (dijRawAssn_eq st n (dijCoreRelaxSkip core)
          { raw with hdrEdgePos := raw.hdrEdgePos + 1 }).symm
        sep_apply dijRawAssn_le_dijState hrep_skip
        sep_entail
        simp only [dijRelaxEdgeCost]; push_cast; wr_omega
  · -- `mark[v] = 0`, i.e., `v0 ∉ A`: skip
    have hvNA : v0 ∉ A := by
      intro h
      rw [hmv_eq] at hcond; simp [h] at hcond
    have hnsr : ¬ core.shouldRelax A v0 w0 := fun h => hvNA h.1
    have hrel_eq : dijCoreRelax A core v0 w0 = dijCoreRelaxSkip core := by
      simp [dijCoreRelax, hnsr]
    sep_run
    rw [hrel_eq]
    sep_apply (dijRawAssn_eq st n (dijCoreRelaxSkip core)
      { raw with hdrEdgePos := raw.hdrEdgePos + 1 }).symm
    sep_apply dijRawAssn_le_dijState hrep_skip
    sep_entail
    simp only [dijRelaxEdgeCost]; push_cast; wr_omega

theorem dijRelaxEdge_meets {w : ℕ} {p : Program} {f unseenP decKeyP : ℕ}
    {Tunseen Tdec : ℕ → ℕ}
    (hp : p.procs[f]? = some (dijRelaxEdge unseenP decKeyP))
    (hunseen : Meets w p unseenP ((dijRelaxUnseenSpec w).withCost fun x _ => Tunseen x.1))
    (hdec : Meets w p decKeyP ((dijRelaxDecKeySpec w).withCost fun x _ => Tdec x.1)) :
    Meets w p f ((dijRelaxEdgeSpec w).withCost fun x _ => dijRelaxEdgeCost Tunseen Tdec x.1) := by
  refine (dijRelaxEdge_meets_raw hp hunseen hdec).conseq
    (fun ⟨n, W, A, marks, core⟩ args => ?_) (fun _ _ _ => Assn.le_mul_gc _)
  simp only [Spec.withCost, dijRelaxEdgeSpec]
  rw [Assn.iSup_mul]
  refine iSup_le fun tgt1 => ?_
  rw [Assn.iSup_mul]
  refine iSup_le fun wt1 => ?_
  rw [Assn.iSup_mul]
  refine iSup_le fun mark => ?_
  rw [Assn.iSup_mul]
  refine iSup_le fun st => ?_
  have hre : ⌜DijRelaxEdgePre w n W A marks core tgt1 wt1 mark st args⌝ *
      Assn.list tgt1 (targets n (adjOfW W)) * Assn.list wt1 (targets n (wtOfW W)) *
      Assn.list mark marks * dijState st n W core * $ (dijRelaxEdgeCost Tunseen Tdec n : ℤ) =
      ⌜DijRelaxEdgePre w n W A marks core tgt1 wt1 mark st args⌝ * dijState st n W core *
      (Assn.list tgt1 (targets n (adjOfW W)) * Assn.list wt1 (targets n (wtOfW W)) *
        Assn.list mark marks * $ (dijRelaxEdgeCost Tunseen Tdec n : ℤ)) := by
    ac_rfl
  rw [hre]
  refine le_trans dijState_unfold_le ?_
  refine Assn.mul_le_mul_of_le (iSup_le fun raw => ?_) le_rfl
  refine le_trans ?_
    (Assn.le_iSup_of tgt1 (Assn.le_iSup_of wt1 (Assn.le_iSup_of mark (Assn.le_iSup_of st
      (Assn.le_iSup_of raw le_rfl)))))
  have hpure : ⌜DijRelaxEdgePre w n W A marks core tgt1 wt1 mark st args ∧ DijRep n W core raw⌝ =
      ⌜args = [tgt1, wt1, mark, st, n] ∧ st + dijStateSize n < 2 ^ w ∧
        ValidMarks n A marks ∧ core.scanning = true ∧ core.cur < n ∧
        core.edgePos < (W core.cur).length ∧
        (∀ e ∈ W core.cur, e.1 < n) ∧
        (∀ x ∈ core.sett, core.tent x ≠ none) ∧
        start (adjOfW W) n < 2 ^ w ∧
        core.accesses + 1 < 2 ^ w ∧
        core.L + ((W core.cur).getD core.edgePos (0, 0)).2 < 2 ^ w ∧
        DijRep n W core raw⌝ := by
    congr 1; unfold DijRelaxEdgePre; simp only [and_assoc]
  rw [hpure]; exact le_of_eq (by ac_rfl)

theorem dijRelaxEdge_meetsO {w : ℕ} {p : Program} {f unseenP decKeyP pushP siftUpP : ℕ}
    (hp : p.procs[f]? = some (dijRelaxEdge unseenP decKeyP))
    (hunseen : p.procs[unseenP]? = some (dijRelaxUnseen pushP))
    (hdec : p.procs[decKeyP]? = some (dijRelaxDecKey siftUpP))
    (hpush : p.procs[pushP]? = some (heapPush siftUpP))
    (hsift : p.procs[siftUpP]? = some heapSiftUp) :
    MeetsO w p f (dijRelaxEdgeSpec w) fun x _ => Nat.log 2 x.1 + 1 :=
  MeetsO.of_meets
    (dijRelaxEdge_meets hp
      (dijRelaxUnseen_meets hunseen (heapPush_meets hpush (heapSiftUp_meets hsift)))
      (dijRelaxDecKey_meets hdec (heapSiftUp_meets hsift)))
    ⟨465, fun x => by
      simp only [dijRelaxEdgeCost, dijRelaxUnseenCost, dijRelaxDecKeyCost, heapPushCost, heapSiftUpCost]
      wr_omega⟩

end NegSSSP.Dijkstra
