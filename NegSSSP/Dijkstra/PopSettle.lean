module

public import NegSSSP.Dijkstra.HeapOps
public import NegSSSP.Dijkstra.Query

/-!
# Popping and settling the next vertex (`dijPopSettle`)

`dijPopSettle (popP) (off1, off2, st, n)` pops the minimum-key vertex `v` from a nonempty heap
(when `scanning = false`), marks `v` settled (`state[v] := 2`, appends `v` to `settled`), records
`lastDist := dist[v]`, and loads `cur := v`, `edgePos := off1[v]`, `edgeEnd := off1[v + 1]`,
`extraRem := off2[v + 1] - off2[v]`, `scanning := 1`.

It transitions `dijState st n W core` to `dijState st n W (dijCorePop extraDeg core v dv)` in
`O(log₂ n + 1)` steps.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace NegSSSP.Dijkstra

/-- Pop the minimum-key vertex from the heap, mark it settled, and load its edge scan range. -/
wram_def dijPopSettle (popP : ℕ) (off1, off2, st, n) {
  a2 := st + n + n
  a3 := a2 + n
  a4 := a3 + n
  a5 := a4 + n
  hdr := a5 + n + n
  sz := mem[hdr + 0]
  cur := popP(a3, a4, st, sz)
  mem[hdr + 0] := sz - 1
  mem[a2 + cur] := 2
  ns := mem[hdr + 1]
  mem[a5 + ns] := cur
  mem[hdr + 1] := ns + 1
  mem[hdr + 3] := 1
  mem[hdr + 4] := cur
  ePos := mem[off1 + cur]
  eEnd := mem[off1 + cur + 1]
  mem[hdr + 5] := ePos
  mem[hdr + 6] := eEnd
  o2a := mem[off2 + cur]
  o2b := mem[off2 + cur + 1]
  mem[hdr + 7] := o2b - o2a
  mem[hdr + 9] := mem[st + cur]
  return cur
}

/-- Pure representation-preservation lemma for `dijPopSettle`. -/
theorem dijRep_pop {n : ℕ} {W : ℕ → List (ℕ × ℕ)} {extraDeg : ℕ → ℕ}
    {core : DijCore} {raw : DijRaw}
    (hr : DijRep n W core raw)
    (hseen : ∀ v d, core.tent v = some d → v < n)
    (hsett_lt : core.sett.length < n)
    (hsz_pos : 0 < raw.sz)
    {arr' pos' : List ℕ}
    (hbij' : HeapBij n (raw.sz - 1) arr' pos')
    (hord' : HeapOrd (raw.sz - 1) arr' raw.dist)
    (hmem' : ∀ x, pos'.getD x 0 = 0 ↔ x = raw.arr.getD 0 0 ∨ raw.pos.getD x 0 = 0) :
    let v := raw.arr.getD 0 0
    let dv := raw.dist.getD v 0
    let core' := dijCorePop extraDeg core v dv
    let raw' : DijRaw :=
      { dist := raw.dist
        par := raw.par
        state := raw.state.set v 2
        arr := arr'
        pos := pos'
        settled := raw.settled.set core.sett.length v
        touched := raw.touched
        sz := raw.sz - 1
        nTouched := raw.nTouched
        hdrEdgePos := start (adjOfW W) v
        hdrEdgeEnd := start (adjOfW W) (v + 1) }
    DijRep n W core' raw' := by
  intro v dv core' raw'
  have hmin : core.IsMinUnsettled v dv := hr.isMinUnsettled_root hseen hsz_pos
  have hv_lt : v < n := hr.heap_bij.arr_lt 0 hsz_pos
  have hsl : raw.state.length = n := hr.state_len
  have hsettl : raw.settled.length = n := hr.settled_len
  refine ⟨hr.dist_len, hr.par_len, by simp [raw', hsl], by simp [raw', hsettl], hr.touched_len,
    hbij', hord', ?_, ?_, ?_, by simp [core', dijCorePop]; omega, ?_, ?_, hr.touched_le,
    hr.touched_nodup, hr.touched_lt, hr.touched_complete, hr.touched_tail, ?_⟩
  · -- unseen_spec
    intro x hx hnone
    have hxv : x ≠ v := fun hc => by
      rw [hc] at hnone; change core.tent v = none at hnone; rw [hmin.2.1] at hnone; simp at hnone
    obtain ⟨h1, h2, h3, h4⟩ := hr.unseen_spec x hx hnone
    dsimp only [raw']
    rw [getD_set_ne' hxv]
    exact ⟨h1, h2, h3, (hmem' x).mpr (Or.inr h4)⟩
  · -- queued_spec
    intro x hx d htd hnx
    simp only [core', dijCorePop, List.mem_append, List.mem_singleton, not_or] at hnx
    obtain ⟨h1, h2, h3, h4⟩ := hr.queued_spec x hx d htd hnx.1
    dsimp only [raw']
    rw [getD_set_ne' hnx.2]
    refine ⟨h1, h2, h3, ?_⟩
    intro h0
    rcases (hmem' x).mp h0 with rfl | h0'
    · exact hnx.2 rfl
    · exact h4 h0'
  · -- settled_spec
    intro x hx d htd hxs
    simp only [core', dijCorePop, List.mem_append, List.mem_singleton] at hxs
    dsimp only [raw']
    rcases hxs with hxs | rfl
    · have hxv : x ≠ v := fun hc => hmin.1 (hc ▸ hxs)
      obtain ⟨h1, h2, h3, h4⟩ := hr.settled_spec x hx d htd hxs
      rw [getD_set_ne' hxv]
      exact ⟨h1, h2, h3, (hmem' x).mpr (Or.inr h4)⟩
    · change core.tent v = some d at htd
      rw [hmin.2.1] at htd; cases htd
      obtain ⟨-, -, h3, -⟩ := hr.queued_spec v hv_lt dv hmin.2.1 hmin.1
      rw [getD_set_self' (by omega)]
      exact ⟨rfl, rfl, h3, (hmem' v).mpr (Or.inl rfl)⟩
  · -- sett_vals
    intro i hi
    simp only [core', dijCorePop, List.length_append, List.length_singleton] at hi ⊢
    dsimp only [raw']
    by_cases hilt : i < core.sett.length
    · rw [getD_set_ne' (by omega), List.getD_append _ _ _ _ hilt]
      exact hr.sett_vals i hilt
    · have hieq : i = core.sett.length := by omega
      subst hieq
      rw [getD_set_self' (by omega), List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
      rfl
  · -- sett_tail
    intro i hge hi
    simp only [core', dijCorePop, List.length_append, List.length_singleton] at hge
    dsimp only [raw']
    rw [getD_set_ne' (by omega)]
    exact hr.sett_tail i (by omega) hi
  · -- hdr_scan
    intro _
    simp [core', dijCorePop, raw']

/-- Specification of `dijPopSettle`. -/
def dijPopSettleSpec (w : ℕ) :
    Spec (ℕ × (ℕ → List (ℕ × ℕ)) × List ℕ × (ℕ → ℕ) × DijCore) where
  pre := fun (n, W, off2L, extraDeg, core) args =>
    ⨆ (off1 : ℕ) (off2 : ℕ) (st : ℕ),
      ⌜args = [off1, off2, st, n] ∧ st + dijStateSize n < 2 ^ w ∧
        ValidOff2 n off2L extraDeg ∧ core.scanning = false ∧ ¬ core.heapEmpty ∧
        (∀ v d, core.tent v = some d → v < n) ∧ core.sett.length < n⌝ *
      Assn.list off1 (offsets n (adjOfW W)) * Assn.list off2 off2L *
      dijState st n W core
  post := fun (n, W, off2L, extraDeg, core) args v =>
    ⨆ (off1 : ℕ) (off2 : ℕ) (st : ℕ) (dv : ℕ),
      ⌜args = [off1, off2, st, n] ∧ core.IsMinUnsettled v dv⌝ *
      Assn.list off1 (offsets n (adjOfW W)) * Assn.list off2 off2L *
      dijState st n W (dijCorePop extraDeg core v dv)

/-- Explicit step bound for `dijPopSettle` (with `heapPop` cost `T n`). -/
def dijPopSettleCost (T : ℕ → ℕ) (n : ℕ) : ℕ := T n + 180

private theorem dijPopSettle_meets_raw {w : ℕ} {p : Program} {f popP : ℕ} {T : ℕ → ℕ}
    (hp : p.procs[f]? = some (dijPopSettle popP))
    (hpop : Meets w p popP ((heapPopSpec w).withCost fun x _ => T x.1)) :
    Meets w p f
      { pre := fun (n, W, off2L, extraDeg, core) args =>
          ⨆ (off1 : ℕ) (off2 : ℕ) (st : ℕ) (raw : DijRaw),
            ⌜args = [off1, off2, st, n] ∧ st + dijStateSize n < 2 ^ w ∧
              ValidOff2 n off2L extraDeg ∧ core.scanning = false ∧ ¬ core.heapEmpty ∧
              (∀ v d, core.tent v = some d → v < n) ∧ core.sett.length < n ∧
              DijRep n W core raw⌝ *
            Assn.list off1 (offsets n (adjOfW W)) * Assn.list off2 off2L *
            dijRawAssn st n core raw * $ (dijPopSettleCost T n : ℤ)
        post := (dijPopSettleSpec w).post } := by
  sep_enter ⟨n, W, off2L, extraDeg, core⟩ with hfit hoff2 hscan hne hseen hsett_lt hrep
  have hfit' : st + 7 * n + 10 < 2 ^ w := by unfold dijStateSize at hfit; wr_omega
  have hsz_pos : 0 < raw.sz := Nat.pos_of_ne_zero fun h0 => hne ((hrep.heapEmpty_iff hseen).mp h0)
  have hbij := hrep.heap_bij
  have hord := hrep.heap_ord
  have hdl := hrep.dist_len
  have hsl := hrep.state_len
  have hsettl := hrep.settled_len
  have hlo1 := length_offsets n (adjOfW W)
  have hlo2 := hoff2.1
  sep_apply dijRawAssn_eq st n core raw
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  have hsz_eq : sz = raw.sz := by simp only [hsz, dijHdr]; rfl
  subst hsz_eq
  sep_step from (n, raw.sz, raw.arr, raw.pos, raw.dist) with hbij' hord' hcur_lt hcur_min hmem'
  have hcur_eq : cur = raw.arr.getD 0 0 := by assumption
  subst hcur_eq
  have hmin := hrep.isMinUnsettled_root hseen hsz_pos
  set cur := raw.arr.getD 0 0
  have hO1a : (offsets n (adjOfW W))[cur]'(by wr_omega) = start (adjOfW W) cur := by
    rw [← List.getD_eq_getElem _ 0, offsets_getD _ (by wr_omega)]
  have hO1b : (offsets n (adjOfW W))[cur + 1]'(by wr_omega) = start (adjOfW W) (cur + 1) := by
    rw [← List.getD_eq_getElem _ 0, offsets_getD _ (by wr_omega)]
  have hO2_spec := hoff2.2 cur hcur_lt
  have hO2a : off2L[cur]'(by wr_omega) = off2L.getD cur 0 := (List.getD_eq_getElem _ _ _).symm
  have hO2b : off2L[cur + 1]'(by wr_omega) = off2L.getD (cur + 1) 0 := (List.getD_eq_getElem _ _ _).symm
  have hdv_eq : raw.dist[cur]'(by wr_omega) = raw.dist.getD cur 0 := (List.getD_eq_getElem _ _ _).symm
  have hrep' := dijRep_pop (extraDeg := extraDeg) hrep hseen hsett_lt hsz_pos hbij' hord' hmem'
  sep_step; sep_step; sep_step
  have hns_eq : ns = core.sett.length := by
    have h1 : hdr + 1 - (st + 7 * n) = 1 := by wr_omega
    simp [hns, h1, dijHdr]
  subst hns_eq
  sep_step; sep_step; sep_step; sep_step
  have hh1 : hdr + 1 - (st + 7 * n) = 1 := by wr_omega
  have hh3 : hdr + 3 - (st + 7 * n) = 3 := by wr_omega
  have hh4 : hdr + 4 - (st + 7 * n) = 4 := by wr_omega
  have hhdr_mid :
      ((((dijHdr core raw).set 0 (raw.sz - 1)).set (hdr + 1 - (st + 7 * n)) (core.sett.length + 1)).set
        (hdr + 3 - (st + 7 * n)) 1).set (hdr + 4 - (st + 7 * n)) cur =
      [raw.sz - 1, core.sett.length + 1, raw.nTouched, 1, cur,
       raw.hdrEdgePos, raw.hdrEdgeEnd, core.extraRem, core.accesses, core.L] := by
    simp only [hh1, hh3, hh4, dijHdr]; rfl
  rw [hhdr_mid]
  sep_run
  have hi2 : a2 + cur - (st + 2 * n) = cur := by wr_omega
  have hi5 : a4 + n + core.sett.length - (st + 5 * n) = core.sett.length := by wr_omega
  have ha3_eq : a2 + n = st + 3 * n := by wr_omega
  have ha4_eq : a4 = st + 4 * n := by wr_omega
  have hh5 : hdr + 5 - (st + 7 * n) = 5 := by wr_omega
  have hh6 : hdr + 6 - (st + 7 * n) = 6 := by wr_omega
  have hh7 : hdr + 7 - (st + 7 * n) = 7 := by wr_omega
  have hh9 : hdr + 9 - (st + 7 * n) = 9 := by wr_omega
  rw [hi2, hi5, ha3_eq, ha4_eq, hh5, hh6, hh7, hh9]
  have hhdr_eq :
      (((([raw.sz - 1, core.sett.length + 1, raw.nTouched, 1, cur,
          raw.hdrEdgePos, raw.hdrEdgeEnd, core.extraRem, core.accesses, core.L].set
        5 ePos).set 6 eEnd).set 7 (o2b - off2L[cur]'(by wr_omega))).set 9 (raw.dist[cur]'(by wr_omega))) =
      dijHdr (dijCorePop extraDeg core cur (raw.dist.getD cur 0))
        { dist := raw.dist, par := raw.par, state := raw.state.set cur 2, arr := arr', pos := pos',
          settled := raw.settled.set core.sett.length cur, touched := raw.touched,
          sz := raw.sz - 1, nTouched := raw.nTouched,
          hdrEdgePos := start (adjOfW W) cur, hdrEdgeEnd := start (adjOfW W) (cur + 1) } := by
    rw [hePos, heEnd, ho2b, hO1a, hO1b, hO2a, hO2b, hO2_spec.2, hdv_eq]
    simp [dijHdr, dijCorePop]
  rw [hhdr_eq]
  sep_apply (dijRawAssn_eq st n (dijCorePop extraDeg core cur (raw.dist.getD cur 0))
    { dist := raw.dist, par := raw.par, state := raw.state.set cur 2, arr := arr', pos := pos',
      settled := raw.settled.set core.sett.length cur, touched := raw.touched,
      sz := raw.sz - 1, nTouched := raw.nTouched,
      hdrEdgePos := start (adjOfW W) cur, hdrEdgeEnd := start (adjOfW W) (cur + 1) }).symm
  sep_apply dijRawAssn_le_dijState hrep'
  sep_exists off1, off2, st, raw.dist.getD cur 0
  simp only [dijPopSettleCost]; push_cast; wr_omega

theorem dijPopSettle_meets {w : ℕ} {p : Program} {f popP : ℕ} {T : ℕ → ℕ}
    (hp : p.procs[f]? = some (dijPopSettle popP))
    (hpop : Meets w p popP ((heapPopSpec w).withCost fun x _ => T x.1)) :
    Meets w p f ((dijPopSettleSpec w).withCost fun x _ => dijPopSettleCost T x.1) := by
  refine (dijPopSettle_meets_raw hp hpop).conseq (fun ⟨n, W, off2L, extraDeg, core⟩ args => ?_)
    (fun _ _ _ => Assn.le_mul_gc _)
  simp only [Spec.withCost, dijPopSettleSpec]
  rw [Assn.iSup_mul]
  refine iSup_le fun off1 => ?_
  rw [Assn.iSup_mul]
  refine iSup_le fun off2 => ?_
  rw [Assn.iSup_mul]
  refine iSup_le fun st => ?_
  have hre : ⌜args = [off1, off2, st, n] ∧ st + dijStateSize n < 2 ^ w ∧
      ValidOff2 n off2L extraDeg ∧ core.scanning = false ∧ ¬ core.heapEmpty ∧
      (∀ v d, core.tent v = some d → v < n) ∧ core.sett.length < n⌝ *
      Assn.list off1 (offsets n (adjOfW W)) * Assn.list off2 off2L *
      dijState st n W core * $ (dijPopSettleCost T n : ℤ) =
      ⌜args = [off1, off2, st, n] ∧ st + dijStateSize n < 2 ^ w ∧
      ValidOff2 n off2L extraDeg ∧ core.scanning = false ∧ ¬ core.heapEmpty ∧
      (∀ v d, core.tent v = some d → v < n) ∧ core.sett.length < n⌝ *
      dijState st n W core *
      (Assn.list off1 (offsets n (adjOfW W)) * Assn.list off2 off2L * $ (dijPopSettleCost T n : ℤ)) := by
    ac_rfl
  rw [hre]
  refine le_trans dijState_unfold_le ?_
  refine Assn.mul_le_mul_of_le (iSup_le fun raw => ?_) le_rfl
  refine le_trans ?_ (Assn.le_iSup_of off1 (Assn.le_iSup_of off2 (Assn.le_iSup_of st (Assn.le_iSup_of raw le_rfl))))
  have hre2 : (⌜(args = [off1, off2, st, n] ∧ st + dijStateSize n < 2 ^ w ∧
      ValidOff2 n off2L extraDeg ∧ core.scanning = false ∧ ¬ core.heapEmpty ∧
      (∀ v d, core.tent v = some d → v < n) ∧ core.sett.length < n) ∧ DijRep n W core raw⌝ *
      dijRawAssn st n core raw *
      (Assn.list off1 (offsets n (adjOfW W)) * Assn.list off2 off2L * $ (dijPopSettleCost T n : ℤ))) ≤
      ⌜args = [off1, off2, st, n] ∧ st + dijStateSize n < 2 ^ w ∧
      ValidOff2 n off2L extraDeg ∧ core.scanning = false ∧ ¬ core.heapEmpty ∧
      (∀ v d, core.tent v = some d → v < n) ∧ core.sett.length < n ∧ DijRep n W core raw⌝ *
      Assn.list off1 (offsets n (adjOfW W)) * Assn.list off2 off2L *
      dijRawAssn st n core raw * $ (dijPopSettleCost T n : ℤ) := by
    have hpure : ⌜(args = [off1, off2, st, n] ∧ st + dijStateSize n < 2 ^ w ∧
        ValidOff2 n off2L extraDeg ∧ core.scanning = false ∧ ¬ core.heapEmpty ∧
        (∀ v d, core.tent v = some d → v < n) ∧ core.sett.length < n) ∧ DijRep n W core raw⌝ =
        ⌜args = [off1, off2, st, n] ∧ st + dijStateSize n < 2 ^ w ∧
        ValidOff2 n off2L extraDeg ∧ core.scanning = false ∧ ¬ core.heapEmpty ∧
        (∀ v d, core.tent v = some d → v < n) ∧ core.sett.length < n ∧ DijRep n W core raw⌝ := by
      congr 1; exact propext ⟨fun ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, h8⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩,
        fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ => ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, h8⟩⟩
    rw [hpure]; exact le_of_eq (by ac_rfl)
  exact hre2

theorem dijPopSettle_meetsO {w : ℕ} {p : Program} {f popP siftDownP bestP : ℕ}
    (hp : p.procs[f]? = some (dijPopSettle popP))
    (hpop : p.procs[popP]? = some (heapPop siftDownP))
    (hsift : p.procs[siftDownP]? = some (heapSiftDown bestP))
    (hbest : p.procs[bestP]? = some heapBestChild) :
    MeetsO w p f (dijPopSettleSpec w) fun x _ => Nat.log 2 x.1 + 1 :=
  MeetsO.of_meets
    (dijPopSettle_meets hp (heapPop_meets hpop (heapSiftDown_meets hsift (heapBestChild_meets hbest))))
    ⟨heapBestChildCost + 365, fun _ => by
      simp only [dijPopSettleCost, heapPopCost, heapSiftDownCost, heapBestChildCost]; wr_omega⟩

end NegSSSP.Dijkstra
