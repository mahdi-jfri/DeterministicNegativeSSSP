module

public import NegSSSP.Dijkstra.Query

/-!
# Local cleanup of a Dijkstra state (`dijCleanup`)

`dijCleanup (st, n)` zeroes every array entry modified during a Dijkstra run (`arr[0..sz-1]`,
`settled[0..nSettled-1]`, `dist[v]`, `par[v]`, `state[v]`, `pos[v]` for `v ∈ touched[0..nTouched-1]`,
`touched[0..nTouched-1]`, and the 10-word header), restoring `Assn.list st (List.replicate (dijStateSize n) 0)`.

Its running time is `O(seenCard n core + 1)` (at most `O(core.accesses + 1)`, hence
`O(deg_G(settled) + 1)` in Section 4.2), with no `O(n)` term.
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace NegSSSP.Dijkstra

/-- Number of seen vertices (`< n` with `core.tent v ≠ none`). -/
noncomputable def seenCard (n : ℕ) (core : DijCore) : ℕ :=
  open Classical in
  ((Finset.range n).filter fun v => core.tent v ≠ none).card

theorem DijRep.sz_le_nTouched {n : ℕ} {W : ℕ → List (ℕ × ℕ)} {core : DijCore} {raw : DijRaw}
    (hr : DijRep n W core raw) : raw.sz ≤ raw.nTouched := by
  rw [hr.nTouched_eq_seen_card]
  have hlen : (raw.arr.take raw.sz).length = raw.sz := by
    rw [List.length_take, hr.heap_bij.arr_len, Nat.min_eq_left hr.heap_bij.sz_le]
  have hnd : (raw.arr.take raw.sz).Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    have hi : i.1 < raw.sz := lt_of_lt_of_eq i.2 hlen
    have hj : j.1 < raw.sz := lt_of_lt_of_eq j.2 hlen
    simp only [List.getElem_take] at hij
    have heq : raw.arr.getD i.1 0 = raw.arr.getD j.1 0 := by
      rw [List.getD_eq_getElem _ _ (by rw [hr.heap_bij.arr_len]; have := hr.heap_bij.sz_le; omega),
          List.getD_eq_getElem _ _ (by rw [hr.heap_bij.arr_len]; have := hr.heap_bij.sz_le; omega)]
      exact hij
    exact Fin.ext (hr.heap_bij.arr_inj hi hj heq)
  rw [← hlen, ← List.toFinset_card_of_nodup hnd]
  refine Finset.card_le_card fun v hv => ?_
  rw [List.mem_toFinset] at hv
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hv
  rw [hlen] at hi
  rw [List.getElem_take] at hget
  have hveq : raw.arr.getD i 0 = v := by
    rw [List.getD_eq_getElem _ _ (by rw [hr.heap_bij.arr_len]; have := hr.heap_bij.sz_le; omega)]
    exact hget
  have hvlt : v < n := hveq ▸ hr.heap_bij.arr_lt i hi
  have hpos : raw.pos.getD v 0 = i + 1 := hveq ▸ hr.heap_bij.pos_arr i hi
  rw [Finset.mem_filter, Finset.mem_range]
  refine ⟨hvlt, ?_⟩
  intro hnone
  have := (hr.unseen_spec v hvlt hnone).2.2.2
  omega

theorem DijRep.sett_le_nTouched {n : ℕ} {W : ℕ → List (ℕ × ℕ)} {core : DijCore} {raw : DijRaw}
    (hr : DijRep n W core raw) (hnd : core.sett.Nodup)
    (hlt : ∀ v ∈ core.sett, v < n ∧ core.tent v ≠ none) :
    core.sett.length ≤ raw.nTouched := by
  rw [hr.nTouched_eq_seen_card, ← List.toFinset_card_of_nodup hnd]
  refine Finset.card_le_card fun v hv => ?_
  rw [List.mem_toFinset] at hv
  rw [Finset.mem_filter, Finset.mem_range]
  exact hlt v hv

/-- Pure zeroing helper: prefix `0 .. i - 1` of `l` zeroed. -/
def zeroPrefix (l : List ℕ) (i : ℕ) : List ℕ :=
  List.replicate i 0 ++ l.drop i

@[simp, sep_len]
theorem length_zeroPrefix {l : List ℕ} {i : ℕ} (hi : i ≤ l.length) :
    (zeroPrefix l i).length = l.length := by
  simp [zeroPrefix]; omega

theorem zeroPrefix_zero (l : List ℕ) : zeroPrefix l 0 = l := by
  simp [zeroPrefix]

theorem zeroPrefix_set {l : List ℕ} {i : ℕ} (hi : i < l.length) :
    (zeroPrefix l i).set i 0 = zeroPrefix l (i + 1) := by
  refine List.ext_getElem (by simp [zeroPrefix]; omega) fun j hj1 hj2 => ?_
  simp only [List.length_set, length_zeroPrefix (le_of_lt hi)] at hj1
  by_cases hji : j = i
  · subst hji
    rw [List.getElem_set_self]
    simp only [zeroPrefix, List.getElem_append_left (by simp : j < (List.replicate (j + 1) 0).length),
      List.getElem_replicate]
  · rw [List.getElem_set_ne (Ne.symm hji)]
    by_cases hlt : j < i
    · simp only [zeroPrefix, List.getElem_append_left (by simp; omega : j < (List.replicate i 0).length),
        List.getElem_append_left (by simp; omega : j < (List.replicate (i + 1) 0).length),
        List.getElem_replicate]
    · simp only [zeroPrefix, List.getElem_append_right (by simp; omega : (List.replicate i 0).length ≤ j),
        List.getElem_append_right (by simp; omega : (List.replicate (i + 1) 0).length ≤ j),
        List.length_replicate, List.getElem_drop]
      congr 1; omega

theorem zeroPrefix_eq_replicate {l : List ℕ} {k : ℕ} (hk : k ≤ l.length)
    (htail : ∀ i, k ≤ i → i < l.length → l.getD i 0 = 0) :
    zeroPrefix l k = List.replicate l.length 0 := by
  refine List.ext_getElem (by simp [length_zeroPrefix hk]) fun j hj1 hj2 => ?_
  rw [length_zeroPrefix hk] at hj1
  rw [List.getElem_replicate]
  by_cases hjk : j < k
  · simp only [zeroPrefix, List.getElem_append_left (by simp; omega : j < (List.replicate k 0).length),
      List.getElem_replicate]
  · simp only [zeroPrefix, List.getElem_append_right (by simp; omega : (List.replicate k 0).length ≤ j),
      List.length_replicate, List.getElem_drop]
    have heq := htail (k + (j - k)) (by omega) (by omega)
    rwa [List.getD_eq_getElem _ _ (by omega)] at heq

/-- Zero the first `len` entries of an array at `base`. -/
wram_def dijZeroPrefix (base, len) {
  for i in 0 .. len {
    mem[base + i] := 0
  }
  return 0
}

/-- Specification of `dijZeroPrefix`. -/
def dijZeroPrefixSpec (w : ℕ) : Spec (List ℕ × ℕ) where
  pre := fun (l, k) args =>
    ⨆ (base : ℕ), ⌜args = [base, k] ∧ k ≤ l.length ∧ 1 < 2 ^ w⌝ * Assn.list base l
  post := fun (l, k) args ret =>
    ⨆ (base : ℕ), ⌜args = [base, k] ∧ ret = 0⌝ * Assn.list base (zeroPrefix l k)

/-- Explicit step bound for `dijZeroPrefix`. -/
def dijZeroPrefixCost (k : ℕ) : ℕ := 25 * k + 40

theorem dijZeroPrefix_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some dijZeroPrefix) :
    Meets w p f ((dijZeroPrefixSpec w).withCost fun x _ => dijZeroPrefixCost x.2) := by
  sep_enter ⟨l, k⟩ with hk hw1
  sep_apply (congrArg (Assn.list base) (zeroPrefix_zero l)).symm
  sep_for fun i => ⟨[base, k, i], i ≤ k, 15 * (k - i) + 15,
    [Assn.list base (zeroPrefix l i)]⟩
  · have hlzp : (zeroPrefix l i).length = l.length := length_zeroPrefix (by wr_omega)
    sep_run
    exact zeroPrefix_set (by wr_omega)
  · sep_run
  · simp only [dijZeroPrefixCost]; push_cast; wr_omega

/-- Zero every array entry touched by a Dijkstra run, restoring a zeroed `dijStateSize n` block. -/
wram_def dijCleanup (zeroP : ℕ) (st, n) {
  a1 := st + n
  a2 := a1 + n
  a3 := a2 + n
  a4 := a3 + n
  a5 := a4 + n
  a6 := a5 + n
  hdr := a6 + n
  sz := mem[hdr + 0]
  ns := mem[hdr + 1]
  nt := mem[hdr + 2]
  r := zeroP(a3, sz)
  r := zeroP(a5, ns)
  for i in 0 .. nt {
    v := mem[a6 + i]
    mem[st + v] := 0
    mem[a1 + v] := 0
    mem[a2 + v] := 0
    mem[a4 + v] := 0
    mem[a6 + i] := 0
  }
  r := zeroP(hdr, 10)
  return 0
}

/-- Specification of `dijCleanup`. -/
def dijCleanupSpec (w : ℕ) : Spec (ℕ × (ℕ → List (ℕ × ℕ)) × DijCore) where
  pre := fun (n, W, core) args =>
    ⨆ (st : ℕ),
      ⌜args = [st, n] ∧ st + dijStateSize n < 2 ^ w ∧
        core.sett.Nodup ∧ (∀ v ∈ core.sett, v < n ∧ core.tent v ≠ none)⌝ *
      dijState st n W core
  post := fun (n, _, _) args ret =>
    ⨆ (st : ℕ),
      ⌜args = [st, n] ∧ ret = 0⌝ *
      Assn.list st (List.replicate (dijStateSize n) 0)

/-- Explicit step bound for `dijCleanup`. -/
def dijCleanupCost (k : ℕ) : ℕ := 160 * k + 550

/-- Invariant predicate for the third loop of `dijCleanup`: all unseen vertices and all vertices in
`raw.touched[0..i-1]` are zeroed in `dC, pC, sC, posC`. -/
def CleanLoopInv (n : ℕ) (core : DijCore) (raw : DijRaw) (i : ℕ)
    (dC pC sC posC : List ℕ) : Prop :=
  dC.length = n ∧ pC.length = n ∧ sC.length = n ∧ posC.length = n ∧
  ∀ v < n, (core.tent v = none ∨ ∃ k < i, raw.touched.getD k 0 = v) →
    dC.getD v 0 = 0 ∧ pC.getD v 0 = 0 ∧ sC.getD v 0 = 0 ∧ posC.getD v 0 = 0

theorem cleanLoopInv_done {n : ℕ} {W : ℕ → List (ℕ × ℕ)} {core : DijCore} {raw : DijRaw}
    (hr : DijRep n W core raw) {dC pC sC posC : List ℕ}
    (hc : CleanLoopInv n core raw raw.nTouched dC pC sC posC) :
    dC = List.replicate n 0 ∧ pC = List.replicate n 0 ∧
    sC = List.replicate n 0 ∧ posC = List.replicate n 0 := by
  have hall : ∀ v < n, dC.getD v 0 = 0 ∧ pC.getD v 0 = 0 ∧ sC.getD v 0 = 0 ∧ posC.getD v 0 = 0 := by
    intro v hv
    apply hc.2.2.2.2 v hv
    by_cases hnone : core.tent v = none
    · left; exact hnone
    · right; exact hr.touched_complete v hv hnone
  have hrep : ∀ l : List ℕ, l.length = n → (∀ v < n, l.getD v 0 = 0) → l = List.replicate n 0 := by
    intro l hlen h0
    refine List.ext_getElem (by simp [hlen]) fun j hj _ => ?_
    rw [List.getElem_replicate]
    have := h0 j (by omega)
    rwa [List.getD_eq_getElem _ _ (by omega)] at this
  exact ⟨hrep dC hc.1 fun v hv => (hall v hv).1,
         hrep pC hc.2.1 fun v hv => (hall v hv).2.1,
         hrep sC hc.2.2.1 fun v hv => (hall v hv).2.2.1,
         hrep posC hc.2.2.2.1 fun v hv => (hall v hv).2.2.2⟩

theorem cleanLoopInv_step {n : ℕ} {core : DijCore} {raw : DijRaw} {i v : ℕ}
    {dC pC sC posC : List ℕ} (hc : CleanLoopInv n core raw i dC pC sC posC)
    (hv : v < n) (hveq : raw.touched.getD i 0 = v) :
    CleanLoopInv n core raw (i + 1)
      (dC.set v 0) (pC.set v 0) (sC.set v 0) (posC.set v 0) := by
  refine ⟨by simp [hc.1], by simp [hc.2.1], by simp [hc.2.2.1], by simp [hc.2.2.2.1], ?_⟩
  intro x hx hcond
  by_cases hxv : x = v
  · subst hxv
    simp [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hx]
  · simp only [getD_set_ne' hxv]
    apply hc.2.2.2.2 x hx
    rcases hcond with hnone | ⟨k, hk, hkx⟩
    · left; exact hnone
    · right
      have hki : k ≠ i := fun heq => hxv (hkx.symm.trans (heq ▸ hveq))
      exact ⟨k, by omega, hkx⟩

theorem dijCleanup_meets {w : ℕ} {p : Program} {f zeroP : ℕ}
    (hp : p.procs[f]? = some (dijCleanup zeroP))
    (hzero : Meets w p zeroP ((dijZeroPrefixSpec w).withCost fun x _ => dijZeroPrefixCost x.2)) :
    Meets w p f ((dijCleanupSpec w).withCost fun x _ => dijCleanupCost (seenCard x.1 x.2.2)) := by
  refine meets_of_dijRaw_only
    (nOf := fun x => x.1) (WOf := fun x => x.2.1) (coreOf := fun x => x.2.2)
    (P := fun x args st => args = [st, x.1] ∧ st + dijStateSize x.1 < 2 ^ w ∧
      x.2.2.sett.Nodup ∧ (∀ v ∈ x.2.2.sett, v < x.1 ∧ x.2.2.tent v ≠ none))
    (fun ⟨_, _, _⟩ _ => rfl) ?_
  sep_enter ⟨n, W, core⟩ with hfit hnd hsett hrep
  have hfit' : st + 7 * n + 10 < 2 ^ w := by unfold dijStateSize at hfit; wr_omega
  have hnt_eq : raw.nTouched = seenCard n core := by
    rw [hrep.nTouched_eq_seen_card]; unfold seenCard
    congr 1
  have hsz_le_nt : raw.sz ≤ raw.nTouched := hrep.sz_le_nTouched
  have hns_le_nt : core.sett.length ≤ raw.nTouched := hrep.sett_le_nTouched hnd hsett
  have hal : raw.arr.length = n := hrep.heap_bij.arr_len
  have hpl : raw.pos.length = n := hrep.heap_bij.pos_len
  have hdl : raw.dist.length = n := hrep.dist_len
  have hparl : raw.par.length = n := hrep.par_len
  have hsl : raw.state.length = n := hrep.state_len
  have hsettl : raw.settled.length = n := hrep.settled_len
  have htl : raw.touched.length = n := hrep.touched_len
  have hsz_le : raw.sz ≤ n := hrep.heap_bij.sz_le
  have hns_le : core.sett.length ≤ n := hrep.sett_le
  have hnt_le : raw.nTouched ≤ n := hrep.touched_le
  sep_apply dijRawAssn_eq st n core raw
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step
  have hsz_eq : sz = raw.sz := by simp only [hsz, dijHdr]; rfl
  have hns_eq : ns = core.sett.length := by
    have h1 : a6 + n + 1 - (st + 7 * n) = 1 := by wr_omega
    simp only [hns, h1, dijHdr]; rfl
  have hnt_eq' : nt = raw.nTouched := by
    have h2 : a6 + n + 2 - (st + 7 * n) = 2 := by wr_omega
    simp only [hnt, h2, dijHdr]; rfl
  subst hsz_eq hns_eq hnt_eq'
  have ha3_eq : st + 3 * n = a2 + n := by wr_omega
  have ha5_eq : st + 5 * n = a4 + n := by wr_omega
  rw [ha3_eq, ha5_eq]
  -- Zero `arr[0..sz-1]` and `settled[0..ns-1]`
  sep_step from (raw.arr, raw.sz)
  sep_step from (raw.settled, core.sett.length)
  rw [zeroPrefix_eq_replicate (by wr_omega) (fun k hk1 hk2 => hrep.heap_bij.tail_zero k hk1 (by wr_omega)), hal]
  rw [zeroPrefix_eq_replicate (by wr_omega) (fun k hk1 hk2 => hrep.sett_tail k hk1 (by wr_omega)), hsettl]
  -- Zero `dist, par, state, pos, touched` for `0..nt-1`
  have hclean0 : CleanLoopInv n core raw 0 raw.dist raw.par raw.state raw.pos :=
    ⟨hdl, hparl, hsl, hpl, fun v hv hc => by
      rcases hc with hnone | ⟨k, hk, _⟩
      · obtain ⟨h1, h2, h3, h4⟩ := hrep.unseen_spec v hv hnone
        exact ⟨h2, h3, h1, h4⟩
      · wr_omega⟩
  sep_apply (congrArg (Assn.list (st + 6 * n)) (zeroPrefix_zero raw.touched)).symm
  sep_for (fun i (s : ℕ × List ℕ × List ℕ × List ℕ × List ℕ) =>
      (⟨[st, n, st + n, a2, a2 + n, a4, a4 + n, a6, a6 + n, raw.sz, core.sett.length,
        raw.nTouched, 0, i, s.1],
        i ≤ raw.nTouched ∧ CleanLoopInv n core raw i s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2,
        65 * (raw.nTouched - i) + 330,
        [Assn.list st s.2.1, Assn.list (st + n) s.2.2.1, Assn.list (st + 2 * n) s.2.2.2.1,
         Assn.list (a2 + n) (List.replicate n 0), Assn.list (st + 4 * n) s.2.2.2.2,
         Assn.list (a4 + n) (List.replicate n 0),
         Assn.list (st + 6 * n) (zeroPrefix raw.touched i),
         Assn.list (st + 7 * n) (dijHdr core raw)]⟩ : SInv))
    with ⟨vR, dC, pC, sC, posC⟩
  · have hlzp : (zeroPrefix raw.touched i).length = n := by
      rw [length_zeroPrefix (by wr_omega), htl]
    have hget_zp : (zeroPrefix raw.touched i)[i]'(by wr_omega) = raw.touched.getD i 0 := by
      rw [List.getD_eq_getElem _ _ (by wr_omega)]
      simp [zeroPrefix]
    have hv_lt : (zeroPrefix raw.touched i)[i]'(by wr_omega) < n := by
      rw [hget_zp]; exact (hrep.touched_lt i hhi).1
    have hdcl := hinv_1.1
    have hpcl := hinv_1.2.1
    have hscl := hinv_1.2.2.1
    have hposcl := hinv_1.2.2.2.1
    sep_step
    have hi6 : a6 + i - (st + 6 * n) = i := by wr_omega
    have hv_eq : v = raw.touched.getD i 0 := by
      rw [hv, ← hget_zp]; congr 1
    have hv_lt' : v < n := by rw [hv_eq]; exact (hrep.touched_lt i hhi).1
    sep_run
    · rw [hi6, zeroPrefix_set (by wr_omega)]
    · have hi2 : a2 + v - (st + 2 * n) = v := by wr_omega
      have hi4 : a4 + v - (st + 4 * n) = v := by wr_omega
      rw [hi2, hi4]
      exact cleanLoopInv_step hinv_1 hv_lt' hv_eq.symm
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := cleanLoopInv_done hrep hinv_1
    rw [zeroPrefix_eq_replicate (by wr_omega) (fun k hk1 hk2 => hrep.touched_tail k hk1 (by wr_omega)), htl]
    have ha7_eq : st + 7 * n = a6 + n := by wr_omega
    rw [ha7_eq]
    sep_step from (dijHdr core raw, 10)
    rw [zeroPrefix_eq_replicate (by simp) (by intro k hk1 hk2; simp at hk2; wr_omega)]
    simp only [length_dijHdr]
    rw [← ha3_eq, ← ha5_eq, ← ha7_eq]
    sep_apply (zeroBlock_split st n).symm
    sep_run
    simp only [dijZeroPrefixCost]; wr_omega
  · simp only [dijCleanupCost, dijZeroPrefixCost]; rw [← hnt_eq]; push_cast; wr_omega

theorem dijCleanup_meetsO {w : ℕ} {p : Program} {f zeroP : ℕ}
    (hp : p.procs[f]? = some (dijCleanup zeroP))
    (hzero : p.procs[zeroP]? = some dijZeroPrefix) :
    MeetsO w p f (dijCleanupSpec w) fun x _ => seenCard x.1 x.2.2 + 1 :=
  MeetsO.of_meets (dijCleanup_meets hp (dijZeroPrefix_meets hzero))
    ⟨550, fun _ => by simp only [dijCleanupCost]; wr_omega⟩

end NegSSSP.Dijkstra
