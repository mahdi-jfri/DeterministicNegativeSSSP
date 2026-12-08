module

public import NegSSSP.Wram.InduceRenumber

/-!
# Projected inter-layer edges (`liftEdges`)

This file implements `liftEdges n' H π rep` (step 2 of constructing `G''` in Section 5.1 of the
paper): given a graph `H`, a projection array `pi` of length `n'` (`π u' = pi[u'] < H.n`), and a
representative array `rep` of length `H.n` (`rep v < n'`), build the `n'`-vertex graph with edges
`(u', rep v, w)` for each `(π u', v, w) ∈ E(H)`, in `O(n' + m_out + 1)` time and space.

Notice `(liftEdges n' H π rep).m = sumOutDeg H pi`, so callers compute `mOut := sumOutDegs(oH, pi, n')`
in `O(n' + 1)` time (`InduceRenumber.lean`) and then call `graphLiftEdges`.

All procedures are packaged in `liftEdgesMod : Module String`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace NegSSSP.Wram

/-! ### CSR identities for `liftEdges` -/

theorem outEdges_liftEdges (n' : ℕ) (H : Graph) (π rep : ℕ → ℕ) {u' : ℕ} (hu' : u' < n') :
    outEdges (liftEdges n' H π rep) u' =
      (outEdges H (π u')).map fun vw => (rep vw.1, vw.2) := by
  conv_lhs => unfold outEdges; simp only [liftEdges, List.filter_flatMap]
  have hchunks : ∀ j ∈ List.range n',
      (((outEdges H (π j)).map fun vw => (j, rep vw.1, vw.2)).filter
        fun e => decide (e.1 = u')) =
      if j = u' then (outEdges H (π j)).map fun vw => (j, rep vw.1, vw.2) else [] := by
    intro j _
    split_ifs with hju
    · subst hju
      rw [List.filter_eq_self]
      intro e he
      simp only [List.mem_map] at he
      rcases he with ⟨vw, _, rfl⟩; simp
    · rw [List.filter_eq_nil_iff]
      intro e he
      simp only [List.mem_map] at he
      rcases he with ⟨vw, _, rfl⟩; simp [hju]
  rw [List.flatMap_congr hchunks]
  have hfm : ∀ k, u' < k →
      ((List.range k).flatMap fun j =>
        if j = u' then (outEdges H (π j)).map fun vw => (j, rep vw.1, vw.2) else []) =
      (outEdges H (π u')).map fun vw => (u', rep vw.1, vw.2) := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
      · have hne : k ≠ u' := by omega
        rw [ite_eq_right hne, List.append_nil, ih hk]
      · have hnil : ((List.range u').flatMap fun j =>
            if j = u' then (outEdges H (π j)).map fun vw => (j, rep vw.1, vw.2) else []) = [] := by
          rw [List.flatMap_eq_nil_iff]
          intro j hj; rw [List.mem_range] at hj
          exact ite_eq_right (by omega)
        rw [hnil, List.nil_append]; simp
  rw [hfm n' hu', List.map_map]; rfl

theorem start_liftEdges_eq_sumOutDeg (H : Graph) (pi : List ℕ) (rep : ℕ → ℕ)
    {k : ℕ} (hk : k ≤ pi.length) :
    start (outAdj (liftEdges pi.length H (fun u => pi.getD u 0) rep)) k =
      sumOutDeg H (pi.take k) := by
  induction k with
  | zero => simp [start_zero, sumOutDeg]
  | succ k ih =>
    rw [start_succ, ih (by omega), sumOutDeg_take_succ H pi (by omega)]
    congr 1
    simp only [outAdj, List.length_map, outEdges_liftEdges _ _ _ _ (show k < pi.length by omega),
      length_outEdges, List.getD_eq_getElem _ 0 (show k < pi.length by omega)]

theorem m_liftEdges_eq_sumOutDeg {H : Graph} {pi : List ℕ} {rep : ℕ → ℕ}
    (hH : EdgesValid H) (hrep : ∀ v < H.n, rep v < pi.length) :
    (liftEdges pi.length H (fun u => pi.getD u 0) rep).m = sumOutDeg H pi := by
  have hG' := edgesValid_liftEdges (n' := pi.length) (π := fun u => pi.getD u 0) hH hrep
  rw [← start_outAdj_n hG']
  change start (outAdj (liftEdges pi.length H (fun u => pi.getD u 0) rep)) pi.length = _
  rw [start_liftEdges_eq_sumOutDeg H pi rep le_rfl, List.take_length]

private theorem liftEdges_getElem {H : Graph} {pi rep : List ℕ}
    (hH : EdgesValid H) (hrep_lt : ∀ v < H.n, rep.getD v 0 < pi.length)
    {u' r : ℕ} (hu' : u' < pi.length) (hr : r < (outEdges H (pi.getD u' 0)).length) :
    let G' := liftEdges pi.length H (fun u => pi.getD u 0) (fun v => rep.getD v 0)
    let vw := (outEdges H (pi.getD u' 0)).getD r (0, 0)
    let pos := start (outAdj G') u' + r
    pos < G'.m ∧
      (targets G'.n (outAdj G')).getD pos 0 = rep.getD vw.1 0 ∧
      (wTargets G').getD pos 0 = encInt vw.2 := by
  intro G' vw pos
  have hG' := edgesValid_liftEdges (n' := pi.length) (π := fun u => pi.getD u 0) hH hrep_lt
  have hfe : outEdges G' u' = (outEdges H (pi.getD u' 0)).map fun e => (rep.getD e.1 0, e.2) :=
    outEdges_liftEdges _ _ _ _ hu'
  have hr' : r < (outEdges G' u').length := by rw [hfe, List.length_map]; exact hr
  have hpos_lt : pos < G'.m := by
    have h1 : start (outAdj G') (u' + 1) ≤ G'.m := by
      have := start_mono (outAdj G') (show u' + 1 ≤ G'.n by exact hu')
      rwa [start_outAdj_n hG'] at this
    rw [start_succ, length_outAdj, ← length_outEdges] at h1
    change start (outAdj G') u' + r < G'.m; omega
  refine ⟨hpos_lt, ?_, ?_⟩
  · change (targets G'.n (outAdj G')).getD (start (outAdj G') u' + r) 0 = _
    rw [targets_outAdj_getD (G := G') hu' hr', hfe,
      List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hr), List.getElem_map]
    simp only [vw, List.getD_eq_getElem _ _ hr]
  · change (wTargets G').getD (start (outAdj G') u' + r) 0 = _
    rw [wTargets_getD (G := G') hu' hr', hfe,
      List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hr), List.getElem_map]
    simp only [vw, List.getD_eq_getElem _ _ hr]

/-! ### `liftEdges` procedures -/

/-- Inner loop: copy outgoing edges `[lo, hi)` of `H` at vertex `π u'`, mapping targets through
`rep`, into `(bOut, wtOut)` starting at `cur`. -/
wram_def liftEdgesVertex (bH, wtH, rep, bOut, wtOut, lo, hi, cur) {
  c := cur
  for k in lo .. hi {
    v := mem[bH + k]
    mem[bOut + c] := mem[rep + v]
    mem[wtOut + c] := mem[wtH + k]
    c := c + 1
  }
  return c
}

def liftEdgesVertexSpec (w : ℕ) : Spec (Graph × List ℕ × List ℕ × ℕ) where
  pre := fun (H, pi, rep, u') args => ⨆ (bH : ℕ) (wtH : ℕ) (rAddr : ℕ) (bOut : ℕ) (wtOut : ℕ),
    let pu := pi.getD u' 0
    let G' := liftEdges pi.length H (fun u => pi.getD u 0) (fun v => rep.getD v 0)
    ⌜args = [bH, wtH, rAddr, bOut, wtOut, start (outAdj H) pu, start (outAdj H) (pu + 1),
        start (outAdj G') u'] ∧
      EdgesValid H ∧ (∀ x ∈ pi, x < H.n) ∧ rep.length = H.n ∧
      (∀ v < H.n, rep.getD v 0 < pi.length) ∧ u' < pi.length ∧ G'.m < 2 ^ w⌝ *
      Assn.list bH (targets H.n (outAdj H)) *
      Assn.list wtH (wTargets H) *
      Assn.list rAddr rep *
      Assn.list bOut ((targets G'.n (outAdj G')).take (start (outAdj G') u') ++
        List.replicate (G'.m - start (outAdj G') u') 0) *
      Assn.list wtOut ((wTargets G').take (start (outAdj G') u') ++
        List.replicate (G'.m - start (outAdj G') u') 0)
  post := fun (H, pi, rep, u') args v => ⨆ (bH : ℕ) (wtH : ℕ) (rAddr : ℕ) (bOut : ℕ) (wtOut : ℕ),
    let pu := pi.getD u' 0
    let G' := liftEdges pi.length H (fun u => pi.getD u 0) (fun v => rep.getD v 0)
    ⌜args = [bH, wtH, rAddr, bOut, wtOut, start (outAdj H) pu, start (outAdj H) (pu + 1),
        start (outAdj G') u'] ∧
      v = start (outAdj G') (u' + 1)⌝ *
      Assn.list bH (targets H.n (outAdj H)) *
      Assn.list wtH (wTargets H) *
      Assn.list rAddr rep *
      Assn.list bOut ((targets G'.n (outAdj G')).take (start (outAdj G') (u' + 1)) ++
        List.replicate (G'.m - start (outAdj G') (u' + 1)) 0) *
      Assn.list wtOut ((wTargets G').take (start (outAdj G') (u' + 1)) ++
        List.replicate (G'.m - start (outAdj G') (u' + 1)) 0)

theorem liftEdgesVertex_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some liftEdgesVertex) :
    Meets w p f ((liftEdgesVertexSpec w).withCost fun x _ =>
      55 * x.1.outDeg (x.2.1.getD x.2.2.2 0) + 25) := by
  sep_enter ⟨H, pi, rep, u'⟩ with hH hpi hrep_len hrep_lt hu' hm_fit
  set pu := pi.getD u' 0 with hpu_def
  set G' := liftEdges pi.length H (fun u => pi.getD u 0) (fun v => rep.getD v 0) with hG'_def
  have hpu : pu < H.n := by
    rw [hpu_def, List.getD_eq_getElem _ 0 hu']; exact hpi _ (List.getElem_mem hu')
  have hG' : EdgesValid G' := edgesValid_liftEdges hH hrep_lt
  have htlen : (targets H.n (outAdj H)).length = H.m := length_targets_outAdj hH
  have hwlen : (wTargets H).length = H.m := length_wTargets_eq hH
  have htlen' : (targets G'.n (outAdj G')).length = G'.m := length_targets_outAdj hG'
  have hwlen' : (wTargets G').length = G'.m := length_wTargets_eq hG'
  have hsu1_le : start (outAdj H) (pu + 1) ≤ H.m := by
    have := start_mono (outAdj H) (show pu + 1 ≤ H.n by omega)
    rwa [start_outAdj_n hH] at this
  have hsu_le : start (outAdj H) pu ≤ start (outAdj H) (pu + 1) := start_mono (outAdj H) (by omega)
  have hdeg : start (outAdj H) (pu + 1) - start (outAdj H) pu = H.outDeg pu := by
    rw [start_succ, length_outAdj]; omega
  have hdeg' : start (outAdj G') (u' + 1) = start (outAdj G') u' + H.outDeg pu := by
    rw [start_succ, outAdj, List.length_map, outEdges_liftEdges _ _ _ _ hu', List.length_map,
      length_outEdges]
  have hsu1'_le : start (outAdj G') (u' + 1) ≤ G'.m := by
    have := start_mono (outAdj G') (show u' + 1 ≤ G'.n by exact hu')
    rwa [start_outAdj_n hG'] at this
  sep_step
  have h0b : start (outAdj G') u' =
      start (outAdj G') u' + (start (outAdj H) pu - start (outAdj H) pu) := by omega
  sep_for (fun k (v : ℕ) =>
      let pos := start (outAdj G') u' + (k - start (outAdj H) pu)
      ⟨[bH, wtH, rAddr, bOut, wtOut, start (outAdj H) pu, start (outAdj H) (pu + 1),
        start (outAdj G') u', pos, k, v],
       start (outAdj H) pu ≤ k ∧ k ≤ start (outAdj H) (pu + 1),
       45 * (start (outAdj H) (pu + 1) - k) + 5,
       [Assn.list bH (targets H.n (outAdj H)),
        Assn.list wtH (wTargets H),
        Assn.list rAddr rep,
        Assn.list bOut ((targets G'.n (outAdj G')).take pos ++ List.replicate (G'.m - pos) 0),
        Assn.list wtOut ((wTargets G').take pos ++ List.replicate (G'.m - pos) 0)]⟩)
    with v
  · set r := k - start (outAdj H) pu
    have hr : r < (outEdges H pu).length := by
      rw [start_succ, length_outAdj] at hhi; rw [length_outEdges]; omega
    have hkr : start (outAdj H) pu + r = k := by omega
    have hr_succ : k + 1 - start (outAdj H) pu = r + 1 := by omega
    set vw := (outEdges H pu).getD r (0, 0)
    have hmem_e : (pu, vw.1, vw.2) ∈ H.edges := by
      rw [← mem_outEdges_iff]; simp only [vw, List.getD_eq_getElem _ _ hr]; exact List.getElem_mem hr
    have hv_lt : vw.1 < H.n := (hH _ hmem_e).2
    have hb_get : (targets H.n (outAdj H))[k]'(by omega) = vw.1 := by
      rw [← List.getD_eq_getElem _ 0 (by omega), ← hkr]; exact targets_outAdj_getD hpu hr
    have hw_get : (wTargets H)[k]'(by omega) = encInt vw.2 := by
      rw [← List.getD_eq_getElem _ 0 (by omega), ← hkr]; exact wTargets_getD hpu hr
    obtain ⟨hpos_lt, hbt, hwt_eq⟩ := liftEdges_getElem hH hrep_lt hu' hr
    have hpos_lt' : start (outAdj G') u' + r < G'.m := hpos_lt
    have hbt' : (targets G'.n (outAdj G'))[start (outAdj G') u' + r]'(by rw [htlen']; exact hpos_lt') =
        rep.getD vw.1 0 := by
      rw [← List.getD_eq_getElem _ 0 (by rw [htlen']; exact hpos_lt')]; exact hbt
    have hwt' : (wTargets G')[start (outAdj G') u' + r]'(by rw [hwlen']; exact hpos_lt') =
        encInt vw.2 := by
      rw [← List.getD_eq_getElem _ 0 (by rw [hwlen']; exact hpos_lt')]; exact hwt_eq
    have hblen : start (outAdj G') u' + r <
        ((targets G'.n (outAdj G')).take (start (outAdj G') u' + r) ++
          List.replicate (G'.m - (start (outAdj G') u' + r)) 0).length := by
      rw [List.length_append, List.length_take, htlen', Nat.min_eq_left hpos_lt'.le,
        List.length_replicate]; omega
    have hwlen_out : start (outAdj G') u' + r <
        ((wTargets G').take (start (outAdj G') u' + r) ++
          List.replicate (G'.m - (start (outAdj G') u' + r)) 0).length := by
      rw [List.length_append, List.length_take, hwlen', Nat.min_eq_left hpos_lt'.le,
        List.length_replicate]; omega
    sep_step
    have hv_eq : v_1 = vw.1 := by rw [hv_1]; exact hb_get
    subst hv_eq
    have hrep_get : rep[vw.1]'(by omega) = rep.getD vw.1 0 :=
      (List.getD_eq_getElem _ 0 (by omega)).symm
    sep_run
    · rw [hrep_get, hr_succ, ← Nat.add_assoc]
      exact set_take_append_rep (by rw [htlen']) (by rw [htlen']; exact hpos_lt') hbt'
    · rw [hw_get, hr_succ, ← Nat.add_assoc]
      exact set_take_append_rep (by rw [hwlen']) (by rw [hwlen']; exact hpos_lt') hwt'
  · have hdone : start (outAdj G') u' + (start (outAdj H) (pu + 1) - start (outAdj H) pu) =
        start (outAdj G') (u' + 1) := by rw [hdeg, hdeg']
    sep_apply (congrArg (fun p => Assn.list bOut ((targets G'.n (outAdj G')).take p ++
      List.replicate (G'.m - p) 0)) hdone)
    sep_apply (congrArg (fun p => Assn.list wtOut ((wTargets G').take p ++
      List.replicate (G'.m - p) 0)) hdone)
    sep_run

/-- Core CSR builder for `liftEdges pi.length H π rep`. -/
wram_def liftEdgesCore (vertP : ℕ) (oH, bH, wtH, pi, rep, oOut, bOut, wtOut, n') {
  cur := 0
  for u in 0 .. n' {
    mem[oOut + u] := cur
    pu := mem[pi + u]
    lo := mem[oH + pu]
    hi := mem[oH + pu + 1]
    cur := vertP(bH, wtH, rep, bOut, wtOut, lo, hi, cur)
  }
  mem[oOut + n'] := cur
  return cur
}

def liftEdgesCoreSpec (w : ℕ) : Spec (Graph × List ℕ × List ℕ) where
  pre := fun (H, pi, rep) args => ⨆ (oH : ℕ) (bH : ℕ) (wtH : ℕ) (pAddr : ℕ) (rAddr : ℕ)
      (oOut : ℕ) (bOut : ℕ) (wtOut : ℕ),
    let G' := liftEdges pi.length H (fun u => pi.getD u 0) (fun v => rep.getD v 0)
    ⌜args = [oH, bH, wtH, pAddr, rAddr, oOut, bOut, wtOut, pi.length] ∧
      EdgesValid H ∧ (∀ x ∈ pi, x < H.n) ∧ rep.length = H.n ∧
      (∀ v < H.n, rep.getD v 0 < pi.length) ∧ G'.m < 2 ^ w⌝ *
      wadj oH bH wtH H * Assn.list pAddr pi * Assn.list rAddr rep *
      Assn.list oOut (List.replicate (pi.length + 1) 0) *
      Assn.list bOut (List.replicate G'.m 0) *
      Assn.list wtOut (List.replicate G'.m 0)
  post := fun (H, pi, rep) args v => ⨆ (oH : ℕ) (bH : ℕ) (wtH : ℕ) (pAddr : ℕ) (rAddr : ℕ)
      (oOut : ℕ) (bOut : ℕ) (wtOut : ℕ),
    let G' := liftEdges pi.length H (fun u => pi.getD u 0) (fun v => rep.getD v 0)
    ⌜args = [oH, bH, wtH, pAddr, rAddr, oOut, bOut, wtOut, pi.length] ∧ v = G'.m⌝ *
      wadj oH bH wtH H * Assn.list pAddr pi * Assn.list rAddr rep *
      wadj oOut bOut wtOut G'

theorem liftEdgesCore_meets {w : ℕ} {p : Program} {f vertP : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some (liftEdgesCore vertP))
    (hvp : Meets w p vertP ((liftEdgesVertexSpec w).withCost fun x _ =>
      55 * x.1.outDeg (x.2.1.getD x.2.2.2 0) + 25)) :
    Meets w p f ((liftEdgesCoreSpec w).withCost fun x _ =>
      60 * sumOutDeg x.1 x.2.1 + 75 * x.2.1.length + 45) := by
  sep_enter ⟨H, pi, rep⟩ with hH hpi hrep_len hrep_lt hm_fit
  set G' := liftEdges pi.length H (fun u => pi.getD u 0) (fun v => rep.getD v 0) with hG'_def
  have hGn : G'.n = pi.length := rfl
  have hG' : EdgesValid G' := edgesValid_liftEdges hH hrep_lt
  have htlen' : (targets G'.n (outAdj G')).length = G'.m := length_targets_outAdj hG'
  have hwlen' : (wTargets G').length = G'.m := length_wTargets_eq hG'
  have hwadj : wadj oH bH wtH H =
      Assn.list oH (offsets H.n (outAdj H)) * Assn.list bH (targets H.n (outAdj H)) *
        Assn.list wtH (wTargets H) := rfl
  sep_apply hwadj
  have h0o : List.replicate (pi.length + 1) 0 =
      (offsets G'.n (outAdj G')).take 0 ++ List.replicate (pi.length + 1 - 0) 0 := by simp
  have h0b : List.replicate G'.m 0 =
      (targets G'.n (outAdj G')).take (start (outAdj G') 0) ++
        List.replicate (G'.m - start (outAdj G') 0) 0 := by simp [start_zero]
  have h0w : List.replicate G'.m 0 =
      (wTargets G').take (start (outAdj G') 0) ++
        List.replicate (G'.m - start (outAdj G') 0) 0 := by simp [start_zero]
  sep_apply (congrArg (Assn.list oOut) h0o)
  sep_apply (congrArg (Assn.list bOut) h0b)
  sep_apply (congrArg (Assn.list wtOut) h0w)
  sep_step
  sep_for (fun u (t : ℕ × ℕ × ℕ) =>
      ⟨[oH, bH, wtH, pAddr, rAddr, oOut, bOut, wtOut, pi.length, start (outAdj G') u, u,
        t.1, t.2.1, t.2.2],
       u ≤ pi.length,
       60 * (sumOutDeg H pi - sumOutDeg H (pi.take u)) + 65 * (pi.length - u) + 15,
       [Assn.list oH (offsets H.n (outAdj H)),
        Assn.list bH (targets H.n (outAdj H)),
        Assn.list wtH (wTargets H),
        Assn.list pAddr pi,
        Assn.list rAddr rep,
        Assn.list oOut ((offsets G'.n (outAdj G')).take u ++ List.replicate (pi.length + 1 - u) 0),
        Assn.list bOut ((targets G'.n (outAdj G')).take (start (outAdj G') u) ++
          List.replicate (G'.m - start (outAdj G') u) 0),
        Assn.list wtOut ((wTargets G').take (start (outAdj G') u) ++
          List.replicate (G'.m - start (outAdj G') u) 0)]⟩)
    with ⟨pu, lo, hi⟩
  · have hpi_lt : pi[u] < H.n := hpi _ (List.getElem_mem hhi)
    have hpi_get : pi.getD u 0 = pi[u] := List.getD_eq_getElem _ 0 hhi
    have hlo_get : (offsets H.n (outAdj H))[pi[u]]'(by simp; omega) = start (outAdj H) pi[u] := by
      simp [offsets]
    have hhi_get : (offsets H.n (outAdj H))[pi[u] + 1]'(by simp; omega) =
        start (outAdj H) (pi[u] + 1) := by
      simp [offsets]
    have hstep_sum : sumOutDeg H (pi.take (u + 1)) = sumOutDeg H (pi.take u) + H.outDeg pi[u] :=
      sumOutDeg_take_succ H pi hhi
    have hsum_le : sumOutDeg H (pi.take (u + 1)) ≤ sumOutDeg H pi := by
      have := sumOutDeg_take_mono H pi (show u + 1 ≤ pi.length by omega)
      rwa [List.take_length] at this
    have ho_len : u < ((offsets G'.n (outAdj G')).take u ++ List.replicate (pi.length + 1 - u) 0).length := by
      simp [length_offsets, hGn]; omega
    sep_step
    have hset_o := set_offsets_step (G' := G') (u := u) (by exact hhi.le)
    sep_apply (congrArg (Assn.list oOut) hset_o)
    sep_step
    sep_step
    have hlo_eq : lo_1 = start (outAdj H) (pi.getD u 0) := by rw [hlo_1, hpi_get]; exact hlo_get
    subst hlo_eq
    sep_step
    have hhi_eq : hi_1 = start (outAdj H) (pi.getD u 0 + 1) := by rw [hhi_1, hpi_get]; exact hhi_get
    subst hhi_eq
    sep_step from (H, pi, rep, u)
  · have ho_len : pi.length <
        ((offsets G'.n (outAdj G')).take pi.length ++
          List.replicate (pi.length + 1 - pi.length) 0).length := by
      simp [length_offsets, hGn]
    sep_step
    have hset_o := set_offsets_step (G' := G') (u := pi.length) le_rfl
    have hfin_o : (offsets G'.n (outAdj G')).take (pi.length + 1) ++
        List.replicate (pi.length + 1 - (pi.length + 1)) 0 = offsets G'.n (outAdj G') := by
      have hlen_o : (offsets G'.n (outAdj G')).length = pi.length + 1 := length_offsets _ _
      rw [List.take_of_length_le (le_of_eq hlen_o), Nat.sub_self, List.replicate_zero,
        List.append_nil]
    sep_apply (congrArg (Assn.list oOut) (hset_o.trans hfin_o))
    have hstart' : start (outAdj G') pi.length = G'.m := start_outAdj_n hG'
    have hfin_b : (targets G'.n (outAdj G')).take (start (outAdj G') pi.length) ++
          List.replicate (G'.m - start (outAdj G') pi.length) 0 = targets G'.n (outAdj G') := by
      rw [hstart', List.take_of_length_le (by rw [htlen']), Nat.sub_self, List.replicate_zero,
        List.append_nil]
    have hfin_w : (wTargets G').take (start (outAdj G') pi.length) ++
          List.replicate (G'.m - start (outAdj G') pi.length) 0 = wTargets G' := by
      rw [hstart', List.take_of_length_le (by rw [hwlen']), Nat.sub_self, List.replicate_zero,
        List.append_nil]
    sep_apply (congrArg (Assn.list bOut) hfin_b)
    sep_apply (congrArg (Assn.list wtOut) hfin_w)
    sep_run
    rw [hwadj, wadj_eq]; sep_entail
    rw [List.take_length]; omega

/-- Space consumed by `graphLiftEdges` with `n'` vertices and `mOut = sumOutDeg H pi` edges. -/
def liftEdgesSpace (n' mOut : ℕ) : ℕ := n' + 1 + 2 * mOut

/-- Tank-allocating builder for `liftEdges n' H π rep` in `n' + 1 + 2 * mOut` tank cells at `h`:
* `oOut = h` (`n' + 1` cells),
* `bOut = h + n' + 1` (`mOut` cells),
* `wtOut = h + n' + 1 + mOut` (`mOut` cells),
where `mOut = sumOutDeg H pi = (liftEdges n' H π rep).m` (computed via `sumOutDegs`). -/
wram_def graphLiftEdges (coreP : ℕ) (oH, bH, wtH, pi, rep, n', mOut, h) {
  m2 := coreP(oH, bH, wtH, pi, rep, h, h + n' + 1, h + n' + 1 + mOut, n')
  return m2
}

def graphLiftEdgesSpec (w : ℕ) : Spec (Graph × List ℕ × List ℕ × ℕ) where
  pre := fun (H, pi, rep, r) args => ⨆ (oH : ℕ) (bH : ℕ) (wtH : ℕ) (pAddr : ℕ) (rAddr : ℕ) (h : ℕ),
    let mOut := sumOutDeg H pi
    ⌜args = [oH, bH, wtH, pAddr, rAddr, pi.length, mOut, h] ∧
      EdgesValid H ∧ (∀ x ∈ pi, x < H.n) ∧ rep.length = H.n ∧
      (∀ v < H.n, rep.getD v 0 < pi.length) ∧
      h + liftEdgesSpace pi.length mOut < 2 ^ w⌝ *
      wadj oH bH wtH H * Assn.list pAddr pi * Assn.list rAddr rep *
      Assn.tank h (liftEdgesSpace pi.length mOut + r)
  post := fun (H, pi, rep, r) args v => ⨆ (oH : ℕ) (bH : ℕ) (wtH : ℕ) (pAddr : ℕ) (rAddr : ℕ) (h : ℕ),
    let mOut := sumOutDeg H pi
    let G' := liftEdges pi.length H (fun u => pi.getD u 0) (fun v => rep.getD v 0)
    ⌜args = [oH, bH, wtH, pAddr, rAddr, pi.length, mOut, h] ∧ v = G'.m⌝ *
      wadj oH bH wtH H * Assn.list pAddr pi * Assn.list rAddr rep *
      wadj h (h + pi.length + 1) (h + pi.length + 1 + mOut) G' *
      Assn.tank (h + liftEdgesSpace pi.length mOut) r

theorem graphLiftEdges_meets {w : ℕ} {p : Program} {f coreP : ℕ}
    (hp : p.procs[f]? = some (graphLiftEdges coreP))
    (hcore : Meets w p coreP ((liftEdgesCoreSpec w).withCost fun x _ =>
      60 * sumOutDeg x.1 x.2.1 + 75 * x.2.1.length + 45)) :
    Meets w p f ((graphLiftEdgesSpec w).withCost fun x _ =>
      60 * sumOutDeg x.1 x.2.1 + 75 * x.2.1.length + 80) := by
  sep_enter ⟨H, pi, rep, r⟩ with hH hpi hrep_len hrep_lt hfit
  set G' := liftEdges pi.length H (fun u => pi.getD u 0) (fun v => rep.getD v 0)
  have hm_eq : G'.m = sumOutDeg H pi := m_liftEdges_eq_sumOutDeg hH hrep_lt
  have hsp : liftEdgesSpace pi.length (sumOutDeg H pi) + r =
      (pi.length + 1 + (G'.m + G'.m)) + r := by
    unfold liftEdgesSpace; omega
  sep_apply (congrArg (Assn.tank h) hsp)
  sep_apply Assn.tank_take h (pi.length + 1 + (G'.m + G'.m)) r
  sep_apply list_replicate_split h (pi.length + 1) (G'.m + G'.m)
  sep_apply list_replicate_split (h + (pi.length + 1)) G'.m G'.m
  have hm_fit : G'.m < 2 ^ w := by unfold liftEdgesSpace at hfit; omega
  sep_step from (H, pi, rep)
  sep_run

/-! ### Module -/

/-- The projected inter-layer edge builder module (`graphLiftEdges`, self-contained). -/
def liftEdgesMod : Module String := ⟨[
  ("liftEdgesVertex", fun _ => liftEdgesVertex),
  ("liftEdgesCore", fun idx => liftEdgesCore (idx "liftEdgesVertex")),
  ("graphLiftEdges", fun idx => graphLiftEdges (idx "liftEdgesCore"))
]⟩

theorem liftEdgesMod_noRand : liftEdgesMod.NoRand := by wram_no_rand

/-- `graphLiftEdges` runs in `O(n' + m_out + 1)` time. -/
theorem liftEdgesMod_meets {w : ℕ} {p : Program} {idx : String → ℕ} (hw : 1 < 2 ^ w)
    (hp : liftEdgesMod.Placed p idx) :
    MeetsO w p (idx "graphLiftEdges") (graphLiftEdgesSpec w)
      (fun x _ => x.2.1.length + sumOutDeg x.1 x.2.1 + 1) := by
  have hv := hp.get (n := "liftEdgesVertex") (b := fun _ => liftEdgesVertex)
    (by simp [liftEdgesMod])
  have hc := hp.get (n := "liftEdgesCore")
    (b := fun idx => liftEdgesCore (idx "liftEdgesVertex")) (by simp [liftEdgesMod])
  have hg := hp.get (n := "graphLiftEdges")
    (b := fun idx => graphLiftEdges (idx "liftEdgesCore")) (by simp [liftEdgesMod])
  exact MeetsO.of_meets (graphLiftEdges_meets hg (liftEdgesCore_meets hw hc (liftEdgesVertex_meets hw hv)))
    ⟨80, fun _ => by dsimp; wr_omega⟩

end NegSSSP.Wram
