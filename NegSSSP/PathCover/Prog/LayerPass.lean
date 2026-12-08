module

public import NegSSSP.PathCover.Prog.LayerReps
public import NegSSSP.PathCover.Prog.LayerInner

/-!
# Per-layer counting and filling passes for `layeredProj`

This file implements and verifies the two per-layer loops that populate the CSR arrays of
`layeredBuiltGraph G Ls`:

* `layerCountOne`: for one layer `(P, Gp)` at vertex offset `off`, computes the outgoing degree
  (intra-layer + inter-layer) of each vertex `off + u'` and writes `oOut[off + u' + 1]`, in
  `O(|V(P)| + projOutDegSum G P + 1)`.
* `layerFillOne`: for one layer `(P, Gp)` at vertex offset `off`, writes shifted intra-layer
  edges followed by inter-layer edges into `(bOut, wtOut)` for each vertex `off + u'`, in
  `O(|V(P)| + |E(P)| + projOutDegSum G P + 1)`.

All seven layering helpers (`layerAddReps`, `clearRepMarks`, `layerCountVertex`, `layerCountOne`,
`layerFillIntra`, `layerFillInter`, `layerFillOne`) are collected in `layerHelpersMod : Module String`
with `layerHelpersMod_meets`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std NegSSSP.Graph NegSSSP.Wram

namespace NegSSSP.PathCover

/-! ## Pure CSR prefix-step and remaining-degree helpers -/

/-- Remaining `G`-out-degree sum for `u' ∈ [i, P.graph.n)`. -/
def projOutDegRem (G : Graph) (P : RepProj) (i : ℕ) : ℕ :=
  ((List.range (P.graph.n - i)).map fun k => G.outDeg (P.proj (i + k))).sum

theorem projOutDegRem_zero (G : Graph) (P : RepProj) :
    projOutDegRem G P 0 = projOutDegSum G P := by
  unfold projOutDegRem projOutDegSum
  have h : ∀ n, ((List.range n).map fun k => G.outDeg (P.proj (0 + k))).sum =
      ∑ u' ∈ Finset.range n, G.outDeg (P.proj u') := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton, Finset.sum_range_succ, ih]
      simp
  simpa using h P.graph.n

theorem projOutDegRem_end (G : Graph) (P : RepProj) :
    projOutDegRem G P P.graph.n = 0 := by
  simp [projOutDegRem]

theorem projOutDegRem_step {G : Graph} {P : RepProj} {i : ℕ} (hi : i < P.graph.n) :
    projOutDegRem G P i = G.outDeg (P.proj i) + projOutDegRem G P (i + 1) := by
  unfold projOutDegRem
  have hsub : P.graph.n - i = (P.graph.n - (i + 1)) + 1 := by omega
  rw [hsub, List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
  simp only [Nat.add_zero, Function.comp_def]
  congr 1
  congr 1
  apply List.map_congr_left
  intro k _
  congr 2; omega

theorem offsets_take_set_succ (G' : Graph) {k : ℕ} (hk : k < G'.n) :
    ((offsets G'.n (outAdj G')).take (k + 1) ++ List.replicate (G'.n - k) 0).set (k + 1)
        (start (outAdj G') (k + 1)) =
      (offsets G'.n (outAdj G')).take (k + 2) ++ List.replicate (G'.n - (k + 1)) 0 := by
  have hlen : ((offsets G'.n (outAdj G')).take (k + 1)).length = k + 1 := by
    rw [List.length_take, length_offsets_outAdj]; omega
  have hcap : G'.n - k = (G'.n + 1) - (k + 1) := by omega
  have hs := set_append_replicate
    (xs := (offsets G'.n (outAdj G')).take (k + 1)) (cap := G'.n + 1)
    (v := start (outAdj G') (k + 1)) (by omega)
  rw [hlen] at hs
  rw [hcap, hs]
  have htake : (offsets G'.n (outAdj G')).take (k + 2) =
      (offsets G'.n (outAdj G')).take (k + 1) ++ [start (outAdj G') (k + 1)] := by
    rw [List.take_add_one, List.getElem?_eq_getElem (by rw [length_offsets_outAdj]; omega)]
    simp [offsets]
  rw [← htake]
  congr 2; omega

theorem targets_take_start_succ {G' : Graph} (hG' : EdgesValid G') {k : ℕ} (hk : k < G'.n) :
    (targets G'.n (outAdj G')).take (start (outAdj G') (k + 1)) =
      (targets G'.n (outAdj G')).take (start (outAdj G') k) ++ outAdj G' k := by
  have hlen_t : (targets G'.n (outAdj G')).length = G'.m := length_targets_outAdj hG'
  have hmono : start (outAdj G') (k + 1) ≤ G'.m := by
    rw [← start_outAdj_n hG']; exact start_mono (outAdj G') (by omega)
  have hsucc : start (outAdj G') (k + 1) = start (outAdj G') k + (outAdj G' k).length :=
    start_succ (outAdj G') k
  apply List.ext_getElem
  · simp only [List.length_take, List.length_append]
    omega
  · intro j hj _
    have hj_lt : j < start (outAdj G') (k + 1) := by
      simp only [List.length_take] at hj; omega
    rw [List.getElem_take]
    by_cases hlt : j < start (outAdj G') k
    · rw [List.getElem_append_left (by simp only [List.length_take]; omega), List.getElem_take]
    · have hr : j - start (outAdj G') k < (outAdj G' k).length := by omega
      have hrE : j - start (outAdj G') k < (outEdges G' k).length := by simpa [outAdj] using hr
      rw [List.getElem_append_right (by simp only [List.length_take]; omega)]
      have hidx : ((targets G'.n (outAdj G')).take (start (outAdj G') k)).length =
          start (outAdj G') k := by simp only [List.length_take]; omega
      simp only [hidx]
      have hget := targets_outAdj_getD hk hrE
      have hadd : start (outAdj G') k + (j - start (outAdj G') k) = j := by omega
      rw [hadd, List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hrE] at hget
      rw [hget]
      simp [outAdj]

theorem wTargetsNat_take_start_succ {G' : Graph} (hG' : EdgesValid G') {k : ℕ} (hk : k < G'.n) :
    (wTargetsNat G').take (start (outAdj G') (k + 1)) =
      (wTargetsNat G').take (start (outAdj G') k) ++ (outWts G' k).map Int.toNat := by
  have hlen_w : (wTargetsNat G').length = G'.m := length_wTargetsNat_eq hG'
  have hmono : start (outAdj G') (k + 1) ≤ G'.m := by
    rw [← start_outAdj_n hG']; exact start_mono (outAdj G') (by omega)
  have hsucc : start (outAdj G') (k + 1) = start (outAdj G') k + (outEdges G' k).length := by
    rw [start_succ, length_outAdj, length_outEdges]
  apply List.ext_getElem
  · simp only [List.length_take, List.length_append, List.length_map, length_outWts,
      ← length_outEdges]
    omega
  · intro j hj _
    have hj_lt : j < start (outAdj G') (k + 1) := by
      simp only [List.length_take] at hj; omega
    rw [List.getElem_take]
    by_cases hlt : j < start (outAdj G') k
    · rw [List.getElem_append_left (by simp only [List.length_take]; omega), List.getElem_take]
    · have hrE : j - start (outAdj G') k < (outEdges G' k).length := by omega
      rw [List.getElem_append_right (by simp only [List.length_take]; omega)]
      have hidx : ((wTargetsNat G').take (start (outAdj G') k)).length =
          start (outAdj G') k := by simp only [List.length_take]; omega
      simp only [hidx]
      have hget := wTargetsNat_getD hk hrE
      have hadd : start (outAdj G') k + (j - start (outAdj G') k) = j := by omega
      rw [hadd, List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hrE] at hget
      rw [hget]
      simp [outWts]

/-! ## `layerCountOne`: counting offsets for one layer -/

/-- Fill `oOut[off + 1 .. off + nP]` for one layer `(P, Gp)` at offset `off`, returning
the updated cumulative edge count `cur`. -/
wram_def layerCountOne (cntVP : ℕ) (oG, bG, oP, piP, mark, oOut, nP, off, cur) {
  c := cur
  nextOff := off + nP
  for u' in 0 .. nP {
    loP := mem[oP + u']
    hiP := mem[oP + u' + 1]
    c := c + (hiP - loP)
    u := mem[piP + u']
    loG := mem[oG + u]
    hiG := mem[oG + u + 1]
    c := cntVP(bG, mark, loG, hiG, nextOff, c)
    mem[oOut + off + u' + 1] := c
  }
  return c
}

def layerCountOneSpec (w : ℕ) :
    Spec (Graph × Graph × RepProj × Graph × (ℕ → Option ℕ) × ℕ) where
  pre := fun (G, G_built, P, Gp, rep, off) args =>
    ⨆ (oG : ℕ) (bG : ℕ) (oP : ℕ) (piP : ℕ) (mark : ℕ) (oOut : ℕ),
      ⌜args = [oG, bG, oP, piP, mark, oOut, P.graph.n, off, start (outAdj G_built) off] ∧
        EdgesValid G ∧ EdgesValid G_built ∧ EdgesValid Gp ∧ Gp.n = P.graph.n ∧
        off + P.graph.n ≤ G_built.n ∧
        (∀ u' < P.graph.n, P.proj u' < G.n) ∧
        (∀ u' < P.graph.n, outEdges G_built (off + u') =
          layerIntraOut Gp off u' ++ layerInterOut G P rep (off + P.graph.n) u') ∧
        G_built.m < 2 ^ w ∧ off + P.graph.n < 2 ^ w ∧ 1 < 2 ^ w⌝ *
        Assn.adj oG bG G.n (outAdj G) *
        Assn.list oP (offsets Gp.n (outAdj Gp)) *
        Assn.list piP (projList P) *
        Assn.list mark (repMarkArr G.n rep) *
        Assn.list oOut ((offsets G_built.n (outAdj G_built)).take (off + 1) ++
          List.replicate (G_built.n - off) 0)
  post := fun (G, G_built, P, Gp, rep, off) args ret =>
    ⨆ (oG : ℕ) (bG : ℕ) (oP : ℕ) (piP : ℕ) (mark : ℕ) (oOut : ℕ),
      ⌜args = [oG, bG, oP, piP, mark, oOut, P.graph.n, off, start (outAdj G_built) off] ∧
        ret = start (outAdj G_built) (off + P.graph.n)⌝ *
        Assn.adj oG bG G.n (outAdj G) *
        Assn.list oP (offsets Gp.n (outAdj Gp)) *
        Assn.list piP (projList P) *
        Assn.list mark (repMarkArr G.n rep) *
        Assn.list oOut ((offsets G_built.n (outAdj G_built)).take (off + P.graph.n + 1) ++
          List.replicate (G_built.n - (off + P.graph.n)) 0)

attribute [local irreducible] offsets targets wTargetsNat outAdj repMarkArr projList
  layerIntraOut layerInterOut interCount in
theorem layerCountOne_meets {w : ℕ} {p : Program} {f cntVP : ℕ}
    (hp : p.procs[f]? = some (layerCountOne cntVP))
    (hcnt : Meets w p cntVP ((layerCountVertexSpec w).withCost fun x _ =>
      45 * (x.2.2.2.1 - x.2.2.1) + 20)) :
    Meets w p f ((layerCountOneSpec w).withCost fun x _ =>
      45 * projOutDegSum x.1 x.2.2.1 + 95 * x.2.2.1.graph.n + 35) := by
  sep_enter ⟨G, G_built, P, Gp, rep, off⟩
    with hG hGb hGp hGpn hoff hproj hout hmGb hno hw1
  sep_apply (show Assn.adj oG bG G.n (outAdj G) =
    Assn.list oG (offsets G.n (outAdj G)) * Assn.list bG (targets G.n (outAdj G)) from rfl)
  sep_step -- c := cur
  sep_step -- nextOff := off + nP
  sep_for (fun u' (t : ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[oG, bG, oP, piP, mark, oOut, P.graph.n, off, start (outAdj G_built) off,
      start (outAdj G_built) (off + u'), off + P.graph.n, u',
      t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2],
      u' ≤ P.graph.n,
      45 * projOutDegRem G P u' + 82 * (P.graph.n - u') + 10,
      [Assn.list oG (offsets G.n (outAdj G)),
       Assn.list bG (targets G.n (outAdj G)),
       Assn.list oP (offsets Gp.n (outAdj Gp)),
       Assn.list piP (projList P),
       Assn.list mark (repMarkArr G.n rep),
       Assn.list oOut ((offsets G_built.n (outAdj G_built)).take (off + u' + 1) ++
         List.replicate (G_built.n - (off + u')) 0)]⟩) with t
  · have hu'_lt : u' < P.graph.n := hhi
    have hu'_Gp : u' < Gp.n := by omega
    have hu_lt : P.proj u' < G.n := hproj u' hu'_lt
    have hout_u : outEdges G_built (off + u') =
        layerIntraOut Gp off u' ++ layerInterOut G P rep (off + P.graph.n) u' := hout u' hu'_lt
    have hdeg_Gb : G_built.outDeg (off + u') =
        Gp.outDeg u' + (layerInterOut G P rep (off + P.graph.n) u').length := by
      rw [← length_outEdges, hout_u, List.length_append]
      simp only [layerIntraOut, List.length_map, length_outEdges]
    have hstart_Gb : start (outAdj G_built) (off + u' + 1) =
        start (outAdj G_built) (off + u') + Gp.outDeg u' +
          (layerInterOut G P rep (off + P.graph.n) u').length := by
      rw [start_succ, length_outAdj, hdeg_Gb]; omega
    have hstart_Gb_le : start (outAdj G_built) (off + u' + 1) ≤ G_built.m := by
      rw [← start_outAdj_n hGb]; exact start_mono (outAdj G_built) (by omega)
    have hstart_Gp_succ : start (outAdj Gp) (u' + 1) = start (outAdj Gp) u' + Gp.outDeg u' := by
      rw [start_succ, length_outAdj]
    have hstart_G_succ : start (outAdj G) (P.proj u' + 1) =
        start (outAdj G) (P.proj u') + G.outDeg (P.proj u') := by
      rw [start_succ, length_outAdj]
    have hstart_G_le : start (outAdj G) (P.proj u' + 1) ≤ (targets G.n (outAdj G)).length := by
      rw [length_targets_outAdj hG, ← start_outAdj_n hG]
      exact start_mono (outAdj G) (by omega)
    have hloP_eq : (offsets Gp.n (outAdj Gp))[u']'(by rw [length_offsets_outAdj]; omega) =
        start (outAdj Gp) u' := by simp [offsets]
    have hhiP_eq : (offsets Gp.n (outAdj Gp))[u' + 1]'(by rw [length_offsets_outAdj]; omega) =
        start (outAdj Gp) (u' + 1) := by simp [offsets]
    have hpi_eq : (projList P)[u']'(by rw [length_projList]; exact hu'_lt) = P.proj u' := by
      simp [projList]
    have hloG_eq : (offsets G.n (outAdj G))[P.proj u']'(by rw [length_offsets_outAdj]; omega) =
        start (outAdj G) (P.proj u') := by simp [offsets]
    have hhiG_eq : (offsets G.n (outAdj G))[P.proj u' + 1]'(by rw [length_offsets_outAdj]; omega) =
        start (outAdj G) (P.proj u' + 1) := by simp [offsets]
    have hinter_eq := interCount_csr_eq hG (P := P) (rep := rep) (nextOff := off + P.graph.n) hu_lt
    have hrem := projOutDegRem_step (G := G) hu'_lt
    sep_step -- loP
    sep_step -- hiP
    have hdiffP : hiP - loP = Gp.outDeg u' := by rw [hloP, hhiP, hloP_eq, hhiP_eq]; omega
    have hc_mid_lt : start (outAdj G_built) (off + u') + (hiP - loP) < 2 ^ w := by omega
    sep_step -- c := c + (hiP - loP)
    sep_step -- u := mem[piP + u']
    have hu_eq : u = P.proj u' := by rw [hu, hpi_eq]
    sep_step -- loG
    sep_step -- hiG
    have hloG_val : loG = start (outAdj G) (P.proj u') := by rw [hloG]; simp only [hu_eq]; exact hloG_eq
    have hhiG_val : hiG = start (outAdj G) (P.proj u' + 1) := by
      rw [hhiG]; simp only [hu_eq]; exact hhiG_eq
    have hlt_targets : ∀ e, start (outAdj G) (P.proj u') ≤ e →
        e < start (outAdj G) (P.proj u' + 1) →
        (targets G.n (outAdj G)).getD e 0 < (repMarkArr G.n rep).length := by
      intro e he1 he2
      rw [length_repMarkArr]
      have hr : e - start (outAdj G) (P.proj u') < (outEdges G (P.proj u')).length := by
        rw [length_outEdges]; omega
      have hget := targets_outAdj_getD hu_lt hr
      rw [show start (outAdj G) (P.proj u') + (e - start (outAdj G) (P.proj u')) = e by omega] at hget
      rw [hget]
      have hmem : (outEdges G (P.proj u')).getD (e - start (outAdj G) (P.proj u')) (0, 0) ∈
          outEdges G (P.proj u') := by
        rw [List.getD_eq_getElem _ _ hr]; exact List.getElem_mem hr
      exact (hG _ (mem_outEdges_iff.1 hmem)).2
    have hcur_cnt : start (outAdj G_built) (off + u') + (hiP - loP) +
        interCount (targets G.n (outAdj G)) (repMarkArr G.n rep)
          (start (outAdj G) (P.proj u')) (start (outAdj G) (P.proj u' + 1)) (off + P.graph.n) <
        2 ^ w := by
      rw [hdiffP, hinter_eq]; omega
    sep_step from (targets G.n (outAdj G), repMarkArr G.n rep,
      start (outAdj G) (P.proj u'), start (outAdj G) (P.proj u' + 1),
      off + P.graph.n, start (outAdj G_built) (off + u') + (hiP - loP))
    have hc_next : c_2 = start (outAdj G_built) (off + u' + 1) := by
      rw [hc_2, hdiffP, hinter_eq]; omega
    have hset := offsets_take_set_succ G_built (k := off + u') (by omega)
    sep_run
  · sep_apply (show Assn.list oG (offsets G.n (outAdj G)) * Assn.list bG (targets G.n (outAdj G)) =
      Assn.adj oG bG G.n (outAdj G) from rfl)
    sep_run
  · rw [projOutDegRem_zero]; omega

/-! ## `layerFillOne`: filling targets and weights for one layer -/

/-- Fill `(bOut, wtOut)` with shifted intra-layer edges and inter-layer edges for one layer
`(P, Gp)` at vertex offset `off`, returning the updated edge cursor `cur`. -/
wram_def layerFillOne (fillInP fillExP : ℕ)
    (oG, bG, wtG, oP, bP, wtP, piP, mark, bOut, wtOut, nP, off, cur) {
  c := cur
  nextOff := off + nP
  for u' in 0 .. nP {
    loP := mem[oP + u']
    hiP := mem[oP + u' + 1]
    c := fillInP(bP, wtP, bOut, wtOut, loP, hiP, off, c)
    u := mem[piP + u']
    loG := mem[oG + u]
    hiG := mem[oG + u + 1]
    c := fillExP(bG, wtG, mark, bOut, wtOut, loG, hiG, nextOff, c)
  }
  return c
}

def layerFillOneSpec (w : ℕ) :
    Spec (Graph × Graph × RepProj × Graph × (ℕ → Option ℕ) × ℕ) where
  pre := fun (G, G_built, P, Gp, rep, off) args =>
    ⨆ (oG : ℕ) (bG : ℕ) (wtG : ℕ) (oP : ℕ) (bP : ℕ) (wtP : ℕ)
      (piP : ℕ) (mark : ℕ) (bOut : ℕ) (wtOut : ℕ),
      ⌜args = [oG, bG, wtG, oP, bP, wtP, piP, mark, bOut, wtOut,
          P.graph.n, off, start (outAdj G_built) off] ∧
        EdgesValid G ∧ EdgesValid G_built ∧ EdgesValid Gp ∧ Gp.n = P.graph.n ∧
        off + P.graph.n ≤ G_built.n ∧
        (∀ u' < P.graph.n, P.proj u' < G.n) ∧
        (∀ u' < P.graph.n, outEdges G_built (off + u') =
          layerIntraOut Gp off u' ++ layerInterOut G P rep (off + P.graph.n) u') ∧
        G_built.m < 2 ^ w ∧ off + P.graph.n < 2 ^ w ∧ 1 < 2 ^ w⌝ *
        wadjNat oG bG wtG G *
        wadjNat oP bP wtP Gp *
        Assn.list piP (projList P) *
        Assn.list mark (repMarkArr G.n rep) *
        Assn.list bOut ((targets G_built.n (outAdj G_built)).take (start (outAdj G_built) off) ++
          List.replicate (G_built.m - start (outAdj G_built) off) 0) *
        Assn.list wtOut ((wTargetsNat G_built).take (start (outAdj G_built) off) ++
          List.replicate (G_built.m - start (outAdj G_built) off) 0)
  post := fun (G, G_built, P, Gp, rep, off) args ret =>
    ⨆ (oG : ℕ) (bG : ℕ) (wtG : ℕ) (oP : ℕ) (bP : ℕ) (wtP : ℕ)
      (piP : ℕ) (mark : ℕ) (bOut : ℕ) (wtOut : ℕ),
      ⌜args = [oG, bG, wtG, oP, bP, wtP, piP, mark, bOut, wtOut,
          P.graph.n, off, start (outAdj G_built) off] ∧
        ret = start (outAdj G_built) (off + P.graph.n)⌝ *
        wadjNat oG bG wtG G *
        wadjNat oP bP wtP Gp *
        Assn.list piP (projList P) *
        Assn.list mark (repMarkArr G.n rep) *
        Assn.list bOut
          ((targets G_built.n (outAdj G_built)).take (start (outAdj G_built) (off + P.graph.n)) ++
            List.replicate (G_built.m - start (outAdj G_built) (off + P.graph.n)) 0) *
        Assn.list wtOut
          ((wTargetsNat G_built).take (start (outAdj G_built) (off + P.graph.n)) ++
            List.replicate (G_built.m - start (outAdj G_built) (off + P.graph.n)) 0)

attribute [local irreducible] offsets targets wTargetsNat outAdj outWts outEdges start
  Graph.outDeg repMarkArr projList layerIntraOut layerInterOut
  interCount interTargets interWeights projOutDegRem in
theorem layerFillOne_meets {w : ℕ} {p : Program} {f fillInP fillExP : ℕ}
    (hp : p.procs[f]? = some (layerFillOne fillInP fillExP))
    (hin : Meets w p fillInP ((layerFillIntraSpec w).withCost fun x _ =>
      48 * (x.2.2.2.2.2.2.1 - x.2.2.2.2.2.1) + 20))
    (hex : Meets w p fillExP ((layerFillInterSpec w).withCost fun x _ =>
      68 * (x.2.2.2.2.2.2.2.1 - x.2.2.2.2.2.2.1) + 25)) :
    Meets w p f ((layerFillOneSpec w).withCost fun x _ =>
      48 * x.2.2.2.1.m + 68 * projOutDegSum x.1 x.2.2.1 + 135 * x.2.2.1.graph.n + 35) := by
  sep_enter ⟨G, G_built, P, Gp, rep, off⟩
    with hG hGb hGp hGpn hoff hproj hout hmGb hno hw1
  sep_apply (show wadjNat oG bG wtG G =
    Assn.list oG (offsets G.n (outAdj G)) * Assn.list bG (targets G.n (outAdj G)) *
      Assn.list wtG (wTargetsNat G) from rfl)
  sep_apply (show wadjNat oP bP wtP Gp =
    Assn.list oP (offsets Gp.n (outAdj Gp)) * Assn.list bP (targets Gp.n (outAdj Gp)) *
      Assn.list wtP (wTargetsNat Gp) from rfl)
  sep_step -- c := cur
  sep_step -- nextOff := off + nP
  sep_for (fun u' (t : ℕ × ℕ × ℕ × ℕ × ℕ) =>
    let pos := start (outAdj G_built) (off + u')
    ⟨[oG, bG, wtG, oP, bP, wtP, piP, mark, bOut, wtOut, P.graph.n, off,
      start (outAdj G_built) off, pos, off + P.graph.n, u',
      t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2],
      u' ≤ P.graph.n,
      48 * (Gp.m - start (outAdj Gp) u') + 68 * projOutDegRem G P u' +
        120 * (P.graph.n - u') + 10,
      [Assn.list oG (offsets G.n (outAdj G)),
       Assn.list bG (targets G.n (outAdj G)),
       Assn.list wtG (wTargetsNat G),
       Assn.list oP (offsets Gp.n (outAdj Gp)),
       Assn.list bP (targets Gp.n (outAdj Gp)),
       Assn.list wtP (wTargetsNat Gp),
       Assn.list piP (projList P),
       Assn.list mark (repMarkArr G.n rep),
       Assn.list bOut ((targets G_built.n (outAdj G_built)).take pos ++
         List.replicate (G_built.m - pos) 0),
       Assn.list wtOut ((wTargetsNat G_built).take pos ++
         List.replicate (G_built.m - pos) 0)]⟩) with t
  · have hu'_lt : u' < P.graph.n := hhi
    have hu'_Gp : u' < Gp.n := by omega
    have hu_lt : P.proj u' < G.n := hproj u' hu'_lt
    have hout_u : outEdges G_built (off + u') =
        layerIntraOut Gp off u' ++ layerInterOut G P rep (off + P.graph.n) u' := hout u' hu'_lt
    have hdeg_Gb : G_built.outDeg (off + u') =
        Gp.outDeg u' + (layerInterOut G P rep (off + P.graph.n) u').length := by
      rw [← length_outEdges, hout_u, List.length_append]
      simp only [layerIntraOut, List.length_map, length_outEdges]
    have hstart_Gb : start (outAdj G_built) (off + u' + 1) =
        start (outAdj G_built) (off + u') + Gp.outDeg u' +
          (layerInterOut G P rep (off + P.graph.n) u').length := by
      rw [start_succ, length_outAdj, hdeg_Gb]; omega
    have hstart_Gb_le : start (outAdj G_built) (off + u' + 1) ≤ G_built.m := by
      rw [← start_outAdj_n hGb]; exact start_mono (outAdj G_built) (by omega)
    have hstart_Gp_succ : start (outAdj Gp) (u' + 1) = start (outAdj Gp) u' + Gp.outDeg u' := by
      rw [start_succ, length_outAdj]
    have hstart_Gp_le : start (outAdj Gp) (u' + 1) ≤ Gp.m := by
      rw [← start_outAdj_n hGp]; exact start_mono (outAdj Gp) (by omega)
    have hstart_G_succ : start (outAdj G) (P.proj u' + 1) =
        start (outAdj G) (P.proj u') + G.outDeg (P.proj u') := by
      rw [start_succ, length_outAdj]
    have hstart_G_le : start (outAdj G) (P.proj u' + 1) ≤ G.m := by
      rw [← start_outAdj_n hG]; exact start_mono (outAdj G) (by omega)
    have hlen_tGp : (targets Gp.n (outAdj Gp)).length = Gp.m := length_targets_outAdj hGp
    have hlen_wGp : (wTargetsNat Gp).length = Gp.m := length_wTargetsNat_eq hGp
    have hlen_tG : (targets G.n (outAdj G)).length = G.m := length_targets_outAdj hG
    have hlen_wG : (wTargetsNat G).length = G.m := length_wTargetsNat_eq hG
    have hlen_tGb : (targets G_built.n (outAdj G_built)).length = G_built.m :=
      length_targets_outAdj hGb
    have hlen_wGb : (wTargetsNat G_built).length = G_built.m := length_wTargetsNat_eq hGb
    have hloP_eq : (offsets Gp.n (outAdj Gp))[u']'(by rw [length_offsets_outAdj]; omega) =
        start (outAdj Gp) u' := by simp [offsets]
    have hhiP_eq : (offsets Gp.n (outAdj Gp))[u' + 1]'(by rw [length_offsets_outAdj]; omega) =
        start (outAdj Gp) (u' + 1) := by simp [offsets]
    have hpi_eq : (projList P)[u']'(by rw [length_projList]; exact hu'_lt) = P.proj u' := by
      simp [projList]
    have hloG_eq : (offsets G.n (outAdj G))[P.proj u']'(by rw [length_offsets_outAdj]; omega) =
        start (outAdj G) (P.proj u') := by simp [offsets]
    have hhiG_eq : (offsets G.n (outAdj G))[P.proj u' + 1]'(by rw [length_offsets_outAdj]; omega) =
        start (outAdj G) (P.proj u' + 1) := by simp [offsets]
    have hinter_c := interCount_csr_eq hG (P := P) (rep := rep) (nextOff := off + P.graph.n) hu_lt
    have hinter_t := interTargets_csr_eq hG (P := P) (rep := rep) (nextOff := off + P.graph.n) hu_lt
    have hinter_w := interWeights_csr_eq hG (P := P) (rep := rep) (nextOff := off + P.graph.n) hu_lt
    have hintra_t := intraTargets_csr_eq hGp (off := off) hu'_Gp
    have hintra_w := intraWeights_csr_eq hGp (off := off) hu'_Gp
    have hrem := projOutDegRem_step (G := G) hu'_lt
    have hoff_bP : ∀ e, start (outAdj Gp) u' ≤ e → e < start (outAdj Gp) (u' + 1) →
        off + (targets Gp.n (outAdj Gp)).getD e 0 < 2 ^ w := by
      intro e he1 he2
      have hr : e - start (outAdj Gp) u' < (outEdges Gp u').length := by
        rw [length_outEdges]; omega
      have hget := targets_outAdj_getD hu'_Gp hr
      rw [show start (outAdj Gp) u' + (e - start (outAdj Gp) u') = e by omega] at hget
      rw [hget]
      have hmem : (outEdges Gp u').getD (e - start (outAdj Gp) u') (0, 0) ∈ outEdges Gp u' := by
        rw [List.getD_eq_getElem _ _ hr]; exact List.getElem_mem hr
      have hv : ((outEdges Gp u').getD (e - start (outAdj Gp) u') (0, 0)).1 < Gp.n :=
        (hGp _ (mem_outEdges_iff.1 hmem)).2
      omega
    sep_step -- loP
    sep_step -- hiP
    have hloP_val : loP = start (outAdj Gp) u' := by rw [hloP, hloP_eq]
    have hhiP_val : hiP = start (outAdj Gp) (u' + 1) := by rw [hhiP, hhiP_eq]
    have hbPref_len : ((targets G_built.n (outAdj G_built)).take
        (start (outAdj G_built) (off + u'))).length = start (outAdj G_built) (off + u') := by
      rw [List.length_take, hlen_tGb]; omega
    have hwtPref_len : ((wTargetsNat G_built).take
        (start (outAdj G_built) (off + u'))).length = start (outAdj G_built) (off + u') := by
      rw [List.length_take, hlen_wGb]; omega
    sep_step from (targets Gp.n (outAdj Gp), wTargetsNat Gp,
      (targets G_built.n (outAdj G_built)).take (start (outAdj G_built) (off + u')),
      (wTargetsNat G_built).take (start (outAdj G_built) (off + u')),
      G_built.m, start (outAdj Gp) u', start (outAdj Gp) (u' + 1),
      off, start (outAdj G_built) (off + u'))
    sep_step -- u := mem[piP + u']
    have hu_eq : u = P.proj u' := by rw [hu, hpi_eq]
    sep_step -- loG
    sep_step -- hiG
    have hloG_val : loG = start (outAdj G) (P.proj u') := by
      rw [hloG]; simp only [hu_eq]; exact hloG_eq
    have hhiG_val : hiG = start (outAdj G) (P.proj u' + 1) := by
      rw [hhiG]; simp only [hu_eq]; exact hhiG_eq
    have hlt_targets : ∀ e, start (outAdj G) (P.proj u') ≤ e →
        e < start (outAdj G) (P.proj u' + 1) →
        (targets G.n (outAdj G)).getD e 0 < (repMarkArr G.n rep).length := by
      intro e he1 he2
      rw [length_repMarkArr]
      have hr : e - start (outAdj G) (P.proj u') < (outEdges G (P.proj u')).length := by
        rw [length_outEdges]; omega
      have hget := targets_outAdj_getD hu_lt hr
      rw [show start (outAdj G) (P.proj u') + (e - start (outAdj G) (P.proj u')) = e by omega] at hget
      rw [hget]
      have hmem : (outEdges G (P.proj u')).getD (e - start (outAdj G) (P.proj u')) (0, 0) ∈
          outEdges G (P.proj u') := by
        rw [List.getD_eq_getElem _ _ hr]; exact List.getElem_mem hr
      exact (hG _ (mem_outEdges_iff.1 hmem)).2
    have hmid_len_b : ((targets G_built.n (outAdj G_built)).take (start (outAdj G_built) (off + u')) ++
        (((targets Gp.n (outAdj Gp)).drop (start (outAdj Gp) u')).take
          (start (outAdj Gp) (u' + 1) - start (outAdj Gp) u')).map (off + ·)).length =
        start (outAdj G_built) (off + u') + (start (outAdj Gp) (u' + 1) - start (outAdj Gp) u') := by
      simp only [List.length_append, List.length_take, List.length_map, List.length_drop]
      omega
    have hmid_len_w : ((wTargetsNat G_built).take (start (outAdj G_built) (off + u')) ++
        ((wTargetsNat Gp).drop (start (outAdj Gp) u')).take
          (start (outAdj Gp) (u' + 1) - start (outAdj Gp) u')).length =
        start (outAdj G_built) (off + u') + (start (outAdj Gp) (u' + 1) - start (outAdj Gp) u') := by
      simp only [List.length_append, List.length_take, List.length_drop]
      omega
    have hcap_ex : start (outAdj G_built) (off + u') +
        (start (outAdj Gp) (u' + 1) - start (outAdj Gp) u') +
        interCount (targets G.n (outAdj G)) (repMarkArr G.n rep)
          (start (outAdj G) (P.proj u')) (start (outAdj G) (P.proj u' + 1)) (off + P.graph.n) ≤
        G_built.m := by
      rw [hinter_c]; clear * - hstart_Gb hstart_Gb_le hstart_Gp_succ; omega
    have hpos_next : start (outAdj G_built) (off + u') +
        (start (outAdj Gp) (u' + 1) - start (outAdj Gp) u') +
        interCount (targets G.n (outAdj G)) (repMarkArr G.n rep)
          (start (outAdj G) (P.proj u')) (start (outAdj G) (P.proj u' + 1)) (off + P.graph.n) =
        start (outAdj G_built) (off + (u' + 1)) := by
      rw [hinter_c, show off + (u' + 1) = off + u' + 1 by omega]
      clear * - hstart_Gb hstart_Gp_succ
      omega
    have hbt_eq : (targets G_built.n (outAdj G_built)).take (start (outAdj G_built) (off + (u' + 1))) =
        (targets G_built.n (outAdj G_built)).take (start (outAdj G_built) (off + u')) ++
          (((targets Gp.n (outAdj Gp)).drop (start (outAdj Gp) u')).take
            (start (outAdj Gp) (u' + 1) - start (outAdj Gp) u')).map (off + ·) ++
          interTargets (targets G.n (outAdj G)) (repMarkArr G.n rep)
            (start (outAdj G) (P.proj u')) (start (outAdj G) (P.proj u' + 1)) (off + P.graph.n) := by
      rw [show off + (u' + 1) = off + u' + 1 by omega, targets_take_start_succ hGb (by omega),
        hintra_t, hinter_t, List.append_assoc]
      congr 1
      unfold outAdj; rw [hout_u, List.map_append]
    have hwt_eq : (wTargetsNat G_built).take (start (outAdj G_built) (off + (u' + 1))) =
        (wTargetsNat G_built).take (start (outAdj G_built) (off + u')) ++
          ((wTargetsNat Gp).drop (start (outAdj Gp) u')).take
            (start (outAdj Gp) (u' + 1) - start (outAdj Gp) u') ++
          interWeights (targets G.n (outAdj G)) (wTargetsNat G) (repMarkArr G.n rep)
            (start (outAdj G) (P.proj u')) (start (outAdj G) (P.proj u' + 1)) (off + P.graph.n) := by
      rw [show off + (u' + 1) = off + u' + 1 by omega, wTargetsNat_take_start_succ hGb (by omega),
        hintra_w, hinter_w, List.append_assoc]
      congr 1
      unfold outWts; rw [hout_u, List.map_append, List.map_append]
    sep_step from (targets G.n (outAdj G), wTargetsNat G, repMarkArr G.n rep,
      (targets G_built.n (outAdj G_built)).take (start (outAdj G_built) (off + u')) ++
        (((targets Gp.n (outAdj Gp)).drop (start (outAdj Gp) u')).take
          (start (outAdj Gp) (u' + 1) - start (outAdj Gp) u')).map (off + ·),
      (wTargetsNat G_built).take (start (outAdj G_built) (off + u')) ++
        ((wTargetsNat Gp).drop (start (outAdj Gp) u')).take
          (start (outAdj Gp) (u' + 1) - start (outAdj Gp) u'),
      G_built.m, start (outAdj G) (P.proj u'), start (outAdj G) (P.proj u' + 1),
      off + P.graph.n,
      start (outAdj G_built) (off + u') + (start (outAdj Gp) (u' + 1) - start (outAdj Gp) u'))
    · rw [hpos_next, hbt_eq]
    · rw [hpos_next, hwt_eq]
  · have hsp : start (outAdj Gp) P.graph.n = Gp.m := by rw [← hGpn, start_outAdj_n hGp]
    sep_apply (show Assn.list oG (offsets G.n (outAdj G)) * Assn.list bG (targets G.n (outAdj G)) *
      Assn.list wtG (wTargetsNat G) = wadjNat oG bG wtG G from rfl)
    sep_apply (show Assn.list oP (offsets Gp.n (outAdj Gp)) * Assn.list bP (targets Gp.n (outAdj Gp)) *
      Assn.list wtP (wTargetsNat Gp) = wadjNat oP bP wtP Gp from rfl)
    sep_run
  · rw [projOutDegRem_zero, start_zero]; omega

/-! ## Module bundling all 7 layering helpers -/

/-- Module containing all seven helper procedures for `layeredProj`. -/
def layerHelpersMod : Module String := ⟨[
  ("layerAddReps",     fun _ => layerAddReps),
  ("clearRepMarks",    fun _ => clearRepMarks),
  ("layerCountVertex", fun _ => layerCountVertex),
  ("layerCountOne",    fun idx => layerCountOne (idx "layerCountVertex")),
  ("layerFillIntra",   fun _ => layerFillIntra),
  ("layerFillInter",   fun _ => layerFillInter),
  ("layerFillOne",     fun idx => layerFillOne (idx "layerFillIntra") (idx "layerFillInter"))
]⟩

theorem layerHelpersMod_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hp : layerHelpersMod.Placed p idx) :
    Meets w p (idx "layerAddReps")
        ((layerAddRepsSpec w).withCost fun x _ => 80 * x.2.2.2.2.1.length + 25) ∧
    Meets w p (idx "clearRepMarks")
        ((clearRepMarksSpec w).withCost fun x _ => 35 * x.2.2.length + 15) ∧
    Meets w p (idx "layerCountVertex")
        ((layerCountVertexSpec w).withCost fun x _ => 45 * (x.2.2.2.1 - x.2.2.1) + 20) ∧
    Meets w p (idx "layerCountOne")
        ((layerCountOneSpec w).withCost fun x _ =>
          45 * projOutDegSum x.1 x.2.2.1 + 95 * x.2.2.1.graph.n + 35) ∧
    Meets w p (idx "layerFillIntra")
        ((layerFillIntraSpec w).withCost fun x _ =>
          48 * (x.2.2.2.2.2.2.1 - x.2.2.2.2.2.1) + 20) ∧
    Meets w p (idx "layerFillInter")
        ((layerFillInterSpec w).withCost fun x _ =>
          68 * (x.2.2.2.2.2.2.2.1 - x.2.2.2.2.2.2.1) + 25) ∧
    Meets w p (idx "layerFillOne")
        ((layerFillOneSpec w).withCost fun x _ =>
          48 * x.2.2.2.1.m + 68 * projOutDegSum x.1 x.2.2.1 + 135 * x.2.2.1.graph.n + 35) := by
  have hadd := layerAddReps_meets (w := w)
    (hp.get (n := "layerAddReps") (b := fun _ => layerAddReps) (by simp [layerHelpersMod]))
  have hclr := clearRepMarks_meets (w := w)
    (hp.get (n := "clearRepMarks") (b := fun _ => clearRepMarks) (by simp [layerHelpersMod]))
  have hcv := layerCountVertex_meets (w := w)
    (hp.get (n := "layerCountVertex") (b := fun _ => layerCountVertex) (by simp [layerHelpersMod]))
  have hco := layerCountOne_meets (w := w)
    (hp.get (n := "layerCountOne") (b := fun idx => layerCountOne (idx "layerCountVertex"))
      (by simp [layerHelpersMod])) hcv
  have hfi := layerFillIntra_meets (w := w)
    (hp.get (n := "layerFillIntra") (b := fun _ => layerFillIntra) (by simp [layerHelpersMod]))
  have hfe := layerFillInter_meets (w := w)
    (hp.get (n := "layerFillInter") (b := fun _ => layerFillInter) (by simp [layerHelpersMod]))
  have hfo := layerFillOne_meets (w := w)
    (hp.get (n := "layerFillOne")
      (b := fun idx => layerFillOne (idx "layerFillIntra") (idx "layerFillInter"))
      (by simp [layerHelpersMod])) hfi hfe
  exact ⟨hadd, hclr, hcv, hco, hfi, hfe, hfo⟩

end NegSSSP.PathCover
