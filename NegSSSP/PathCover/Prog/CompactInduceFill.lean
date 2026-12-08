module

public import WordRAM.Sep.Tactic
public import WordRAM.Sep.CostSpec
public import WordRAM.Std.Adjacency
public import WordRAM.Syntax
public import WordRAM.Module
public import NegSSSP.PathCover.Prog.CompactInduceCount

/-!
# Edge-filling pass for `compactInduce`

This file implements `compactFillVertex` and `compactFillEdges`, filling the CSR targets and
nonnegative weights arrays of `compactInduce G S repSet` in `O(|S| + outDegSum G S + 1)`, and
bundles all six low-level helper procedures into `compactInduceHelpersMod`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std NegSSSP.Graph NegSSSP.Wram

namespace NegSSSP.PathCover

private theorem ciKept_getElem {G : Graph} (_hG : EdgesValid G) (S repSet : Finset ℕ)
    {i r : ℕ} (hi : i < S.card)
    (hr : r < (outEdges G ((S.sort (· ≤ ·)).getD i 0)).length)
    (hmem : ((outEdges G ((S.sort (· ≤ ·)).getD i 0)).getD r (0, 0)).1 ∈ S) :
    let u := (S.sort (· ≤ ·)).getD i 0
    let G' := (compactInduce G S repSet).graph
    let pos := start (outAdj G') i + ciKept G S u r
    pos < G'.m ∧
      (targets S.card (outAdj G')).getD pos 0 =
        (S.sort (· ≤ ·)).idxOf ((outEdges G u).getD r (0, 0)).1 ∧
      (wTargetsNat G').getD pos 0 = ((outEdges G u).getD r (0, 0)).2.toNat := by
  intro u G' pos
  have hvalid' : EdgesValid G' := edgesValid_compactInduce G S repSet
  have hn' : G'.n = S.card := compactInduce_n G S repSet
  have hsplit : outEdges G u = (outEdges G u).take r ++
      (outEdges G u).getD r (0, 0) :: (outEdges G u).drop (r + 1) := by
    rw [List.getD_eq_getElem _ _ hr, ← List.drop_eq_getElem_cons hr, List.take_append_drop]
  have hmem' : ((outEdges G u).getD r (0, 0)).1 ∈ S := hmem
  have hoe : outEdges G' i =
      (((outEdges G u).take r).filterMap fun vw =>
        if vw.1 ∈ S then some ((S.sort (· ≤ ·)).idxOf vw.1, vw.2) else none) ++
      ((S.sort (· ≤ ·)).idxOf ((outEdges G u).getD r (0, 0)).1,
        ((outEdges G u).getD r (0, 0)).2) ::
      (((outEdges G u).drop (r + 1)).filterMap fun vw =>
        if vw.1 ∈ S then some ((S.sort (· ≤ ·)).idxOf vw.1, vw.2) else none) := by
    conv_lhs => rw [outEdges_compactInduce G S repSet hi, hsplit]
    simp only [List.filterMap_append, List.filterMap_cons, hmem', ↓reduceIte]
  have hpre_len : (((outEdges G u).take r).filterMap fun vw =>
      if vw.1 ∈ S then some ((S.sort (· ≤ ·)).idxOf vw.1, vw.2) else none).length =
      ciKept G S u r :=
    length_filterMap_ite_eq_length_filter _ _ _
  have hkb_lt : ciKept G S u r < (outEdges G' i).length := by
    rw [hoe, List.length_append, hpre_len]; simp
  have hpos_lt : pos < G'.m := by
    have h1 : start (outAdj G') (i + 1) ≤ G'.m := by
      have := start_mono (outAdj G') (show i + 1 ≤ G'.n by omega)
      rwa [start_outAdj_n hvalid'] at this
    rw [start_succ, length_outAdj, ← length_outEdges] at h1
    change start (outAdj G') i + ciKept G S u r < G'.m
    omega
  refine ⟨hpos_lt, ?_, ?_⟩
  · change (targets S.card (outAdj G')).getD (start (outAdj G') i + ciKept G S u r) 0 = _
    rw [← hn', targets_outAdj_getD (G := G') (by omega) hkb_lt, hoe,
      List.getD_append_right _ _ _ _ (le_of_eq hpre_len), hpre_len, Nat.sub_self]
    rfl
  · change (wTargetsNat G').getD (start (outAdj G') i + ciKept G S u r) 0 = _
    rw [wTargetsNat_getD (G := G') (by omega) hkb_lt, hoe,
      List.getD_append_right _ _ _ _ (le_of_eq hpre_len), hpre_len, Nat.sub_self]
    rfl

theorem set_take_append_rep_exact {xs : List ℕ} {pos v : ℕ}
    (hpos : pos < xs.length) (hv : xs[pos]'hpos = v) :
    (xs.take pos ++ List.replicate (xs.length - pos) 0).set pos v =
      xs.take (pos + 1) ++ List.replicate (xs.length - (pos + 1)) 0 := by
  have h1 : xs.take (pos + 1) = xs.take pos ++ [v] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hpos, hv]; simp
  have hrem : xs.length - pos = 1 + (xs.length - (pos + 1)) := by omega
  have htk : (xs.take pos).length = pos := by simp; omega
  rw [h1, hrem, List.replicate_add, List.set_append_right _ _ (by omega), htk, Nat.sub_self]
  simp [List.append_assoc]

/-- Fill targets and weights of `compactInduce G S repSet` for vertex `i` (`u = vs[i]`). -/
wram_def compactFillVertex (b, wt, mark, bOut, wtOut, lo, hi, cur) {
  c := cur
  for e in lo .. hi {
    v := mem[b + e]
    mv := mem[mark + v]
    if mv {
      mem[bOut + c] := mv - 1
      mem[wtOut + c] := mem[wt + e]
      c := c + 1
    }
  }
  return c
}

def compactFillVertexSpec (w : ℕ) : Spec (Graph × Finset ℕ × Finset ℕ × ℕ) where
  pre := fun (G, S, repSet, i) args => ⨆ (b : ℕ) (wt : ℕ) (mark : ℕ) (bOut : ℕ) (wtOut : ℕ),
    let u := (S.sort (· ≤ ·)).getD i 0
    let G' := (compactInduce G S repSet).graph
    ⌜args = [b, wt, mark, bOut, wtOut, start (outAdj G) u, start (outAdj G) (u + 1),
        start (outAdj G') i] ∧ EdgesValid G ∧ i < S.card ∧ u < G.n ∧ G'.m < 2 ^ w⌝ *
      Assn.list b (targets G.n (outAdj G)) *
      Assn.list wt (wTargetsNat G) *
      Assn.list mark (idxMarkArr G.n (S.sort (· ≤ ·)) S.card) *
      Assn.list bOut ((targets S.card (outAdj G')).take (start (outAdj G') i) ++
        List.replicate (G'.m - start (outAdj G') i) 0) *
      Assn.list wtOut ((wTargetsNat G').take (start (outAdj G') i) ++
        List.replicate (G'.m - start (outAdj G') i) 0)
  post := fun (G, S, repSet, i) args r => ⨆ (b : ℕ) (wt : ℕ) (mark : ℕ) (bOut : ℕ) (wtOut : ℕ),
    let u := (S.sort (· ≤ ·)).getD i 0
    let G' := (compactInduce G S repSet).graph
    ⌜args = [b, wt, mark, bOut, wtOut, start (outAdj G) u, start (outAdj G) (u + 1),
        start (outAdj G') i] ∧ r = start (outAdj G') (i + 1)⌝ *
      Assn.list b (targets G.n (outAdj G)) *
      Assn.list wt (wTargetsNat G) *
      Assn.list mark (idxMarkArr G.n (S.sort (· ≤ ·)) S.card) *
      Assn.list bOut ((targets S.card (outAdj G')).take (start (outAdj G') (i + 1)) ++
        List.replicate (G'.m - start (outAdj G') (i + 1)) 0) *
      Assn.list wtOut ((wTargetsNat G').take (start (outAdj G') (i + 1)) ++
        List.replicate (G'.m - start (outAdj G') (i + 1)) 0)

attribute [local irreducible] compactInduce targets wTargetsNat outAdj ciKept idxMarkArr in
theorem compactFillVertex_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some compactFillVertex) :
    Meets w p f ((compactFillVertexSpec w).withCost fun x _ =>
      58 * x.1.outDeg ((x.2.1.sort (· ≤ ·)).getD x.2.2.2 0) + 25) := by
  sep_enter ⟨G, S, repSet, i⟩ with hG hi hu hm'w
  set u := (S.sort (· ≤ ·)).getD i 0
  set G' := (compactInduce G S repSet).graph
  have hslen : (S.sort (· ≤ ·)).length = S.card := Finset.length_sort _
  have hvalid' : EdgesValid G' := edgesValid_compactInduce G S repSet
  have hn' : G'.n = S.card := compactInduce_n G S repSet
  have htlen : (targets G.n (outAdj G)).length = G.m := length_targets_outAdj hG
  have hwlen : (wTargetsNat G).length = G.m := length_wTargetsNat_eq hG
  have htlen' : (targets S.card (outAdj G')).length = G'.m := by
    rw [← hn']; exact length_targets_outAdj hvalid'
  have hwlen' : (wTargetsNat G').length = G'.m := length_wTargetsNat_eq hvalid'
  have hsu1 : start (outAdj G) (u + 1) ≤ G.m := by
    have := start_mono (outAdj G) (show u + 1 ≤ G.n by omega)
    rwa [start_outAdj_n hG] at this
  have hsu : start (outAdj G) u ≤ start (outAdj G) (u + 1) := start_mono (outAdj G) (by omega)
  have hdeg : start (outAdj G) (u + 1) - start (outAdj G) u = G.outDeg u := by
    rw [start_succ, length_outAdj]; omega
  sep_step
  subst hc
  sep_for (fun e (t : ℕ × ℕ) =>
    let pos := start (outAdj G') i + ciKept G S u (e - start (outAdj G) u)
    ⟨[b, wt, mark, bOut, wtOut, start (outAdj G) u, start (outAdj G) (u + 1),
      start (outAdj G') i, pos, e, t.1, t.2],
     start (outAdj G) u ≤ e ∧ e ≤ start (outAdj G) (u + 1),
     48 * (start (outAdj G) (u + 1) - e) + 4,
     [Assn.list b (targets G.n (outAdj G)),
      Assn.list wt (wTargetsNat G),
      Assn.list mark (idxMarkArr G.n (S.sort (· ≤ ·)) S.card),
      Assn.list bOut ((targets S.card (outAdj G')).take pos ++ List.replicate (G'.m - pos) 0),
      Assn.list wtOut ((wTargetsNat G').take pos ++ List.replicate (G'.m - pos) 0)]⟩) with ⟨v, mv⟩
  · set r := e - start (outAdj G) u
    have hr : r < (outEdges G u).length := by
      rw [start_succ, length_outAdj] at hhi; rw [length_outEdges]; omega
    have her : start (outAdj G) u + r = e := by omega
    have hr_succ : e + 1 - start (outAdj G) u = r + 1 := by omega
    have hve : (targets G.n (outAdj G))[e]'(by omega) = ((outEdges G u).getD r (0, 0)).1 := by
      rw [← List.getD_eq_getElem _ 0 (by omega), ← her]
      exact targets_outAdj_getD hu hr
    have hwe : (wTargetsNat G)[e]'(by omega) = ((outEdges G u).getD r (0, 0)).2.toNat := by
      rw [← List.getD_eq_getElem _ 0 (by omega), ← her]
      exact wTargetsNat_getD hu hr
    have hvlt : ((outEdges G u).getD r (0, 0)).1 < G.n := by
      rw [← hve]; exact targets_outAdj_lt hG (List.getElem_mem _)
    sep_step
    have hveq : v_1 = ((outEdges G u).getD r (0, 0)).1 := by rw [hv_1, hve]
    sep_step
    have hmv : mv_1 = if ((outEdges G u).getD r (0, 0)).1 ∈ S then
        (S.sort (· ≤ ·)).idxOf ((outEdges G u).getD r (0, 0)).1 + 1 else 0 := by
      rw [hmv_1, ← hslen, idxMarkArr_full_getElem, hveq]; simp only [Finset.mem_sort]
    by_cases hmem : ((outEdges G u).getD r (0, 0)).1 ∈ S
    · simp only [hmem, ↓reduceIte] at hmv
      have hks : ciKept G S u (r + 1) = ciKept G S u r + 1 := by
        rw [ciKept_succ G S hr]; simp only [hmem, ↓reduceIte]
      obtain ⟨hpos_lt, hbt, hwt⟩ := ciKept_getElem hG S repSet hi hr hmem
      have hpos_lt' : start (outAdj G') i + ciKept G S u r < G'.m := hpos_lt
      have hbt' : (targets S.card (outAdj G'))[start (outAdj G') i + ciKept G S u r]'(by omega) =
          (S.sort (· ≤ ·)).idxOf ((outEdges G u).getD r (0, 0)).1 := by
        rw [← List.getD_eq_getElem _ 0 (by omega)]; exact hbt
      have hwt' : (wTargetsNat G')[start (outAdj G') i + ciKept G S u r]'(by omega) =
          ((outEdges G u).getD r (0, 0)).2.toNat := by
        rw [← List.getD_eq_getElem _ 0 (by omega)]; exact hwt
      have hblen : ((targets S.card (outAdj G')).take (start (outAdj G') i + ciKept G S u r) ++
          List.replicate (G'.m - (start (outAdj G') i + ciKept G S u r)) 0).length = G'.m := by
        simp [htlen']; omega
      have hwblen : ((wTargetsNat G').take (start (outAdj G') i + ciKept G S u r) ++
          List.replicate (G'.m - (start (outAdj G') i + ciKept G S u r)) 0).length = G'.m := by
        simp [hwlen']; omega
      have hpos1_lt : start (outAdj G') i + ciKept G S u r + 1 < 2 ^ w := by omega
      subst hmv
      sep_run
      · rw [hr_succ, hks, ← Nat.add_assoc, ← htlen']
        exact set_take_append_rep_exact (by omega) hbt'
      · rw [hr_succ, hks, ← Nat.add_assoc, ← hwlen', hwe]
        exact set_take_append_rep_exact (by omega) hwt'
      · rw [hr_succ, hks]; omega
    · simp only [hmem, ↓reduceIte] at hmv
      have hks : ciKept G S u (r + 1) = ciKept G S u r := by
        rw [ciKept_succ G S hr]; simp only [hmem, ↓reduceIte]; omega
      subst hmv
      sep_run
      all_goals (rw [hr_succ, hks])
  · sep_run
    all_goals (rw [hdeg, ← length_outEdges, ciKept_all G S repSet hi, start_succ])
  all_goals (simp [ciKept_zero])

/-- Fill the CSR targets and weights arrays of `compactInduce G S repSet`. -/
wram_def compactFillEdges (fillV : ℕ) (o, b, wt, pi, mark, bOut, wtOut, k) {
  cur := 0
  for i in 0 .. k {
    u := mem[pi + i]
    lo := mem[o + u]
    hi := mem[o + u + 1]
    cur := fillV(b, wt, mark, bOut, wtOut, lo, hi, cur)
  }
  return cur
}

def compactFillEdgesSpec (w : ℕ) : Spec (Graph × Finset ℕ × Finset ℕ) where
  pre := fun (G, S, repSet) args => ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (pi : ℕ) (mark : ℕ)
      (bOut : ℕ) (wtOut : ℕ),
    let G' := (compactInduce G S repSet).graph
    ⌜args = [o, b, wt, pi, mark, bOut, wtOut, S.card] ∧ EdgesValid G ∧ S ⊆ Finset.range G.n ∧
      G'.m < 2 ^ w⌝ *
      wadjNat o b wt G *
      Assn.list pi (S.sort (· ≤ ·)) *
      Assn.list mark (idxMarkArr G.n (S.sort (· ≤ ·)) S.card) *
      Assn.list bOut (List.replicate G'.m 0) *
      Assn.list wtOut (List.replicate G'.m 0)
  post := fun (G, S, repSet) args r => ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (pi : ℕ) (mark : ℕ)
      (bOut : ℕ) (wtOut : ℕ),
    let G' := (compactInduce G S repSet).graph
    ⌜args = [o, b, wt, pi, mark, bOut, wtOut, S.card] ∧ r = G'.m⌝ *
      wadjNat o b wt G *
      Assn.list pi (S.sort (· ≤ ·)) *
      Assn.list mark (idxMarkArr G.n (S.sort (· ≤ ·)) S.card) *
      Assn.list bOut (targets S.card (outAdj G')) *
      Assn.list wtOut (wTargetsNat G')

theorem compactFillEdges_meets {w : ℕ} {p : Program} {f fillV : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some (compactFillEdges fillV))
    (hfill : Meets w p fillV ((compactFillVertexSpec w).withCost fun x _ =>
      58 * x.1.outDeg ((x.2.1.sort (· ≤ ·)).getD x.2.2.2 0) + 25)) :
    Meets w p f ((compactFillEdgesSpec w).withCost fun x _ =>
      58 * outDegSum x.1 x.2.1 + 75 * x.2.1.card + 35) := by
  sep_enter ⟨G, S, repSet⟩ with hG hSn hm'w
  set vs := S.sort (· ≤ ·)
  set G' := (compactInduce G S repSet).graph
  have hlen : vs.length = S.card := Finset.length_sort _
  have hvalid' : EdgesValid G' := edgesValid_compactInduce G S repSet
  have hn' : G'.n = S.card := compactInduce_n G S repSet
  have hwadj : wadjNat o b wt G =
      Assn.list o (offsets G.n (outAdj G)) * Assn.list b (targets G.n (outAdj G)) *
        Assn.list wt (wTargetsNat G) := rfl
  sep_apply hwadj
  sep_step
  have hrem0 : outDegRem G vs 0 = outDegSum G S := outDegRem_zero_sort G S
  sep_for (fun i (t : ℕ × ℕ × ℕ) =>
    ⟨[o, b, wt, pi, mark, bOut, wtOut, S.card, start (outAdj G') i, i, t.1, t.2.1, t.2.2],
     i ≤ S.card,
     58 * outDegRem G vs i + 64 * (S.card - i) + 4,
     [Assn.list o (offsets G.n (outAdj G)), Assn.list b (targets G.n (outAdj G)),
      Assn.list wt (wTargetsNat G), Assn.list pi vs,
      Assn.list mark (idxMarkArr G.n vs S.card),
      Assn.list bOut ((targets S.card (outAdj G')).take (start (outAdj G') i) ++
        List.replicate (G'.m - start (outAdj G') i) 0),
      Assn.list wtOut ((wTargetsNat G').take (start (outAdj G') i) ++
        List.replicate (G'.m - start (outAdj G') i) 0)]⟩) with ⟨u, lo, hi⟩
  · have hui_mem : vs[i]'(by omega) ∈ S := (Finset.mem_sort _).1 (List.getElem_mem _)
    have hui_lt : vs[i]'(by omega) < G.n := Finset.mem_range.1 (hSn hui_mem)
    have hgetD : vs.getD i 0 = vs[i]'(by omega) := List.getD_eq_getElem _ _ (by omega)
    have hrem_s : outDegRem G vs i = G.outDeg (vs[i]'(by omega)) + outDegRem G vs (i + 1) :=
      outDegRem_step G vs (by omega)
    sep_step
    sep_step
    sep_step
    have hlo_eq : lo_1 = start (outAdj G) (vs.getD i 0) := by
      rw [hlo_1, ← List.getD_eq_getElem _ 0 (by simp; omega), offsets_getD _ (by omega), hgetD]
    have hhi_eq : hi_1 = start (outAdj G) (vs.getD i 0 + 1) := by
      rw [hhi_1, ← List.getD_eq_getElem _ 0 (by simp; omega), offsets_getD _ (by omega), hgetD]
    have hu_lt : (S.sort (· ≤ ·)).getD i 0 < G.n := by rw [hgetD]; exact hui_lt
    sep_step from (G, S, repSet, i)
    rw [hrem_s, hgetD]; omega
  · sep_apply hwadj.symm
    have hstart : start (outAdj G') S.card = G'.m := by
      rw [← hn']; exact start_outAdj_n hvalid'
    have htlen' : (targets S.card (outAdj G')).length = G'.m := by
      rw [← hn']; exact length_targets_outAdj hvalid'
    have hwlen' : (wTargetsNat G').length = G'.m := length_wTargetsNat_eq hvalid'
    sep_run
    · rw [hstart, ← htlen', List.take_length]; simp; rfl
    · rw [hstart, ← hwlen', List.take_length]; simp; rfl

/-! ## Module -/

/-- Module containing the helper passes for `compactInduce`. -/
def compactInduceHelpersMod : Module String := ⟨[
  ("markIndices", fun _ => markIndices),
  ("buildCompactReps", fun _ => buildCompactReps),
  ("compactCountVertex", fun _ => compactCountVertex),
  ("compactCountOffsets", fun idx => compactCountOffsets (idx "compactCountVertex")),
  ("compactFillVertex", fun _ => compactFillVertex),
  ("compactFillEdges", fun idx => compactFillEdges (idx "compactFillVertex"))
]⟩

theorem compactInduceHelpersMod_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hw : 1 < 2 ^ w) (hp : compactInduceHelpersMod.Placed p idx) :
    Meets w p (idx "markIndices")
      ((markIndicesSpec w).withCost fun x _ => 28 * x.2.length + 15) ∧
    Meets w p (idx "buildCompactReps")
      ((buildCompactRepsSpec w).withCost fun x _ => 55 * x.2.2.length + 20) ∧
    Meets w p (idx "compactCountOffsets")
      ((compactCountOffsetsSpec w).withCost fun x _ => 38 * outDegSum x.1 x.2.1 + 75 * x.2.1.card + 35) ∧
    Meets w p (idx "compactFillEdges")
      ((compactFillEdgesSpec w).withCost fun x _ => 58 * outDegSum x.1 x.2.1 + 75 * x.2.1.card + 35) := by
  have hmi := markIndices_meets (w := w)
    (hp.get (n := "markIndices") (b := fun _ => markIndices) (by simp [compactInduceHelpersMod]))
  have hbr := buildCompactReps_meets (w := w)
    (hp.get (n := "buildCompactReps") (b := fun _ => buildCompactReps) (by simp [compactInduceHelpersMod]))
  have hcv := compactCountVertex_meets hw
    (hp.get (n := "compactCountVertex") (b := fun _ => compactCountVertex) (by simp [compactInduceHelpersMod]))
  have hco := compactCountOffsets_meets hw
    (hp.get (n := "compactCountOffsets")
      (b := fun idx => compactCountOffsets (idx "compactCountVertex")) (by simp [compactInduceHelpersMod])) hcv
  have hfv := compactFillVertex_meets hw
    (hp.get (n := "compactFillVertex") (b := fun _ => compactFillVertex) (by simp [compactInduceHelpersMod]))
  have hfe := compactFillEdges_meets hw
    (hp.get (n := "compactFillEdges")
      (b := fun idx => compactFillEdges (idx "compactFillVertex")) (by simp [compactInduceHelpersMod])) hfv
  exact ⟨hmi, hbr, hco, hfe⟩

end NegSSSP.PathCover
