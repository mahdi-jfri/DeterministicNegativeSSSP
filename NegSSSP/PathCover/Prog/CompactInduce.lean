module

public import WordRAM.Sep.Tactic
public import WordRAM.Sep.CostSpec
public import WordRAM.Std.Sort
public import WordRAM.Syntax
public import WordRAM.Module
public import NegSSSP.PathCover.Prog.CompactInduceFill

/-!
# Building `compactInduce G S repSet` on the word RAM

This file implements `compactInduceProg` (and `compactInduceAt`, which accepts an explicit header
address so `midGraphProg` can share the same uniform output convention):

* `compactInduceBuild`: given the sorted vertex array `pi = S.sort (· ≤ ·)`, builds the
  representative pair list, CSR offsets, CSR targets and nonnegative weights of
  `compactInduce G S repSet`, clears the scratch array `mark`, and writes the 8-word header, in
  `O(|S| + |repSet| + outDegSum G S + 1)`.
* `compactInduceAt`: copies `S` to `pi`, sorts `pi` with `WordRAM.Std.sort`, and calls
  `compactInduceBuild`, in `O(outDegSum G S + |S| * Nat.clog 2 |S| + |S| + |repSet| + 1)`.
* `compactInduceProg`: allocates the 8-word header at `h` and calls `compactInduceAt` with data at
  `h + 8`, producing `repProj h (compactInduce G S repSet)` and returning `h + used` with
  `used ≤ compactInduceSpace G S`.

All procedures are collected in `compactInduceMod : Module String` with `compactInduceMod_meetsO`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std NegSSSP.Graph NegSSSP.Wram

namespace NegSSSP.PathCover

/-! ## Space bounds -/

/-- Tank cells sufficient for `compactInduceBuild`. -/
def compactInduceBuildSpace (G : Graph) (S : Finset ℕ) : ℕ :=
  3 * S.card + 1 + 2 * outDegSum G S

/-- Tank cells sufficient for `compactInduceAt` (data without the 8-word header). -/
def compactInduceAtSpace (G : Graph) (S : Finset ℕ) : ℕ :=
  5 * S.card + 1 + 2 * outDegSum G S

/-- Tank cells sufficient for `compactInduceProg` (8-word header plus all data arrays). -/
def compactInduceSpace (G : Graph) (S : Finset ℕ) : ℕ :=
  9 + 5 * S.card + 2 * outDegSum G S

theorem projList_compactInduce (G : Graph) (S repSet : Finset ℕ) :
    projList (compactInduce G S repSet) = S.sort (· ≤ ·) := by
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  simp only [projList, compactInduce, List.getElem_map, List.getElem_range]
  exact List.getD_eq_getElem _ 0 h₂

/-! ## Building CSR arrays, representatives, and header from sorted `S` -/

/-- Build `compactInduce G S repSet` from the sorted array `pi` of length `k`, writing its header
at `hdr` and allocating arrays from `h`, returning the new heap pointer `hEnd`. -/
wram_def compactInduceBuild (miP brP cntP fillP clrP hdrP : ℕ)
    (o, b, wt, pi, k, rAddr, rLen, mark, hdr, h) {
  x := miP(pi, k, mark)
  repLen := brP(rAddr, rLen, mark, h)
  oOut := h + k + k
  m' := cntP(o, b, pi, mark, oOut, k)
  bOut := oOut + k + 1
  wtOut := bOut + m'
  x := fillP(o, b, wt, pi, mark, bOut, wtOut, k)
  x := clrP(pi, k, mark)
  x := hdrP(hdr, k, m', oOut, bOut, wtOut, pi, repLen, h)
  return wtOut + m'
}

def compactInduceBuildSpec (w : ℕ) :
    Spec (Graph × Finset ℕ × Finset ℕ × List ℕ × ℕ) where
  pre := fun (G, S, repSet, rs, r) args =>
    ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (pi : ℕ) (rAddr : ℕ) (mark : ℕ) (hdr : ℕ) (h : ℕ),
      ⌜args = [o, b, wt, pi, S.card, rAddr, repSet.card, mark, hdr, h] ∧
        EdgesValid G ∧ S ⊆ Finset.range G.n ∧ repSet ⊆ Finset.range G.n ∧
        IsVertList repSet rs ∧
        h + compactInduceBuildSpace G S < 2 ^ w ∧ 8 < 2 ^ w⌝ *
        wadjNat o b wt G *
        Assn.list pi (S.sort (· ≤ ·)) *
        Assn.list rAddr rs *
        Assn.list mark (List.replicate G.n 0) *
        Assn.list hdr (List.replicate 8 0) *
        Assn.tank h (compactInduceBuildSpace G S + r)
  post := fun (G, S, repSet, rs, r) args v =>
    ⨆ (used : ℕ) (o : ℕ) (b : ℕ) (wt : ℕ) (pi : ℕ) (rAddr : ℕ) (mark : ℕ) (hdr : ℕ) (h : ℕ),
      ⌜args = [o, b, wt, pi, S.card, rAddr, repSet.card, mark, hdr, h] ∧
        used ≤ compactInduceBuildSpace G S ∧ v = h + used⌝ *
        wadjNat o b wt G *
        Assn.list rAddr rs *
        Assn.list mark (List.replicate G.n 0) *
        repProj hdr (compactInduce G S repSet) *
        Assn.tank (h + used) (compactInduceBuildSpace G S - used + r)

theorem compactInduceBuild_meets {w : ℕ} {p : Program}
    {f miP brP cntP fillP clrP hdrP Kc Kh : ℕ}
    (hw : 8 < 2 ^ w)
    (hp : p.procs[f]? = some (compactInduceBuild miP brP cntP fillP clrP hdrP))
    (hmi : Meets w p miP ((markIndicesSpec w).withCost fun x _ => 28 * x.2.length + 15))
    (hbr : Meets w p brP ((buildCompactRepsSpec w).withCost fun x _ => 55 * x.2.2.length + 20))
    (hcnt : Meets w p cntP ((compactCountOffsetsSpec w).withCost fun x _ =>
      38 * outDegSum x.1 x.2.1 + 75 * x.2.1.card + 35))
    (hfill : Meets w p fillP ((compactFillEdgesSpec w).withCost fun x _ =>
      58 * outDegSum x.1 x.2.1 + 75 * x.2.1.card + 35))
    (hclr : Meets w p clrP ((clearVertsSpec w).withCost fun x _ => Kc * (x.1.length + 1)))
    (hhdr : Meets w p hdrP ((writeRepProjHeaderSpec w).withCost fun _ _ => Kh)) :
    Meets w p f ((compactInduceBuildSpec w).withCost fun x _ =>
      96 * outDegSum x.1 x.2.1 + (Kc + 180) * x.2.1.card + 55 * x.2.2.1.card + Kc + Kh + 250) := by
  sep_enter ⟨G, S, repSet, rs, r⟩ with hG hSn hRn hvr hfit _
  set vs := S.sort (· ≤ ·)
  set P := compactInduce G S repSet
  set G' := P.graph
  have hlen : vs.length = S.card := Finset.length_sort _
  have hnd : vs.Nodup := Finset.sort_nodup _ _
  have hltS : ∀ v ∈ vs, v < G.n := fun v hv => Finset.mem_range.1 (hSn ((Finset.mem_sort _).1 hv))
  have hrlen : rs.length = repSet.card := hvr.length_eq
  have hrnd : rs.Nodup := hvr.1
  have hltR : ∀ v ∈ rs, v < G.n := fun v hv => hvr.lt_of_subset_range hRn hv
  have hm'_le : G'.m ≤ outDegSum G S := compactInduce_m_le_outDegSum G S repSet
  have hrep_le : (compactRepList S rs).length ≤ S.card := compactRepList_length_le hvr.1
  have hsp_eq : compactInduceBuildSpace G S = 2 * S.card + (S.card + 1) + 2 * outDegSum G S := by
    unfold compactInduceBuildSpace; omega
  have hused_le : 3 * S.card + 1 + 2 * G'.m ≤ compactInduceBuildSpace G S := by
    unfold compactInduceBuildSpace; omega
  have htake : compactInduceBuildSpace G S + r =
      (2 * S.card + (S.card + 1) + (G'.m + G'.m)) +
        (compactInduceBuildSpace G S - (3 * S.card + 1 + 2 * G'.m) + r) := by omega
  sep_apply (congrArg (Assn.tank h) htake)
  sep_apply Assn.tank_take h (2 * S.card + (S.card + 1) + (G'.m + G'.m))
    (compactInduceBuildSpace G S - (3 * S.card + 1 + 2 * G'.m) + r)
  sep_apply list_replicate_split h (2 * S.card) ((S.card + 1) + (G'.m + G'.m))
  sep_apply list_replicate_split (h + 2 * S.card) (S.card + 1) (G'.m + G'.m)
  sep_apply list_replicate_split (h + 2 * S.card + (S.card + 1)) G'.m G'.m
  have hSlt : S.card < 2 ^ w := by unfold compactInduceBuildSpace at hfit; omega
  -- 1. markIndices
  sep_step from (G.n, vs)
  -- 2. buildCompactReps
  rw [hlen]
  sep_step from (G.n, S, rs) with hrepLen
  -- 3. oOut := h + k + k; compactCountOffsets
  sep_step
  have hwadj_split : wadjNat o b wt G = Assn.adj o b G.n (outAdj G) * Assn.list wt (wTargetsNat G) := rfl
  sep_apply hwadj_split
  have hm'w : G'.m < 2 ^ w := by unfold compactInduceBuildSpace at hfit; omega
  sep_step from (G, S, repSet) with hm'
  sep_apply hwadj_split.symm
  -- 4. bOut, wtOut; compactFillEdges
  have hoOut_lt : oOut + S.card + 1 < 2 ^ w := by
    rw [hoOut]; unfold compactInduceBuildSpace at hfit; omega
  sep_step
  have hb_eq : bOut = h + 2 * S.card + (S.card + 1) := by
    rw [hbOut, hoOut]; omega
  have hwt_eq : bOut + m' = h + 2 * S.card + (S.card + 1) + G'.m := by
    rw [hb_eq, hm']
  have hbOut_lt : bOut + m' < 2 ^ w := by
    rw [hwt_eq]; unfold compactInduceBuildSpace at hfit; omega
  sep_step
  sep_apply (congrArg (fun a => Assn.list a (List.replicate G'.m 0)) hb_eq.symm)
  sep_apply (congrArg (fun a => Assn.list a (List.replicate G'.m 0)) hwt_eq.symm)
  sep_step from (G, S, repSet)
  -- 5. clearVerts
  have hzero : ∀ v < (idxMarkArr G.n vs S.card).length, v ∉ vs →
      (idxMarkArr G.n vs S.card).getD v 0 = 0 := by
    intro v hv hnot
    rw [List.getD_eq_getElem _ _ hv, idxMarkArr_getElem]
    have ht : vs.take S.card = vs := by rw [← hlen, List.take_length]
    simp [ht, hnot]
  sep_step from (vs, idxMarkArr G.n vs S.card)
  -- 6. writeRepProjHeader
  sep_step from (S.card, G'.m, oOut, bOut, bOut + m', pi, (compactRepList S rs).length, h)
  -- Assemble `repProj hdr P`
  sep_apply list_append_eq h (repCells (compactRepList S rs))
    (List.replicate (2 * S.card - 2 * (compactRepList S rs).length) 0)
  let raw : RepProjRaw :=
    ⟨G', oOut, bOut, bOut + m', pi, h, compactRepList S rs⟩
  have hpi_eq : vs = projList P := (projList_compactInduce G S repSet).symm
  have hwadj_out :
      Assn.list oOut (offsets S.card (outAdj G')) *
      Assn.list bOut (targets S.card (outAdj G')) *
      Assn.list (bOut + m') (wTargetsNat G') =
      wadjNat raw.o raw.b raw.wt raw.G' := by
    unfold wadjNat Assn.adj
    have hn' : G'.n = S.card := compactInduce_n G S repSet
    simp only [raw, hn']
  have hrep_pack :
      Assn.list hdr [S.card, G'.m, raw.o, raw.b, raw.wt, raw.pi,
        (compactRepList S rs).length, raw.repPtr] *
      wadjNat raw.o raw.b raw.wt raw.G' *
      Assn.list pi (projList P) *
      Assn.list h (repCells (compactRepList S rs)) ≤ repProj hdr P := by
    refine le_trans ?_ (repProjAt_le_repProj hdr P raw)
    unfold repProjAt
    have hpack_eq :
        Assn.list hdr [S.card, G'.m, raw.o, raw.b, raw.wt, raw.pi,
          (compactRepList S rs).length, raw.repPtr] *
        wadjNat raw.o raw.b raw.wt raw.G' *
        Assn.list pi (projList P) *
        Assn.list h (repCells (compactRepList S rs)) =
        Assn.list hdr [P.graph.n, P.graph.m, raw.o, raw.b, raw.wt, raw.pi,
          raw.reps.length, raw.repPtr] *
        wadjNat raw.o raw.b raw.wt raw.G' *
        Assn.list raw.pi (projList P) *
        Assn.list raw.repPtr (repCells raw.reps) := by
      have hn' : P.graph.n = S.card := compactInduce_n G S repSet
      simp only [raw, hn']; rfl
    rw [hpack_eq]
    have hgood : SameGraph raw.G' P.graph ∧ IsRepPairs P raw.reps :=
      ⟨SameGraph.refl _, compactRepList_isRepPairs G hvr⟩
    calc _ ≤ ⌜SameGraph raw.G' P.graph ∧ IsRepPairs P raw.reps⌝ *
          (Assn.list hdr [P.graph.n, P.graph.m, raw.o, raw.b, raw.wt, raw.pi,
            raw.reps.length, raw.repPtr] *
          wadjNat raw.o raw.b raw.wt raw.G' *
          Assn.list raw.pi (projList P) *
          Assn.list raw.repPtr (repCells raw.reps)) := Assn.le_pure_mul hgood le_rfl
      _ = _ := by ac_rfl
  sep_apply (congrArg (Assn.list pi) hpi_eq)
  sep_apply (congrArg (fun a => Assn.list a (offsets S.card (outAdj G')))
    (show h + 2 * S.card = oOut by rw [hoOut]; omega))
  sep_apply hwadj_out
  sep_apply hrep_pack
  have hret_lt : bOut + m' + m' < 2 ^ w := by
    rw [hwt_eq, hm']; unfold compactInduceBuildSpace at hfit; omega
  sep_step
  rw [hlen, hrlen]; push_cast; wr_nlinarith

/-! ## Copying, sorting, and building `compactInduce` at an explicit header address -/

/-- Copy `S` from `sAddr` to `h`, sort it in place with buffer at `h + k`, and build
`compactInduce G S repSet` with header at `hdr`. -/
wram_def compactInduceAt (copyP sortP buildP : ℕ)
    (o, b, wt, sAddr, k, rAddr, rLen, mark, hdr, h) {
  x := copyP(sAddr, h, k)
  h1 := sortP(h, k, h + k)
  hEnd := buildP(o, b, wt, h, k, rAddr, rLen, mark, hdr, h1)
  return hEnd
}

def compactInduceAtListSpec (w : ℕ) :
    Spec ((Graph × Finset ℕ × Finset ℕ × ℕ) × (List ℕ × List ℕ)) where
  pre := fun ((G, S, repSet, r), (vs, rs)) args =>
    ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (sAddr : ℕ) (rAddr : ℕ) (mark : ℕ) (hdr : ℕ) (h : ℕ),
      ⌜args = [o, b, wt, sAddr, S.card, rAddr, repSet.card, mark, hdr, h] ∧
        EdgesValid G ∧ S ⊆ Finset.range G.n ∧ repSet ⊆ Finset.range G.n ∧
        IsVertList S vs ∧ IsVertList repSet rs ∧
        h + compactInduceAtSpace G S < 2 ^ w ∧ 8 < 2 ^ w⌝ *
        wadjNat o b wt G *
        Assn.list sAddr vs * Assn.list rAddr rs *
        Assn.list mark (List.replicate G.n 0) *
        Assn.list hdr (List.replicate 8 0) *
        Assn.tank h (compactInduceAtSpace G S + r)
  post := fun ((G, S, repSet, r), _) args v =>
    ⨆ (used : ℕ) (o : ℕ) (b : ℕ) (wt : ℕ) (sAddr : ℕ) (rAddr : ℕ) (mark : ℕ) (hdr : ℕ) (h : ℕ),
      ⌜args = [o, b, wt, sAddr, S.card, rAddr, repSet.card, mark, hdr, h] ∧
        used ≤ compactInduceAtSpace G S ∧ v = h + used⌝ *
        wadjNat o b wt G *
        vset sAddr S * vset rAddr repSet *
        Assn.list mark (List.replicate G.n 0) *
        repProj hdr (compactInduce G S repSet) *
        Assn.tank (h + used) (compactInduceAtSpace G S - used + r)

def compactInduceAtSpec (w : ℕ) : Spec (Graph × Finset ℕ × Finset ℕ × ℕ) where
  pre := fun (G, S, repSet, r) args =>
    ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (sAddr : ℕ) (rAddr : ℕ) (mark : ℕ) (hdr : ℕ) (h : ℕ),
      ⌜args = [o, b, wt, sAddr, S.card, rAddr, repSet.card, mark, hdr, h] ∧
        EdgesValid G ∧ S ⊆ Finset.range G.n ∧ repSet ⊆ Finset.range G.n ∧
        h + compactInduceAtSpace G S < 2 ^ w ∧ 8 < 2 ^ w⌝ *
        wadjNat o b wt G *
        vset sAddr S * vset rAddr repSet *
        Assn.list mark (List.replicate G.n 0) *
        Assn.list hdr (List.replicate 8 0) *
        Assn.tank h (compactInduceAtSpace G S + r)
  post := fun (G, S, repSet, r) args v =>
    ⨆ (used : ℕ) (o : ℕ) (b : ℕ) (wt : ℕ) (sAddr : ℕ) (rAddr : ℕ) (mark : ℕ) (hdr : ℕ) (h : ℕ),
      ⌜args = [o, b, wt, sAddr, S.card, rAddr, repSet.card, mark, hdr, h] ∧
        used ≤ compactInduceAtSpace G S ∧ v = h + used⌝ *
        wadjNat o b wt G *
        vset sAddr S * vset rAddr repSet *
        Assn.list mark (List.replicate G.n 0) *
        repProj hdr (compactInduce G S repSet) *
        Assn.tank (h + used) (compactInduceAtSpace G S - used + r)

theorem compactInduceAtList_meets {w : ℕ} {p : Program}
    {f copyP sortP buildP Kcp Ks Kb : ℕ}
    (hp : p.procs[f]? = some (compactInduceAt copyP sortP buildP))
    (hcopy : Meets w p copyP ((copySpec w).withCost fun x _ => Kcp * (x.1.length + 1)))
    (hsort : Meets w p sortP ((sortSpec w).withCost fun x _ =>
      Ks * (x.1.length * Nat.clog 2 x.1.length + x.1.length + 1)))
    (hbuild : Meets w p buildP ((compactInduceBuildSpec w).withCost fun x _ =>
      Kb * (outDegSum x.1 x.2.1 + x.2.1.card + x.2.2.1.card + 1))) :
    Meets w p f ((compactInduceAtListSpec w).withCost fun x _ =>
      (Kcp + Ks + Kb) * (outDegSum x.1.1 x.1.2.1 +
        x.1.2.1.card * Nat.clog 2 x.1.2.1.card + x.1.2.1.card + x.1.2.2.1.card + 1) + 50) := by
  sep_enter ⟨⟨G, S, repSet, r⟩, ⟨vs, rs⟩⟩ with hG hSn hRn hvs hvr hfit hw8
  have hlen : vs.length = S.card := hvs.length_eq
  have hsort_eq : vs.mergeSort = S.sort (· ≤ ·) := hvs.mergeSort_eq_sort
  have hsp : compactInduceAtSpace G S + r =
      S.card + (S.card + (compactInduceBuildSpace G S + r)) := by
    unfold compactInduceAtSpace compactInduceBuildSpace; omega
  sep_apply (congrArg (Assn.tank h) hsp)
  sep_apply Assn.tank_take h S.card (S.card + (compactInduceBuildSpace G S + r))
  sep_step from (vs, List.replicate S.card 0)
  have hfit_sort : h + S.card + S.card < 2 ^ w := by
    unfold compactInduceAtSpace at hfit; omega
  sep_step from (vs, compactInduceBuildSpace G S + r)
  rw [hsort_eq]
  have hfit_build : h + S.card + S.card + compactInduceBuildSpace G S < 2 ^ w := by
    unfold compactInduceAtSpace at hfit; unfold compactInduceBuildSpace; omega
  sep_step from (G, S, repSet, rs, r)
  sep_apply list_le_vset (a := sAddr) hvs
  sep_apply list_le_vset (a := rAddr) hvr
  sep_step
  sep_exists (2 * S.card + used)
  have hclog : (0 : ℤ) ≤ (S.card : ℤ) * (Nat.clog 2 S.card : ℤ) :=
    mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  rw [hlen]; push_cast; wr_nlinarith

theorem compactInduceAt_meets {w : ℕ} {p : Program}
    {f copyP sortP buildP Kcp Ks Kb : ℕ}
    (hp : p.procs[f]? = some (compactInduceAt copyP sortP buildP))
    (hcopy : Meets w p copyP ((copySpec w).withCost fun x _ => Kcp * (x.1.length + 1)))
    (hsort : Meets w p sortP ((sortSpec w).withCost fun x _ =>
      Ks * (x.1.length * Nat.clog 2 x.1.length + x.1.length + 1)))
    (hbuild : Meets w p buildP ((compactInduceBuildSpec w).withCost fun x _ =>
      Kb * (outDegSum x.1 x.2.1 + x.2.1.card + x.2.2.1.card + 1))) :
    Meets w p f ((compactInduceAtSpec w).withCost fun x _ =>
      (Kcp + Ks + Kb) * (outDegSum x.1 x.2.1 +
        x.2.1.card * Nat.clog 2 x.2.1.card + x.2.1.card + x.2.2.1.card + 1) + 50) := by
  refine meets_of_exists_witness ?_ (fun _ _ _ _ => Assn.le_mul_gc _)
    (compactInduceAtList_meets hp hcopy hsort hbuild)
  intro ⟨G, S, repSet, r⟩ args
  simp only [Spec.withCost, compactInduceAtSpec, compactInduceAtListSpec, vset]
  sep_entail

theorem compactInduceAt_meetsO {w : ℕ} {p : Program} {f copyP sortP buildP : ℕ}
    (hp : p.procs[f]? = some (compactInduceAt copyP sortP buildP))
    (hcopy : MeetsO w p copyP (copySpec w) fun x _ => x.1.length + 1)
    (hsort : MeetsO w p sortP (sortSpec w) fun x _ =>
      x.1.length * Nat.clog 2 x.1.length + x.1.length + 1)
    (hbuild : MeetsO w p buildP (compactInduceBuildSpec w) fun x _ =>
      outDegSum x.1 x.2.1 + x.2.1.card + x.2.2.1.card + 1) :
    MeetsO w p f (compactInduceAtSpec w) fun x _ =>
      outDegSum x.1 x.2.1 + x.2.1.card * Nat.clog 2 x.2.1.card + x.2.1.card + x.2.2.1.card + 1 := by
  obtain ⟨Kcp, hKcp⟩ := hcopy
  obtain ⟨Ks, hKs⟩ := hsort
  obtain ⟨Kb, hKb⟩ := hbuild
  exact MeetsO.of_meets (compactInduceAt_meets hp hKcp hKs hKb) (by wram_dominated)

/-! ## Top-level `compactInduceProg`: header at `h`, returns `h + used` -/

/-- Build `compactInduce G S repSet` in memory with its 8-word header at `h` and arrays from
`h + 8`, returning `h + used` with `used ≤ compactInduceSpace G S`. -/
wram_def compactInduceProg (ciAtP : ℕ) (o, b, wt, sAddr, k, rAddr, rLen, mark, h) {
  hEnd := ciAtP(o, b, wt, sAddr, k, rAddr, rLen, mark, h, h + 8)
  return hEnd
}

/-- Specification of `compactInduceProg`: builds `repProj h (compactInduce G S repSet)` from
`wadjNat o b wt G`, `vset sAddr S`, `vset rAddr repSet`, and zeroed `mark` in local time
`O(outDegSum G S + |S| * Nat.clog 2 |S| + |S| + |repSet| + 1)`. -/
def compactInduceSpec (w : ℕ) : Spec (Graph × Finset ℕ × Finset ℕ × ℕ) where
  pre := fun (G, S, repSet, r) args =>
    ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (sAddr : ℕ) (rAddr : ℕ) (mark : ℕ) (h : ℕ),
      ⌜args = [o, b, wt, sAddr, S.card, rAddr, repSet.card, mark, h] ∧
        EdgesValid G ∧ S ⊆ Finset.range G.n ∧ repSet ⊆ Finset.range G.n ∧
        h + compactInduceSpace G S < 2 ^ w⌝ *
        wadjNat o b wt G *
        vset sAddr S * vset rAddr repSet *
        Assn.list mark (List.replicate G.n 0) *
        Assn.tank h (compactInduceSpace G S + r)
  post := fun (G, S, repSet, r) args v =>
    ⨆ (used : ℕ) (o : ℕ) (b : ℕ) (wt : ℕ) (sAddr : ℕ) (rAddr : ℕ) (mark : ℕ) (h : ℕ),
      ⌜args = [o, b, wt, sAddr, S.card, rAddr, repSet.card, mark, h] ∧
        used ≤ compactInduceSpace G S ∧ v = h + used⌝ *
        wadjNat o b wt G *
        vset sAddr S * vset rAddr repSet *
        Assn.list mark (List.replicate G.n 0) *
        repProj h (compactInduce G S repSet) *
        Assn.tank (h + used) (compactInduceSpace G S - used + r)

theorem compactInduceProg_meets {w : ℕ} {p : Program} {f ciAtP K : ℕ}
    (hp : p.procs[f]? = some (compactInduceProg ciAtP))
    (hci : Meets w p ciAtP ((compactInduceAtSpec w).withCost fun x _ =>
      K * (outDegSum x.1 x.2.1 + x.2.1.card * Nat.clog 2 x.2.1.card +
        x.2.1.card + x.2.2.1.card + 1))) :
    Meets w p f ((compactInduceSpec w).withCost fun x _ =>
      K * (outDegSum x.1 x.2.1 + x.2.1.card * Nat.clog 2 x.2.1.card +
        x.2.1.card + x.2.2.1.card + 1) + 25) := by
  sep_enter ⟨G, S, repSet, r⟩ with hG hSn hRn hfit
  have hw8 : 8 < 2 ^ w := by unfold compactInduceSpace at hfit; omega
  have hsp : compactInduceSpace G S + r = 8 + (compactInduceAtSpace G S + r) := by
    unfold compactInduceSpace compactInduceAtSpace; omega
  sep_apply (congrArg (Assn.tank h) hsp)
  sep_apply Assn.tank_take h 8 (compactInduceAtSpace G S + r)
  have hfit_at : h + 8 + compactInduceAtSpace G S < 2 ^ w := by
    unfold compactInduceSpace at hfit; unfold compactInduceAtSpace; omega
  sep_step from (G, S, repSet, r)
  sep_step
  sep_exists (8 + used)

theorem compactInduceProg_meetsO {w : ℕ} {p : Program} {f ciAtP : ℕ}
    (hp : p.procs[f]? = some (compactInduceProg ciAtP))
    (hci : MeetsO w p ciAtP (compactInduceAtSpec w) fun x _ =>
      outDegSum x.1 x.2.1 + x.2.1.card * Nat.clog 2 x.2.1.card + x.2.1.card + x.2.2.1.card + 1) :
    MeetsO w p f (compactInduceSpec w) fun x _ =>
      outDegSum x.1 x.2.1 + x.2.1.card * Nat.clog 2 x.2.1.card + x.2.1.card + x.2.2.1.card + 1 := by
  obtain ⟨K, hK⟩ := hci
  exact MeetsO.of_meets (compactInduceProg_meets hp hK) (by wram_dominated)

/-- Corollary for `repSet ⊆ S`: the cost is `O(G.degSum S + |S| * Nat.clog 2 |S| + |S| + 1)`. -/
def compactInduceSubSpec (w : ℕ) : Spec (Graph × Finset ℕ × Finset ℕ × ℕ) where
  pre := fun x args => ⌜x.2.2.1 ⊆ x.2.1⌝ * (compactInduceSpec w).pre x args
  post := (compactInduceSpec w).post

theorem compactInduceProg_meetsO_sub {w : ℕ} {p : Program} {f ciAtP : ℕ}
    (hp : p.procs[f]? = some (compactInduceProg ciAtP))
    (hci : MeetsO w p ciAtP (compactInduceAtSpec w) fun x _ =>
      outDegSum x.1 x.2.1 + x.2.1.card * Nat.clog 2 x.2.1.card + x.2.1.card + x.2.2.1.card + 1) :
    MeetsO w p f (compactInduceSubSpec w) fun x _ =>
      x.1.degSum x.2.1 + x.2.1.card * Nat.clog 2 x.2.1.card + x.2.1.card + 1 := by
  obtain ⟨K, hK⟩ := compactInduceProg_meetsO hp hci
  refine ⟨2 * K, hK.conseq (fun ⟨G, S, repSet, r⟩ args => ?_) (fun _ _ _ => Assn.le_mul_gc _)⟩
  simp only [Spec.withCost, compactInduceSubSpec]
  rw [mul_assoc]
  refine Assn.pure_mul_le.2 fun hsub => ?_
  have hrc : repSet.card ≤ S.card := Finset.card_le_card hsub
  have hd : outDegSum G S ≤ G.degSum S := outDegSum_le_degSum G S
  have hle : K * (outDegSum G S + S.card * Nat.clog 2 S.card + S.card + repSet.card + 1) ≤
      2 * K * (G.degSum S + S.card * Nat.clog 2 S.card + S.card + 1) := by
    have : outDegSum G S + S.card * Nat.clog 2 S.card + S.card + repSet.card + 1 ≤
        2 * (G.degSum S + S.card * Nat.clog 2 S.card + S.card + 1) := by omega
    nlinarith
  have hc : $ ((2 * K * (G.degSum S + S.card * Nat.clog 2 S.card + S.card + 1) : ℕ) : ℤ) ≤
      $ ((K * (outDegSum G S + S.card * Nat.clog 2 S.card + S.card + repSet.card + 1) : ℕ) : ℤ) *
        Assn.gc := by
    have hdiff : ((2 * K * (G.degSum S + S.card * Nat.clog 2 S.card + S.card + 1) : ℕ) : ℤ) =
        ((K * (outDegSum G S + S.card * Nat.clog 2 S.card + S.card + repSet.card + 1) : ℕ) : ℤ) +
        ((2 * K * (G.degSum S + S.card * Nat.clog 2 S.card + S.card + 1) -
          K * (outDegSum G S + S.card * Nat.clog 2 S.card + S.card + repSet.card + 1) : ℕ) : ℤ) := by
      omega
    rw [hdiff, Assn.credits_add]
    exact Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc (Int.natCast_nonneg _))
  calc (compactInduceSpec w).pre (G, S, repSet, r) args *
        $ ((2 * K * (G.degSum S + S.card * Nat.clog 2 S.card + S.card + 1) : ℕ) : ℤ)
      ≤ (compactInduceSpec w).pre (G, S, repSet, r) args *
        ($ ((K * (outDegSum G S + S.card * Nat.clog 2 S.card + S.card + repSet.card + 1) : ℕ) : ℤ) *
          Assn.gc) := Assn.mul_le_mul_of_le le_rfl hc
    _ = _ := by ac_rfl

/-! ## Module -/

/-- Module containing `writeRepProjHeader`, `compactInduceBuild`, `compactInduceAt`, and
`compactInduceProg`. Calls `compactInduceHelpersMod`, `"clearVerts"` from `setOpsMod`, `"copy"`
from `arrayMod`, and `"sort"` from `sortMod`. -/
def compactInduceMod : Module String := ⟨[
  ("writeRepProjHeader", fun _ => writeRepProjHeader),
  ("compactInduceBuild", fun idx => compactInduceBuild
    (idx "markIndices") (idx "buildCompactReps") (idx "compactCountOffsets")
    (idx "compactFillEdges") (idx "clearVerts") (idx "writeRepProjHeader")),
  ("compactInduceAt", fun idx => compactInduceAt
    (idx "copy") (idx "sort") (idx "compactInduceBuild")),
  ("compactInduceProg", fun idx => compactInduceProg (idx "compactInduceAt"))
]⟩

theorem compactInduceMod_meetsO {w : ℕ} {p : Program} {idx : String → ℕ}
    (hw : 8 < 2 ^ w)
    (hp : compactInduceMod.Placed p idx)
    (hh : compactInduceHelpersMod.Placed p idx)
    (hclear : MeetsO w p (idx "clearVerts") (clearVertsSpec w) fun x _ => x.1.length + 1)
    (hcopy : MeetsO w p (idx "copy") (copySpec w) fun x _ => x.1.length + 1)
    (hsort : MeetsO w p (idx "sort") (sortSpec w) fun x _ =>
      x.1.length * Nat.clog 2 x.1.length + x.1.length + 1) :
    MeetsO w p (idx "writeRepProjHeader") (writeRepProjHeaderSpec w) (fun _ _ => 1) ∧
    MeetsO w p (idx "compactInduceAt") (compactInduceAtSpec w) (fun x _ =>
      outDegSum x.1 x.2.1 + x.2.1.card * Nat.clog 2 x.2.1.card + x.2.1.card + x.2.2.1.card + 1) ∧
    MeetsO w p (idx "compactInduceProg") (compactInduceSpec w) (fun x _ =>
      outDegSum x.1 x.2.1 + x.2.1.card * Nat.clog 2 x.2.1.card + x.2.1.card + x.2.2.1.card + 1) := by
  have hw1 : 1 < 2 ^ w := by omega
  obtain ⟨hmi, hbr, hcnt, hfill⟩ := compactInduceHelpersMod_meets hw1 hh
  have hhdrO := writeRepProjHeader_meetsO (w := w)
    (hp.get (n := "writeRepProjHeader") (b := fun _ => writeRepProjHeader)
      (by simp [compactInduceMod]))
  obtain ⟨Kc, hKc⟩ := hclear
  have ⟨Kh, hKh⟩ := hhdrO
  have hbuildM := compactInduceBuild_meets hw
    (hp.get (n := "compactInduceBuild")
      (b := fun idx => compactInduceBuild
        (idx "markIndices") (idx "buildCompactReps") (idx "compactCountOffsets")
        (idx "compactFillEdges") (idx "clearVerts") (idx "writeRepProjHeader"))
      (by simp [compactInduceMod])) hmi hbr hcnt hfill hKc (by simpa using hKh)
  have hbuildO : MeetsO w p (idx "compactInduceBuild") (compactInduceBuildSpec w)
      fun x _ => outDegSum x.1 x.2.1 + x.2.1.card + x.2.2.1.card + 1 :=
    MeetsO.of_meets hbuildM (by wram_dominated)
  have hatO := compactInduceAt_meetsO
    (hp.get (n := "compactInduceAt")
      (b := fun idx => compactInduceAt (idx "copy") (idx "sort") (idx "compactInduceBuild"))
      (by simp [compactInduceMod])) hcopy hsort hbuildO
  have hprogO := compactInduceProg_meetsO
    (hp.get (n := "compactInduceProg")
      (b := fun idx => compactInduceProg (idx "compactInduceAt"))
      (by simp [compactInduceMod])) hatO
  exact ⟨hhdrO, hatO, hprogO⟩

end NegSSSP.PathCover
