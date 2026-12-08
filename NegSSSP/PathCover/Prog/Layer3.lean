module

public import NegSSSP.PathCover.Prog.Layer3Parts

/-!
# Definition 4.7 (`layeredProj`) on 3 layers on the word RAM

This file implements and verifies `layer3Prog`, which builds
`repProj h (layeredProj (G.induce A) [P₁, P₂, P₃])` in memory from `G` and three `RepProj`s
`P₁, P₂, P₃` in local time:
`O(∑_{i=1}^3 (|V(P_i)| + |E(P_i)| + projOutDegSum G P_i) + 1)`
(and hence `O(∑_{i=1}^3 (|V(P_i)| + |E(P_i)| + ∑_{u' ∈ V(P_i)} deg_G(π(u'))) + 1)`).

It builds directly on the four 3-call pass helpers in `Layer3Parts`:
* `layer3Finish`: calls `layer3FillAll`, clears `mark` via `clearRepMarks`, and writes the
  8-word `RepProj` header at `h`.
* `layer3Prog`: carves the tank at `h`, calls `layer3CopyPi`, `layer3AddAllReps`,
  `layer3CountAll`, and `layer3Finish`, returning `h + used` with
  `used ≤ layer3Space G P₁ P₂ P₃`.

All procedures are collected in `layer3Mod : Module String` with `layer3Mod_meetsO`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std NegSSSP.Graph NegSSSP.Wram

namespace NegSSSP.PathCover

/-! ## `layer3Finish`: fill edges, clear marks, write header -/

wram_def layer3Finish (fillAllP clrRepP hdrP : ℕ)
    (oG, bG, wtG, hdr1, hdr2, hdr3, mark, h, repLen, mTot) {
  n1 := mem[hdr1]
  n2 := mem[hdr2]
  n3 := mem[hdr3]
  nTot := n1 + n2 + n3
  oOut := h + 8
  piOut := oOut + nTot + 1
  repOut := piOut + nTot
  bOut := repOut + nTot + nTot
  wtOut := bOut + mTot
  tmp := fillAllP(oG, bG, wtG, hdr1, hdr2, hdr3, mark, bOut, wtOut)
  tmp := clrRepP(repOut, repLen, mark)
  tmp := hdrP(h, nTot, mTot, oOut, bOut, wtOut, piOut, repLen, repOut)
  return wtOut + mTot
}

def layer3FinishSpec (w : ℕ) :
    Spec (Graph × Finset ℕ × RepProj × RepProj × RepProj ×
      RepProjRaw × RepProjRaw × RepProjRaw) where
  pre := fun (G, A, P₁, P₂, P₃, raw1, raw2, raw3) args =>
    ⨆ (oG : ℕ) (bG : ℕ) (wtG : ℕ) (hdr1 : ℕ) (hdr2 : ℕ) (hdr3 : ℕ) (mark : ℕ) (h : ℕ),
      let G_built := layeredBuiltGraph G [(P₁, raw1.G'), (P₂, raw2.G'), (P₃, raw3.G')]
      let outReps := layer3Reps P₁ P₂ raw1.reps raw2.reps raw3.reps
      let nTot := P₁.graph.n + P₂.graph.n + P₃.graph.n
      let oOut := h + 8
      let piOut := oOut + nTot + 1
      let repOut := piOut + nTot
      let bOut := repOut + 2 * nTot
      let wtOut := bOut + G_built.m
      ⌜args = [oG, bG, wtG, hdr1, hdr2, hdr3, mark, h, outReps.length, G_built.m] ∧
        EdgesValid G ∧
        P₁.IsValid (G.induce A) ∧ P₂.IsValid (G.induce A) ∧ P₃.IsValid (G.induce A) ∧
        P₁.ProjIn A ∧ P₂.ProjIn A ∧ P₃.ProjIn A ∧
        SameGraph raw1.G' P₁.graph ∧ IsRepPairs P₁ raw1.reps ∧
        SameGraph raw2.G' P₂.graph ∧ IsRepPairs P₂ raw2.reps ∧
        SameGraph raw3.G' P₃.graph ∧ IsRepPairs P₃ raw3.reps ∧
        h + layer3Space G P₁ P₂ P₃ < 2 ^ w⌝ *
        wadjNat oG bG wtG G *
        repProjBody hdr1 P₁ raw1 * repProjBody hdr2 P₂ raw2 * repProjBody hdr3 P₃ raw3 *
        Assn.list mark (repMarkArr G.n (layeredRep [P₁, P₂, P₃])) *
        Assn.list h (List.replicate 8 0) *
        Assn.list oOut (offsets G_built.n (outAdj G_built)) *
        Assn.list piOut (projList (layeredProj G [P₁, P₂, P₃])) *
        Assn.list repOut (repCells outReps) *
        Assn.list bOut (List.replicate G_built.m 0) *
        Assn.list wtOut (List.replicate G_built.m 0)
  post := fun (G, A, P₁, P₂, P₃, raw1, raw2, raw3) args ret =>
    ⨆ (oG : ℕ) (bG : ℕ) (wtG : ℕ) (hdr1 : ℕ) (hdr2 : ℕ) (hdr3 : ℕ) (mark : ℕ) (h : ℕ),
      let G_built := layeredBuiltGraph G [(P₁, raw1.G'), (P₂, raw2.G'), (P₃, raw3.G')]
      let outReps := layer3Reps P₁ P₂ raw1.reps raw2.reps raw3.reps
      let nTot := P₁.graph.n + P₂.graph.n + P₃.graph.n
      ⌜args = [oG, bG, wtG, hdr1, hdr2, hdr3, mark, h, outReps.length, G_built.m] ∧
        ret = h + (9 + 4 * nTot + 2 * G_built.m)⌝ *
        wadjNat oG bG wtG G *
        repProjBody hdr1 P₁ raw1 * repProjBody hdr2 P₂ raw2 * repProjBody hdr3 P₃ raw3 *
        Assn.list mark (List.replicate G.n 0) *
        repProj h (layeredProj (G.induce A) [P₁, P₂, P₃])

attribute [local irreducible] repMarkArr repCells projList wadjNat offsets targets wTargetsNat
  outAdj start in
theorem layer3Finish_meets {w : ℕ} {p : Program} {f fillAllP clrRepP hdrP : ℕ}
    (hp : p.procs[f]? = some (layer3Finish fillAllP clrRepP hdrP))
    (hfillAll : Meets w p fillAllP ((layer3FillAllSpec w).withCost fun x _ =>
      let (G, _, P₁, P₂, P₃, _, _, _) := x
      48 * (P₁.graph.m + P₂.graph.m + P₃.graph.m) +
        68 * (projOutDegSum G P₁ + projOutDegSum G P₂ + projOutDegSum G P₃) +
        135 * (P₁.graph.n + P₂.graph.n + P₃.graph.n) + 270))
    (hclr : Meets w p clrRepP ((clearRepMarksSpec w).withCost fun x _ => 35 * x.2.2.length + 15))
    (hhdr : Meets w p hdrP ((writeRepProjHeaderSpec w).withCost fun _ _ => 90)) :
    Meets w p f ((layer3FinishSpec w).withCost fun x _ =>
      let (G, _, P₁, P₂, P₃, _, _, _) := x
      48 * (P₁.graph.m + P₂.graph.m + P₃.graph.m) +
        68 * (projOutDegSum G P₁ + projOutDegSum G P₂ + projOutDegSum G P₃) +
        170 * (P₁.graph.n + P₂.graph.n + P₃.graph.n) + 490) := by
  sep_enter ⟨G, A, P₁, P₂, P₃, raw1, raw2, raw3⟩
    with hG hP₁ hP₂ hP₃ hPr1 hPr2 hPr3 hS1 hr1 hS2 hr2 hS3 hr3 hfit
  sep_apply (show repProjBody hdr1 P₁ raw1 =
    Assn.list hdr1 [P₁.graph.n, P₁.graph.m, raw1.o, raw1.b, raw1.wt, raw1.pi,
        raw1.reps.length, raw1.repPtr] *
      wadjNat raw1.o raw1.b raw1.wt raw1.G' *
      Assn.list raw1.pi (projList P₁) *
      Assn.list raw1.repPtr (repCells raw1.reps) from rfl)
  sep_apply (show repProjBody hdr2 P₂ raw2 =
    Assn.list hdr2 [P₂.graph.n, P₂.graph.m, raw2.o, raw2.b, raw2.wt, raw2.pi,
        raw2.reps.length, raw2.repPtr] *
      wadjNat raw2.o raw2.b raw2.wt raw2.G' *
      Assn.list raw2.pi (projList P₂) *
      Assn.list raw2.repPtr (repCells raw2.reps) from rfl)
  sep_apply (show repProjBody hdr3 P₃ raw3 =
    Assn.list hdr3 [P₃.graph.n, P₃.graph.m, raw3.o, raw3.b, raw3.wt, raw3.pi,
        raw3.reps.length, raw3.repPtr] *
      wadjNat raw3.o raw3.b raw3.wt raw3.G' *
      Assn.list raw3.pi (projList P₃) *
      Assn.list raw3.repPtr (repCells raw3.reps) from rfl)
  let Ls : List (RepProj × Graph) := [(P₁, raw1.G'), (P₂, raw2.G'), (P₃, raw3.G')]
  let G_built := layeredBuiltGraph G Ls
  let outReps := layer3Reps P₁ P₂ raw1.reps raw2.reps raw3.reps
  let nTot := P₁.graph.n + P₂.graph.n + P₃.graph.n
  let oOut := h + 8
  let piOut := oOut + nTot + 1
  let repOut := piOut + nTot
  let bOut := repOut + 2 * nTot
  let wtOut := bOut + G_built.m
  have hEv1 : EdgesValid raw1.G' := hS1.edgesValid.2 (EdgesValid.of_isValid hP₁.1)
  have hEv2 : EdgesValid raw2.G' := hS2.edgesValid.2 (EdgesValid.of_isValid hP₂.1)
  have hEv3 : EdgesValid raw3.G' := hS3.edgesValid.2 (EdgesValid.of_isValid hP₃.1)
  have hS_all : ∀ q ∈ Ls, SameGraph q.2 q.1.graph := by
    intro q hq; simp only [Ls, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> assumption
  have hEv_all : ∀ q ∈ Ls, EdgesValid q.2 := by
    intro q hq; simp only [Ls, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> assumption
  have hGb_same : SameGraph G_built (layeredProj G [P₁, P₂, P₃]).graph :=
    sameGraph_layeredBuiltGraph hS_all hEv_all
  have hGb_m_le : G_built.m ≤ P₁.graph.m + P₂.graph.m + P₃.graph.m +
      projOutDegSum G P₁ + projOutDegSum G P₂ + projOutDegSum G P₃ := by
    have hm := m_layeredBuiltGraph_le (G := G) hS_all hEv_all
    simpa [G_built, Ls, Nat.add_assoc] using hm
  have houtReps_le : outReps.length ≤ nTot := layer3Reps_length_le hP₁ hP₂ hP₃ hr1 hr2 hr3
  have hisRep : IsRepPairs (layeredProj G [P₁, P₂, P₃]) outReps :=
    isRepPairs_layer3Reps G hr1 hr2 hr3
  have hGbn_fit : h + (9 + 4 * nTot + 2 * G_built.m) < 2 ^ w := by
    unfold layer3Space at hfit; dsimp only [nTot]; omega
  have hrep_lt : ∀ q ∈ outReps, q.1 < G.n := by
    intro ⟨v, y⟩ hmem
    have hrv := (hisRep.2 v y).1 hmem
    have hPs : ∀ P ∈ ([P₁, P₂, P₃] : List RepProj), P.IsValid (G.induce A) := by
      intro P hP; simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
      rcases hP with rfl | rfl | rfl <;> assumption
    obtain ⟨i, hi, x, hx, -, -⟩ := layeredRep_eq_some_iff.1 hrv
    have hvi := (hPs ([P₁, P₂, P₃])[i] (List.getElem_mem hi)).2.2 v x hx
    have hlt := (hPs ([P₁, P₂, P₃])[i] (List.getElem_mem hi)).2.1.1 x hvi.1
    rw [hvi.2] at hlt; exact hlt
  have hrep_cov : ∀ v y, layeredRep [P₁, P₂, P₃] v = some y → v ∈ outReps.map Prod.fst := by
    intro v y hrv
    exact List.mem_map.2 ⟨(v, y), (hisRep.2 v y).2 hrv, rfl⟩
  sep_step -- n1
  sep_step -- n2
  sep_step -- n3
  dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at hn1 hn2 hn3
  subst hn1 hn2 hn3
  sep_apply (show Assn.list hdr1 [P₁.graph.n, P₁.graph.m, raw1.o, raw1.b, raw1.wt, raw1.pi,
        raw1.reps.length, raw1.repPtr] *
      wadjNat raw1.o raw1.b raw1.wt raw1.G' *
      Assn.list raw1.pi (projList P₁) *
      Assn.list raw1.repPtr (repCells raw1.reps) = repProjBody hdr1 P₁ raw1 from rfl)
  sep_apply (show Assn.list hdr2 [P₂.graph.n, P₂.graph.m, raw2.o, raw2.b, raw2.wt, raw2.pi,
        raw2.reps.length, raw2.repPtr] *
      wadjNat raw2.o raw2.b raw2.wt raw2.G' *
      Assn.list raw2.pi (projList P₂) *
      Assn.list raw2.repPtr (repCells raw2.reps) = repProjBody hdr2 P₂ raw2 from rfl)
  sep_apply (show Assn.list hdr3 [P₃.graph.n, P₃.graph.m, raw3.o, raw3.b, raw3.wt, raw3.pi,
        raw3.reps.length, raw3.repPtr] *
      wadjNat raw3.o raw3.b raw3.wt raw3.G' *
      Assn.list raw3.pi (projList P₃) *
      Assn.list raw3.repPtr (repCells raw3.reps) = repProjBody hdr3 P₃ raw3 from rfl)
  sep_step -- nTot
  sep_step -- oOut
  sep_step -- piOut
  sep_step -- repOut
  sep_step -- bOut
  sep_step -- wtOut
  have hbOut_eq : bOut_1 = bOut := by dsimp only [bOut, repOut, piOut, oOut, nTot]; omega
  have hwtOut_eq : wtOut_1 = wtOut := by
    dsimp only [wtOut, bOut, repOut, piOut, oOut, nTot, G_built, Ls]; omega
  sep_step from (G, A, P₁, P₂, P₃, raw1, raw2, raw3)
  sep_step from (G.n, layeredRep [P₁, P₂, P₃], outReps)
  sep_step from (nTot, G_built.m, oOut, bOut, wtOut, piOut, outReps.length, repOut)
  have hind_eq : layeredProj (G.induce A) [P₁, P₂, P₃] = layeredProj G [P₁, P₂, P₃] := by
    apply layeredProj_induce_eq
    · intro P hP; simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
      rcases hP with rfl | rfl | rfl <;> assumption
    · intro P hP; simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
      rcases hP with rfl | rfl | rfl; exact hP₁.2.2; exact hP₂.2.2; exact hP₃.2.2
  let rawOut : RepProjRaw :=
    ⟨G_built, oOut, bOut, wtOut, piOut, repOut, outReps⟩
  have hwadj_out : Assn.list oOut (offsets G_built.n (outAdj G_built)) *
      Assn.list bOut (targets G_built.n (outAdj G_built)) *
      Assn.list wtOut (wTargetsNat G_built) = wadjNat oOut bOut wtOut G_built := by
    unfold wadjNat Assn.adj; rfl
  sep_apply hwadj_out
  have hrawOut_eq : Assn.list h [nTot, G_built.m, oOut, bOut, wtOut, piOut, outReps.length, repOut] *
      wadjNat oOut bOut wtOut G_built *
      Assn.list piOut (projList (layeredProj G [P₁, P₂, P₃])) *
      Assn.list repOut (repCells outReps) ≤
      repProj h (layeredProj (G.induce A) [P₁, P₂, P₃]) := by
    rw [hind_eq]
    refine le_trans ?_ (repProjAt_le_repProj h (layeredProj G [P₁, P₂, P₃]) rawOut)
    have hn_eq : (layeredProj G [P₁, P₂, P₃]).graph.n = nTot := by
      simp [layeredProj, layeredN, nTot, Nat.add_assoc]
    have hm_eq : (layeredProj G [P₁, P₂, P₃]).graph.m = G_built.m := hGb_same.m.symm
    unfold repProjAt
    rw [hn_eq, hm_eq]
    have hp : SameGraph G_built (layeredProj G [P₁, P₂, P₃]).graph ∧
        IsRepPairs (layeredProj G [P₁, P₂, P₃]) outReps := ⟨hGb_same, hisRep⟩
    exact (Assn.le_pure_mul hp le_rfl).trans (le_of_eq (by dsimp only [rawOut]; ac_rfl))
  sep_apply hrawOut_eq
  sep_run
  dsimp only [G_built, Ls] at *; omega

/-! ## `layer3Prog`: complete 3-layer `layeredProj` builder -/

/-- Build `layeredProj (G.induce A) [P₁, P₂, P₃]` with its 8-word header at `h`, returning
`h + used` with `used ≤ layer3Space G P₁ P₂ P₃`. -/
wram_def layer3Prog (copyPiP addAllP cntAllP finP : ℕ)
    (oG, bG, wtG, hdr1, hdr2, hdr3, mark, h) {
  n1 := mem[hdr1]
  n2 := mem[hdr2]
  n3 := mem[hdr3]
  nTot := n1 + n2 + n3
  oOut := h + 8
  piOut := oOut + nTot + 1
  repOut := piOut + nTot
  tmp := copyPiP(hdr1, hdr2, hdr3, piOut)
  repLen := addAllP(hdr1, hdr2, hdr3, mark, repOut)
  mTot := cntAllP(oG, bG, hdr1, hdr2, hdr3, mark, oOut)
  hEnd := finP(oG, bG, wtG, hdr1, hdr2, hdr3, mark, h, repLen, mTot)
  return hEnd
}

/-- Concrete-witness specification of `layer3Prog`. -/
def layer3RawSpec (w : ℕ) :
    Spec ((Graph × Finset ℕ × RepProj × RepProj × RepProj × ℕ) ×
      (RepProjRaw × RepProjRaw × RepProjRaw)) where
  pre := fun ((G, A, P₁, P₂, P₃, r), (raw1, raw2, raw3)) args =>
    ⨆ (oG : ℕ) (bG : ℕ) (wtG : ℕ) (hdr1 : ℕ) (hdr2 : ℕ) (hdr3 : ℕ) (mark : ℕ) (h : ℕ),
      ⌜args = [oG, bG, wtG, hdr1, hdr2, hdr3, mark, h] ∧
        EdgesValid G ∧
        P₁.IsValid (G.induce A) ∧ P₂.IsValid (G.induce A) ∧ P₃.IsValid (G.induce A) ∧
        P₁.ProjIn A ∧ P₂.ProjIn A ∧ P₃.ProjIn A ∧
        SameGraph raw1.G' P₁.graph ∧ IsRepPairs P₁ raw1.reps ∧
        SameGraph raw2.G' P₂.graph ∧ IsRepPairs P₂ raw2.reps ∧
        SameGraph raw3.G' P₃.graph ∧ IsRepPairs P₃ raw3.reps ∧
        h + layer3Space G P₁ P₂ P₃ < 2 ^ w⌝ *
        wadjNat oG bG wtG G *
        repProjBody hdr1 P₁ raw1 * repProjBody hdr2 P₂ raw2 * repProjBody hdr3 P₃ raw3 *
        Assn.list mark (List.replicate G.n 0) *
        Assn.tank h (layer3Space G P₁ P₂ P₃ + r)
  post := fun ((G, A, P₁, P₂, P₃, r), (raw1, raw2, raw3)) args v =>
    ⨆ (used : ℕ) (oG : ℕ) (bG : ℕ) (wtG : ℕ) (hdr1 : ℕ) (hdr2 : ℕ) (hdr3 : ℕ)
      (mark : ℕ) (h : ℕ),
      ⌜args = [oG, bG, wtG, hdr1, hdr2, hdr3, mark, h] ∧
        SameGraph raw1.G' P₁.graph ∧ IsRepPairs P₁ raw1.reps ∧
        SameGraph raw2.G' P₂.graph ∧ IsRepPairs P₂ raw2.reps ∧
        SameGraph raw3.G' P₃.graph ∧ IsRepPairs P₃ raw3.reps ∧
        used ≤ layer3Space G P₁ P₂ P₃ ∧ v = h + used⌝ *
        wadjNat oG bG wtG G *
        repProjBody hdr1 P₁ raw1 * repProjBody hdr2 P₂ raw2 * repProjBody hdr3 P₃ raw3 *
        Assn.list mark (List.replicate G.n 0) *
        repProj h (layeredProj (G.induce A) [P₁, P₂, P₃]) *
        Assn.tank (h + used) (layer3Space G P₁ P₂ P₃ - used + r)

/-- Abstract specification of `layer3Prog`: builds
`repProj h (layeredProj (G.induce A) [P₁, P₂, P₃])` from `wadjNat oG bG wtG G`,
`repProj hdr1 P₁`, `repProj hdr2 P₂`, `repProj hdr3 P₃`, and zeroed `mark`. -/
def layer3Spec (w : ℕ) : Spec (Graph × Finset ℕ × RepProj × RepProj × RepProj × ℕ) where
  pre := fun (G, A, P₁, P₂, P₃, r) args =>
    ⨆ (oG : ℕ) (bG : ℕ) (wtG : ℕ) (hdr1 : ℕ) (hdr2 : ℕ) (hdr3 : ℕ) (mark : ℕ) (h : ℕ),
      ⌜args = [oG, bG, wtG, hdr1, hdr2, hdr3, mark, h] ∧
        EdgesValid G ∧
        P₁.IsValid (G.induce A) ∧ P₂.IsValid (G.induce A) ∧ P₃.IsValid (G.induce A) ∧
        P₁.ProjIn A ∧ P₂.ProjIn A ∧ P₃.ProjIn A ∧
        h + layer3Space G P₁ P₂ P₃ < 2 ^ w⌝ *
        wadjNat oG bG wtG G *
        repProj hdr1 P₁ * repProj hdr2 P₂ * repProj hdr3 P₃ *
        Assn.list mark (List.replicate G.n 0) *
        Assn.tank h (layer3Space G P₁ P₂ P₃ + r)
  post := fun (G, A, P₁, P₂, P₃, r) args v =>
    ⨆ (used : ℕ) (oG : ℕ) (bG : ℕ) (wtG : ℕ) (hdr1 : ℕ) (hdr2 : ℕ) (hdr3 : ℕ)
      (mark : ℕ) (h : ℕ),
      ⌜args = [oG, bG, wtG, hdr1, hdr2, hdr3, mark, h] ∧
        used ≤ layer3Space G P₁ P₂ P₃ ∧ v = h + used⌝ *
        wadjNat oG bG wtG G *
        repProj hdr1 P₁ * repProj hdr2 P₂ * repProj hdr3 P₃ *
        Assn.list mark (List.replicate G.n 0) *
        repProj h (layeredProj (G.induce A) [P₁, P₂, P₃]) *
        Assn.tank (h + used) (layer3Space G P₁ P₂ P₃ - used + r)

attribute [local irreducible] repMarkArr repCells projList wadjNat offsets targets wTargetsNat
  outAdj start in
theorem layer3Prog_raw_meets {w : ℕ} {p : Program} {f copyPiP addAllP cntAllP finP : ℕ}
    (hp : p.procs[f]? = some (layer3Prog copyPiP addAllP cntAllP finP))
    (hcopyPi : Meets w p copyPiP ((layer3CopyPiSpec w).withCost fun x _ =>
      17 * (x.2.1.graph.n + x.2.2.1.graph.n + x.2.2.2.1.graph.n) + 120))
    (haddAll : Meets w p addAllP ((layer3AddAllRepsSpec w).withCost fun x _ =>
      80 * (x.2.2.1.graph.n + x.2.2.2.1.graph.n + x.2.2.2.2.1.graph.n) + 190))
    (hcntAll : Meets w p cntAllP ((layer3CountAllSpec w).withCost fun x _ =>
      let (G, _, P₁, P₂, P₃, _, _, _) := x
      45 * (projOutDegSum G P₁ + projOutDegSum G P₂ + projOutDegSum G P₃) +
        95 * (P₁.graph.n + P₂.graph.n + P₃.graph.n) + 210))
    (hfin : Meets w p finP ((layer3FinishSpec w).withCost fun x _ =>
      let (G, _, P₁, P₂, P₃, _, _, _) := x
      48 * (P₁.graph.m + P₂.graph.m + P₃.graph.m) +
        68 * (projOutDegSum G P₁ + projOutDegSum G P₂ + projOutDegSum G P₃) +
        170 * (P₁.graph.n + P₂.graph.n + P₃.graph.n) + 490)) :
    Meets w p f ((layer3RawSpec w).withCost fun x _ =>
      let (G, _, P₁, P₂, P₃, _) := x.1
      48 * (P₁.graph.m + P₂.graph.m + P₃.graph.m) +
        113 * (projOutDegSum G P₁ + projOutDegSum G P₂ + projOutDegSum G P₃) +
        362 * (P₁.graph.n + P₂.graph.n + P₃.graph.n) + 1150) := by
  sep_enter ⟨⟨G, A, P₁, P₂, P₃, r⟩, ⟨raw1, raw2, raw3⟩⟩
    with hG hP₁ hP₂ hP₃ hPr1 hPr2 hPr3 hS1 hr1 hS2 hr2 hS3 hr3 hfit
  sep_apply (show repProjBody hdr1 P₁ raw1 =
    Assn.list hdr1 [P₁.graph.n, P₁.graph.m, raw1.o, raw1.b, raw1.wt, raw1.pi,
        raw1.reps.length, raw1.repPtr] *
      wadjNat raw1.o raw1.b raw1.wt raw1.G' *
      Assn.list raw1.pi (projList P₁) *
      Assn.list raw1.repPtr (repCells raw1.reps) from rfl)
  sep_apply (show repProjBody hdr2 P₂ raw2 =
    Assn.list hdr2 [P₂.graph.n, P₂.graph.m, raw2.o, raw2.b, raw2.wt, raw2.pi,
        raw2.reps.length, raw2.repPtr] *
      wadjNat raw2.o raw2.b raw2.wt raw2.G' *
      Assn.list raw2.pi (projList P₂) *
      Assn.list raw2.repPtr (repCells raw2.reps) from rfl)
  sep_apply (show repProjBody hdr3 P₃ raw3 =
    Assn.list hdr3 [P₃.graph.n, P₃.graph.m, raw3.o, raw3.b, raw3.wt, raw3.pi,
        raw3.reps.length, raw3.repPtr] *
      wadjNat raw3.o raw3.b raw3.wt raw3.G' *
      Assn.list raw3.pi (projList P₃) *
      Assn.list raw3.repPtr (repCells raw3.reps) from rfl)
  let Ls : List (RepProj × Graph) := [(P₁, raw1.G'), (P₂, raw2.G'), (P₃, raw3.G')]
  let G_built := layeredBuiltGraph G Ls
  let outReps := layer3Reps P₁ P₂ raw1.reps raw2.reps raw3.reps
  let nTot := P₁.graph.n + P₂.graph.n + P₃.graph.n
  have hEv1 : EdgesValid raw1.G' := hS1.edgesValid.2 (EdgesValid.of_isValid hP₁.1)
  have hEv2 : EdgesValid raw2.G' := hS2.edgesValid.2 (EdgesValid.of_isValid hP₂.1)
  have hEv3 : EdgesValid raw3.G' := hS3.edgesValid.2 (EdgesValid.of_isValid hP₃.1)
  have hS_all : ∀ q ∈ Ls, SameGraph q.2 q.1.graph := by
    intro q hq; simp only [Ls, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> assumption
  have hEv_all : ∀ q ∈ Ls, EdgesValid q.2 := by
    intro q hq; simp only [Ls, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> assumption
  have hGb_m_le : G_built.m ≤ P₁.graph.m + P₂.graph.m + P₃.graph.m +
      projOutDegSum G P₁ + projOutDegSum G P₂ + projOutDegSum G P₃ := by
    have hm := m_layeredBuiltGraph_le (G := G) hS_all hEv_all
    simpa [G_built, Ls, Nat.add_assoc] using hm
  have houtReps_le : outReps.length ≤ nTot := layer3Reps_length_le hP₁ hP₂ hP₃ hr1 hr2 hr3
  let used := 9 + 4 * nTot + 2 * G_built.m
  have hused_le : used ≤ layer3Space G P₁ P₂ P₃ := by
    dsimp only [used, nTot, layer3Space]; omega
  sep_apply tank_take_le h used (layer3Space G P₁ P₂ P₃) r hused_le
  have hused_eq : used = 8 + ((nTot + 1) + (nTot + (2 * nTot + (G_built.m + G_built.m)))) := by
    dsimp only [used]; omega
  sep_apply (congrArg (fun k => Assn.list h (List.replicate k 0)) hused_eq)
  sep_apply list_replicate_split h 8 ((nTot + 1) + (nTot + (2 * nTot + (G_built.m + G_built.m))))
  sep_apply list_replicate_split (h + 8) (nTot + 1)
    (nTot + (2 * nTot + (G_built.m + G_built.m)))
  sep_apply list_replicate_split (h + 8 + (nTot + 1)) nTot
    (2 * nTot + (G_built.m + G_built.m))
  sep_apply list_replicate_split (h + 8 + (nTot + 1) + nTot) (2 * nTot)
    (G_built.m + G_built.m)
  sep_apply list_replicate_split (h + 8 + (nTot + 1) + nTot + 2 * nTot) G_built.m G_built.m
  have hfit_used : h + used < 2 ^ w := by omega
  sep_step -- n1
  sep_step -- n2
  sep_step -- n3
  dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at hn1 hn2 hn3
  subst hn1 hn2 hn3
  sep_apply (show Assn.list hdr1 [P₁.graph.n, P₁.graph.m, raw1.o, raw1.b, raw1.wt, raw1.pi,
        raw1.reps.length, raw1.repPtr] *
      wadjNat raw1.o raw1.b raw1.wt raw1.G' *
      Assn.list raw1.pi (projList P₁) *
      Assn.list raw1.repPtr (repCells raw1.reps) = repProjBody hdr1 P₁ raw1 from rfl)
  sep_apply (show Assn.list hdr2 [P₂.graph.n, P₂.graph.m, raw2.o, raw2.b, raw2.wt, raw2.pi,
        raw2.reps.length, raw2.repPtr] *
      wadjNat raw2.o raw2.b raw2.wt raw2.G' *
      Assn.list raw2.pi (projList P₂) *
      Assn.list raw2.repPtr (repCells raw2.reps) = repProjBody hdr2 P₂ raw2 from rfl)
  sep_apply (show Assn.list hdr3 [P₃.graph.n, P₃.graph.m, raw3.o, raw3.b, raw3.wt, raw3.pi,
        raw3.reps.length, raw3.repPtr] *
      wadjNat raw3.o raw3.b raw3.wt raw3.G' *
      Assn.list raw3.pi (projList P₃) *
      Assn.list raw3.repPtr (repCells raw3.reps) = repProjBody hdr3 P₃ raw3 from rfl)
  sep_step -- nTot
  sep_step -- oOut
  sep_step -- piOut
  sep_step -- repOut
  sep_apply (congrArg (fun a => Assn.list a (List.replicate nTot 0))
    (show h + 8 + (nTot + 1) = h + 8 + nTot + 1 by omega))
  sep_apply (congrArg (fun a => Assn.list a (List.replicate (2 * nTot) 0))
    (show h + 8 + (nTot + 1) + nTot = h + 8 + nTot + 1 + nTot by omega))
  sep_apply (congrArg (fun a => Assn.list a (List.replicate G_built.m 0))
    (show h + 8 + (nTot + 1) + nTot + 2 * nTot = h + 8 + nTot + 1 + nTot + 2 * nTot by omega))
  sep_apply (congrArg (fun a => Assn.list a (List.replicate G_built.m 0))
    (show h + 8 + (nTot + 1) + nTot + 2 * nTot + G_built.m =
      h + 8 + nTot + 1 + nTot + 2 * nTot + G_built.m by omega))
  sep_step from (G, P₁, P₂, P₃, raw1, raw2, raw3)
  sep_step from (G, A, P₁, P₂, P₃, raw1, raw2, raw3)
  sep_apply (show wadjNat oG bG wtG G =
    Assn.adj oG bG G.n (outAdj G) * Assn.list wtG (wTargetsNat G) by unfold wadjNat; rfl)
  have hGbm_lt : (layeredBuiltGraph G [(P₁, raw1.G'), (P₂, raw2.G'), (P₃, raw3.G')]).m < 2 ^ w := by
    change G_built.m < 2 ^ w; dsimp only [used] at hfit_used; omega
  sep_step from (G, A, P₁, P₂, P₃, raw1, raw2, raw3)
  sep_apply (show Assn.adj oG bG G.n (outAdj G) * Assn.list wtG (wTargetsNat G) =
    wadjNat oG bG wtG G by unfold wadjNat; rfl)
  sep_apply (Assn.list_append (h + 8 + nTot + 1 + nTot) (repCells outReps)
    (List.replicate (2 * (nTot - outReps.length)) 0))
  sep_step from (G, A, P₁, P₂, P₃, raw1, raw2, raw3)
  sep_step

/-- Lift `layer3Prog_raw_meets` to the abstract `repProj` specification `layer3Spec`. -/
theorem layer3Prog_meets {w : ℕ} {p : Program} {f copyPiP addAllP cntAllP finP : ℕ}
    (hp : p.procs[f]? = some (layer3Prog copyPiP addAllP cntAllP finP))
    (hcopyPi : Meets w p copyPiP ((layer3CopyPiSpec w).withCost fun x _ =>
      17 * (x.2.1.graph.n + x.2.2.1.graph.n + x.2.2.2.1.graph.n) + 120))
    (haddAll : Meets w p addAllP ((layer3AddAllRepsSpec w).withCost fun x _ =>
      80 * (x.2.2.1.graph.n + x.2.2.2.1.graph.n + x.2.2.2.2.1.graph.n) + 190))
    (hcntAll : Meets w p cntAllP ((layer3CountAllSpec w).withCost fun x _ =>
      let (G, _, P₁, P₂, P₃, _, _, _) := x
      45 * (projOutDegSum G P₁ + projOutDegSum G P₂ + projOutDegSum G P₃) +
        95 * (P₁.graph.n + P₂.graph.n + P₃.graph.n) + 210))
    (hfin : Meets w p finP ((layer3FinishSpec w).withCost fun x _ =>
      let (G, _, P₁, P₂, P₃, _, _, _) := x
      48 * (P₁.graph.m + P₂.graph.m + P₃.graph.m) +
        68 * (projOutDegSum G P₁ + projOutDegSum G P₂ + projOutDegSum G P₃) +
        170 * (P₁.graph.n + P₂.graph.n + P₃.graph.n) + 490)) :
    Meets w p f ((layer3Spec w).withCost fun x _ =>
      let (G, _, P₁, P₂, P₃, _) := x
      48 * (P₁.graph.m + P₂.graph.m + P₃.graph.m) +
        113 * (projOutDegSum G P₁ + projOutDegSum G P₂ + projOutDegSum G P₃) +
        362 * (P₁.graph.n + P₂.graph.n + P₃.graph.n) + 1150) := by
  refine meets_of_exists_witness
    (S₁ := (layer3RawSpec w).withCost fun x _ =>
      let (G, _, P₁, P₂, P₃, _) := x.1
      48 * (P₁.graph.m + P₂.graph.m + P₃.graph.m) +
        113 * (projOutDegSum G P₁ + projOutDegSum G P₂ + projOutDegSum G P₃) +
        362 * (P₁.graph.n + P₂.graph.n + P₃.graph.n) + 1150)
    ?_ ?_ (layer3Prog_raw_meets hp hcopyPi haddAll hcntAll hfin)
  · rintro ⟨G, A, P₁, P₂, P₃, r⟩ args
    simp only [Spec.withCost, layer3Spec, layer3RawSpec]
    rw [Assn.iSup_mul]; refine Assn.iSup_le_iff'.2 fun oG => ?_
    rw [Assn.iSup_mul]; refine Assn.iSup_le_iff'.2 fun bG => ?_
    rw [Assn.iSup_mul]; refine Assn.iSup_le_iff'.2 fun wtG => ?_
    rw [Assn.iSup_mul]; refine Assn.iSup_le_iff'.2 fun hdr1 => ?_
    rw [Assn.iSup_mul]; refine Assn.iSup_le_iff'.2 fun hdr2 => ?_
    rw [Assn.iSup_mul]; refine Assn.iSup_le_iff'.2 fun hdr3 => ?_
    rw [Assn.iSup_mul]; refine Assn.iSup_le_iff'.2 fun mark => ?_
    rw [Assn.iSup_mul]; refine Assn.iSup_le_iff'.2 fun h => ?_
    simp only [repProj]
    have hdist : ∀ (P : Assn) (Q₁ Q₂ Q₃ : RepProjRaw → Assn) (R : Assn),
        P * (⨆ x, Q₁ x) * (⨆ y, Q₂ y) * (⨆ z, Q₃ z) * R =
          ⨆ xyz : RepProjRaw × RepProjRaw × RepProjRaw,
            P * Q₁ xyz.1 * Q₂ xyz.2.1 * Q₃ xyz.2.2 * R := by
      intro P Q₁ Q₂ Q₃ R
      simp_rw [Assn.mul_iSup, Assn.iSup_mul]
      apply le_antisymm
      · refine Assn.iSup_le_iff'.2 fun z => Assn.iSup_le_iff'.2 fun y =>
          Assn.iSup_le_iff'.2 fun x => Assn.le_iSup_of (x, y, z) le_rfl
      · refine Assn.iSup_le_iff'.2 fun ⟨x, y, z⟩ =>
          Assn.le_iSup_of z (Assn.le_iSup_of y (Assn.le_iSup_of x le_rfl))
    let cA : Assn := $ (↑(48 * (P₁.graph.m + P₂.graph.m + P₃.graph.m) +
      113 * (projOutDegSum G P₁ + projOutDegSum G P₂ + projOutDegSum G P₃) +
      362 * (P₁.graph.n + P₂.graph.n + P₃.graph.n) + 1150) : ℤ)
    let p0 : Prop := args = [oG, bG, wtG, hdr1, hdr2, hdr3, mark, h] ∧
      EdgesValid G ∧
      P₁.IsValid (G.induce A) ∧ P₂.IsValid (G.induce A) ∧ P₃.IsValid (G.induce A) ∧
      P₁.ProjIn A ∧ P₂.ProjIn A ∧ P₃.ProjIn A ∧
      h + layer3Space G P₁ P₂ P₃ < 2 ^ w
    change (⌜p0⌝ * wadjNat oG bG wtG G * (⨆ raw1, repProjAt hdr1 P₁ raw1) *
        (⨆ raw2, repProjAt hdr2 P₂ raw2) * (⨆ raw3, repProjAt hdr3 P₃ raw3) *
        Assn.list mark (List.replicate G.n 0) * Assn.tank h (layer3Space G P₁ P₂ P₃ + r)) * cA ≤ _
    have hre : (⌜p0⌝ * wadjNat oG bG wtG G * (⨆ raw1, repProjAt hdr1 P₁ raw1) *
          (⨆ raw2, repProjAt hdr2 P₂ raw2) * (⨆ raw3, repProjAt hdr3 P₃ raw3) *
          Assn.list mark (List.replicate G.n 0) * Assn.tank h (layer3Space G P₁ P₂ P₃ + r)) * cA =
        (⌜p0⌝ * wadjNat oG bG wtG G) * (⨆ raw1, repProjAt hdr1 P₁ raw1) *
          (⨆ raw2, repProjAt hdr2 P₂ raw2) * (⨆ raw3, repProjAt hdr3 P₃ raw3) *
          (Assn.list mark (List.replicate G.n 0) * Assn.tank h (layer3Space G P₁ P₂ P₃ + r) * cA) := by
      ac_rfl
    rw [hre, hdist]
    refine le_trans (Assn.iSup_le_iff'.2 fun xyz => Assn.le_iSup_of xyz ?_) (Assn.le_mul_gc _)
    rw [repProjAt_eq_pure_mul_body, repProjAt_eq_pure_mul_body, repProjAt_eq_pure_mul_body]
    have hpull : (⌜p0⌝ * wadjNat oG bG wtG G) *
        (⌜SameGraph xyz.1.G' P₁.graph ∧ IsRepPairs P₁ xyz.1.reps⌝ * repProjBody hdr1 P₁ xyz.1) *
        (⌜SameGraph xyz.2.1.G' P₂.graph ∧ IsRepPairs P₂ xyz.2.1.reps⌝ *
          repProjBody hdr2 P₂ xyz.2.1) *
        (⌜SameGraph xyz.2.2.G' P₃.graph ∧ IsRepPairs P₃ xyz.2.2.reps⌝ *
          repProjBody hdr3 P₃ xyz.2.2) *
        (Assn.list mark (List.replicate G.n 0) * Assn.tank h (layer3Space G P₁ P₂ P₃ + r) * cA) =
        ⌜p0⌝ * (⌜SameGraph xyz.1.G' P₁.graph ∧ IsRepPairs P₁ xyz.1.reps⌝ *
        (⌜SameGraph xyz.2.1.G' P₂.graph ∧ IsRepPairs P₂ xyz.2.1.reps⌝ *
        (⌜SameGraph xyz.2.2.G' P₃.graph ∧ IsRepPairs P₃ xyz.2.2.reps⌝ *
        (wadjNat oG bG wtG G * repProjBody hdr1 P₁ xyz.1 * repProjBody hdr2 P₂ xyz.2.1 *
          repProjBody hdr3 P₃ xyz.2.2 * Assn.list mark (List.replicate G.n 0) *
          Assn.tank h (layer3Space G P₁ P₂ P₃ + r) * cA)))) := by
      ac_rfl
    rw [hpull]
    refine Assn.pure_mul_le.2 fun h0 => Assn.pure_mul_le.2 fun h1 =>
      Assn.pure_mul_le.2 fun h2 => Assn.pure_mul_le.2 fun h3 => ?_
    have hall : args = [oG, bG, wtG, hdr1, hdr2, hdr3, mark, h] ∧
        EdgesValid G ∧
        P₁.IsValid (G.induce A) ∧ P₂.IsValid (G.induce A) ∧ P₃.IsValid (G.induce A) ∧
        P₁.ProjIn A ∧ P₂.ProjIn A ∧ P₃.ProjIn A ∧
        SameGraph xyz.1.G' P₁.graph ∧ IsRepPairs P₁ xyz.1.reps ∧
        SameGraph xyz.2.1.G' P₂.graph ∧ IsRepPairs P₂ xyz.2.1.reps ∧
        SameGraph xyz.2.2.G' P₃.graph ∧ IsRepPairs P₃ xyz.2.2.reps ∧
        h + layer3Space G P₁ P₂ P₃ < 2 ^ w :=
      ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, h0.2.2.2.2.1, h0.2.2.2.2.2.1, h0.2.2.2.2.2.2.1,
        h0.2.2.2.2.2.2.2.1, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h0.2.2.2.2.2.2.2.2⟩
    refine Assn.mul_le_mul_of_le
      (Assn.le_iSup_of oG (Assn.le_iSup_of bG (Assn.le_iSup_of wtG
        (Assn.le_iSup_of hdr1 (Assn.le_iSup_of hdr2 (Assn.le_iSup_of hdr3
          (Assn.le_iSup_of mark (Assn.le_iSup_of h ?_)))))))) le_rfl
    exact (Assn.le_pure_mul hall le_rfl).trans (le_of_eq (by ac_rfl))
  · rintro ⟨G, A, P₁, P₂, P₃, r⟩ ⟨raw1, raw2, raw3⟩ args v
    simp only [Spec.withCost, layer3Spec, layer3RawSpec]
    refine Assn.iSup_le_iff'.2 fun used => Assn.iSup_le_iff'.2 fun oG =>
      Assn.iSup_le_iff'.2 fun bG => Assn.iSup_le_iff'.2 fun wtG =>
      Assn.iSup_le_iff'.2 fun hdr1 => Assn.iSup_le_iff'.2 fun hdr2 =>
      Assn.iSup_le_iff'.2 fun hdr3 => Assn.iSup_le_iff'.2 fun mark =>
      Assn.iSup_le_iff'.2 fun h => ?_
    simp only [mul_assoc]
    refine Assn.pure_mul_le.2 fun hp => ?_
    rcases hp with ⟨hargs, hS1, hr1, hS2, hr2, hS3, hr3, hused, hv⟩
    refine le_trans (Assn.le_iSup_of used (Assn.le_iSup_of oG (Assn.le_iSup_of bG
      (Assn.le_iSup_of wtG (Assn.le_iSup_of hdr1 (Assn.le_iSup_of hdr2
        (Assn.le_iSup_of hdr3 (Assn.le_iSup_of mark (Assn.le_iSup_of h ?_)))))))))
      (Assn.le_mul_gc _)
    have h1 : repProjBody hdr1 P₁ raw1 ≤ repProj hdr1 P₁ := by
      refine le_trans ?_ (repProjAt_le_repProj hdr1 P₁ raw1)
      rw [repProjAt_eq_pure_mul_body]
      exact Assn.le_pure_mul ⟨hS1, hr1⟩ le_rfl
    have h2 : repProjBody hdr2 P₂ raw2 ≤ repProj hdr2 P₂ := by
      refine le_trans ?_ (repProjAt_le_repProj hdr2 P₂ raw2)
      rw [repProjAt_eq_pure_mul_body]
      exact Assn.le_pure_mul ⟨hS2, hr2⟩ le_rfl
    have h3 : repProjBody hdr3 P₃ raw3 ≤ repProj hdr3 P₃ := by
      refine le_trans ?_ (repProjAt_le_repProj hdr3 P₃ raw3)
      rw [repProjAt_eq_pure_mul_body]
      exact Assn.le_pure_mul ⟨hS3, hr3⟩ le_rfl
    have hp_post : args = [oG, bG, wtG, hdr1, hdr2, hdr3, mark, h] ∧
        used ≤ layer3Space G P₁ P₂ P₃ ∧ v = h + used := ⟨hargs, hused, hv⟩
    refine le_trans ?_ (Assn.le_pure_mul hp_post le_rfl)
    exact Assn.mul_le_mul_of_le le_rfl
      (Assn.mul_le_mul_of_le h1 (Assn.mul_le_mul_of_le h2 (Assn.mul_le_mul_of_le h3 le_rfl)))

theorem layer3Prog_meetsO {w : ℕ} {p : Program} {f copyPiP addAllP cntAllP finP : ℕ}
    (hp : p.procs[f]? = some (layer3Prog copyPiP addAllP cntAllP finP))
    (hcopyPi : Meets w p copyPiP ((layer3CopyPiSpec w).withCost fun x _ =>
      17 * (x.2.1.graph.n + x.2.2.1.graph.n + x.2.2.2.1.graph.n) + 120))
    (haddAll : Meets w p addAllP ((layer3AddAllRepsSpec w).withCost fun x _ =>
      80 * (x.2.2.1.graph.n + x.2.2.2.1.graph.n + x.2.2.2.2.1.graph.n) + 190))
    (hcntAll : Meets w p cntAllP ((layer3CountAllSpec w).withCost fun x _ =>
      let (G, _, P₁, P₂, P₃, _, _, _) := x
      45 * (projOutDegSum G P₁ + projOutDegSum G P₂ + projOutDegSum G P₃) +
        95 * (P₁.graph.n + P₂.graph.n + P₃.graph.n) + 210))
    (hfin : Meets w p finP ((layer3FinishSpec w).withCost fun x _ =>
      let (G, _, P₁, P₂, P₃, _, _, _) := x
      48 * (P₁.graph.m + P₂.graph.m + P₃.graph.m) +
        68 * (projOutDegSum G P₁ + projOutDegSum G P₂ + projOutDegSum G P₃) +
        170 * (P₁.graph.n + P₂.graph.n + P₃.graph.n) + 490)) :
    MeetsO w p f (layer3Spec w) fun x _ =>
      let (G, _, P₁, P₂, P₃, _) := x
      P₁.graph.n + P₂.graph.n + P₃.graph.n +
        P₁.graph.m + P₂.graph.m + P₃.graph.m +
        projOutDegSum G P₁ + projOutDegSum G P₂ + projOutDegSum G P₃ + 1 :=
  MeetsO.of_meets (layer3Prog_meets hp hcopyPi haddAll hcntAll hfin) (by wram_dominated)

/-- Degree-sum form of `layer3Prog_meetsO`, matching
`O(∑_{i=1}^3 (|V(P_i)| + |E(P_i)| + ∑_{u' ∈ V(P_i)} deg_G(π(u'))) + 1)`. -/
theorem layer3Prog_meetsO_deg {w : ℕ} {p : Program} {f copyPiP addAllP cntAllP finP : ℕ}
    (hp : p.procs[f]? = some (layer3Prog copyPiP addAllP cntAllP finP))
    (hcopyPi : Meets w p copyPiP ((layer3CopyPiSpec w).withCost fun x _ =>
      17 * (x.2.1.graph.n + x.2.2.1.graph.n + x.2.2.2.1.graph.n) + 120))
    (haddAll : Meets w p addAllP ((layer3AddAllRepsSpec w).withCost fun x _ =>
      80 * (x.2.2.1.graph.n + x.2.2.2.1.graph.n + x.2.2.2.2.1.graph.n) + 190))
    (hcntAll : Meets w p cntAllP ((layer3CountAllSpec w).withCost fun x _ =>
      let (G, _, P₁, P₂, P₃, _, _, _) := x
      45 * (projOutDegSum G P₁ + projOutDegSum G P₂ + projOutDegSum G P₃) +
        95 * (P₁.graph.n + P₂.graph.n + P₃.graph.n) + 210))
    (hfin : Meets w p finP ((layer3FinishSpec w).withCost fun x _ =>
      let (G, _, P₁, P₂, P₃, _, _, _) := x
      48 * (P₁.graph.m + P₂.graph.m + P₃.graph.m) +
        68 * (projOutDegSum G P₁ + projOutDegSum G P₂ + projOutDegSum G P₃) +
        170 * (P₁.graph.n + P₂.graph.n + P₃.graph.n) + 490)) :
    MeetsO w p f (layer3Spec w) fun x _ =>
      let (G, _, P₁, P₂, P₃, _) := x
      P₁.graph.n + P₂.graph.n + P₃.graph.n +
        P₁.graph.m + P₂.graph.m + P₃.graph.m +
        projDegSum G P₁ + projDegSum G P₂ + projDegSum G P₃ + 1 := by
  refine MeetsO.of_meets (layer3Prog_meets hp hcopyPi haddAll hcntAll hfin) ?_
  refine ⟨1150, fun ⟨⟨G, A, P₁, P₂, P₃, r⟩, _⟩ => ?_⟩
  have h1 := projOutDegSum_le_projDegSum G P₁
  have h2 := projOutDegSum_le_projDegSum G P₂
  have h3 := projOutDegSum_le_projDegSum G P₃
  dsimp only; omega

/-! ## Module -/

/-- Module containing the 3-layer procedures (`layer3CopyPi`, `layer3AddAllReps`, `layer3CountAll`,
`layer3FillAll`, `layer3Finish`, `layer3Prog`). Calls `"copy"` (from `arrayMod`),
`"writeRepProjHeader"`, and `layerHelpersMod`. -/
def layer3Mod : Module String := ⟨[
  ("layer3CopyPi",     fun idx => layer3CopyPi (idx "copy")),
  ("layer3AddAllReps", fun idx => layer3AddAllReps (idx "layerAddReps")),
  ("layer3CountAll",   fun idx => layer3CountAll (idx "layerCountOne")),
  ("layer3FillAll",    fun idx => layer3FillAll (idx "layerFillOne")),
  ("layer3Finish",     fun idx => layer3Finish (idx "layer3FillAll") (idx "clearRepMarks")
    (idx "writeRepProjHeader")),
  ("layer3Prog",       fun idx => layer3Prog (idx "layer3CopyPi") (idx "layer3AddAllReps")
    (idx "layer3CountAll") (idx "layer3Finish"))
]⟩

theorem layer3Mod_meetsO {w : ℕ} {p : Program} {idx : String → ℕ}
    (hp : layer3Mod.Placed p idx)
    (hcopy : Meets w p (idx "copy") ((copySpec w).withCost fun x _ => 17 * x.1.length + 10))
    (hhdr : Meets w p (idx "writeRepProjHeader") ((writeRepProjHeaderSpec w).withCost fun _ _ => 90))
    (hhlp : layerHelpersMod.Placed p idx) :
    MeetsO w p (idx "layer3Prog") (layer3Spec w) fun x _ =>
      let (G, _, P₁, P₂, P₃, _) := x
      P₁.graph.n + P₂.graph.n + P₃.graph.n +
        P₁.graph.m + P₂.graph.m + P₃.graph.m +
        projOutDegSum G P₁ + projOutDegSum G P₂ + projOutDegSum G P₃ + 1 := by
  obtain ⟨hadd, hclr, -, hcnt, -, -, hfill⟩ := layerHelpersMod_meets (w := w) hhlp
  have hcopyPi := layer3CopyPi_meets
    (hp.get (n := "layer3CopyPi") (b := fun idx => layer3CopyPi (idx "copy"))
      (by simp [layer3Mod])) hcopy
  have haddAll := layer3AddAllReps_meets
    (hp.get (n := "layer3AddAllReps") (b := fun idx => layer3AddAllReps (idx "layerAddReps"))
      (by simp [layer3Mod])) hadd
  have hcntAll := layer3CountAll_meets
    (hp.get (n := "layer3CountAll") (b := fun idx => layer3CountAll (idx "layerCountOne"))
      (by simp [layer3Mod])) hcnt
  have hfillAll := layer3FillAll_meets
    (hp.get (n := "layer3FillAll") (b := fun idx => layer3FillAll (idx "layerFillOne"))
      (by simp [layer3Mod])) hfill
  have hfin := layer3Finish_meets
    (hp.get (n := "layer3Finish")
      (b := fun idx => layer3Finish (idx "layer3FillAll") (idx "clearRepMarks")
        (idx "writeRepProjHeader"))
      (by simp [layer3Mod])) hfillAll hclr hhdr
  exact layer3Prog_meetsO
    (hp.get (n := "layer3Prog")
      (b := fun idx => layer3Prog (idx "layer3CopyPi") (idx "layer3AddAllReps")
        (idx "layer3CountAll") (idx "layer3Finish"))
      (by simp [layer3Mod])) hcopyPi haddAll hcntAll hfin

end NegSSSP.PathCover
