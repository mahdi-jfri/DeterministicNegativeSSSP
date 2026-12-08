module

public import NegSSSP.PathCover.Prog.LayerPass
public import WordRAM.Std.Array

/-!
# Definition 4.7 (`layeredProj`) on 2 layers on the word RAM

This file implements and verifies `layer2Prog`, which builds
`repProj h (layeredProj (G.induce A) [P₁, P₂])` in memory from `G` and two `RepProj`s `P₁, P₂`
in local time:
`O(|V(P₁)| + |V(P₂)| + |E(P₁)| + |E(P₂)| + projOutDegSum G P₁ + projOutDegSum G P₂ + 1)`
(and hence `O(∑_i (|V(P_i)| + |E(P_i)| + ∑_{u' ∈ V(P_i)} deg_G(π(u'))) + 1)`).

The implementation splits cleanly into three 4-call procedures:
* `layer2Setup`: copies `π₁`, `π₂` into `piOut` and populates `repOut` and `mark` via `layerAddReps`.
* `layer2Finish`: fills `(bOut, wtOut)` via `layerFillOne`, restores `mark` to zeros via
  `clearRepMarks`, and writes the 8-word header at `h`.
* `layer2Prog`: runs `layer2Setup`, two `layerCountOne` passes, and `layer2Finish`, returning
  `h + used` with `used ≤ layer2Space G P₁ P₂`.

All procedures are collected in `layer2Mod : Module String` with `layer2Mod_meetsO`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std NegSSSP.Graph NegSSSP.Wram

namespace NegSSSP.PathCover

/-! ## Pure memory-body split for `repProjAt` and 2-layer helpers -/

/-- The spatial (non-pure) part of `repProjAt hdr P raw`. -/
def repProjBody (hdr : ℕ) (P : RepProj) (raw : RepProjRaw) : Assn :=
  Assn.list hdr
    [P.graph.n, P.graph.m, raw.o, raw.b, raw.wt, raw.pi, raw.reps.length, raw.repPtr] *
  wadjNat raw.o raw.b raw.wt raw.G' *
  Assn.list raw.pi (projList P) *
  Assn.list raw.repPtr (repCells raw.reps)

theorem repProjAt_eq_pure_mul_body (hdr : ℕ) (P : RepProj) (raw : RepProjRaw) :
    repProjAt hdr P raw =
      ⌜SameGraph raw.G' P.graph ∧ IsRepPairs P raw.reps⌝ * repProjBody hdr P raw := by
  unfold repProjAt repProjBody
  ac_rfl

/-- Tank cells sufficient for `layer2Prog`. -/
def layer2Space (G : Graph) (P₁ P₂ : RepProj) : ℕ :=
  9 + 4 * (P₁.graph.n + P₂.graph.n) +
    2 * (P₁.graph.m + P₂.graph.m + projOutDegSum G P₁ + projOutDegSum G P₂)

/-- Output representative pair list built by `layer2Setup`. -/
def layer2Reps (P₁ : RepProj) (r₁ r₂ : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  appendNewReps 0 (fun _ => none) r₁ ++
    appendNewReps P₁.graph.n (addRepsFold 0 (fun _ => none) r₁) r₂

theorem isRepPairs_layer2Reps (G : Graph) {P₁ P₂ : RepProj} {r₁ r₂ : List (ℕ × ℕ)}
    (hr₁ : IsRepPairs P₁ r₁) (hr₂ : IsRepPairs P₂ r₂) :
    IsRepPairs (layeredProj G [P₁, P₂]) (layer2Reps P₁ r₁ r₂) := by
  have h1 := appendNewReps_nodup_and_mem (off := 0) (acc := fun _ => none) (prevReps := [])
    (by simp) (by intro v y; simp) hr₁
  simp only [List.nil_append] at h1
  have h2 := appendNewReps_nodup_and_mem (off := P₁.graph.n)
    (acc := addRepsFold 0 (fun _ => none) r₁) h1.1 h1.2 hr₂
  refine ⟨h2.1, fun v y => ?_⟩
  rw [layer2Reps, h2.2, layeredRep_two_eq P₁ P₂ r₁ r₂ hr₁ hr₂]
  rfl

theorem layer2Reps_length_le {G : Graph} {A : Finset ℕ} {P₁ P₂ : RepProj} {r₁ r₂ : List (ℕ × ℕ)}
    (hP₁ : P₁.IsValid (G.induce A)) (hP₂ : P₂.IsValid (G.induce A))
    (hr₁ : IsRepPairs P₁ r₁) (hr₂ : IsRepPairs P₂ r₂) :
    (layer2Reps P₁ r₁ r₂).length ≤ P₁.graph.n + P₂.graph.n := by
  unfold layer2Reps
  rw [List.length_append]
  have h1 : (appendNewReps 0 (fun _ => none) r₁).length ≤ P₁.graph.n :=
    le_trans (appendNewReps_length_le 0 (fun _ => none) r₁) (hr₁.length_le hP₁)
  have h2 : (appendNewReps P₁.graph.n (addRepsFold 0 (fun _ => none) r₁) r₂).length ≤ P₂.graph.n :=
    le_trans (appendNewReps_length_le P₁.graph.n (addRepsFold 0 (fun _ => none) r₁) r₂)
      (hr₂.length_le hP₂)
  omega

theorem projList_layeredProj_two (G : Graph) (P₁ P₂ : RepProj) :
    projList (layeredProj G [P₁, P₂]) = projList P₁ ++ projList P₂ := by
  rw [projList_layeredProj_cons, projList_layeredProj_cons, projList_layeredProj_nil, List.append_nil]

/-! ## `layer2Setup`: copying `π` and merging representatives -/

wram_def layer2Setup (copyP addRepP : ℕ) (hdr1, hdr2, mark, piOut, repOut) {
  n1 := mem[hdr1]
  pi1 := mem[hdr1 + 5]
  rLen1 := mem[hdr1 + 6]
  rPtr1 := mem[hdr1 + 7]
  n2 := mem[hdr2]
  pi2 := mem[hdr2 + 5]
  rLen2 := mem[hdr2 + 6]
  rPtr2 := mem[hdr2 + 7]
  tmp := copyP(pi1, piOut, n1)
  tmp := copyP(pi2, piOut + n1, n2)
  repLen := addRepP(rPtr1, rLen1, 0, mark, repOut, 0)
  repLen := addRepP(rPtr2, rLen2, n1, mark, repOut, repLen)
  return repLen
}

def layer2SetupSpec (w : ℕ) :
    Spec (Graph × Finset ℕ × RepProj × RepProj × RepProjRaw × RepProjRaw) where
  pre := fun (G, A, P₁, P₂, raw1, raw2) args =>
    ⨆ (hdr1 : ℕ) (hdr2 : ℕ) (mark : ℕ) (piOut : ℕ) (repOut : ℕ),
      ⌜args = [hdr1, hdr2, mark, piOut, repOut] ∧
        P₁.IsValid (G.induce A) ∧ P₂.IsValid (G.induce A) ∧
        SameGraph raw1.G' P₁.graph ∧ IsRepPairs P₁ raw1.reps ∧
        SameGraph raw2.G' P₂.graph ∧ IsRepPairs P₂ raw2.reps ∧
        piOut + (P₁.graph.n + P₂.graph.n) < 2 ^ w ∧
        repOut + 2 * (P₁.graph.n + P₂.graph.n) < 2 ^ w ∧
        P₁.graph.n + P₂.graph.n + 1 < 2 ^ w ∧ 8 < 2 ^ w⌝ *
        repProjBody hdr1 P₁ raw1 * repProjBody hdr2 P₂ raw2 *
        Assn.list mark (List.replicate G.n 0) *
        Assn.list piOut (List.replicate (P₁.graph.n + P₂.graph.n) 0) *
        Assn.list repOut (List.replicate (2 * (P₁.graph.n + P₂.graph.n)) 0)
  post := fun (G, _, P₁, P₂, raw1, raw2) args ret =>
    ⨆ (hdr1 : ℕ) (hdr2 : ℕ) (mark : ℕ) (piOut : ℕ) (repOut : ℕ),
      let outReps := layer2Reps P₁ raw1.reps raw2.reps
      ⌜args = [hdr1, hdr2, mark, piOut, repOut] ∧ ret = outReps.length⌝ *
        repProjBody hdr1 P₁ raw1 * repProjBody hdr2 P₂ raw2 *
        Assn.list mark (repMarkArr G.n (layeredRep [P₁, P₂])) *
        Assn.list piOut (projList (layeredProj G [P₁, P₂])) *
        Assn.list repOut (repCells outReps ++
          List.replicate (2 * (P₁.graph.n + P₂.graph.n - outReps.length)) 0)

attribute [local irreducible] repMarkArr repCells projList wadjNat in
theorem layer2Setup_meets {w : ℕ} {p : Program} {f copyP addRepP : ℕ}
    (hp : p.procs[f]? = some (layer2Setup copyP addRepP))
    (hcopy : Meets w p copyP ((copySpec w).withCost fun x _ => 17 * x.1.length + 10))
    (hadd : Meets w p addRepP ((layerAddRepsSpec w).withCost fun x _ =>
      80 * x.2.2.2.2.1.length + 25)) :
    Meets w p f ((layer2SetupSpec w).withCost fun x _ =>
      97 * (x.2.2.1.graph.n + x.2.2.2.1.graph.n) + 170) := by
  sep_enter ⟨G, A, P₁, P₂, raw1, raw2⟩ with hP₁ hP₂ hS1 hr1 hS2 hr2 hpiOut hrepOut hnTot hw8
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
  have hr1_le : raw1.reps.length ≤ P₁.graph.n := hr1.length_le hP₁
  have hr2_le : raw2.reps.length ≤ P₂.graph.n := hr2.length_le hP₂
  have hpi1_len : (projList P₁).length = P₁.graph.n := length_projList P₁
  have hpi2_len : (projList P₂).length = P₂.graph.n := length_projList P₂
  have hrc1_len : (repCells raw1.reps).length = 2 * raw1.reps.length := length_repCells raw1.reps
  have hrc2_len : (repCells raw2.reps).length = 2 * raw2.reps.length := length_repCells raw2.reps
  have hreps1_ok : ∀ q ∈ raw1.reps, q.1 < G.n ∧ 0 + q.2 + 1 < 2 ^ w := by
    intro ⟨v, r⟩ hmem
    have hrv := hP₁.2.2 v r ((hr1.2 v r).1 hmem)
    have hv := hP₁.2.1.1 r hrv.1
    rw [hrv.2] at hv
    exact ⟨hv, by omega⟩
  have hreps2_ok : ∀ q ∈ raw2.reps, q.1 < G.n ∧ P₁.graph.n + q.2 + 1 < 2 ^ w := by
    intro ⟨v, r⟩ hmem
    have hrv := hP₂.2.2 v r ((hr2.2 v r).1 hmem)
    have hv := hP₂.2.1.1 r hrv.1
    rw [hrv.2] at hv
    exact ⟨hv, by omega⟩
  have hacc1_ok : ∀ v y, addRepsFold 0 (fun _ => none) raw1.reps v = some y → y + 1 < 2 ^ w := by
    intro v y hy
    rw [addRepsFold_eq_merge hr1] at hy
    simp only [Option.map_eq_some_iff] at hy
    obtain ⟨r, hr, rfl⟩ := hy
    have hrv := (hP₁.2.2 v r hr).1
    omega
  sep_apply list_replicate_split piOut P₁.graph.n P₂.graph.n
  sep_apply (congrArg (Assn.list mark) (repMarkArr_none G.n).symm)
  sep_apply (show Assn.list repOut (List.replicate (2 * (P₁.graph.n + P₂.graph.n)) 0) =
    Assn.list repOut (repCells [] ++ List.replicate (2 * (P₁.graph.n + P₂.graph.n - [].length)) 0) by
    simp [repCells])
  sep_step -- n1
  sep_step -- pi1
  sep_step -- rLen1
  sep_step -- rPtr1
  sep_step -- n2
  sep_step -- pi2
  sep_step -- rLen2
  sep_step -- rPtr2
  dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at hn1 hpi1 hrLen1 hrPtr1 hn2 hpi2 hrLen2 hrPtr2
  subst hn1 hpi1 hrLen1 hrPtr1 hn2 hpi2 hrLen2 hrPtr2
  sep_step from (projList P₁, List.replicate P₁.graph.n 0)
  sep_step from (projList P₂, List.replicate P₂.graph.n 0)
  have hnd1 : (raw1.reps.map Prod.fst).Nodup := hr1.1
  have hnd2 : (raw2.reps.map Prod.fst).Nodup := hr2.1
  have hacc0_ok : ∀ (v y : ℕ), (fun _ => (none : Option ℕ)) v = some y → y + 1 < 2 ^ w := by
    intro _ _ h; simp at h
  sep_step from (G.n, 0, fun _ => none, ([] : List (ℕ × ℕ)), raw1.reps, P₁.graph.n + P₂.graph.n)
  have hout1_le : ([] ++ appendNewReps 0 (fun _ => none) raw1.reps).length ≤ P₁.graph.n := by
    simp only [List.nil_append]; exact le_trans (appendNewReps_length_le _ _ _) hr1_le
  sep_step from (G.n, P₁.graph.n, addRepsFold 0 (fun _ => none) raw1.reps,
    [] ++ appendNewReps 0 (fun _ => none) raw1.reps, raw2.reps, P₁.graph.n + P₂.graph.n)
  have hpi_merge : Assn.list piOut (projList P₁) * Assn.list (piOut + P₁.graph.n) (projList P₂) =
      Assn.list piOut (projList (layeredProj G [P₁, P₂])) := by
    rw [projList_layeredProj_two, Assn.list_append, hpi1_len]
  sep_apply hpi_merge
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
  have hrep_eq := layeredRep_two_eq P₁ P₂ raw1.reps raw2.reps hr1 hr2
  sep_apply (congrArg (fun f => Assn.list mark (repMarkArr G.n f)) hrep_eq)
  sep_run
  rw [hrepLen_1]; simp [layer2Reps]

/-! ## `layer2Finish`: filling edges, clearing marks, writing header -/

wram_def layer2Finish (fillP clrRepP hdrP : ℕ)
    (oG, bG, wtG, hdr1, hdr2, mark, h, repLen, mTot) {
  n1 := mem[hdr1]
  o1 := mem[hdr1 + 2]
  b1 := mem[hdr1 + 3]
  wt1 := mem[hdr1 + 4]
  pi1 := mem[hdr1 + 5]
  n2 := mem[hdr2]
  o2 := mem[hdr2 + 2]
  b2 := mem[hdr2 + 3]
  wt2 := mem[hdr2 + 4]
  pi2 := mem[hdr2 + 5]
  nTot := n1 + n2
  oOut := h + 8
  piOut := oOut + nTot + 1
  repOut := piOut + nTot
  bOut := repOut + nTot + nTot
  wtOut := bOut + mTot
  cur := fillP(oG, bG, wtG, o1, b1, wt1, pi1, mark, bOut, wtOut, n1, 0, 0)
  cur := fillP(oG, bG, wtG, o2, b2, wt2, pi2, mark, bOut, wtOut, n2, n1, cur)
  tmp := clrRepP(repOut, repLen, mark)
  tmp := hdrP(h, nTot, mTot, oOut, bOut, wtOut, piOut, repLen, repOut)
  return wtOut + mTot
}

def layer2FinishSpec (w : ℕ) :
    Spec (Graph × Finset ℕ × RepProj × RepProj × RepProjRaw × RepProjRaw) where
  pre := fun (G, A, P₁, P₂, raw1, raw2) args =>
    ⨆ (oG : ℕ) (bG : ℕ) (wtG : ℕ) (hdr1 : ℕ) (hdr2 : ℕ) (mark : ℕ) (h : ℕ),
      let G_built := layeredBuiltGraph G [(P₁, raw1.G'), (P₂, raw2.G')]
      let outReps := layer2Reps P₁ raw1.reps raw2.reps
      let nTot := P₁.graph.n + P₂.graph.n
      let oOut := h + 8
      let piOut := oOut + nTot + 1
      let repOut := piOut + nTot
      let bOut := repOut + 2 * nTot
      let wtOut := bOut + G_built.m
      ⌜args = [oG, bG, wtG, hdr1, hdr2, mark, h, outReps.length, G_built.m] ∧
        EdgesValid G ∧
        P₁.IsValid (G.induce A) ∧ P₂.IsValid (G.induce A) ∧
        P₁.ProjIn A ∧ P₂.ProjIn A ∧
        SameGraph raw1.G' P₁.graph ∧ IsRepPairs P₁ raw1.reps ∧
        SameGraph raw2.G' P₂.graph ∧ IsRepPairs P₂ raw2.reps ∧
        h + layer2Space G P₁ P₂ < 2 ^ w⌝ *
        wadjNat oG bG wtG G *
        repProjBody hdr1 P₁ raw1 * repProjBody hdr2 P₂ raw2 *
        Assn.list mark (repMarkArr G.n (layeredRep [P₁, P₂])) *
        Assn.list h (List.replicate 8 0) *
        Assn.list oOut (offsets G_built.n (outAdj G_built)) *
        Assn.list piOut (projList (layeredProj G [P₁, P₂])) *
        Assn.list repOut (repCells outReps) *
        Assn.list bOut (List.replicate G_built.m 0) *
        Assn.list wtOut (List.replicate G_built.m 0)
  post := fun (G, A, P₁, P₂, raw1, raw2) args ret =>
    ⨆ (oG : ℕ) (bG : ℕ) (wtG : ℕ) (hdr1 : ℕ) (hdr2 : ℕ) (mark : ℕ) (h : ℕ),
      let G_built := layeredBuiltGraph G [(P₁, raw1.G'), (P₂, raw2.G')]
      let outReps := layer2Reps P₁ raw1.reps raw2.reps
      let nTot := P₁.graph.n + P₂.graph.n
      ⌜args = [oG, bG, wtG, hdr1, hdr2, mark, h, outReps.length, G_built.m] ∧
        ret = h + (9 + 4 * nTot + 2 * G_built.m)⌝ *
        wadjNat oG bG wtG G *
        repProjBody hdr1 P₁ raw1 * repProjBody hdr2 P₂ raw2 *
        Assn.list mark (List.replicate G.n 0) *
        repProj h (layeredProj (G.induce A) [P₁, P₂])

attribute [local irreducible] repMarkArr repCells projList wadjNat offsets targets wTargetsNat
  outAdj start in
theorem layer2Finish_meets {w : ℕ} {p : Program} {f fillP clrRepP hdrP : ℕ}
    (hp : p.procs[f]? = some (layer2Finish fillP clrRepP hdrP))
    (hfill : Meets w p fillP ((layerFillOneSpec w).withCost fun x _ =>
      48 * x.2.2.2.1.m + 68 * projOutDegSum x.1 x.2.2.1 + 135 * x.2.2.1.graph.n + 35))
    (hclr : Meets w p clrRepP ((clearRepMarksSpec w).withCost fun x _ => 35 * x.2.2.length + 15))
    (hhdr : Meets w p hdrP ((writeRepProjHeaderSpec w).withCost fun _ _ => 90)) :
    Meets w p f ((layer2FinishSpec w).withCost fun x _ =>
      let (G, _, P₁, P₂, _, _) := x
      48 * (P₁.graph.m + P₂.graph.m) + 68 * (projOutDegSum G P₁ + projOutDegSum G P₂) +
        170 * (P₁.graph.n + P₂.graph.n) + 330) := by
  sep_enter ⟨G, A, P₁, P₂, raw1, raw2⟩ with hG hP₁ hP₂ hPr1 hPr2 hS1 hr1 hS2 hr2 hfit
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
  let Ls : List (RepProj × Graph) := [(P₁, raw1.G'), (P₂, raw2.G')]
  let G_built := layeredBuiltGraph G Ls
  let outReps := layer2Reps P₁ raw1.reps raw2.reps
  let nTot := P₁.graph.n + P₂.graph.n
  let oOut := h + 8
  let piOut := oOut + nTot + 1
  let repOut := piOut + nTot
  let bOut := repOut + 2 * nTot
  let wtOut := bOut + G_built.m
  have hEv1 : EdgesValid raw1.G' := hS1.edgesValid.2 (EdgesValid.of_isValid hP₁.1)
  have hEv2 : EdgesValid raw2.G' := hS2.edgesValid.2 (EdgesValid.of_isValid hP₂.1)
  have hn1_eq : raw1.G'.n = P₁.graph.n := hS1.1
  have hn2_eq : raw2.G'.n = P₂.graph.n := hS2.1
  have hS_all : ∀ q ∈ Ls, SameGraph q.2 q.1.graph := by
    intro q hq; simp only [Ls, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> assumption
  have hEv_all : ∀ q ∈ Ls, EdgesValid q.2 := by
    intro q hq; simp only [Ls, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> assumption
  have hV_all : ∀ q ∈ Ls, q.1.IsValid (G.induce A) := by
    intro q hq; simp only [Ls, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> assumption
  have hGb_ev : EdgesValid G_built := edgesValid_layeredBuiltGraph hV_all hS_all
  have hGb_same : SameGraph G_built (layeredProj G [P₁, P₂]).graph :=
    sameGraph_layeredBuiltGraph hS_all hEv_all
  have hGb_n : G_built.n = nTot := by simp [G_built, layeredBuiltGraph, Ls, layeredN, nTot]
  have hGb_m_le : G_built.m ≤ P₁.graph.m + P₂.graph.m + projOutDegSum G P₁ + projOutDegSum G P₂ := by
    have hm := m_layeredBuiltGraph_le (G := G) hS_all hEv_all
    simpa [G_built, Ls, Nat.add_assoc] using hm
  have houtReps_le : outReps.length ≤ nTot := layer2Reps_length_le hP₁ hP₂ hr1 hr2
  have hisRep : IsRepPairs (layeredProj G [P₁, P₂]) outReps := isRepPairs_layer2Reps G hr1 hr2
  have hGbn_fit : h + (9 + 4 * nTot + 2 * G_built.m) < 2 ^ w := by
    unfold layer2Space at hfit; dsimp only [nTot]; omega
  have hproj1 : ∀ u' < P₁.graph.n, P₁.proj u' < G.n := fun u' hu' => hP₁.2.1.1 u' hu'
  have hproj2 : ∀ u' < P₂.graph.n, P₂.proj u' < G.n := fun u' hu' => hP₂.2.1.1 u' hu'
  have hout1 : ∀ u' < P₁.graph.n, outEdges G_built (0 + u') =
      layerIntraOut raw1.G' 0 u' ++ layerInterOut G P₁ (layeredRep [P₁, P₂]) (0 + P₁.graph.n) u' := by
    intro u' hu'
    simpa [G_built, Ls, layerOffset] using
      outEdges_layeredBuiltGraph (G := G) (Ls := Ls) (i := 0) (u' := u') (by simp [Ls]) hu'
  have hout2 : ∀ u' < P₂.graph.n, outEdges G_built (P₁.graph.n + u') =
      layerIntraOut raw2.G' P₁.graph.n u' ++
        layerInterOut G P₂ (layeredRep [P₁, P₂]) (P₁.graph.n + P₂.graph.n) u' := by
    intro u' hu'
    simpa [G_built, Ls, layerOffset] using
      outEdges_layeredBuiltGraph (G := G) (Ls := Ls) (i := 1) (u' := u') (by simp [Ls]) hu'
  have hrep_lt : ∀ q ∈ outReps, q.1 < G.n := by
    intro ⟨v, y⟩ hmem
    have hrv := (hisRep.2 v y).1 hmem
    have hPs : ∀ P ∈ ([P₁, P₂] : List RepProj), P.IsValid (G.induce A) := by
      intro P hP; simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
      rcases hP with rfl | rfl <;> assumption
    obtain ⟨i, hi, x, hx, -, -⟩ := layeredRep_eq_some_iff.1 hrv
    have hvi := (hPs ([P₁, P₂])[i] (List.getElem_mem hi)).2.2 v x hx
    have hlt := (hPs ([P₁, P₂])[i] (List.getElem_mem hi)).2.1.1 x hvi.1
    rw [hvi.2] at hlt; exact hlt
  have hrep_cov : ∀ v y, layeredRep [P₁, P₂] v = some y → v ∈ outReps.map Prod.fst := by
    intro v y hrv
    exact List.mem_map.2 ⟨(v, y), (hisRep.2 v y).2 hrv, rfl⟩
  have hst0 : start (outAdj G_built) 0 = 0 := start_zero (outAdj G_built)
  sep_apply (show Assn.list (h + 8 + nTot + 1 + nTot + 2 * nTot) (List.replicate G_built.m 0) =
    Assn.list (h + 8 + nTot + 1 + nTot + 2 * nTot)
      ((targets G_built.n (outAdj G_built)).take (start (outAdj G_built) 0) ++
        List.replicate (G_built.m - start (outAdj G_built) 0) 0) by rw [hst0]; simp)
  sep_apply (show Assn.list (h + 8 + nTot + 1 + nTot + 2 * nTot + G_built.m)
      (List.replicate G_built.m 0) =
    Assn.list (h + 8 + nTot + 1 + nTot + 2 * nTot + G_built.m)
      ((wTargetsNat G_built).take (start (outAdj G_built) 0) ++
        List.replicate (G_built.m - start (outAdj G_built) 0) 0) by rw [hst0]; simp)
  sep_step -- n1
  sep_step -- o1
  sep_step -- b1
  sep_step -- wt1
  sep_step -- pi1
  sep_step -- n2
  sep_step -- o2
  sep_step -- b2
  sep_step -- wt2
  sep_step -- pi2
  dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at hn1 ho1 hb1 hwt1 hpi1 hn2 ho2 hb2 hwt2 hpi2
  subst hn1 ho1 hb1 hwt1 hpi1 hn2 ho2 hb2 hwt2 hpi2
  sep_step -- nTot
  sep_step -- oOut
  sep_step -- piOut
  sep_step -- repOut
  sep_step -- bOut
  sep_step -- wtOut
  have hbOut_eq : bOut_1 = bOut := by dsimp only [bOut, repOut, piOut, oOut, nTot]; omega
  have hwtOut_eq : wtOut_1 = wtOut := by
    dsimp only [wtOut, bOut, repOut, piOut, oOut, nTot, G_built, Ls]; omega
  sep_step from (G, G_built, P₁, raw1.G', layeredRep [P₁, P₂], 0)
  have h0n1 : 0 + P₁.graph.n = P₁.graph.n := Nat.zero_add _
  have hcur1 : cur = start (outAdj G_built) P₁.graph.n := by rw [hcur, h0n1]
  sep_apply (show Assn.list bOut
      ((targets G_built.n (outAdj G_built)).take (start (outAdj G_built) (0 + P₁.graph.n)) ++
        List.replicate (G_built.m - start (outAdj G_built) (0 + P₁.graph.n)) 0) =
    Assn.list bOut
      ((targets G_built.n (outAdj G_built)).take (start (outAdj G_built) P₁.graph.n) ++
        List.replicate (G_built.m - start (outAdj G_built) P₁.graph.n) 0) by rw [h0n1])
  sep_apply (show Assn.list wtOut
      ((wTargetsNat G_built).take (start (outAdj G_built) (0 + P₁.graph.n)) ++
        List.replicate (G_built.m - start (outAdj G_built) (0 + P₁.graph.n)) 0) =
    Assn.list wtOut
      ((wTargetsNat G_built).take (start (outAdj G_built) P₁.graph.n) ++
        List.replicate (G_built.m - start (outAdj G_built) P₁.graph.n) 0) by rw [h0n1])
  sep_step from (G, G_built, P₂, raw2.G', layeredRep [P₁, P₂], P₁.graph.n)
  sep_step from (G.n, layeredRep [P₁, P₂], outReps)
  sep_step from (nTot, G_built.m, oOut, bOut, wtOut, piOut, outReps.length, repOut)
  have hst_end : start (outAdj G_built) nTot = G_built.m := by
    rw [← hGb_n]; exact start_outAdj_n hGb_ev
  have ht_full : (targets G_built.n (outAdj G_built)).take (start (outAdj G_built) nTot) ++
      List.replicate (G_built.m - start (outAdj G_built) nTot) 0 =
      targets G_built.n (outAdj G_built) := by
    rw [hst_end, Nat.sub_self, List.replicate_zero, List.append_nil,
      ← length_targets_outAdj hGb_ev, List.take_length]
  have hw_full : (wTargetsNat G_built).take (start (outAdj G_built) nTot) ++
      List.replicate (G_built.m - start (outAdj G_built) nTot) 0 = wTargetsNat G_built := by
    rw [hst_end, Nat.sub_self, List.replicate_zero, List.append_nil,
      ← length_wTargetsNat_eq hGb_ev, List.take_length]
  have hind_eq : layeredProj (G.induce A) [P₁, P₂] = layeredProj G [P₁, P₂] := by
    apply layeredProj_induce_eq
    · intro P hP; simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
      rcases hP with rfl | rfl <;> assumption
    · intro P hP; simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
      rcases hP with rfl | rfl; exact hP₁.2.2; exact hP₂.2.2
  let rawOut : RepProjRaw :=
    ⟨G_built, oOut, bOut, wtOut, piOut, repOut, outReps⟩
  have hwadj_out : Assn.list oOut (offsets G_built.n (outAdj G_built)) *
      Assn.list bOut (targets G_built.n (outAdj G_built)) *
      Assn.list wtOut (wTargetsNat G_built) = wadjNat oOut bOut wtOut G_built := by
    unfold wadjNat Assn.adj; rfl
  sep_apply (congrArg (Assn.list bOut) ht_full)
  sep_apply (congrArg (Assn.list wtOut) hw_full)
  sep_apply hwadj_out
  have hrawOut_eq : Assn.list h [nTot, G_built.m, oOut, bOut, wtOut, piOut, outReps.length, repOut] *
      wadjNat oOut bOut wtOut G_built *
      Assn.list piOut (projList (layeredProj G [P₁, P₂])) *
      Assn.list repOut (repCells outReps) ≤
      repProj h (layeredProj (G.induce A) [P₁, P₂]) := by
    rw [hind_eq]
    refine le_trans ?_ (repProjAt_le_repProj h (layeredProj G [P₁, P₂]) rawOut)
    have hn_eq : (layeredProj G [P₁, P₂]).graph.n = nTot := by
      simp [layeredProj, layeredN, nTot]
    have hm_eq : (layeredProj G [P₁, P₂]).graph.m = G_built.m := hGb_same.m.symm
    unfold repProjAt
    rw [hn_eq, hm_eq]
    have hp : SameGraph G_built (layeredProj G [P₁, P₂]).graph ∧
        IsRepPairs (layeredProj G [P₁, P₂]) outReps := ⟨hGb_same, hisRep⟩
    exact (Assn.le_pure_mul hp le_rfl).trans (le_of_eq (by dsimp only [rawOut]; ac_rfl))
  sep_apply hrawOut_eq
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
  have hm1_eq : raw1.G'.m = P₁.graph.m := hS1.m
  have hm2_eq : raw2.G'.m = P₂.graph.m := hS2.m
  sep_run
  dsimp only [G_built, Ls] at *; omega

/-! ## `layer2Prog`: complete 2-layer `layeredProj` builder -/

/-- Build `layeredProj (G.induce A) [P₁, P₂]` with its 8-word header at `h`, returning `h + used`
with `used ≤ layer2Space G P₁ P₂`. -/
wram_def layer2Prog (setupP cntP finP : ℕ) (oG, bG, wtG, hdr1, hdr2, mark, h) {
  n1 := mem[hdr1]
  o1 := mem[hdr1 + 2]
  pi1 := mem[hdr1 + 5]
  n2 := mem[hdr2]
  o2 := mem[hdr2 + 2]
  pi2 := mem[hdr2 + 5]
  nTot := n1 + n2
  oOut := h + 8
  piOut := oOut + nTot + 1
  repOut := piOut + nTot
  repLen := setupP(hdr1, hdr2, mark, piOut, repOut)
  mTot := cntP(oG, bG, o1, pi1, mark, oOut, n1, 0, 0)
  mTot := cntP(oG, bG, o2, pi2, mark, oOut, n2, n1, mTot)
  hEnd := finP(oG, bG, wtG, hdr1, hdr2, mark, h, repLen, mTot)
  return hEnd
}

/-- Concrete-witness specification of `layer2Prog`. -/
def layer2RawSpec (w : ℕ) :
    Spec ((Graph × Finset ℕ × RepProj × RepProj × ℕ) × (RepProjRaw × RepProjRaw)) where
  pre := fun ((G, A, P₁, P₂, r), (raw1, raw2)) args =>
    ⨆ (oG : ℕ) (bG : ℕ) (wtG : ℕ) (hdr1 : ℕ) (hdr2 : ℕ) (mark : ℕ) (h : ℕ),
      ⌜args = [oG, bG, wtG, hdr1, hdr2, mark, h] ∧
        EdgesValid G ∧
        P₁.IsValid (G.induce A) ∧ P₂.IsValid (G.induce A) ∧
        P₁.ProjIn A ∧ P₂.ProjIn A ∧
        SameGraph raw1.G' P₁.graph ∧ IsRepPairs P₁ raw1.reps ∧
        SameGraph raw2.G' P₂.graph ∧ IsRepPairs P₂ raw2.reps ∧
        h + layer2Space G P₁ P₂ < 2 ^ w⌝ *
        wadjNat oG bG wtG G *
        repProjBody hdr1 P₁ raw1 * repProjBody hdr2 P₂ raw2 *
        Assn.list mark (List.replicate G.n 0) *
        Assn.tank h (layer2Space G P₁ P₂ + r)
  post := fun ((G, A, P₁, P₂, r), (raw1, raw2)) args v =>
    ⨆ (used : ℕ) (oG : ℕ) (bG : ℕ) (wtG : ℕ) (hdr1 : ℕ) (hdr2 : ℕ) (mark : ℕ) (h : ℕ),
      ⌜args = [oG, bG, wtG, hdr1, hdr2, mark, h] ∧
        SameGraph raw1.G' P₁.graph ∧ IsRepPairs P₁ raw1.reps ∧
        SameGraph raw2.G' P₂.graph ∧ IsRepPairs P₂ raw2.reps ∧
        used ≤ layer2Space G P₁ P₂ ∧ v = h + used⌝ *
        wadjNat oG bG wtG G *
        repProjBody hdr1 P₁ raw1 * repProjBody hdr2 P₂ raw2 *
        Assn.list mark (List.replicate G.n 0) *
        repProj h (layeredProj (G.induce A) [P₁, P₂]) *
        Assn.tank (h + used) (layer2Space G P₁ P₂ - used + r)

/-- Abstract specification of `layer2Prog`: builds `repProj h (layeredProj (G.induce A) [P₁, P₂])`
from `wadjNat oG bG wtG G`, `repProj hdr1 P₁`, `repProj hdr2 P₂`, and zeroed `mark`. -/
def layer2Spec (w : ℕ) : Spec (Graph × Finset ℕ × RepProj × RepProj × ℕ) where
  pre := fun (G, A, P₁, P₂, r) args =>
    ⨆ (oG : ℕ) (bG : ℕ) (wtG : ℕ) (hdr1 : ℕ) (hdr2 : ℕ) (mark : ℕ) (h : ℕ),
      ⌜args = [oG, bG, wtG, hdr1, hdr2, mark, h] ∧
        EdgesValid G ∧
        P₁.IsValid (G.induce A) ∧ P₂.IsValid (G.induce A) ∧
        P₁.ProjIn A ∧ P₂.ProjIn A ∧
        h + layer2Space G P₁ P₂ < 2 ^ w⌝ *
        wadjNat oG bG wtG G *
        repProj hdr1 P₁ * repProj hdr2 P₂ *
        Assn.list mark (List.replicate G.n 0) *
        Assn.tank h (layer2Space G P₁ P₂ + r)
  post := fun (G, A, P₁, P₂, r) args v =>
    ⨆ (used : ℕ) (oG : ℕ) (bG : ℕ) (wtG : ℕ) (hdr1 : ℕ) (hdr2 : ℕ) (mark : ℕ) (h : ℕ),
      ⌜args = [oG, bG, wtG, hdr1, hdr2, mark, h] ∧
        used ≤ layer2Space G P₁ P₂ ∧ v = h + used⌝ *
        wadjNat oG bG wtG G *
        repProj hdr1 P₁ * repProj hdr2 P₂ *
        Assn.list mark (List.replicate G.n 0) *
        repProj h (layeredProj (G.induce A) [P₁, P₂]) *
        Assn.tank (h + used) (layer2Space G P₁ P₂ - used + r)

attribute [local irreducible] repMarkArr repCells projList wadjNat offsets targets wTargetsNat
  outAdj start in
theorem layer2Prog_raw_meets {w : ℕ} {p : Program} {f setupP cntP finP : ℕ}
    (hp : p.procs[f]? = some (layer2Prog setupP cntP finP))
    (hsetup : Meets w p setupP ((layer2SetupSpec w).withCost fun x _ =>
      97 * (x.2.2.1.graph.n + x.2.2.2.1.graph.n) + 170))
    (hcnt : Meets w p cntP ((layerCountOneSpec w).withCost fun x _ =>
      45 * projOutDegSum x.1 x.2.2.1 + 95 * x.2.2.1.graph.n + 35))
    (hfin : Meets w p finP ((layer2FinishSpec w).withCost fun x _ =>
      let (G, _, P₁, P₂, _, _) := x
      48 * (P₁.graph.m + P₂.graph.m) + 68 * (projOutDegSum G P₁ + projOutDegSum G P₂) +
        170 * (P₁.graph.n + P₂.graph.n) + 330)) :
    Meets w p f ((layer2RawSpec w).withCost fun x _ =>
      let (G, _, P₁, P₂, _) := x.1
      48 * (P₁.graph.m + P₂.graph.m) + 113 * (projOutDegSum G P₁ + projOutDegSum G P₂) +
        362 * (P₁.graph.n + P₂.graph.n) + 680) := by
  sep_enter ⟨⟨G, A, P₁, P₂, r⟩, ⟨raw1, raw2⟩⟩ with hG hP₁ hP₂ hPr1 hPr2 hS1 hr1 hS2 hr2 hfit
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
  let Ls : List (RepProj × Graph) := [(P₁, raw1.G'), (P₂, raw2.G')]
  let G_built := layeredBuiltGraph G Ls
  let outReps := layer2Reps P₁ raw1.reps raw2.reps
  let nTot := P₁.graph.n + P₂.graph.n
  let oOut := h + 8
  let piOut := oOut + nTot + 1
  let repOut := piOut + nTot
  let bOut := repOut + 2 * nTot
  let wtOut := bOut + G_built.m
  have hEv1 : EdgesValid raw1.G' := hS1.edgesValid.2 (EdgesValid.of_isValid hP₁.1)
  have hEv2 : EdgesValid raw2.G' := hS2.edgesValid.2 (EdgesValid.of_isValid hP₂.1)
  have hn1_eq : raw1.G'.n = P₁.graph.n := hS1.1
  have hn2_eq : raw2.G'.n = P₂.graph.n := hS2.1
  have hS_all : ∀ q ∈ Ls, SameGraph q.2 q.1.graph := by
    intro q hq; simp only [Ls, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> assumption
  have hEv_all : ∀ q ∈ Ls, EdgesValid q.2 := by
    intro q hq; simp only [Ls, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> assumption
  have hV_all : ∀ q ∈ Ls, q.1.IsValid (G.induce A) := by
    intro q hq; simp only [Ls, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> assumption
  have hGb_ev : EdgesValid G_built := edgesValid_layeredBuiltGraph hV_all hS_all
  have hGb_n : G_built.n = nTot := by simp [G_built, layeredBuiltGraph, Ls, layeredN, nTot]
  have hGb_m_le : G_built.m ≤ P₁.graph.m + P₂.graph.m + projOutDegSum G P₁ + projOutDegSum G P₂ := by
    have hm := m_layeredBuiltGraph_le (G := G) hS_all hEv_all
    simpa [G_built, Ls, Nat.add_assoc] using hm
  have houtReps_le : outReps.length ≤ nTot := layer2Reps_length_le hP₁ hP₂ hr1 hr2
  let used := 9 + 4 * nTot + 2 * G_built.m
  have hused_le : used ≤ layer2Space G P₁ P₂ := by
    dsimp only [used, nTot, layer2Space]; omega
  sep_apply tank_take_le h used (layer2Space G P₁ P₂) r hused_le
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
  sep_step -- o1
  sep_step -- pi1
  sep_step -- n2
  sep_step -- o2
  sep_step -- pi2
  dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at hn1 ho1 hpi1 hn2 ho2 hpi2
  subst hn1 ho1 hpi1 hn2 ho2 hpi2
  sep_step -- nTot
  sep_step -- oOut
  sep_step -- piOut
  sep_step -- repOut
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
  sep_step from (G, A, P₁, P₂, raw1, raw2)
  sep_apply (show repProjBody hdr1 P₁ raw1 =
    Assn.list hdr1 [P₁.graph.n, P₁.graph.m, raw1.o, raw1.b, raw1.wt, raw1.pi,
        raw1.reps.length, raw1.repPtr] *
      (Assn.list raw1.o (offsets raw1.G'.n (outAdj raw1.G')) *
        Assn.list raw1.b (targets raw1.G'.n (outAdj raw1.G')) *
        Assn.list raw1.wt (wTargetsNat raw1.G')) *
      Assn.list raw1.pi (projList P₁) *
      Assn.list raw1.repPtr (repCells raw1.reps) by unfold repProjBody wadjNat Assn.adj; rfl)
  sep_apply (show repProjBody hdr2 P₂ raw2 =
    Assn.list hdr2 [P₂.graph.n, P₂.graph.m, raw2.o, raw2.b, raw2.wt, raw2.pi,
        raw2.reps.length, raw2.repPtr] *
      (Assn.list raw2.o (offsets raw2.G'.n (outAdj raw2.G')) *
        Assn.list raw2.b (targets raw2.G'.n (outAdj raw2.G')) *
        Assn.list raw2.wt (wTargetsNat raw2.G')) *
      Assn.list raw2.pi (projList P₂) *
      Assn.list raw2.repPtr (repCells raw2.reps) by unfold repProjBody wadjNat Assn.adj; rfl)
  sep_apply (show wadjNat oG bG wtG G =
    Assn.adj oG bG G.n (outAdj G) * Assn.list wtG (wTargetsNat G) by unfold wadjNat; rfl)
  have ho_init : List.replicate (nTot + 1) 0 =
      (offsets G_built.n (outAdj G_built)).take (0 + 1) ++
        List.replicate (G_built.n - 0) 0 := by
    have htake : (offsets G_built.n (outAdj G_built)).take 1 = [0] := by
      rw [show (1 : ℕ) = 0 + 1 from rfl, List.take_add_one, List.take_zero, List.nil_append,
        List.getElem?_eq_getElem (by rw [length_offsets_outAdj]; omega)]
      unfold offsets; simp [start_zero]
    rw [show nTot + 1 = 1 + nTot by omega, List.replicate_add, Nat.sub_zero, hGb_n]
    change [0] ++ List.replicate nTot 0 = (offsets G_built.n (outAdj G_built)).take 1 ++ List.replicate nTot 0
    rw [htake]
  sep_apply (congrArg (Assn.list (h + 8)) ho_init)
  have hproj1 : ∀ u' < P₁.graph.n, P₁.proj u' < G.n := fun u' hu' => hP₁.2.1.1 u' hu'
  have hproj2 : ∀ u' < P₂.graph.n, P₂.proj u' < G.n := fun u' hu' => hP₂.2.1.1 u' hu'
  have hout1 : ∀ u' < P₁.graph.n, outEdges G_built (0 + u') =
      layerIntraOut raw1.G' 0 u' ++ layerInterOut G P₁ (layeredRep [P₁, P₂]) (0 + P₁.graph.n) u' := by
    intro u' hu'
    simpa [G_built, Ls, layerOffset] using
      outEdges_layeredBuiltGraph (G := G) (Ls := Ls) (i := 0) (u' := u') (by simp [Ls]) hu'
  have hout2 : ∀ u' < P₂.graph.n, outEdges G_built (P₁.graph.n + u') =
      layerIntraOut raw2.G' P₁.graph.n u' ++
        layerInterOut G P₂ (layeredRep [P₁, P₂]) (P₁.graph.n + P₂.graph.n) u' := by
    intro u' hu'
    simpa [G_built, Ls, layerOffset] using
      outEdges_layeredBuiltGraph (G := G) (Ls := Ls) (i := 1) (u' := u') (by simp [Ls]) hu'
  have hst0 : start (outAdj G_built) 0 = 0 := start_zero (outAdj G_built)
  sep_step from (G, G_built, P₁, raw1.G', layeredRep [P₁, P₂], 0)
  have h0n1 : 0 + P₁.graph.n = P₁.graph.n := Nat.zero_add _
  have hmTot1 : mTot = start (outAdj G_built) P₁.graph.n := by rw [hmTot, h0n1]
  sep_apply (congrArg (fun k => Assn.list (h + 8)
      ((offsets G_built.n (outAdj G_built)).take (k + 1) ++
        List.replicate (G_built.n - k) 0)) h0n1)
  sep_step from (G, G_built, P₂, raw2.G', layeredRep [P₁, P₂], P₁.graph.n)
  have ho_full : (offsets G_built.n (outAdj G_built)).take (nTot + 1) ++
      List.replicate (G_built.n - nTot) 0 = offsets G_built.n (outAdj G_built) := by
    rw [hGb_n, Nat.sub_self, List.replicate_zero, List.append_nil,
      ← hGb_n, ← length_offsets_outAdj G_built, List.take_length]
  sep_apply (congrArg (Assn.list (h + 8)) ho_full)
  sep_apply (Assn.list_append (h + 8 + (nTot + 1) + nTot) (repCells outReps)
    (List.replicate (2 * (nTot - outReps.length)) 0))
  sep_apply (show Assn.adj oG bG G.n (outAdj G) * Assn.list wtG (wTargetsNat G) =
    wadjNat oG bG wtG G by unfold wadjNat; rfl)
  sep_apply (show Assn.list hdr1 [P₁.graph.n, P₁.graph.m, raw1.o, raw1.b, raw1.wt, raw1.pi,
        raw1.reps.length, raw1.repPtr] *
      (Assn.list raw1.o (offsets raw1.G'.n (outAdj raw1.G')) *
        Assn.list raw1.b (targets raw1.G'.n (outAdj raw1.G')) *
        Assn.list raw1.wt (wTargetsNat raw1.G')) *
      Assn.list raw1.pi (projList P₁) *
      Assn.list raw1.repPtr (repCells raw1.reps) = repProjBody hdr1 P₁ raw1 by
      unfold repProjBody wadjNat Assn.adj; rfl)
  sep_apply (show Assn.list hdr2 [P₂.graph.n, P₂.graph.m, raw2.o, raw2.b, raw2.wt, raw2.pi,
        raw2.reps.length, raw2.repPtr] *
      (Assn.list raw2.o (offsets raw2.G'.n (outAdj raw2.G')) *
        Assn.list raw2.b (targets raw2.G'.n (outAdj raw2.G')) *
        Assn.list raw2.wt (wTargetsNat raw2.G')) *
      Assn.list raw2.pi (projList P₂) *
      Assn.list raw2.repPtr (repCells raw2.reps) = repProjBody hdr2 P₂ raw2 by
      unfold repProjBody wadjNat Assn.adj; rfl)
  have hm_end : start (outAdj G_built) nTot = G_built.m := by
    rw [← hGb_n]; exact start_outAdj_n hGb_ev
  sep_apply (congrArg (fun a => Assn.list a (projList (layeredProj G [P₁, P₂])))
    (show h + 8 + (nTot + 1) = h + 8 + nTot + 1 by omega))
  sep_apply (congrArg (fun a => Assn.list a (repCells outReps))
    (show h + 8 + (nTot + 1) + nTot = h + 8 + nTot + 1 + nTot by omega))
  sep_apply (congrArg (fun a => Assn.list a (List.replicate G_built.m 0))
    (show h + 8 + (nTot + 1) + nTot + 2 * nTot = h + 8 + nTot + 1 + nTot + 2 * nTot by omega))
  sep_apply (congrArg (fun a => Assn.list a (List.replicate G_built.m 0))
    (show h + 8 + (nTot + 1) + nTot + 2 * nTot + G_built.m =
      h + 8 + nTot + 1 + nTot + 2 * nTot + G_built.m by omega))
  sep_step from (G, A, P₁, P₂, raw1, raw2)
  sep_step

/-- Lift `layer2Prog_raw_meets` to the abstract `repProj` specification `layer2Spec`. -/
theorem layer2Prog_meets {w : ℕ} {p : Program} {f setupP cntP finP : ℕ}
    (hp : p.procs[f]? = some (layer2Prog setupP cntP finP))
    (hsetup : Meets w p setupP ((layer2SetupSpec w).withCost fun x _ =>
      97 * (x.2.2.1.graph.n + x.2.2.2.1.graph.n) + 170))
    (hcnt : Meets w p cntP ((layerCountOneSpec w).withCost fun x _ =>
      45 * projOutDegSum x.1 x.2.2.1 + 95 * x.2.2.1.graph.n + 35))
    (hfin : Meets w p finP ((layer2FinishSpec w).withCost fun x _ =>
      let (G, _, P₁, P₂, _, _) := x
      48 * (P₁.graph.m + P₂.graph.m) + 68 * (projOutDegSum G P₁ + projOutDegSum G P₂) +
        170 * (P₁.graph.n + P₂.graph.n) + 330)) :
    Meets w p f ((layer2Spec w).withCost fun x _ =>
      let (G, _, P₁, P₂, _) := x
      48 * (P₁.graph.m + P₂.graph.m) + 113 * (projOutDegSum G P₁ + projOutDegSum G P₂) +
        362 * (P₁.graph.n + P₂.graph.n) + 680) := by
  refine meets_of_exists_witness
    (S₁ := (layer2RawSpec w).withCost fun x _ =>
      let (G, _, P₁, P₂, _) := x.1
      48 * (P₁.graph.m + P₂.graph.m) + 113 * (projOutDegSum G P₁ + projOutDegSum G P₂) +
        362 * (P₁.graph.n + P₂.graph.n) + 680)
    ?_ ?_ (layer2Prog_raw_meets hp hsetup hcnt hfin)
  · rintro ⟨G, A, P₁, P₂, r⟩ args
    simp only [Spec.withCost, layer2Spec, layer2RawSpec]
    rw [Assn.iSup_mul]; refine Assn.iSup_le_iff'.2 fun oG => ?_
    rw [Assn.iSup_mul]; refine Assn.iSup_le_iff'.2 fun bG => ?_
    rw [Assn.iSup_mul]; refine Assn.iSup_le_iff'.2 fun wtG => ?_
    rw [Assn.iSup_mul]; refine Assn.iSup_le_iff'.2 fun hdr1 => ?_
    rw [Assn.iSup_mul]; refine Assn.iSup_le_iff'.2 fun hdr2 => ?_
    rw [Assn.iSup_mul]; refine Assn.iSup_le_iff'.2 fun mark => ?_
    rw [Assn.iSup_mul]; refine Assn.iSup_le_iff'.2 fun h => ?_
    simp only [repProj]
    have hdist : ∀ (P : Assn) (Q₁ Q₂ : RepProjRaw → Assn) (R : Assn),
        P * (⨆ x, Q₁ x) * (⨆ y, Q₂ y) * R =
          ⨆ xy : RepProjRaw × RepProjRaw, P * Q₁ xy.1 * Q₂ xy.2 * R := by
      intro P Q₁ Q₂ R
      simp_rw [Assn.mul_iSup, Assn.iSup_mul]
      apply le_antisymm
      · refine Assn.iSup_le_iff'.2 fun y => Assn.iSup_le_iff'.2 fun x =>
          Assn.le_iSup_of (x, y) le_rfl
      · refine Assn.iSup_le_iff'.2 fun ⟨x, y⟩ =>
          Assn.le_iSup_of y (Assn.le_iSup_of x le_rfl)
    let cA : Assn := $ (↑(48 * (P₁.graph.m + P₂.graph.m) +
      113 * (projOutDegSum G P₁ + projOutDegSum G P₂) +
      362 * (P₁.graph.n + P₂.graph.n) + 680) : ℤ)
    let p0 : Prop := args = [oG, bG, wtG, hdr1, hdr2, mark, h] ∧
      EdgesValid G ∧
      P₁.IsValid (G.induce A) ∧ P₂.IsValid (G.induce A) ∧
      P₁.ProjIn A ∧ P₂.ProjIn A ∧
      h + layer2Space G P₁ P₂ < 2 ^ w
    change (⌜p0⌝ * wadjNat oG bG wtG G * (⨆ raw1, repProjAt hdr1 P₁ raw1) *
        (⨆ raw2, repProjAt hdr2 P₂ raw2) * Assn.list mark (List.replicate G.n 0) *
        Assn.tank h (layer2Space G P₁ P₂ + r)) * cA ≤ _
    have hre : (⌜p0⌝ * wadjNat oG bG wtG G * (⨆ raw1, repProjAt hdr1 P₁ raw1) *
          (⨆ raw2, repProjAt hdr2 P₂ raw2) * Assn.list mark (List.replicate G.n 0) *
          Assn.tank h (layer2Space G P₁ P₂ + r)) * cA =
        (⌜p0⌝ * wadjNat oG bG wtG G) * (⨆ raw1, repProjAt hdr1 P₁ raw1) *
          (⨆ raw2, repProjAt hdr2 P₂ raw2) *
          (Assn.list mark (List.replicate G.n 0) * Assn.tank h (layer2Space G P₁ P₂ + r) * cA) := by
      ac_rfl
    rw [hre, hdist]
    refine le_trans (Assn.iSup_le_iff'.2 fun xy => Assn.le_iSup_of xy ?_) (Assn.le_mul_gc _)
    rw [repProjAt_eq_pure_mul_body, repProjAt_eq_pure_mul_body]
    have hpull : (⌜p0⌝ * wadjNat oG bG wtG G) *
        (⌜SameGraph xy.1.G' P₁.graph ∧ IsRepPairs P₁ xy.1.reps⌝ * repProjBody hdr1 P₁ xy.1) *
        (⌜SameGraph xy.2.G' P₂.graph ∧ IsRepPairs P₂ xy.2.reps⌝ * repProjBody hdr2 P₂ xy.2) *
        (Assn.list mark (List.replicate G.n 0) * Assn.tank h (layer2Space G P₁ P₂ + r) * cA) =
        ⌜p0⌝ * (⌜SameGraph xy.1.G' P₁.graph ∧ IsRepPairs P₁ xy.1.reps⌝ *
        (⌜SameGraph xy.2.G' P₂.graph ∧ IsRepPairs P₂ xy.2.reps⌝ *
        (wadjNat oG bG wtG G * repProjBody hdr1 P₁ xy.1 * repProjBody hdr2 P₂ xy.2 *
          Assn.list mark (List.replicate G.n 0) * Assn.tank h (layer2Space G P₁ P₂ + r) * cA))) := by
      ac_rfl
    rw [hpull]
    refine Assn.pure_mul_le.2 fun h0 => Assn.pure_mul_le.2 fun h1 => Assn.pure_mul_le.2 fun h2 => ?_
    have hall : args = [oG, bG, wtG, hdr1, hdr2, mark, h] ∧
        EdgesValid G ∧
        P₁.IsValid (G.induce A) ∧ P₂.IsValid (G.induce A) ∧
        P₁.ProjIn A ∧ P₂.ProjIn A ∧
        SameGraph xy.1.G' P₁.graph ∧ IsRepPairs P₁ xy.1.reps ∧
        SameGraph xy.2.G' P₂.graph ∧ IsRepPairs P₂ xy.2.reps ∧
        h + layer2Space G P₁ P₂ < 2 ^ w :=
      ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, h0.2.2.2.2.1, h0.2.2.2.2.2.1,
        h1.1, h1.2, h2.1, h2.2, h0.2.2.2.2.2.2⟩
    refine Assn.mul_le_mul_of_le
      (Assn.le_iSup_of oG (Assn.le_iSup_of bG (Assn.le_iSup_of wtG
        (Assn.le_iSup_of hdr1 (Assn.le_iSup_of hdr2 (Assn.le_iSup_of mark
          (Assn.le_iSup_of h ?_))))))) le_rfl
    have hbody : wadjNat oG bG wtG G * repProjBody hdr1 P₁ xy.1 * repProjBody hdr2 P₂ xy.2 *
        Assn.list mark (List.replicate G.n 0) * Assn.tank h (layer2Space G P₁ P₂ + r) ≤
        ⌜args = [oG, bG, wtG, hdr1, hdr2, mark, h] ∧
          EdgesValid G ∧
          P₁.IsValid (G.induce A) ∧ P₂.IsValid (G.induce A) ∧
          P₁.ProjIn A ∧ P₂.ProjIn A ∧
          SameGraph xy.1.G' P₁.graph ∧ IsRepPairs P₁ xy.1.reps ∧
          SameGraph xy.2.G' P₂.graph ∧ IsRepPairs P₂ xy.2.reps ∧
          h + layer2Space G P₁ P₂ < 2 ^ w⌝ *
          wadjNat oG bG wtG G * repProjBody hdr1 P₁ xy.1 * repProjBody hdr2 P₂ xy.2 *
          Assn.list mark (List.replicate G.n 0) * Assn.tank h (layer2Space G P₁ P₂ + r) := by
      exact (Assn.le_pure_mul hall le_rfl).trans (le_of_eq (by ac_rfl))
    exact hbody
  · rintro ⟨G, A, P₁, P₂, r⟩ ⟨raw1, raw2⟩ args v
    simp only [Spec.withCost, layer2Spec, layer2RawSpec]
    refine Assn.iSup_le_iff'.2 fun used => Assn.iSup_le_iff'.2 fun oG =>
      Assn.iSup_le_iff'.2 fun bG => Assn.iSup_le_iff'.2 fun wtG =>
      Assn.iSup_le_iff'.2 fun hdr1 => Assn.iSup_le_iff'.2 fun hdr2 =>
      Assn.iSup_le_iff'.2 fun mark => Assn.iSup_le_iff'.2 fun h => ?_
    simp only [mul_assoc]
    refine Assn.pure_mul_le.2 fun hp => ?_
    rcases hp with ⟨hargs, hS1, hr1, hS2, hr2, hused, hv⟩
    refine le_trans (Assn.le_iSup_of used (Assn.le_iSup_of oG (Assn.le_iSup_of bG
      (Assn.le_iSup_of wtG (Assn.le_iSup_of hdr1 (Assn.le_iSup_of hdr2
        (Assn.le_iSup_of mark (Assn.le_iSup_of h ?_)))))))) (Assn.le_mul_gc _)
    have h1 : repProjBody hdr1 P₁ raw1 ≤ repProj hdr1 P₁ := by
      refine le_trans ?_ (repProjAt_le_repProj hdr1 P₁ raw1)
      rw [repProjAt_eq_pure_mul_body]
      exact Assn.le_pure_mul ⟨hS1, hr1⟩ le_rfl
    have h2 : repProjBody hdr2 P₂ raw2 ≤ repProj hdr2 P₂ := by
      refine le_trans ?_ (repProjAt_le_repProj hdr2 P₂ raw2)
      rw [repProjAt_eq_pure_mul_body]
      exact Assn.le_pure_mul ⟨hS2, hr2⟩ le_rfl
    have hp_post : args = [oG, bG, wtG, hdr1, hdr2, mark, h] ∧
        used ≤ layer2Space G P₁ P₂ ∧ v = h + used := ⟨hargs, hused, hv⟩
    refine le_trans ?_ (Assn.le_pure_mul hp_post le_rfl)
    exact Assn.mul_le_mul_of_le le_rfl (Assn.mul_le_mul_of_le h1 (Assn.mul_le_mul_of_le h2 le_rfl))

theorem layer2Prog_meetsO {w : ℕ} {p : Program} {f setupP cntP finP : ℕ}
    (hp : p.procs[f]? = some (layer2Prog setupP cntP finP))
    (hsetup : Meets w p setupP ((layer2SetupSpec w).withCost fun x _ =>
      97 * (x.2.2.1.graph.n + x.2.2.2.1.graph.n) + 170))
    (hcnt : Meets w p cntP ((layerCountOneSpec w).withCost fun x _ =>
      45 * projOutDegSum x.1 x.2.2.1 + 95 * x.2.2.1.graph.n + 35))
    (hfin : Meets w p finP ((layer2FinishSpec w).withCost fun x _ =>
      let (G, _, P₁, P₂, _, _) := x
      48 * (P₁.graph.m + P₂.graph.m) + 68 * (projOutDegSum G P₁ + projOutDegSum G P₂) +
        170 * (P₁.graph.n + P₂.graph.n) + 330)) :
    MeetsO w p f (layer2Spec w) fun x _ =>
      let (G, _, P₁, P₂, _) := x
      P₁.graph.n + P₂.graph.n + P₁.graph.m + P₂.graph.m +
        projOutDegSum G P₁ + projOutDegSum G P₂ + 1 :=
  MeetsO.of_meets (layer2Prog_meets hp hsetup hcnt hfin) (by wram_dominated)

/-- Degree-sum form of `layer2Prog_meetsO`, matching `O(∑_i (|V(P_i)| + |E(P_i)| + ∑ deg_G(π(u'))) + 1)`. -/
theorem layer2Prog_meetsO_deg {w : ℕ} {p : Program} {f setupP cntP finP : ℕ}
    (hp : p.procs[f]? = some (layer2Prog setupP cntP finP))
    (hsetup : Meets w p setupP ((layer2SetupSpec w).withCost fun x _ =>
      97 * (x.2.2.1.graph.n + x.2.2.2.1.graph.n) + 170))
    (hcnt : Meets w p cntP ((layerCountOneSpec w).withCost fun x _ =>
      45 * projOutDegSum x.1 x.2.2.1 + 95 * x.2.2.1.graph.n + 35))
    (hfin : Meets w p finP ((layer2FinishSpec w).withCost fun x _ =>
      let (G, _, P₁, P₂, _, _) := x
      48 * (P₁.graph.m + P₂.graph.m) + 68 * (projOutDegSum G P₁ + projOutDegSum G P₂) +
        170 * (P₁.graph.n + P₂.graph.n) + 330)) :
    MeetsO w p f (layer2Spec w) fun x _ =>
      let (G, _, P₁, P₂, _) := x
      P₁.graph.n + P₂.graph.n + P₁.graph.m + P₂.graph.m +
        projDegSum G P₁ + projDegSum G P₂ + 1 := by
  refine MeetsO.of_meets (layer2Prog_meets hp hsetup hcnt hfin) ?_
  refine ⟨680, fun ⟨⟨G, A, P₁, P₂, r⟩, _⟩ => ?_⟩
  have h1 := projOutDegSum_le_projDegSum G P₁
  have h2 := projOutDegSum_le_projDegSum G P₂
  dsimp only; omega

/-! ## Module -/

/-- Module containing `layer2Setup`, `layer2Finish`, and `layer2Prog`. Calls `"copy"` (from
`arrayMod`), `"writeRepProjHeader"`, and `"layerAddReps"`, `"clearRepMarks"`, `"layerCountOne"`,
`"layerFillOne"` (from `layerHelpersMod`). -/
def layer2Mod : Module String := ⟨[
  ("layer2Setup",  fun idx => layer2Setup (idx "copy") (idx "layerAddReps")),
  ("layer2Finish", fun idx => layer2Finish (idx "layerFillOne") (idx "clearRepMarks")
    (idx "writeRepProjHeader")),
  ("layer2Prog",   fun idx => layer2Prog (idx "layer2Setup") (idx "layerCountOne")
    (idx "layer2Finish"))
]⟩

theorem layer2Mod_meetsO {w : ℕ} {p : Program} {idx : String → ℕ}
    (hp : layer2Mod.Placed p idx)
    (hcopy : Meets w p (idx "copy") ((copySpec w).withCost fun x _ => 17 * x.1.length + 10))
    (hhdr : Meets w p (idx "writeRepProjHeader") ((writeRepProjHeaderSpec w).withCost fun _ _ => 90))
    (hhlp : layerHelpersMod.Placed p idx) :
    MeetsO w p (idx "layer2Prog") (layer2Spec w) fun x _ =>
      let (G, _, P₁, P₂, _) := x
      P₁.graph.n + P₂.graph.n + P₁.graph.m + P₂.graph.m +
        projOutDegSum G P₁ + projOutDegSum G P₂ + 1 := by
  obtain ⟨hadd, hclr, -, hcnt, -, -, hfill⟩ := layerHelpersMod_meets (w := w) hhlp
  have hsetup := layer2Setup_meets
    (hp.get (n := "layer2Setup")
      (b := fun idx => layer2Setup (idx "copy") (idx "layerAddReps"))
      (by simp [layer2Mod])) hcopy hadd
  have hfin := layer2Finish_meets
    (hp.get (n := "layer2Finish")
      (b := fun idx => layer2Finish (idx "layerFillOne") (idx "clearRepMarks")
        (idx "writeRepProjHeader"))
      (by simp [layer2Mod])) hfill hclr hhdr
  exact layer2Prog_meetsO
    (hp.get (n := "layer2Prog")
      (b := fun idx => layer2Prog (idx "layer2Setup") (idx "layerCountOne") (idx "layer2Finish"))
      (by simp [layer2Mod])) hsetup hcnt hfin

end NegSSSP.PathCover
