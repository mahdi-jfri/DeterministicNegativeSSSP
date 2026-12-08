module

public import NegSSSP.PathCover.Prog.Layer2

/-!
# Three-layer helper procedures for `layeredProj` (Definition 4.7)

This file provides the four 3-call pass wrappers shared by `Layer3.lean`:

* `layer3CopyPi`: copies `π₁`, `π₂`, `π₃` into `piOut` in `O(n₁ + n₂ + n₃ + 1)`.
* `layer3AddAllReps`: merges the representative lists of `P₁`, `P₂`, `P₃` into `mark` and `repOut`
  in `O(n₁ + n₂ + n₃ + 1)`.
* `layer3CountAll`: computes `offsets` of `layeredBuiltGraph G [(P₁, G₁), (P₂, G₂), (P₃, G₃)]` in
  `O(∑_i (n_i + projOutDegSum G P_i) + 1)`.
* `layer3FillAll`: fills `targets` and `wTargetsNat` of `layeredBuiltGraph` in
  `O(∑_i (n_i + m_i + projOutDegSum G P_i) + 1)`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std NegSSSP.Graph NegSSSP.Wram

namespace NegSSSP.PathCover

/-! ## Pure 3-layer helpers and space bound -/

/-- Tank cells sufficient for `layer3Prog`. -/
def layer3Space (G : Graph) (P₁ P₂ P₃ : RepProj) : ℕ :=
  9 + 4 * (P₁.graph.n + P₂.graph.n + P₃.graph.n) +
    2 * (P₁.graph.m + P₂.graph.m + P₃.graph.m +
      projOutDegSum G P₁ + projOutDegSum G P₂ + projOutDegSum G P₃)

/-- Output representative pair list built by `layer3AddAllReps`. -/
def layer3Reps (P₁ P₂ : RepProj) (r₁ r₂ r₃ : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  let acc1 := addRepsFold 0 (fun _ => none) r₁
  let acc2 := addRepsFold P₁.graph.n acc1 r₂
  appendNewReps 0 (fun _ => none) r₁ ++
    appendNewReps P₁.graph.n acc1 r₂ ++
    appendNewReps (P₁.graph.n + P₂.graph.n) acc2 r₃

theorem isRepPairs_layer3Reps (G : Graph) {P₁ P₂ P₃ : RepProj} {r₁ r₂ r₃ : List (ℕ × ℕ)}
    (hr₁ : IsRepPairs P₁ r₁) (hr₂ : IsRepPairs P₂ r₂) (hr₃ : IsRepPairs P₃ r₃) :
    IsRepPairs (layeredProj G [P₁, P₂, P₃]) (layer3Reps P₁ P₂ r₁ r₂ r₃) := by
  have h1 := appendNewReps_nodup_and_mem (off := 0) (acc := fun _ => none) (prevReps := [])
    (by simp) (by intro v y; simp) hr₁
  simp only [List.nil_append] at h1
  have h2 := appendNewReps_nodup_and_mem (off := P₁.graph.n)
    (acc := addRepsFold 0 (fun _ => none) r₁) h1.1 h1.2 hr₂
  have h3 := appendNewReps_nodup_and_mem (off := P₁.graph.n + P₂.graph.n)
    (acc := addRepsFold P₁.graph.n (addRepsFold 0 (fun _ => none) r₁) r₂) h2.1 h2.2 hr₃
  refine ⟨h3.1, fun v y => ?_⟩
  rw [layer3Reps, h3.2, layeredRep_three_eq P₁ P₂ P₃ r₁ r₂ r₃ hr₁ hr₂ hr₃]
  rfl

theorem layer3Reps_length_le {G : Graph} {A : Finset ℕ} {P₁ P₂ P₃ : RepProj}
    {r₁ r₂ r₃ : List (ℕ × ℕ)}
    (hP₁ : P₁.IsValid (G.induce A)) (hP₂ : P₂.IsValid (G.induce A))
    (hP₃ : P₃.IsValid (G.induce A))
    (hr₁ : IsRepPairs P₁ r₁) (hr₂ : IsRepPairs P₂ r₂) (hr₃ : IsRepPairs P₃ r₃) :
    (layer3Reps P₁ P₂ r₁ r₂ r₃).length ≤ P₁.graph.n + P₂.graph.n + P₃.graph.n := by
  unfold layer3Reps
  rw [List.length_append, List.length_append]
  have h1 : (appendNewReps 0 (fun _ => none) r₁).length ≤ P₁.graph.n :=
    le_trans (appendNewReps_length_le 0 (fun _ => none) r₁) (hr₁.length_le hP₁)
  have h2 : (appendNewReps P₁.graph.n (addRepsFold 0 (fun _ => none) r₁) r₂).length ≤ P₂.graph.n :=
    le_trans (appendNewReps_length_le P₁.graph.n (addRepsFold 0 (fun _ => none) r₁) r₂)
      (hr₂.length_le hP₂)
  have h3 : (appendNewReps (P₁.graph.n + P₂.graph.n)
      (addRepsFold P₁.graph.n (addRepsFold 0 (fun _ => none) r₁) r₂) r₃).length ≤ P₃.graph.n :=
    le_trans (appendNewReps_length_le _ _ r₃) (hr₃.length_le hP₃)
  omega

theorem projList_layeredProj_three (G : Graph) (P₁ P₂ P₃ : RepProj) :
    projList (layeredProj G [P₁, P₂, P₃]) = projList P₁ ++ projList P₂ ++ projList P₃ := by
  rw [projList_layeredProj_cons, projList_layeredProj_cons, projList_layeredProj_cons,
    projList_layeredProj_nil, List.append_nil, List.append_assoc]

/-! ## `layer3CopyPi`: copy `π₁`, `π₂`, `π₃` into `piOut` -/

wram_def layer3CopyPi (copyP : ℕ) (hdr1, hdr2, hdr3, piOut) {
  n1 := mem[hdr1]
  pi1 := mem[hdr1 + 5]
  n2 := mem[hdr2]
  pi2 := mem[hdr2 + 5]
  n3 := mem[hdr3]
  pi3 := mem[hdr3 + 5]
  tmp := copyP(pi1, piOut, n1)
  tmp := copyP(pi2, piOut + n1, n2)
  tmp := copyP(pi3, piOut + n1 + n2, n3)
  return 0
}

def layer3CopyPiSpec (w : ℕ) :
    Spec (Graph × RepProj × RepProj × RepProj × RepProjRaw × RepProjRaw × RepProjRaw) where
  pre := fun (_, P₁, P₂, P₃, raw1, raw2, raw3) args =>
    ⨆ (hdr1 : ℕ) (hdr2 : ℕ) (hdr3 : ℕ) (piOut : ℕ),
      ⌜args = [hdr1, hdr2, hdr3, piOut] ∧
        piOut + (P₁.graph.n + P₂.graph.n + P₃.graph.n) < 2 ^ w ∧ 8 < 2 ^ w⌝ *
        repProjBody hdr1 P₁ raw1 * repProjBody hdr2 P₂ raw2 * repProjBody hdr3 P₃ raw3 *
        Assn.list piOut (List.replicate (P₁.graph.n + P₂.graph.n + P₃.graph.n) 0)
  post := fun (G, P₁, P₂, P₃, raw1, raw2, raw3) args ret =>
    ⨆ (hdr1 : ℕ) (hdr2 : ℕ) (hdr3 : ℕ) (piOut : ℕ),
      ⌜args = [hdr1, hdr2, hdr3, piOut] ∧ ret = 0⌝ *
        repProjBody hdr1 P₁ raw1 * repProjBody hdr2 P₂ raw2 * repProjBody hdr3 P₃ raw3 *
        Assn.list piOut (projList (layeredProj G [P₁, P₂, P₃]))

attribute [local irreducible] repCells projList wadjNat in
theorem layer3CopyPi_meets {w : ℕ} {p : Program} {f copyP : ℕ}
    (hp : p.procs[f]? = some (layer3CopyPi copyP))
    (hcopy : Meets w p copyP ((copySpec w).withCost fun x _ => 17 * x.1.length + 10)) :
    Meets w p f ((layer3CopyPiSpec w).withCost fun x _ =>
      17 * (x.2.1.graph.n + x.2.2.1.graph.n + x.2.2.2.1.graph.n) + 120) := by
  sep_enter ⟨G, P₁, P₂, P₃, raw1, raw2, raw3⟩ with hpiOut hw8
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
  have hpi1_len : (projList P₁).length = P₁.graph.n := length_projList P₁
  have hpi2_len : (projList P₂).length = P₂.graph.n := length_projList P₂
  have hpi3_len : (projList P₃).length = P₃.graph.n := length_projList P₃
  sep_apply list_replicate_split piOut (P₁.graph.n + P₂.graph.n) P₃.graph.n
  sep_apply list_replicate_split piOut P₁.graph.n P₂.graph.n
  sep_step -- n1
  sep_step -- pi1
  sep_step -- n2
  sep_step -- pi2
  sep_step -- n3
  sep_step -- pi3
  dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at hn1 hpi1 hn2 hpi2 hn3 hpi3
  subst hn1 hpi1 hn2 hpi2 hn3 hpi3
  sep_step from (projList P₁, List.replicate P₁.graph.n 0)
  sep_step from (projList P₂, List.replicate P₂.graph.n 0)
  sep_apply (congrArg (fun a => Assn.list a (List.replicate P₃.graph.n 0))
    (show piOut + (P₁.graph.n + P₂.graph.n) = piOut + P₁.graph.n + P₂.graph.n by omega))
  sep_step from (projList P₃, List.replicate P₃.graph.n 0)
  have hmerge : Assn.list piOut (projList P₁) * Assn.list (piOut + P₁.graph.n) (projList P₂) *
      Assn.list (piOut + P₁.graph.n + P₂.graph.n) (projList P₃) =
      Assn.list piOut (projList (layeredProj G [P₁, P₂, P₃])) := by
    rw [projList_layeredProj_three, Assn.list_append, Assn.list_append,
      List.length_append, hpi1_len, hpi2_len, Nat.add_assoc]
  sep_apply hmerge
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
  sep_run

/-! ## `layer3AddAllReps`: merge representatives from all 3 layers -/

wram_def layer3AddAllReps (addRepP : ℕ) (hdr1, hdr2, hdr3, mark, repOut) {
  n1 := mem[hdr1]
  rLen1 := mem[hdr1 + 6]
  rPtr1 := mem[hdr1 + 7]
  n2 := mem[hdr2]
  rLen2 := mem[hdr2 + 6]
  rPtr2 := mem[hdr2 + 7]
  rLen3 := mem[hdr3 + 6]
  rPtr3 := mem[hdr3 + 7]
  repLen := addRepP(rPtr1, rLen1, 0, mark, repOut, 0)
  repLen := addRepP(rPtr2, rLen2, n1, mark, repOut, repLen)
  repLen := addRepP(rPtr3, rLen3, n1 + n2, mark, repOut, repLen)
  return repLen
}

def layer3AddAllRepsSpec (w : ℕ) :
    Spec (Graph × Finset ℕ × RepProj × RepProj × RepProj ×
      RepProjRaw × RepProjRaw × RepProjRaw) where
  pre := fun (G, A, P₁, P₂, P₃, raw1, raw2, raw3) args =>
    ⨆ (hdr1 : ℕ) (hdr2 : ℕ) (hdr3 : ℕ) (mark : ℕ) (repOut : ℕ),
      let nTot := P₁.graph.n + P₂.graph.n + P₃.graph.n
      ⌜args = [hdr1, hdr2, hdr3, mark, repOut] ∧
        P₁.IsValid (G.induce A) ∧ P₂.IsValid (G.induce A) ∧ P₃.IsValid (G.induce A) ∧
        IsRepPairs P₁ raw1.reps ∧ IsRepPairs P₂ raw2.reps ∧ IsRepPairs P₃ raw3.reps ∧
        repOut + 2 * nTot < 2 ^ w ∧ nTot + 1 < 2 ^ w ∧ 8 < 2 ^ w⌝ *
        repProjBody hdr1 P₁ raw1 * repProjBody hdr2 P₂ raw2 * repProjBody hdr3 P₃ raw3 *
        Assn.list mark (List.replicate G.n 0) *
        Assn.list repOut (List.replicate (2 * nTot) 0)
  post := fun (G, _, P₁, P₂, P₃, raw1, raw2, raw3) args ret =>
    ⨆ (hdr1 : ℕ) (hdr2 : ℕ) (hdr3 : ℕ) (mark : ℕ) (repOut : ℕ),
      let nTot := P₁.graph.n + P₂.graph.n + P₃.graph.n
      let outReps := layer3Reps P₁ P₂ raw1.reps raw2.reps raw3.reps
      ⌜args = [hdr1, hdr2, hdr3, mark, repOut] ∧ ret = outReps.length⌝ *
        repProjBody hdr1 P₁ raw1 * repProjBody hdr2 P₂ raw2 * repProjBody hdr3 P₃ raw3 *
        Assn.list mark (repMarkArr G.n (layeredRep [P₁, P₂, P₃])) *
        Assn.list repOut (repCells outReps ++ List.replicate (2 * (nTot - outReps.length)) 0)

attribute [local irreducible] repMarkArr repCells projList wadjNat in
theorem layer3AddAllReps_meets {w : ℕ} {p : Program} {f addRepP : ℕ}
    (hp : p.procs[f]? = some (layer3AddAllReps addRepP))
    (hadd : Meets w p addRepP ((layerAddRepsSpec w).withCost fun x _ =>
      80 * x.2.2.2.2.1.length + 25)) :
    Meets w p f ((layer3AddAllRepsSpec w).withCost fun x _ =>
      80 * (x.2.2.1.graph.n + x.2.2.2.1.graph.n + x.2.2.2.2.1.graph.n) + 190) := by
  sep_enter ⟨G, A, P₁, P₂, P₃, raw1, raw2, raw3⟩
    with hP₁ hP₂ hP₃ hr1 hr2 hr3 hrepOut hnTot hw8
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
  let nTot := P₁.graph.n + P₂.graph.n + P₃.graph.n
  let acc1 := addRepsFold 0 (fun _ => none) raw1.reps
  let acc2 := addRepsFold P₁.graph.n acc1 raw2.reps
  have hr1_le : raw1.reps.length ≤ P₁.graph.n := hr1.length_le hP₁
  have hr2_le : raw2.reps.length ≤ P₂.graph.n := hr2.length_le hP₂
  have hr3_le : raw3.reps.length ≤ P₃.graph.n := hr3.length_le hP₃
  have hnd1 : (raw1.reps.map Prod.fst).Nodup := hr1.1
  have hnd2 : (raw2.reps.map Prod.fst).Nodup := hr2.1
  have hnd3 : (raw3.reps.map Prod.fst).Nodup := hr3.1
  have hrc1_len : (repCells raw1.reps).length = 2 * raw1.reps.length := length_repCells raw1.reps
  have hrc2_len : (repCells raw2.reps).length = 2 * raw2.reps.length := length_repCells raw2.reps
  have hrc3_len : (repCells raw3.reps).length = 2 * raw3.reps.length := length_repCells raw3.reps
  have hreps1_ok : ∀ q ∈ raw1.reps, q.1 < G.n ∧ 0 + q.2 + 1 < 2 ^ w := by
    intro ⟨v, r⟩ hmem
    have hrv := hP₁.2.2 v r ((hr1.2 v r).1 hmem)
    have hv := hP₁.2.1.1 r hrv.1; rw [hrv.2] at hv; exact ⟨hv, by omega⟩
  have hreps2_ok : ∀ q ∈ raw2.reps, q.1 < G.n ∧ P₁.graph.n + q.2 + 1 < 2 ^ w := by
    intro ⟨v, r⟩ hmem
    have hrv := hP₂.2.2 v r ((hr2.2 v r).1 hmem)
    have hv := hP₂.2.1.1 r hrv.1; rw [hrv.2] at hv; exact ⟨hv, by omega⟩
  have hreps3_ok : ∀ q ∈ raw3.reps, q.1 < G.n ∧ (P₁.graph.n + P₂.graph.n) + q.2 + 1 < 2 ^ w := by
    intro ⟨v, r⟩ hmem
    have hrv := hP₃.2.2 v r ((hr3.2 v r).1 hmem)
    have hv := hP₃.2.1.1 r hrv.1; rw [hrv.2] at hv; exact ⟨hv, by omega⟩
  have hacc0_ok : ∀ (v y : ℕ), (fun _ => (none : Option ℕ)) v = some y → y + 1 < 2 ^ w := by
    intro _ _ h; simp at h
  have hacc1_ok : ∀ v y, acc1 v = some y → y + 1 < 2 ^ w := by
    intro v y hy
    rw [show acc1 = addRepsFold 0 (fun _ => none) raw1.reps from rfl, addRepsFold_eq_merge hr1] at hy
    simp only [Option.map_eq_some_iff] at hy
    obtain ⟨r, hr, rfl⟩ := hy; have := (hP₁.2.2 v r hr).1; omega
  have hacc2_ok : ∀ v y, acc2 v = some y → y + 1 < 2 ^ w := by
    intro v y hy
    rw [show acc2 = layeredRep [P₁, P₂] from layeredRep_two_eq P₁ P₂ raw1.reps raw2.reps hr1 hr2] at hy
    have hPs : ∀ P ∈ ([P₁, P₂] : List RepProj), P.IsValid (G.induce A) := by
      intro P hP; simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
      rcases hP with rfl | rfl <;> assumption
    have hlt := (layeredRep_valid hPs hy).1
    simp only [layeredN, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hlt
    omega
  sep_apply (congrArg (Assn.list mark) (repMarkArr_none G.n).symm)
  sep_apply (show Assn.list repOut (List.replicate (2 * nTot) 0) =
    Assn.list repOut (repCells [] ++ List.replicate (2 * (nTot - [].length)) 0) by
    simp [repCells])
  sep_step -- n1
  sep_step -- rLen1
  sep_step -- rPtr1
  sep_step -- n2
  sep_step -- rLen2
  sep_step -- rPtr2
  sep_step -- rLen3
  sep_step -- rPtr3
  dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at hn1 hrLen1 hrPtr1 hn2 hrLen2 hrPtr2 hrLen3 hrPtr3
  subst hn1 hrLen1 hrPtr1 hn2 hrLen2 hrPtr2 hrLen3 hrPtr3
  sep_step from (G.n, 0, fun _ => none, ([] : List (ℕ × ℕ)), raw1.reps, nTot)
  have hout1_le : ([] ++ appendNewReps 0 (fun _ => none) raw1.reps).length ≤ P₁.graph.n := by
    simp only [List.nil_append]; exact le_trans (appendNewReps_length_le _ _ _) hr1_le
  sep_step from (G.n, P₁.graph.n, acc1,
    [] ++ appendNewReps 0 (fun _ => none) raw1.reps, raw2.reps, nTot)
  have hout2_le : ([] ++ appendNewReps 0 (fun _ => none) raw1.reps ++
      appendNewReps P₁.graph.n acc1 raw2.reps).length ≤ P₁.graph.n + P₂.graph.n := by
    simp only [List.nil_append, List.length_append]
    have h1 := le_trans (appendNewReps_length_le 0 (fun _ => none) raw1.reps) hr1_le
    have h2 := le_trans (appendNewReps_length_le P₁.graph.n acc1 raw2.reps) hr2_le
    omega
  sep_step from (G.n, P₁.graph.n + P₂.graph.n, acc2,
    [] ++ appendNewReps 0 (fun _ => none) raw1.reps ++
      appendNewReps P₁.graph.n acc1 raw2.reps, raw3.reps, nTot)
  have hrep_eq := layeredRep_three_eq P₁ P₂ P₃ raw1.reps raw2.reps raw3.reps hr1 hr2 hr3
  sep_apply (congrArg (fun f => Assn.list mark (repMarkArr G.n f)) hrep_eq)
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
  sep_run
  rw [hrepLen_2]; simp [layer3Reps, acc1, acc2]

/-! ## `layer3CountAll`: count offsets across all 3 layers -/

wram_def layer3CountAll (cntP : ℕ) (oG, bG, hdr1, hdr2, hdr3, mark, oOut) {
  n1 := mem[hdr1]
  o1 := mem[hdr1 + 2]
  pi1 := mem[hdr1 + 5]
  n2 := mem[hdr2]
  o2 := mem[hdr2 + 2]
  pi2 := mem[hdr2 + 5]
  n3 := mem[hdr3]
  o3 := mem[hdr3 + 2]
  pi3 := mem[hdr3 + 5]
  mTot := cntP(oG, bG, o1, pi1, mark, oOut, n1, 0, 0)
  mTot := cntP(oG, bG, o2, pi2, mark, oOut, n2, n1, mTot)
  mTot := cntP(oG, bG, o3, pi3, mark, oOut, n3, n1 + n2, mTot)
  return mTot
}

def layer3CountAllSpec (w : ℕ) :
    Spec (Graph × Finset ℕ × RepProj × RepProj × RepProj ×
      RepProjRaw × RepProjRaw × RepProjRaw) where
  pre := fun (G, A, P₁, P₂, P₃, raw1, raw2, raw3) args =>
    ⨆ (oG : ℕ) (bG : ℕ) (hdr1 : ℕ) (hdr2 : ℕ) (hdr3 : ℕ) (mark : ℕ) (oOut : ℕ),
      let nTot := P₁.graph.n + P₂.graph.n + P₃.graph.n
      ⌜args = [oG, bG, hdr1, hdr2, hdr3, mark, oOut] ∧
        EdgesValid G ∧
        P₁.IsValid (G.induce A) ∧ P₂.IsValid (G.induce A) ∧ P₃.IsValid (G.induce A) ∧
        SameGraph raw1.G' P₁.graph ∧ SameGraph raw2.G' P₂.graph ∧ SameGraph raw3.G' P₃.graph ∧
        (layeredBuiltGraph G [(P₁, raw1.G'), (P₂, raw2.G'), (P₃, raw3.G')]).m < 2 ^ w ∧
        nTot < 2 ^ w ∧ 8 < 2 ^ w⌝ *
        Assn.adj oG bG G.n (outAdj G) *
        repProjBody hdr1 P₁ raw1 * repProjBody hdr2 P₂ raw2 * repProjBody hdr3 P₃ raw3 *
        Assn.list mark (repMarkArr G.n (layeredRep [P₁, P₂, P₃])) *
        Assn.list oOut (List.replicate (nTot + 1) 0)
  post := fun (G, _, P₁, P₂, P₃, raw1, raw2, raw3) args ret =>
    ⨆ (oG : ℕ) (bG : ℕ) (hdr1 : ℕ) (hdr2 : ℕ) (hdr3 : ℕ) (mark : ℕ) (oOut : ℕ),
      let G_built := layeredBuiltGraph G [(P₁, raw1.G'), (P₂, raw2.G'), (P₃, raw3.G')]
      ⌜args = [oG, bG, hdr1, hdr2, hdr3, mark, oOut] ∧ ret = G_built.m⌝ *
        Assn.adj oG bG G.n (outAdj G) *
        repProjBody hdr1 P₁ raw1 * repProjBody hdr2 P₂ raw2 * repProjBody hdr3 P₃ raw3 *
        Assn.list mark (repMarkArr G.n (layeredRep [P₁, P₂, P₃])) *
        Assn.list oOut (offsets G_built.n (outAdj G_built))

attribute [local irreducible] repMarkArr repCells projList wadjNat offsets targets wTargetsNat
  outAdj start in
theorem layer3CountAll_meets {w : ℕ} {p : Program} {f cntP : ℕ}
    (hp : p.procs[f]? = some (layer3CountAll cntP))
    (hcnt : Meets w p cntP ((layerCountOneSpec w).withCost fun x _ =>
      45 * projOutDegSum x.1 x.2.2.1 + 95 * x.2.2.1.graph.n + 35)) :
    Meets w p f ((layer3CountAllSpec w).withCost fun x _ =>
      let (G, _, P₁, P₂, P₃, _, _, _) := x
      45 * (projOutDegSum G P₁ + projOutDegSum G P₂ + projOutDegSum G P₃) +
        95 * (P₁.graph.n + P₂.graph.n + P₃.graph.n) + 210) := by
  sep_enter ⟨G, A, P₁, P₂, P₃, raw1, raw2, raw3⟩
    with hG hP₁ hP₂ hP₃ hS1 hS2 hS3 hmGb hnTot hw8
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
  sep_apply (show repProjBody hdr3 P₃ raw3 =
    Assn.list hdr3 [P₃.graph.n, P₃.graph.m, raw3.o, raw3.b, raw3.wt, raw3.pi,
        raw3.reps.length, raw3.repPtr] *
      (Assn.list raw3.o (offsets raw3.G'.n (outAdj raw3.G')) *
        Assn.list raw3.b (targets raw3.G'.n (outAdj raw3.G')) *
        Assn.list raw3.wt (wTargetsNat raw3.G')) *
      Assn.list raw3.pi (projList P₃) *
      Assn.list raw3.repPtr (repCells raw3.reps) by unfold repProjBody wadjNat Assn.adj; rfl)
  let Ls : List (RepProj × Graph) := [(P₁, raw1.G'), (P₂, raw2.G'), (P₃, raw3.G')]
  let G_built := layeredBuiltGraph G Ls
  let nTot := P₁.graph.n + P₂.graph.n + P₃.graph.n
  have hEv1 : EdgesValid raw1.G' := hS1.edgesValid.2 (EdgesValid.of_isValid hP₁.1)
  have hEv2 : EdgesValid raw2.G' := hS2.edgesValid.2 (EdgesValid.of_isValid hP₂.1)
  have hEv3 : EdgesValid raw3.G' := hS3.edgesValid.2 (EdgesValid.of_isValid hP₃.1)
  have hn1_eq : raw1.G'.n = P₁.graph.n := hS1.1
  have hn2_eq : raw2.G'.n = P₂.graph.n := hS2.1
  have hn3_eq : raw3.G'.n = P₃.graph.n := hS3.1
  have hS_all : ∀ q ∈ Ls, SameGraph q.2 q.1.graph := by
    intro q hq; simp only [Ls, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> assumption
  have hV_all : ∀ q ∈ Ls, q.1.IsValid (G.induce A) := by
    intro q hq; simp only [Ls, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> assumption
  have hGb_ev : EdgesValid G_built := edgesValid_layeredBuiltGraph hV_all hS_all
  have hGb_n : G_built.n = nTot := by
    simp [G_built, layeredBuiltGraph, Ls, layeredN, nTot, Nat.add_assoc]
  have hproj1 : ∀ u' < P₁.graph.n, P₁.proj u' < G.n := fun u' hu' => hP₁.2.1.1 u' hu'
  have hproj2 : ∀ u' < P₂.graph.n, P₂.proj u' < G.n := fun u' hu' => hP₂.2.1.1 u' hu'
  have hproj3 : ∀ u' < P₃.graph.n, P₃.proj u' < G.n := fun u' hu' => hP₃.2.1.1 u' hu'
  have hout1 : ∀ u' < P₁.graph.n, outEdges G_built (0 + u') =
      layerIntraOut raw1.G' 0 u' ++
        layerInterOut G P₁ (layeredRep [P₁, P₂, P₃]) (0 + P₁.graph.n) u' := by
    intro u' hu'
    simpa [G_built, Ls, layerOffset] using
      outEdges_layeredBuiltGraph (G := G) (Ls := Ls) (i := 0) (u' := u') (by simp [Ls]) hu'
  have hout2 : ∀ u' < P₂.graph.n, outEdges G_built (P₁.graph.n + u') =
      layerIntraOut raw2.G' P₁.graph.n u' ++
        layerInterOut G P₂ (layeredRep [P₁, P₂, P₃]) (P₁.graph.n + P₂.graph.n) u' := by
    intro u' hu'
    simpa [G_built, Ls, layerOffset] using
      outEdges_layeredBuiltGraph (G := G) (Ls := Ls) (i := 1) (u' := u') (by simp [Ls]) hu'
  have hout3 : ∀ u' < P₃.graph.n, outEdges G_built ((P₁.graph.n + P₂.graph.n) + u') =
      layerIntraOut raw3.G' (P₁.graph.n + P₂.graph.n) u' ++
        layerInterOut G P₃ (layeredRep [P₁, P₂, P₃]) ((P₁.graph.n + P₂.graph.n) + P₃.graph.n) u' := by
    intro u' hu'
    simpa [G_built, Ls, layerOffset] using
      outEdges_layeredBuiltGraph (G := G) (Ls := Ls) (i := 2) (u' := u') (by simp [Ls]) hu'
  have ho_init : List.replicate (nTot + 1) 0 =
      (offsets G_built.n (outAdj G_built)).take (0 + 1) ++
        List.replicate (G_built.n - 0) 0 := by
    have htake : (offsets G_built.n (outAdj G_built)).take 1 = [0] := by
      rw [show (1 : ℕ) = 0 + 1 from rfl, List.take_add_one, List.take_zero, List.nil_append,
        List.getElem?_eq_getElem (by rw [length_offsets_outAdj]; omega)]
      unfold offsets; simp [start_zero]
    rw [show nTot + 1 = 1 + nTot by omega, List.replicate_add, Nat.sub_zero,
      show (0 + 1 : ℕ) = 1 from rfl, htake, hGb_n]
    rfl
  sep_apply (congrArg (Assn.list oOut) ho_init)
  sep_step -- n1
  sep_step -- o1
  sep_step -- pi1
  sep_step -- n2
  sep_step -- o2
  sep_step -- pi2
  sep_step -- n3
  sep_step -- o3
  sep_step -- pi3
  dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at hn1 ho1 hpi1 hn2 ho2 hpi2 hn3 ho3 hpi3
  subst hn1 ho1 hpi1 hn2 ho2 hpi2 hn3 ho3 hpi3
  have hst0 : start (outAdj G_built) 0 = 0 := start_zero (outAdj G_built)
  sep_step from (G, G_built, P₁, raw1.G', layeredRep [P₁, P₂, P₃], 0)
  have h0n1 : 0 + P₁.graph.n = P₁.graph.n := Nat.zero_add _
  have hmTot1 : mTot = start (outAdj G_built) P₁.graph.n := by rw [hmTot, h0n1]
  sep_apply (congrArg (fun k => Assn.list oOut
      ((offsets G_built.n (outAdj G_built)).take (k + 1) ++
        List.replicate (G_built.n - k) 0)) h0n1)
  sep_step from (G, G_built, P₂, raw2.G', layeredRep [P₁, P₂, P₃], P₁.graph.n)
  sep_step from (G, G_built, P₃, raw3.G', layeredRep [P₁, P₂, P₃], P₁.graph.n + P₂.graph.n)
  have ho_full : (offsets G_built.n (outAdj G_built)).take (nTot + 1) ++
      List.replicate (G_built.n - nTot) 0 = offsets G_built.n (outAdj G_built) := by
    rw [hGb_n, Nat.sub_self, List.replicate_zero, List.append_nil,
      ← hGb_n, ← length_offsets_outAdj G_built, List.take_length]
  sep_apply (congrArg (Assn.list oOut) ho_full)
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
  sep_apply (show Assn.list hdr3 [P₃.graph.n, P₃.graph.m, raw3.o, raw3.b, raw3.wt, raw3.pi,
        raw3.reps.length, raw3.repPtr] *
      (Assn.list raw3.o (offsets raw3.G'.n (outAdj raw3.G')) *
        Assn.list raw3.b (targets raw3.G'.n (outAdj raw3.G')) *
        Assn.list raw3.wt (wTargetsNat raw3.G')) *
      Assn.list raw3.pi (projList P₃) *
      Assn.list raw3.repPtr (repCells raw3.reps) = repProjBody hdr3 P₃ raw3 by
      unfold repProjBody wadjNat Assn.adj; rfl)
  have hm_end : start (outAdj G_built) nTot = G_built.m := by
    rw [← hGb_n]; exact start_outAdj_n hGb_ev
  sep_run

/-! ## `layer3FillAll`: fill targets and weights across all 3 layers -/

wram_def layer3FillAll (fillP : ℕ) (oG, bG, wtG, hdr1, hdr2, hdr3, mark, bOut, wtOut) {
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
  n3 := mem[hdr3]
  o3 := mem[hdr3 + 2]
  b3 := mem[hdr3 + 3]
  wt3 := mem[hdr3 + 4]
  pi3 := mem[hdr3 + 5]
  cur := fillP(oG, bG, wtG, o1, b1, wt1, pi1, mark, bOut, wtOut, n1, 0, 0)
  cur := fillP(oG, bG, wtG, o2, b2, wt2, pi2, mark, bOut, wtOut, n2, n1, cur)
  cur := fillP(oG, bG, wtG, o3, b3, wt3, pi3, mark, bOut, wtOut, n3, n1 + n2, cur)
  return cur
}

def layer3FillAllSpec (w : ℕ) :
    Spec (Graph × Finset ℕ × RepProj × RepProj × RepProj ×
      RepProjRaw × RepProjRaw × RepProjRaw) where
  pre := fun (G, A, P₁, P₂, P₃, raw1, raw2, raw3) args =>
    ⨆ (oG : ℕ) (bG : ℕ) (wtG : ℕ) (hdr1 : ℕ) (hdr2 : ℕ) (hdr3 : ℕ)
      (mark : ℕ) (bOut : ℕ) (wtOut : ℕ),
      let G_built := layeredBuiltGraph G [(P₁, raw1.G'), (P₂, raw2.G'), (P₃, raw3.G')]
      let nTot := P₁.graph.n + P₂.graph.n + P₃.graph.n
      ⌜args = [oG, bG, wtG, hdr1, hdr2, hdr3, mark, bOut, wtOut] ∧
        EdgesValid G ∧
        P₁.IsValid (G.induce A) ∧ P₂.IsValid (G.induce A) ∧ P₃.IsValid (G.induce A) ∧
        SameGraph raw1.G' P₁.graph ∧ SameGraph raw2.G' P₂.graph ∧ SameGraph raw3.G' P₃.graph ∧
        G_built.m < 2 ^ w ∧ nTot < 2 ^ w ∧ 8 < 2 ^ w⌝ *
        wadjNat oG bG wtG G *
        repProjBody hdr1 P₁ raw1 * repProjBody hdr2 P₂ raw2 * repProjBody hdr3 P₃ raw3 *
        Assn.list mark (repMarkArr G.n (layeredRep [P₁, P₂, P₃])) *
        Assn.list bOut (List.replicate G_built.m 0) *
        Assn.list wtOut (List.replicate G_built.m 0)
  post := fun (G, _, P₁, P₂, P₃, raw1, raw2, raw3) args ret =>
    ⨆ (oG : ℕ) (bG : ℕ) (wtG : ℕ) (hdr1 : ℕ) (hdr2 : ℕ) (hdr3 : ℕ)
      (mark : ℕ) (bOut : ℕ) (wtOut : ℕ),
      let G_built := layeredBuiltGraph G [(P₁, raw1.G'), (P₂, raw2.G'), (P₃, raw3.G')]
      ⌜args = [oG, bG, wtG, hdr1, hdr2, hdr3, mark, bOut, wtOut] ∧ ret = G_built.m⌝ *
        wadjNat oG bG wtG G *
        repProjBody hdr1 P₁ raw1 * repProjBody hdr2 P₂ raw2 * repProjBody hdr3 P₃ raw3 *
        Assn.list mark (repMarkArr G.n (layeredRep [P₁, P₂, P₃])) *
        Assn.list bOut (targets G_built.n (outAdj G_built)) *
        Assn.list wtOut (wTargetsNat G_built)

attribute [local irreducible] repMarkArr repCells projList wadjNat offsets targets wTargetsNat
  outAdj start in
theorem layer3FillAll_meets {w : ℕ} {p : Program} {f fillP : ℕ}
    (hp : p.procs[f]? = some (layer3FillAll fillP))
    (hfill : Meets w p fillP ((layerFillOneSpec w).withCost fun x _ =>
      48 * x.2.2.2.1.m + 68 * projOutDegSum x.1 x.2.2.1 + 135 * x.2.2.1.graph.n + 35)) :
    Meets w p f ((layer3FillAllSpec w).withCost fun x _ =>
      let (G, _, P₁, P₂, P₃, _, _, _) := x
      48 * (P₁.graph.m + P₂.graph.m + P₃.graph.m) +
        68 * (projOutDegSum G P₁ + projOutDegSum G P₂ + projOutDegSum G P₃) +
        135 * (P₁.graph.n + P₂.graph.n + P₃.graph.n) + 270) := by
  sep_enter ⟨G, A, P₁, P₂, P₃, raw1, raw2, raw3⟩
    with hG hP₁ hP₂ hP₃ hS1 hS2 hS3 hmGb hnTot hw8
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
  let nTot := P₁.graph.n + P₂.graph.n + P₃.graph.n
  have hEv1 : EdgesValid raw1.G' := hS1.edgesValid.2 (EdgesValid.of_isValid hP₁.1)
  have hEv2 : EdgesValid raw2.G' := hS2.edgesValid.2 (EdgesValid.of_isValid hP₂.1)
  have hEv3 : EdgesValid raw3.G' := hS3.edgesValid.2 (EdgesValid.of_isValid hP₃.1)
  have hn1_eq : raw1.G'.n = P₁.graph.n := hS1.1
  have hn2_eq : raw2.G'.n = P₂.graph.n := hS2.1
  have hn3_eq : raw3.G'.n = P₃.graph.n := hS3.1
  have hm1_eq : raw1.G'.m = P₁.graph.m := hS1.m
  have hm2_eq : raw2.G'.m = P₂.graph.m := hS2.m
  have hm3_eq : raw3.G'.m = P₃.graph.m := hS3.m
  have hS_all : ∀ q ∈ Ls, SameGraph q.2 q.1.graph := by
    intro q hq; simp only [Ls, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> assumption
  have hV_all : ∀ q ∈ Ls, q.1.IsValid (G.induce A) := by
    intro q hq; simp only [Ls, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> assumption
  have hGb_ev : EdgesValid G_built := edgesValid_layeredBuiltGraph hV_all hS_all
  have hGb_n : G_built.n = nTot := by
    simp [G_built, layeredBuiltGraph, Ls, layeredN, nTot, Nat.add_assoc]
  have hproj1 : ∀ u' < P₁.graph.n, P₁.proj u' < G.n := fun u' hu' => hP₁.2.1.1 u' hu'
  have hproj2 : ∀ u' < P₂.graph.n, P₂.proj u' < G.n := fun u' hu' => hP₂.2.1.1 u' hu'
  have hproj3 : ∀ u' < P₃.graph.n, P₃.proj u' < G.n := fun u' hu' => hP₃.2.1.1 u' hu'
  have hout1 : ∀ u' < P₁.graph.n, outEdges G_built (0 + u') =
      layerIntraOut raw1.G' 0 u' ++
        layerInterOut G P₁ (layeredRep [P₁, P₂, P₃]) (0 + P₁.graph.n) u' := by
    intro u' hu'
    simpa [G_built, Ls, layerOffset] using
      outEdges_layeredBuiltGraph (G := G) (Ls := Ls) (i := 0) (u' := u') (by simp [Ls]) hu'
  have hout2 : ∀ u' < P₂.graph.n, outEdges G_built (P₁.graph.n + u') =
      layerIntraOut raw2.G' P₁.graph.n u' ++
        layerInterOut G P₂ (layeredRep [P₁, P₂, P₃]) (P₁.graph.n + P₂.graph.n) u' := by
    intro u' hu'
    simpa [G_built, Ls, layerOffset] using
      outEdges_layeredBuiltGraph (G := G) (Ls := Ls) (i := 1) (u' := u') (by simp [Ls]) hu'
  have hout3 : ∀ u' < P₃.graph.n, outEdges G_built ((P₁.graph.n + P₂.graph.n) + u') =
      layerIntraOut raw3.G' (P₁.graph.n + P₂.graph.n) u' ++
        layerInterOut G P₃ (layeredRep [P₁, P₂, P₃]) ((P₁.graph.n + P₂.graph.n) + P₃.graph.n) u' := by
    intro u' hu'
    simpa [G_built, Ls, layerOffset] using
      outEdges_layeredBuiltGraph (G := G) (Ls := Ls) (i := 2) (u' := u') (by simp [Ls]) hu'
  have hst0 : start (outAdj G_built) 0 = 0 := start_zero (outAdj G_built)
  sep_apply (show Assn.list bOut (List.replicate G_built.m 0) =
    Assn.list bOut ((targets G_built.n (outAdj G_built)).take (start (outAdj G_built) 0) ++
      List.replicate (G_built.m - start (outAdj G_built) 0) 0) by rw [hst0]; simp)
  sep_apply (show Assn.list wtOut (List.replicate G_built.m 0) =
    Assn.list wtOut ((wTargetsNat G_built).take (start (outAdj G_built) 0) ++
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
  sep_step -- n3
  sep_step -- o3
  sep_step -- b3
  sep_step -- wt3
  sep_step -- pi3
  dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at hn1 ho1 hb1 hwt1 hpi1 hn2 ho2 hb2 hwt2 hpi2 hn3 ho3 hb3 hwt3 hpi3
  subst hn1 ho1 hb1 hwt1 hpi1 hn2 ho2 hb2 hwt2 hpi2 hn3 ho3 hb3 hwt3 hpi3
  sep_step from (G, G_built, P₁, raw1.G', layeredRep [P₁, P₂, P₃], 0)
  have h0n1 : 0 + P₁.graph.n = P₁.graph.n := Nat.zero_add _
  have hcur1 : cur = start (outAdj G_built) P₁.graph.n := by rw [hcur, h0n1]
  sep_apply (congrArg (fun k => Assn.list bOut
      ((targets G_built.n (outAdj G_built)).take (start (outAdj G_built) k) ++
        List.replicate (G_built.m - start (outAdj G_built) k) 0)) h0n1)
  sep_apply (congrArg (fun k => Assn.list wtOut
      ((wTargetsNat G_built).take (start (outAdj G_built) k) ++
        List.replicate (G_built.m - start (outAdj G_built) k) 0)) h0n1)
  sep_step from (G, G_built, P₂, raw2.G', layeredRep [P₁, P₂, P₃], P₁.graph.n)
  sep_step from (G, G_built, P₃, raw3.G', layeredRep [P₁, P₂, P₃], P₁.graph.n + P₂.graph.n)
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
  sep_apply (congrArg (Assn.list bOut) ht_full)
  sep_apply (congrArg (Assn.list wtOut) hw_full)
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
  sep_run

end NegSSSP.PathCover
