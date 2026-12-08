module

public import NegSSSP.PathCover.Prog.Layout
public import NegSSSP.PathCover.Layer

/-!
# Pure graph and representative-map lemmas for `layeredProj`

This file provides the mathematical bridge shared by `LayerReps`, `LayerInner`, `LayerPass`,
`Layer2`, and `Layer3` (Definition 4.7, `layeredProj`):

* `repMarkArr n rep`: `mark[v] = y + 1` when `rep v = some y` and `0` otherwise. Storing `y + 1`
  lets the inter-layer edge scan check both "`v` has a representative" and "`nextOff ≤ y`" with a
  single comparison `nextOff < mark[v]`.
* `addRepsFold`, `appendNewReps`: incremental construction of `layeredRep` and its pair list across
  layers, preserving `IsRepPairs`.
* `layeredBuiltGraph G Ls`: the exact CSR-ordered graph built from concrete memory witnesses
  `Ls : List (RepProj × Graph)`, proved `EdgesValid`, `SameGraph` to
  `(layeredProj G (Ls.map Prod.fst)).graph`, with `outEdges` splitting cleanly into shifted
  intra-layer edges followed by inter-layer edges, and `m ≤ ∑_i (m_i + projOutDegSum G P_i)`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std NegSSSP.Graph NegSSSP.Wram

namespace NegSSSP.PathCover

/-! ## Representative mark array `repMarkArr` -/

/-- Mark array encoding a partial representative map `rep : ℕ → Option ℕ`:
entry `v` stores `y + 1` when `rep v = some y`, and `0` when `rep v = none`. -/
def repMarkArr (n : ℕ) (rep : ℕ → Option ℕ) : List ℕ :=
  (List.range n).map fun v =>
    match rep v with
    | none => 0
    | some y => y + 1

@[simp, sep_len]
theorem length_repMarkArr (n : ℕ) (rep : ℕ → Option ℕ) : (repMarkArr n rep).length = n := by
  simp [repMarkArr]

theorem repMarkArr_none (n : ℕ) : repMarkArr n (fun _ => none) = List.replicate n 0 := by
  apply List.ext_getElem (by simp)
  intro i hi _
  simp [repMarkArr]

theorem repMarkArr_getD {n v : ℕ} {rep : ℕ → Option ℕ} (hv : v < n) :
    (repMarkArr n rep).getD v 0 = match rep v with | none => 0 | some y => y + 1 := by
  simp [repMarkArr, hv]

theorem repMarkArr_getElem {n v : ℕ} {rep : ℕ → Option ℕ} (hv : v < (repMarkArr n rep).length) :
    (repMarkArr n rep)[v] = match rep v with | none => 0 | some y => y + 1 := by
  have hv' : v < n := by simpa using hv
  simp [repMarkArr]

theorem repMarkArr_set_some {n v y : ℕ} {rep : ℕ → Option ℕ} (_ : v < n) :
    (repMarkArr n rep).set v (y + 1) =
      repMarkArr n (fun x => if x = v then some y else rep x) := by
  apply List.ext_getElem (by simp)
  intro i hi _
  by_cases hvi : v = i
  · subst hvi; simp [repMarkArr]
  · have hiv : i ≠ v := Ne.symm hvi
    rw [List.getElem_set_ne hvi]
    simp [repMarkArr, hiv]

theorem repMarkArr_set_zero {n v : ℕ} {rep : ℕ → Option ℕ} (_ : v < n) :
    (repMarkArr n rep).set v 0 =
      repMarkArr n (fun x => if x = v then none else rep x) := by
  apply List.ext_getElem (by simp)
  intro i hi _
  by_cases hvi : v = i
  · subst hvi; simp [repMarkArr]
  · have hiv : i ≠ v := Ne.symm hvi
    rw [List.getElem_set_ne hvi]
    simp [repMarkArr, hiv]

/-! ## Incremental representative merging across layers -/

/-- Insert one `(v, r)` pair from a layer at offset `off` if `v` has no representative yet. -/
def addRepStep (off : ℕ) (acc : ℕ → Option ℕ) (p : ℕ × ℕ) : ℕ → Option ℕ :=
  fun v =>
    match acc v with
    | some y => some y
    | none => if v = p.1 then some (off + p.2) else none

/-- Fold `addRepStep` over a list of `(v, r)` pairs from a layer at offset `off`. -/
def addRepsFold (off : ℕ) (acc : ℕ → Option ℕ) (reps : List (ℕ × ℕ)) : ℕ → Option ℕ :=
  reps.foldl (addRepStep off) acc

/-- Pairs `(v, off + r)` from `reps` whose vertex `v` is not yet assigned in `acc`. -/
def appendNewReps (off : ℕ) (acc : ℕ → Option ℕ) (reps : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  reps.filterMap fun p =>
    match acc p.1 with
    | none => some (p.1, off + p.2)
    | some _ => none

theorem addRepsFold_nil (off : ℕ) (acc : ℕ → Option ℕ) :
    addRepsFold off acc [] = acc := rfl

theorem addRepsFold_append (off : ℕ) (acc : ℕ → Option ℕ) (l₁ l₂ : List (ℕ × ℕ)) :
    addRepsFold off acc (l₁ ++ l₂) = addRepsFold off (addRepsFold off acc l₁) l₂ := by
  simp [addRepsFold, List.foldl_append]

theorem addRepsFold_singleton (off : ℕ) (acc : ℕ → Option ℕ) (p : ℕ × ℕ) :
    addRepsFold off acc [p] = addRepStep off acc p := rfl

theorem addRepsFold_of_some {off : ℕ} {acc : ℕ → Option ℕ} {reps : List (ℕ × ℕ)} {v y : ℕ}
    (h : acc v = some y) : addRepsFold off acc reps v = some y := by
  induction reps generalizing acc with
  | nil => exact h
  | cons p rest ih =>
    apply ih
    simp [addRepStep, h]

theorem addRepsFold_not_mem_fst {off : ℕ} {acc : ℕ → Option ℕ} {reps : List (ℕ × ℕ)} {v : ℕ}
    (hmem : v ∉ reps.map Prod.fst) : addRepsFold off acc reps v = acc v := by
  induction reps generalizing acc with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hmem
    rw [addRepsFold, List.foldl_cons]
    change addRepsFold off (addRepStep off acc p) rest v = acc v
    rw [ih hmem.2]
    unfold addRepStep
    cases hacc : acc v with
    | some y => rfl
    | none => simp [hmem.1]

theorem addRepsFold_take_getElem {off : ℕ} {acc : ℕ → Option ℕ} {reps : List (ℕ × ℕ)}
    (hnd : (reps.map Prod.fst).Nodup) {j : ℕ} (hj : j < reps.length) :
    addRepsFold off acc (reps.take j) reps[j].1 = acc reps[j].1 := by
  apply addRepsFold_not_mem_fst
  intro hmem
  rw [List.mem_map] at hmem
  obtain ⟨q, hq, hq1⟩ := hmem
  obtain ⟨k, hk, hkq⟩ := List.mem_iff_getElem.1 hq
  rw [List.length_take, Nat.min_eq_left hj.le] at hk
  rw [List.getElem_take] at hkq
  have hinj := List.nodup_iff_injective_getElem.1 hnd
  have heq : (⟨k, by simp; omega⟩ : Fin (reps.map Prod.fst).length) =
      ⟨j, by simp; omega⟩ := hinj (by simp [hkq, hq1])
  have : k = j := Fin.mk.inj heq
  omega

theorem addRepsFold_eq_merge {off : ℕ} {acc : ℕ → Option ℕ} {P : RepProj} {reps : List (ℕ × ℕ)}
    (hr : IsRepPairs P reps) (v : ℕ) :
    addRepsFold off acc reps v =
      match acc v with
      | some y => some y
      | none => (P.rep v).map (· + off) := by
  cases hacc : acc v with
  | some y => exact addRepsFold_of_some hacc
  | none =>
    cases hP : P.rep v with
    | none =>
      have hnot : v ∉ reps.map Prod.fst := by
        intro hmem
        rw [List.mem_map] at hmem
        obtain ⟨⟨v', r⟩, hm, hv⟩ := hmem
        dsimp at hv
        subst v'
        have := (hr.2 v r).1 hm
        rw [hP] at this; simp at this
      rw [addRepsFold_not_mem_fst hnot, hacc]; rfl
    | some r =>
      have hmem : (v, r) ∈ reps := (hr.2 v r).2 hP
      obtain ⟨j, hj, hjv⟩ := List.mem_iff_getElem.1 hmem
      have hsplit : reps = reps.take j ++ [reps[j]] ++ reps.drop (j + 1) := by
        simp [List.take_append_getElem, List.take_append_drop]
      rw [hsplit, addRepsFold_append, addRepsFold_append, addRepsFold_singleton]
      have hprev : addRepsFold off acc (reps.take j) v = none := by
        have := addRepsFold_take_getElem (off := off) (acc := acc) hr.1 hj
        rw [hjv] at this; simpa [hacc] using this
      have hstep : addRepStep off (addRepsFold off acc (reps.take j)) reps[j] v =
          some (off + r) := by
        simp [addRepStep, hprev, hjv]
      rw [addRepsFold_of_some hstep]
      simp [Nat.add_comm]

theorem appendNewReps_map_fst_sublist (off : ℕ) (acc : ℕ → Option ℕ) (reps : List (ℕ × ℕ)) :
    ((appendNewReps off acc reps).map Prod.fst).Sublist (reps.map Prod.fst) := by
  unfold appendNewReps
  induction reps with
  | nil => simp
  | cons p rest ih =>
    simp only [List.filterMap_cons, List.map_cons]
    cases acc p.1 with
    | none => exact List.Sublist.cons_cons _ ih
    | some _ => exact List.Sublist.cons _ ih

theorem appendNewReps_nodup_and_mem {off : ℕ} {acc : ℕ → Option ℕ} {P : RepProj}
    {prevReps reps : List (ℕ × ℕ)}
    (hprev_nd : (prevReps.map Prod.fst).Nodup)
    (hprev_mem : ∀ v y, (v, y) ∈ prevReps ↔ acc v = some y)
    (hr : IsRepPairs P reps) :
    ((prevReps ++ appendNewReps off acc reps).map Prod.fst).Nodup ∧
      ∀ v y, (v, y) ∈ prevReps ++ appendNewReps off acc reps ↔
        addRepsFold off acc reps v = some y := by
  have hnew_nd : ((appendNewReps off acc reps).map Prod.fst).Nodup :=
    (appendNewReps_map_fst_sublist off acc reps).nodup hr.1
  have hdisj : ∀ a ∈ prevReps.map Prod.fst,
      ∀ b ∈ (appendNewReps off acc reps).map Prod.fst, a ≠ b := by
    intro a ha b hb hab
    subst hab
    rw [List.mem_map] at ha hb
    obtain ⟨⟨v1, y1⟩, h1, ha1⟩ := ha
    obtain ⟨⟨v2, y2⟩, h2, hb2⟩ := hb
    dsimp at ha1 hb2
    subst ha1
    have hacc1 : acc v1 = some y1 := (hprev_mem v1 y1).1 h1
    simp only [appendNewReps, List.mem_filterMap] at h2
    obtain ⟨p, -, hp⟩ := h2
    cases haccp : acc p.1 with
    | none =>
      simp only [haccp, Option.some.injEq, Prod.mk.injEq] at hp
      have hp1 : p.1 = v1 := hp.1.trans hb2
      rw [hp1] at haccp; rw [hacc1] at haccp; simp at haccp
    | some _ => simp [haccp] at hp
  refine ⟨by rw [List.map_append]; exact List.nodup_append.2 ⟨hprev_nd, hnew_nd, hdisj⟩, ?_⟩
  intro v y
  rw [List.mem_append, hprev_mem, addRepsFold_eq_merge hr]
  cases hacc : acc v with
  | some y₀ =>
    have hnot : (v, y) ∉ appendNewReps off acc reps := by
      simp only [appendNewReps, List.mem_filterMap, not_exists, not_and]
      intro p _ hp
      cases hpacc : acc p.1 with
      | none =>
        simp only [hpacc, Option.some.injEq, Prod.mk.injEq] at hp
        rw [hp.1] at hpacc; rw [hacc] at hpacc; simp at hpacc
      | some _ => simp [hpacc] at hp
    simp [hnot]
  | none =>
    simp only [reduceCtorEq, false_or, Option.map_eq_some_iff, appendNewReps, List.mem_filterMap]
    constructor
    · rintro ⟨⟨v', r⟩, hm, hp⟩
      cases hpacc : acc v' with
      | none =>
        simp only [hpacc, Option.some.injEq, Prod.mk.injEq] at hp
        rcases hp with ⟨hv', hy⟩
        subst hv'; subst hy
        exact ⟨r, (hr.2 v' r).1 hm, Nat.add_comm _ _⟩
      | some _ => simp [hpacc] at hp
    · rintro ⟨r, hP, rfl⟩
      exact ⟨(v, r), (hr.2 v r).2 hP, by simp [hacc, Nat.add_comm]⟩

theorem layeredRep_two_eq (P₁ P₂ : RepProj) (r₁ r₂ : List (ℕ × ℕ))
    (hr₁ : IsRepPairs P₁ r₁) (hr₂ : IsRepPairs P₂ r₂) :
    addRepsFold P₁.graph.n (addRepsFold 0 (fun _ => none) r₁) r₂ = layeredRep [P₁, P₂] := by
  funext v
  rw [addRepsFold_eq_merge hr₂, addRepsFold_eq_merge hr₁]
  simp only [layeredRep]
  cases P₁.rep v with
  | none =>
    cases P₂.rep v with
    | none => rfl
    | some y => simp
  | some x => simp

theorem layeredRep_three_eq (P₁ P₂ P₃ : RepProj) (r₁ r₂ r₃ : List (ℕ × ℕ))
    (hr₁ : IsRepPairs P₁ r₁) (hr₂ : IsRepPairs P₂ r₂) (hr₃ : IsRepPairs P₃ r₃) :
    addRepsFold (P₁.graph.n + P₂.graph.n)
      (addRepsFold P₁.graph.n (addRepsFold 0 (fun _ => none) r₁) r₂) r₃ =
      layeredRep [P₁, P₂, P₃] := by
  funext v
  rw [addRepsFold_eq_merge hr₃, layeredRep_two_eq P₁ P₂ r₁ r₂ hr₁ hr₂]
  simp only [layeredRep]
  cases P₁.rep v with
  | some x => simp
  | none =>
    cases P₂.rep v with
    | some x => simp
    | none =>
      cases P₃.rep v with
      | none => rfl
      | some y => simp; omega

theorem appendNewReps_length_le (off : ℕ) (acc : ℕ → Option ℕ) (reps : List (ℕ × ℕ)) :
    (appendNewReps off acc reps).length ≤ reps.length := by
  unfold appendNewReps
  induction reps with
  | nil => simp
  | cons p rest ih =>
    simp only [List.filterMap_cons, List.length_cons]
    cases acc p.1 with
    | none => simp; omega
    | some _ => simp; omega

/-! ## Concrete CSR-ordered layered graph `layeredBuiltGraph` -/

/-- Shifted intra-layer outgoing `(head, weight)` pairs of vertex `u'` in concrete layer `Gp`. -/
def layerIntraOut (Gp : Graph) (off u' : ℕ) : List (ℕ × ℤ) :=
  (outEdges Gp u').map fun e => (off + e.1, e.2)

/-- Inter-layer outgoing `(head, weight)` pairs of vertex `u'` in layer `P` to strictly later
representatives (`nextOff ≤ y`). -/
def layerInterOut (G : Graph) (P : RepProj) (rep : ℕ → Option ℕ) (nextOff u' : ℕ) : List (ℕ × ℤ) :=
  (outEdges G (P.proj u')).filterMap fun e =>
    match rep e.1 with
    | some y => if nextOff ≤ y then some (y, e.2) else none
    | none => none

/-- All edges emitted for vertex `off + u'` of layer `(P, Gp)`. -/
def layerVertEdges (G : Graph) (P : RepProj) (Gp : Graph) (rep : ℕ → Option ℕ)
    (off u' : ℕ) : List (ℕ × ℕ × ℤ) :=
  (layerIntraOut Gp off u' ++ layerInterOut G P rep (off + P.graph.n) u').map fun e =>
    (off + u', e.1, e.2)

/-- All edges emitted for layer `(P, Gp)` at offset `off`, in CSR vertex order. -/
def layerEdgesOf (G : Graph) (P : RepProj) (Gp : Graph) (rep : ℕ → Option ℕ)
    (off : ℕ) : List (ℕ × ℕ × ℤ) :=
  (List.range P.graph.n).flatMap (layerVertEdges G P Gp rep off)

/-- Concatenation of `layerEdgesOf` across all layers in `Ls`, starting at offset `off`. -/
def layeredBuiltEdges (G : Graph) (rep : ℕ → Option ℕ) :
    ℕ → List (RepProj × Graph) → List (ℕ × ℕ × ℤ)
  | _, [] => []
  | off, (P, Gp) :: rest =>
    layerEdgesOf G P Gp rep off ++ layeredBuiltEdges G rep (off + P.graph.n) rest

/-- Concrete CSR-ordered graph constructed by `layer2Prog`/`layer3Prog` from witnesses `Ls`. -/
def layeredBuiltGraph (G : Graph) (Ls : List (RepProj × Graph)) : Graph :=
  ⟨layeredN (Ls.map Prod.fst), layeredBuiltEdges G (layeredRep (Ls.map Prod.fst)) 0 Ls⟩

theorem mem_layerEdgesOf_fst {G : Graph} {P : RepProj} {Gp : Graph} {rep : ℕ → Option ℕ}
    {off : ℕ} {e : ℕ × ℕ × ℤ} (he : e ∈ layerEdgesOf G P Gp rep off) :
    off ≤ e.1 ∧ e.1 < off + P.graph.n := by
  simp only [layerEdgesOf, List.mem_flatMap, List.mem_range, layerVertEdges, List.mem_map] at he
  obtain ⟨u', hu', _, -, rfl⟩ := he
  omega

theorem mem_layeredBuiltEdges_fst_ge {G : Graph} {rep : ℕ → Option ℕ} {off : ℕ}
    {Ls : List (RepProj × Graph)} {e : ℕ × ℕ × ℤ} (he : e ∈ layeredBuiltEdges G rep off Ls) :
    off ≤ e.1 := by
  induction Ls generalizing off with
  | nil => simp [layeredBuiltEdges] at he
  | cons x rest ih =>
    rcases x with ⟨P, Gp⟩
    simp only [layeredBuiltEdges, List.mem_append] at he
    rcases he with h1 | h2
    · exact (mem_layerEdgesOf_fst h1).1
    · have := ih h2; omega

theorem filter_layerEdgesOf_eq {G : Graph} {P : RepProj} {Gp : Graph} {rep : ℕ → Option ℕ}
    {off u' : ℕ} (hu' : u' < P.graph.n) :
    ((layerEdgesOf G P Gp rep off).filter fun e => e.1 = off + u').map (fun e => (e.2.1, e.2.2)) =
      layerIntraOut Gp off u' ++ layerInterOut G P rep (off + P.graph.n) u' := by
  unfold layerEdgesOf
  rw [List.filter_flatMap]
  have hpart : ∀ k ∈ List.range P.graph.n,
      (layerVertEdges G P Gp rep off k).filter (fun e => e.1 = off + u') =
        if k = u' then layerVertEdges G P Gp rep off u' else [] := by
    intro k _
    by_cases hku : k = u'
    · subst hku
      simp only [↓reduceIte, layerVertEdges, List.filter_map, Function.comp_def, decide_true]
      simp
    · simp only [hku, ↓reduceIte, layerVertEdges, List.filter_map, Function.comp_def]
      have hne : off + k ≠ off + u' := by omega
      rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
      intro _ _; simp [hku]
  rw [List.flatMap_congr hpart]
  have hflat : (List.range P.graph.n).flatMap
      (fun k => if k = u' then layerVertEdges G P Gp rep off u' else []) =
      layerVertEdges G P Gp rep off u' := by
    have hsplit : List.range P.graph.n =
        List.range u' ++ [u'] ++ (List.range (P.graph.n - u' - 1)).map (· + (u' + 1)) := by
      apply List.ext_getElem (by simp; omega)
      intro i hi _
      simp only [List.length_range] at hi
      by_cases h1 : i < u'
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
        simp
      · by_cases h2 : i = u'
        · subst h2
          rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
          simp
        · rw [List.getElem_append_right (by simp; omega)]
          simp only [List.length_append, List.length_range, List.length_singleton,
            List.getElem_map, List.getElem_range]
          omega
    rw [hsplit, List.flatMap_append, List.flatMap_append]
    have hL : (List.range u').flatMap
        (fun k => if k = u' then layerVertEdges G P Gp rep off u' else []) = [] := by
      rw [List.flatMap_eq_nil_iff]
      intro k hk; rw [List.mem_range] at hk; simp [Nat.ne_of_lt hk]
    have hR : ((List.range (P.graph.n - u' - 1)).map (· + (u' + 1))).flatMap
        (fun k => if k = u' then layerVertEdges G P Gp rep off u' else []) = [] := by
      rw [List.flatMap_eq_nil_iff]
      intro k hk; rw [List.mem_map] at hk
      obtain ⟨j, -, rfl⟩ := hk
      simp [show j + (u' + 1) ≠ u' by omega]
    rw [hL, hR]; simp
  rw [hflat]
  simp [layerVertEdges, List.map_map, Function.comp_def]

theorem outEdges_layeredBuiltEdges_aux {G : Graph} {rep : ℕ → Option ℕ} {off : ℕ}
    {Ls : List (RepProj × Graph)} {i u' : ℕ} (hi : i < Ls.length)
    (hu' : u' < Ls[i].1.graph.n) :
    ((layeredBuiltEdges G rep off Ls).filter fun e =>
        e.1 = off + layerOffset (Ls.map Prod.fst) i + u').map (fun e => (e.2.1, e.2.2)) =
      layerIntraOut Ls[i].2 (off + layerOffset (Ls.map Prod.fst) i) u' ++
        layerInterOut G Ls[i].1 rep (off + layerOffset (Ls.map Prod.fst) i + Ls[i].1.graph.n) u' := by
  induction Ls generalizing off i with
  | nil => simp at hi
  | cons x rest ih =>
    rcases x with ⟨P, Gp⟩
    cases i with
    | zero =>
      simp only [List.map_cons, layerOffset_zero, Nat.add_zero, List.getElem_cons_zero,
        layeredBuiltEdges, List.filter_append, List.map_append]
      have hrest : (layeredBuiltEdges G rep (off + P.graph.n) rest).filter
          (fun e => e.1 = off + u') = [] := by
        rw [List.filter_eq_nil_iff]
        intro e he
        have hge := mem_layeredBuiltEdges_fst_ge he
        simp only [decide_eq_true_eq]
        simp only [List.getElem_cons_zero] at hu'
        omega
      rw [hrest, List.map_nil, List.append_nil]
      exact filter_layerEdgesOf_eq hu'
    | succ i =>
      simp only [List.map_cons, layerOffset_cons_succ, List.getElem_cons_succ,
        layeredBuiltEdges, List.filter_append, List.map_append]
      have hhead : (layerEdgesOf G P Gp rep off).filter
          (fun e => e.1 = off + (P.graph.n + layerOffset (rest.map Prod.fst) i) + u') = [] := by
        rw [List.filter_eq_nil_iff]
        intro e he
        have hlt := (mem_layerEdgesOf_fst he).2
        simp only [decide_eq_true_eq]
        omega
      rw [hhead, List.map_nil, List.nil_append]
      have hi' : i < rest.length := by simpa using hi
      have h1 := ih (off := off + P.graph.n) hi' hu'
      simpa [Nat.add_assoc] using h1

/-- Exact `outEdges` of `layeredBuiltGraph G Ls` at layer `i`, local vertex `u'`. -/
theorem outEdges_layeredBuiltGraph {G : Graph} {Ls : List (RepProj × Graph)} {i u' : ℕ}
    (hi : i < Ls.length) (hu' : u' < Ls[i].1.graph.n) :
    outEdges (layeredBuiltGraph G Ls) (layerOffset (Ls.map Prod.fst) i + u') =
      layerIntraOut Ls[i].2 (layerOffset (Ls.map Prod.fst) i) u' ++
        layerInterOut G Ls[i].1 (layeredRep (Ls.map Prod.fst))
          (layerOffset (Ls.map Prod.fst) i + Ls[i].1.graph.n) u' := by
  simpa [outEdges, layeredBuiltGraph, Nat.zero_add] using
    outEdges_layeredBuiltEdges_aux (G := G) (rep := layeredRep (Ls.map Prod.fst))
      (off := 0) hi hu'

private theorem perm_flatMap_append {α β : Type*} (l : List α) (f g : α → List β) :
    (l.flatMap fun x => f x ++ g x).Perm (l.flatMap f ++ l.flatMap g) := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.flatMap_cons]
    refine (List.Perm.append_left _ ih).trans ?_
    simp only [List.append_assoc]
    apply List.Perm.append_left
    rw [← List.append_assoc (g a), ← List.append_assoc (rest.flatMap f)]
    exact List.Perm.append_right _ List.perm_append_comm

private theorem layerInterOut_eq_filterMap (G : Graph) (P : RepProj) (rep : ℕ → Option ℕ)
    (off u' : ℕ) :
    (layerInterOut G P rep (off + P.graph.n) u').map (fun e => (off + u', e.1, e.2)) =
      G.edges.filterMap fun e =>
        if e.1 = P.proj u' then
          match rep e.2.1 with
          | some y => if off + P.graph.n ≤ y then some (off + u', y, e.2.2) else none
          | none => none
        else none := by
  unfold layerInterOut outEdges
  rw [List.map_filterMap, List.filterMap_map, List.filterMap_filter]
  apply List.filterMap_congr
  intro e _
  by_cases h : e.1 = P.proj u'
  · simp only [h, ↓reduceIte, decide_true, Function.comp_def]
    cases rep e.2.1 with
    | none => rfl
    | some y =>
      by_cases hy : off + P.graph.n ≤ y <;> simp [hy]
  · simp [h]

private theorem layerEdgesOf_perm {G : Graph} {P : RepProj} {Gp : Graph} {rep : ℕ → Option ℕ}
    {off : ℕ} (hSame : SameGraph Gp P.graph) (hEv : EdgesValid Gp) :
    (layerEdgesOf G P Gp rep off).Perm
      ((P.graph.edges.map fun e => (off + e.1, off + e.2.1, e.2.2)) ++
        (List.range P.graph.n).flatMap fun u' =>
          G.edges.filterMap fun e =>
            if e.1 = P.proj u' then
              match rep e.2.1 with
              | some y => if off + P.graph.n ≤ y then some (off + u', y, e.2.2) else none
              | none => none
            else none) := by
  unfold layerEdgesOf layerVertEdges
  have h1 : (List.range P.graph.n).flatMap
      (fun u' => (layerIntraOut Gp off u' ++ layerInterOut G P rep (off + P.graph.n) u').map
        fun e => (off + u', e.1, e.2)) =
      (List.range P.graph.n).flatMap
        (fun u' =>
          (layerIntraOut Gp off u').map (fun e => (off + u', e.1, e.2)) ++
          (layerInterOut G P rep (off + P.graph.n) u').map (fun e => (off + u', e.1, e.2))) := by
    apply List.flatMap_congr; intro u' _; rw [List.map_append]
  rw [h1]
  refine (perm_flatMap_append _ _ _).trans ?_
  apply List.Perm.append
  · have hintra : (List.range P.graph.n).flatMap
        (fun u' => (layerIntraOut Gp off u').map fun e => (off + u', e.1, e.2)) =
        (csrEdges Gp).map fun e => (off + e.1, off + e.2.1, e.2.2) := by
      rw [← hSame.1]
      unfold csrEdges layerIntraOut
      rw [List.map_flatMap]
      apply List.flatMap_congr; intro u' _
      simp [List.map_map, Function.comp_def]
    rw [hintra]
    exact ((csrEdges_perm hEv).trans hSame.2).map _
  · refine List.Perm.of_eq ?_
    apply List.flatMap_congr; intro u' _
    exact layerInterOut_eq_filterMap G P rep off u'

/-- `layeredBuiltGraph G Ls` is equivalent up to edge order (`SameGraph`) to
`(layeredProj G (Ls.map Prod.fst)).graph`. -/
theorem sameGraph_layeredBuiltGraph {G : Graph} {Ls : List (RepProj × Graph)}
    (hSame : ∀ p ∈ Ls, SameGraph p.2 p.1.graph)
    (hEv : ∀ p ∈ Ls, EdgesValid p.2) :
    SameGraph (layeredBuiltGraph G Ls) (layeredProj G (Ls.map Prod.fst)).graph := by
  refine ⟨rfl, ?_⟩
  let Ps := Ls.map Prod.fst
  let rep := layeredRep Ps
  suffices haux : ∀ (k : ℕ) (sub : List (RepProj × Graph)),
      (∀ p ∈ sub, SameGraph p.2 p.1.graph) →
      (∀ p ∈ sub, EdgesValid p.2) →
      (layeredBuiltEdges G rep k sub).Perm
        (((List.range sub.length).flatMap fun i =>
            match sub[i]? with
            | none => []
            | some (P, _) =>
              let off := k + layerOffset (sub.map Prod.fst) i
              P.graph.edges.map fun e => (off + e.1, off + e.2.1, e.2.2)) ++
         ((List.range sub.length).flatMap fun i =>
            match sub[i]? with
            | none => []
            | some (P, _) =>
              let off := k + layerOffset (sub.map Prod.fst) i
              (List.range P.graph.n).flatMap fun u' =>
                G.edges.filterMap fun e =>
                  if e.1 = P.proj u' then
                    match rep e.2.1 with
                    | some y => if off + P.graph.n ≤ y then some (off + u', y, e.2.2) else none
                    | none => none
                  else none)) by
    have h0 := haux 0 Ls hSame hEv
    have hintra_eq : ((List.range Ls.length).flatMap fun i =>
        match Ls[i]? with
        | none => []
        | some (P, _) =>
          let off := 0 + layerOffset (Ls.map Prod.fst) i
          P.graph.edges.map fun e => (off + e.1, off + e.2.1, e.2.2)) =
        layeredIntraEdges Ps := by
      unfold layeredIntraEdges
      simp only [Ps, List.length_map]
      apply List.flatMap_congr; intro i hi
      rw [List.mem_range] at hi
      have hiM : i < (Ls.map Prod.fst).length := by simp [hi]
      rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hiM]
      simp
    have hinter_eq : ((List.range Ls.length).flatMap fun i =>
        match Ls[i]? with
        | none => []
        | some (P, _) =>
          let off := 0 + layerOffset (Ls.map Prod.fst) i
          (List.range P.graph.n).flatMap fun u' =>
            G.edges.filterMap fun e =>
              if e.1 = P.proj u' then
                match rep e.2.1 with
                | some y => if off + P.graph.n ≤ y then some (off + u', y, e.2.2) else none
                | none => none
              else none) =
        layeredInterEdges G Ps := by
      unfold layeredInterEdges
      simp only [Ps, rep, List.length_map]
      apply List.flatMap_congr; intro i hi
      rw [List.mem_range] at hi
      have hiM : i < (Ls.map Prod.fst).length := by simp [hi]
      rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hiM]
      simp; rfl
    rw [hintra_eq, hinter_eq] at h0
    exact h0
  intro k sub
  induction sub generalizing k with
  | nil => intro _ _; simp [layeredBuiltEdges]
  | cons x rest ih =>
    intro hS hE
    rcases x with ⟨P, Gp⟩
    have hS0 : SameGraph Gp P.graph := hS (P, Gp) (by simp)
    have hE0 : EdgesValid Gp := hE (P, Gp) (by simp)
    have hSrest : ∀ p ∈ rest, SameGraph p.2 p.1.graph := fun p hp => hS p (by simp [hp])
    have hErest : ∀ p ∈ rest, EdgesValid p.2 := fun p hp => hE p (by simp [hp])
    simp only [layeredBuiltEdges]
    have hhead := layerEdgesOf_perm (G := G) (rep := rep) (off := k) hS0 hE0
    have htail := ih (k + P.graph.n) hSrest hErest
    have hcomb : (layerEdgesOf G P Gp rep k ++ layeredBuiltEdges G rep (k + P.graph.n) rest).Perm
        (((P.graph.edges.map fun e => (k + e.1, k + e.2.1, e.2.2)) ++
          ((List.range rest.length).flatMap fun i =>
            match rest[i]? with
            | none => []
            | some (Q, _) =>
              let off := k + P.graph.n + layerOffset (rest.map Prod.fst) i
              Q.graph.edges.map fun e => (off + e.1, off + e.2.1, e.2.2))) ++
         (((List.range P.graph.n).flatMap fun u' =>
            G.edges.filterMap fun e =>
              if e.1 = P.proj u' then
                match rep e.2.1 with
                | some y => if k + P.graph.n ≤ y then some (k + u', y, e.2.2) else none
                | none => none
              else none) ++
          ((List.range rest.length).flatMap fun i =>
            match rest[i]? with
            | none => []
            | some (Q, _) =>
              let off := k + P.graph.n + layerOffset (rest.map Prod.fst) i
              (List.range Q.graph.n).flatMap fun u' =>
                G.edges.filterMap fun e =>
                  if e.1 = Q.proj u' then
                    match rep e.2.1 with
                    | some y => if off + Q.graph.n ≤ y then some (off + u', y, e.2.2) else none
                    | none => none
                  else none))) := by
      refine (hhead.append htail).trans ?_
      simp only [List.append_assoc]
      apply List.Perm.append_left
      rw [← List.append_assoc _ _ _, ← List.append_assoc _ _ _]
      apply List.Perm.append_right
      exact List.perm_append_comm
    refine hcomb.trans (List.Perm.of_eq ?_)
    congr 1
    · rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
      simp only [List.getElem?_cons_zero, List.map_cons, layerOffset_zero, Nat.add_zero]
      congr 1
      apply List.flatMap_congr; intro i _
      simp only [List.getElem?_cons_succ, layerOffset_cons_succ, Nat.add_assoc]
    · rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
      simp only [List.getElem?_cons_zero, List.map_cons, layerOffset_zero, Nat.add_zero]
      congr 1
      apply List.flatMap_congr; intro i _
      simp only [List.getElem?_cons_succ, layerOffset_cons_succ, Nat.add_assoc]

/-- `layeredBuiltGraph G Ls` has all edge endpoints `< layeredN (Ls.map Prod.fst)`. -/
theorem edgesValid_layeredBuiltGraph {G : Graph} {A : Finset ℕ} {Ls : List (RepProj × Graph)}
    (hValid : ∀ p ∈ Ls, p.1.IsValid (G.induce A))
    (hSame : ∀ p ∈ Ls, SameGraph p.2 p.1.graph) :
    EdgesValid (layeredBuiltGraph G Ls) := by
  have hEv : ∀ p ∈ Ls, EdgesValid p.2 := fun p hp =>
    (hSame p hp).edgesValid.2 (EdgesValid.of_isValid (hValid p hp).1)
  have hS := sameGraph_layeredBuiltGraph (G := G) hSame hEv
  rw [hS.edgesValid]
  intro e he
  simp only [layeredProj, List.mem_append] at he
  rcases he with h1 | h2
  · simp only [layeredIntraEdges, List.mem_flatMap, List.mem_range] at h1
    obtain ⟨i, hi, he'⟩ := h1
    rw [List.getElem?_eq_getElem hi] at he'
    simp only [List.mem_map] at he'
    obtain ⟨e₀, he₀, rfl⟩ := he'
    have hi' : i < Ls.length := by simpa using hi
    have hPs : (Ls.map Prod.fst)[i].IsValid (G.induce A) := by
      simpa using hValid Ls[i] (List.getElem_mem hi')
    have hev := hPs.1.1 e₀ he₀
    exact ⟨layerOffset_add_lt_layeredN hi hev.1, layerOffset_add_lt_layeredN hi hev.2⟩
  · simp only [layeredInterEdges, List.mem_flatMap, List.mem_range] at h2
    obtain ⟨i, hi, hrest⟩ := h2
    rw [List.getElem?_eq_getElem hi] at hrest
    simp only [List.mem_flatMap, List.mem_range, List.mem_filterMap] at hrest
    obtain ⟨u', hu', e₀, -, hf⟩ := hrest
    split_ifs at hf with h1
    cases hrep : layeredRep (Ls.map Prod.fst) e₀.2.1 with
    | none => simp [hrep] at hf
    | some y =>
      simp only [hrep] at hf
      split_ifs at hf with hle
      simp only [Option.some.injEq] at hf
      subst hf
      have hPs : ∀ P ∈ Ls.map Prod.fst, P.IsValid (G.induce A) := by
        intro P hP; rw [List.mem_map] at hP; obtain ⟨p, hp, rfl⟩ := hP; exact hValid p hp
      exact ⟨layerOffset_add_lt_layeredN hi hu', (layeredRep_valid hPs hrep).1⟩

private theorem list_sum_map_range (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ u ∈ Finset.range n, f u := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      Finset.sum_range_succ, ih]

/-- Upper bound on the number of edges in `layeredBuiltGraph G Ls`. -/
theorem m_layeredBuiltGraph_le {G : Graph} {Ls : List (RepProj × Graph)}
    (hSame : ∀ p ∈ Ls, SameGraph p.2 p.1.graph)
    (hEv : ∀ p ∈ Ls, EdgesValid p.2) :
    (layeredBuiltGraph G Ls).m ≤
      ((Ls.map Prod.fst).map (·.graph.m)).sum +
        ((Ls.map Prod.fst).map (projOutDegSum G)).sum := by
  let rep := layeredRep (Ls.map Prod.fst)
  suffices h : ∀ (off : ℕ) (sub : List (RepProj × Graph)),
      (∀ p ∈ sub, SameGraph p.2 p.1.graph) →
      (∀ p ∈ sub, EdgesValid p.2) →
      (layeredBuiltEdges G rep off sub).length ≤
        ((sub.map Prod.fst).map (·.graph.m)).sum +
          ((sub.map Prod.fst).map (projOutDegSum G)).sum from
    h 0 Ls hSame hEv
  intro off sub
  induction sub generalizing off with
  | nil => intro _ _; simp [layeredBuiltEdges]
  | cons x rest ih =>
    intro hS hE
    rcases x with ⟨P, Gp⟩
    have hS0 : SameGraph Gp P.graph := hS (P, Gp) (by simp)
    have hE0 : EdgesValid Gp := hE (P, Gp) (by simp)
    have htail := ih (off + P.graph.n) (fun p hp => hS p (by simp [hp]))
      (fun p hp => hE p (by simp [hp]))
    have hhead : (layerEdgesOf G P Gp rep off).length ≤ P.graph.m + projOutDegSum G P := by
      unfold layerEdgesOf
      rw [List.length_flatMap]
      have hsum : ((List.range P.graph.n).map fun u' =>
          (layerVertEdges G P Gp rep off u').length) =
          (List.range P.graph.n).map fun u' =>
            (layerIntraOut Gp off u').length +
              (layerInterOut G P rep (off + P.graph.n) u').length := by
        apply List.map_congr_left; intro u' _
        simp [layerVertEdges]
      rw [hsum, List.sum_map_add]
      apply Nat.add_le_add
      · have hintra : ((List.range P.graph.n).map fun u' => (layerIntraOut Gp off u').length).sum =
            Gp.m := by
          rw [← hS0.1]
          have hlen : (csrEdges Gp).length = Gp.m := (csrEdges_perm hE0).length_eq
          rw [← hlen]
          unfold csrEdges layerIntraOut
          rw [List.length_flatMap]
          congr 1; apply List.map_congr_left; intro u' _; simp
        rw [hintra, hS0.m]
      · unfold projOutDegSum
        rw [list_sum_map_range]
        exact Finset.sum_le_sum fun u' _ => by
          unfold layerInterOut
          calc ((outEdges G (P.proj u')).filterMap _).length
              ≤ (outEdges G (P.proj u')).length := List.length_filterMap_le _ _
            _ = G.outDeg (P.proj u') := length_outEdges G (P.proj u')
    simp only [layeredBuiltEdges, List.length_append, List.map_cons, List.sum_cons]
    omega

/-- `projList` of `layeredProj` splits along `Ps`. -/
theorem projList_layeredProj_cons (G : Graph) (P : RepProj) (rest : List RepProj) :
    projList (layeredProj G (P :: rest)) = projList P ++ projList (layeredProj G rest) := by
  unfold projList layeredProj
  simp only [layeredN, List.map_cons, List.sum_cons]
  rw [List.range_add, List.map_append, List.map_map]
  congr 1
  · apply List.map_congr_left; intro x hx
    rw [List.mem_range] at hx
    simp [layeredProjMap, hx]
  · apply List.map_congr_left; intro x _
    simp only [Function.comp_def, layeredProjMap]
    split_ifs with h
    · omega
    · simp

theorem projList_layeredProj_nil (G : Graph) : projList (layeredProj G []) = [] := by
  simp [projList, layeredProj, layeredN]

end NegSSSP.PathCover
