module

public import NegSSSP.PathCover.Prog.LayerMath

/-!
# Inner edge-scanning loops for `layeredProj`

This file defines and verifies the three raw-array inner loops used per vertex in `layeredProj`:

* `layerCountVertex`: counts inter-layer edges `e ∈ [lo, hi)` of `G` whose target `v = bG[e]`
  satisfies `nextOff < mark[v]`, in `O(hi - lo + 1)`.
* `layerFillIntra`: copies intra-layer edges `e ∈ [lo, hi)` of a layer `P` into `(bOut, wtOut)`
  with targets shifted by `off`, in `O(hi - lo + 1)`.
* `layerFillInter`: appends inter-layer edges `e ∈ [lo, hi)` of `G` with `nextOff < mark[bG[e]]`
  (target `mark[v] - 1`, weight `wtG[e]`) into `(bOut, wtOut)`, in `O(hi - lo + 1)`.

It also proves the bridge lemmas equating these raw-list operations on CSR arrays of `G` and `Gp`
with `layerIntraOut` and `layerInterOut`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std NegSSSP.Graph NegSSSP.Wram

namespace NegSSSP.PathCover

/-! ## Pure list helpers for inter-layer filtering -/

/-- Number of positions `e ∈ [lo, hi)` with `nextOff < marks.getD (bs.getD e 0) 0`. -/
def interCount (bs marks : List ℕ) (lo hi nextOff : ℕ) : ℕ :=
  ((List.range (hi - lo)).filter fun k => nextOff < marks.getD (bs.getD (lo + k) 0) 0).length

/-- Filtered target list `marks[bs[e]] - 1` for `e ∈ [lo, hi)` with `nextOff < marks[bs[e]]`. -/
def interTargets (bs marks : List ℕ) (lo hi nextOff : ℕ) : List ℕ :=
  (List.range (hi - lo)).filterMap fun k =>
    let mv := marks.getD (bs.getD (lo + k) 0) 0
    if nextOff < mv then some (mv - 1) else none

/-- Filtered weight list `wts[e]` for `e ∈ [lo, hi)` with `nextOff < marks[bs[e]]`. -/
def interWeights (bs wts marks : List ℕ) (lo hi nextOff : ℕ) : List ℕ :=
  (List.range (hi - lo)).filterMap fun k =>
    let mv := marks.getD (bs.getD (lo + k) 0) 0
    if nextOff < mv then some (wts.getD (lo + k) 0) else none

theorem interCount_self (bs marks : List ℕ) (lo nextOff : ℕ) :
    interCount bs marks lo lo nextOff = 0 := by
  simp [interCount]

theorem interTargets_self (bs marks : List ℕ) (lo nextOff : ℕ) :
    interTargets bs marks lo lo nextOff = [] := by
  simp [interTargets]

theorem interWeights_self (bs wts marks : List ℕ) (lo nextOff : ℕ) :
    interWeights bs wts marks lo lo nextOff = [] := by
  simp [interWeights]

theorem length_interTargets (bs marks : List ℕ) (lo hi nextOff : ℕ) :
    (interTargets bs marks lo hi nextOff).length = interCount bs marks lo hi nextOff := by
  unfold interTargets interCount
  generalize List.range (hi - lo) = l
  induction l with
  | nil => simp
  | cons k rest ih =>
    simp only [List.filterMap_cons, List.filter_cons]
    by_cases h : nextOff < marks.getD (bs.getD (lo + k) 0) 0
    · simp only [h, ↓reduceIte, decide_true, List.length_cons, ih]
    · simp only [h, ↓reduceIte, decide_false, Bool.false_eq_true, ih]

theorem length_interWeights (bs wts marks : List ℕ) (lo hi nextOff : ℕ) :
    (interWeights bs wts marks lo hi nextOff).length = interCount bs marks lo hi nextOff := by
  unfold interWeights interCount
  generalize List.range (hi - lo) = l
  induction l with
  | nil => simp
  | cons k rest ih =>
    simp only [List.filterMap_cons, List.filter_cons]
    by_cases h : nextOff < marks.getD (bs.getD (lo + k) 0) 0
    · simp only [h, ↓reduceIte, decide_true, List.length_cons, ih]
    · simp only [h, ↓reduceIte, decide_false, Bool.false_eq_true, ih]

theorem interCount_mono {bs marks : List ℕ} {lo e hi nextOff : ℕ} (hle : lo ≤ e) (he : e ≤ hi) :
    interCount bs marks lo e nextOff ≤ interCount bs marks lo hi nextOff := by
  unfold interCount
  have hsplit : hi - lo = (e - lo) + (hi - e) := by omega
  rw [hsplit, List.range_add, List.filter_append, List.length_append]
  omega

theorem interCount_le (bs marks : List ℕ) (lo hi nextOff : ℕ) :
    interCount bs marks lo hi nextOff ≤ hi - lo := by
  unfold interCount
  calc ((List.range (hi - lo)).filter _).length ≤ (List.range (hi - lo)).length :=
        List.length_filter_le _ _
    _ = hi - lo := List.length_range

theorem interCount_succ {bs marks : List ℕ} {lo e nextOff : ℕ} (hle : lo ≤ e) :
    interCount bs marks lo (e + 1) nextOff =
      interCount bs marks lo e nextOff +
        if nextOff < marks.getD (bs.getD e 0) 0 then 1 else 0 := by
  unfold interCount
  have hsub : e + 1 - lo = (e - lo) + 1 := by omega
  rw [hsub, List.range_succ, List.filter_append, List.length_append, List.filter_singleton]
  have hadd : lo + (e - lo) = e := by omega
  rw [hadd]
  by_cases h : nextOff < marks.getD (bs.getD e 0) 0
  · simp only [h, ↓reduceIte, decide_true, Bool.cond_true, List.length_singleton]
  · simp only [h, ↓reduceIte, decide_false, Bool.cond_false, List.length_nil]

theorem interTargets_succ {bs marks : List ℕ} {lo e nextOff : ℕ} (hle : lo ≤ e) :
    interTargets bs marks lo (e + 1) nextOff =
      interTargets bs marks lo e nextOff ++
        let mv := marks.getD (bs.getD e 0) 0
        if nextOff < mv then [mv - 1] else [] := by
  unfold interTargets
  have hsub : e + 1 - lo = (e - lo) + 1 := by omega
  rw [hsub, List.range_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
  have hadd : lo + (e - lo) = e := by omega
  rw [hadd]
  dsimp only
  split_ifs <;> rfl

theorem interWeights_succ {bs wts marks : List ℕ} {lo e nextOff : ℕ} (hle : lo ≤ e) :
    interWeights bs wts marks lo (e + 1) nextOff =
      interWeights bs wts marks lo e nextOff ++
        if nextOff < marks.getD (bs.getD e 0) 0 then [wts.getD e 0] else [] := by
  unfold interWeights
  have hsub : e + 1 - lo = (e - lo) + 1 := by omega
  rw [hsub, List.range_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
  have hadd : lo + (e - lo) = e := by omega
  rw [hadd]
  dsimp only
  split_ifs <;> rfl

/-! ## CSR bridge lemmas for `layerIntraOut` and `layerInterOut` -/

private theorem range_filterMap_eq_list_filterMap {α β : Type*} [Inhabited α] (l : List α)
    (f : α → Option β) :
    (List.range l.length).filterMap (fun k => f (l.getD k default)) = l.filterMap f := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.filterMap_cons, List.filterMap_map]
    simp only [List.getD_cons_zero, List.filterMap_cons]
    have hrest : (fun k => f ((a :: rest).getD (k + 1) default)) =
        fun k => f (rest.getD k default) := by
      funext k; simp
    change (match f a with | none => _ | some b => b :: _) = _
    cases f a with
    | none => simpa [Function.comp_def, hrest] using ih
    | some b => simpa [Function.comp_def, hrest] using ih

theorem interTargets_csr_eq {G : Graph} (hG : EdgesValid G) {P : RepProj} {rep : ℕ → Option ℕ}
    {nextOff u' : ℕ} (hu : P.proj u' < G.n) :
    interTargets (targets G.n (outAdj G)) (repMarkArr G.n rep)
      (start (outAdj G) (P.proj u')) (start (outAdj G) (P.proj u' + 1)) nextOff =
      (layerInterOut G P rep nextOff u').map Prod.fst := by
  unfold interTargets layerInterOut
  have hdiff : start (outAdj G) (P.proj u' + 1) - start (outAdj G) (P.proj u') =
      (outEdges G (P.proj u')).length := by
    rw [start_succ, length_outAdj, length_outEdges]; omega
  rw [hdiff, List.map_filterMap]
  have hcongr : (List.range (outEdges G (P.proj u')).length).filterMap
      (fun k =>
        let mv := (repMarkArr G.n rep).getD
          ((targets G.n (outAdj G)).getD (start (outAdj G) (P.proj u') + k) 0) 0
        if nextOff < mv then some (mv - 1) else none) =
      (List.range (outEdges G (P.proj u')).length).filterMap
        (fun k =>
          let e := (outEdges G (P.proj u')).getD k (0, 0)
          (match rep e.1 with
            | some y => if nextOff ≤ y then some (y, e.2) else none
            | none => none).map Prod.fst) := by
    apply List.filterMap_congr
    intro k hk
    rw [List.mem_range] at hk
    rw [targets_outAdj_getD hu hk]
    have hmem : (outEdges G (P.proj u')).getD k (0, 0) ∈ outEdges G (P.proj u') := by
      rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
    have hvlt : ((outEdges G (P.proj u')).getD k (0, 0)).1 < G.n :=
      (hG _ (mem_outEdges_iff.1 hmem)).2
    rw [repMarkArr_getD hvlt]
    dsimp only
    cases rep ((outEdges G (P.proj u')).getD k (0, 0)).1 with
    | none => simp
    | some y =>
      by_cases hle : nextOff ≤ y
      · have hlt : nextOff < y + 1 := by omega
        simp [hle, hlt]
      · have hlt : ¬ nextOff < y + 1 := by omega
        simp [hle, hlt]
  rw [hcongr]
  exact range_filterMap_eq_list_filterMap (outEdges G (P.proj u'))
    (fun e =>
      (match rep e.1 with
        | some y => if nextOff ≤ y then some (y, e.2) else none
        | none => none).map Prod.fst)

theorem interWeights_csr_eq {G : Graph} (hG : EdgesValid G) {P : RepProj} {rep : ℕ → Option ℕ}
    {nextOff u' : ℕ} (hu : P.proj u' < G.n) :
    interWeights (targets G.n (outAdj G)) (wTargetsNat G) (repMarkArr G.n rep)
      (start (outAdj G) (P.proj u')) (start (outAdj G) (P.proj u' + 1)) nextOff =
      ((layerInterOut G P rep nextOff u').map Prod.snd).map Int.toNat := by
  unfold interWeights layerInterOut
  have hdiff : start (outAdj G) (P.proj u' + 1) - start (outAdj G) (P.proj u') =
      (outEdges G (P.proj u')).length := by
    rw [start_succ, length_outAdj, length_outEdges]; omega
  rw [hdiff, List.map_map, List.map_filterMap]
  have hcongr : (List.range (outEdges G (P.proj u')).length).filterMap
      (fun k =>
        let mv := (repMarkArr G.n rep).getD
          ((targets G.n (outAdj G)).getD (start (outAdj G) (P.proj u') + k) 0) 0
        if nextOff < mv then some ((wTargetsNat G).getD (start (outAdj G) (P.proj u') + k) 0)
        else none) =
      (List.range (outEdges G (P.proj u')).length).filterMap
        (fun k =>
          let e := (outEdges G (P.proj u')).getD k (0, 0)
          (match rep e.1 with
            | some y => if nextOff ≤ y then some (y, e.2) else none
            | none => none).map (Int.toNat ∘ Prod.snd)) := by
    apply List.filterMap_congr
    intro k hk
    rw [List.mem_range] at hk
    rw [targets_outAdj_getD hu hk, wTargetsNat_getD hu hk]
    have hmem : (outEdges G (P.proj u')).getD k (0, 0) ∈ outEdges G (P.proj u') := by
      rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
    have hvlt : ((outEdges G (P.proj u')).getD k (0, 0)).1 < G.n :=
      (hG _ (mem_outEdges_iff.1 hmem)).2
    rw [repMarkArr_getD hvlt]
    dsimp only
    cases rep ((outEdges G (P.proj u')).getD k (0, 0)).1 with
    | none => simp
    | some y =>
      by_cases hle : nextOff ≤ y
      · have hlt : nextOff < y + 1 := by omega
        simp [hle, hlt]
      · have hlt : ¬ nextOff < y + 1 := by omega
        simp [hle, hlt]
  rw [hcongr]
  exact range_filterMap_eq_list_filterMap (outEdges G (P.proj u'))
    (fun e =>
      (match rep e.1 with
        | some y => if nextOff ≤ y then some (y, e.2) else none
        | none => none).map (Int.toNat ∘ Prod.snd))

theorem interCount_csr_eq {G : Graph} (hG : EdgesValid G) {P : RepProj} {rep : ℕ → Option ℕ}
    {nextOff u' : ℕ} (hu : P.proj u' < G.n) :
    interCount (targets G.n (outAdj G)) (repMarkArr G.n rep)
      (start (outAdj G) (P.proj u')) (start (outAdj G) (P.proj u' + 1)) nextOff =
      (layerInterOut G P rep nextOff u').length := by
  rw [← length_interTargets, interTargets_csr_eq hG hu, List.length_map]

theorem intraTargets_csr_eq {Gp : Graph} (hGp : EdgesValid Gp) {off u' : ℕ} (hu' : u' < Gp.n) :
    (((targets Gp.n (outAdj Gp)).drop (start (outAdj Gp) u')).take
      (start (outAdj Gp) (u' + 1) - start (outAdj Gp) u')).map (off + ·) =
      (layerIntraOut Gp off u').map Prod.fst := by
  have hdiff : start (outAdj Gp) (u' + 1) - start (outAdj Gp) u' = (outEdges Gp u').length := by
    rw [start_succ, length_outAdj, length_outEdges]; omega
  rw [hdiff]
  have hlen_t : (targets Gp.n (outAdj Gp)).length = Gp.m := length_targets_outAdj hGp
  have hmono : start (outAdj Gp) (u' + 1) ≤ Gp.m := by
    rw [← start_outAdj_n hGp]; exact start_mono (outAdj Gp) (by omega)
  have hstart : start (outAdj Gp) u' + (outEdges Gp u').length ≤ (targets Gp.n (outAdj Gp)).length := by
    rw [hlen_t]
    rw [start_succ, length_outAdj, ← length_outEdges] at hmono
    omega
  apply List.ext_getElem
  · simp only [List.length_map, List.length_take, List.length_drop, layerIntraOut,
      List.length_map]
    omega
  · intro k hk _
    have hk' : k < (outEdges Gp u').length := by
      simp only [List.length_map, List.length_take, List.length_drop] at hk; omega
    simp only [List.getElem_map, List.getElem_take, List.getElem_drop, layerIntraOut]
    have hget := targets_outAdj_getD hu' hk'
    have hidx : start (outAdj Gp) u' + k < (targets Gp.n (outAdj Gp)).length := by omega
    rw [List.getD_eq_getElem _ _ hidx, List.getD_eq_getElem _ _ hk'] at hget
    rw [hget]

theorem intraWeights_csr_eq {Gp : Graph} (hGp : EdgesValid Gp) {off u' : ℕ} (hu' : u' < Gp.n) :
    ((wTargetsNat Gp).drop (start (outAdj Gp) u')).take
      (start (outAdj Gp) (u' + 1) - start (outAdj Gp) u') =
      ((layerIntraOut Gp off u').map Prod.snd).map Int.toNat := by
  have hdiff : start (outAdj Gp) (u' + 1) - start (outAdj Gp) u' = (outEdges Gp u').length := by
    rw [start_succ, length_outAdj, length_outEdges]; omega
  rw [hdiff]
  have hlen_w : (wTargetsNat Gp).length = Gp.m := length_wTargetsNat_eq hGp
  have hmono : start (outAdj Gp) (u' + 1) ≤ Gp.m := by
    rw [← start_outAdj_n hGp]; exact start_mono (outAdj Gp) (by omega)
  have hstart : start (outAdj Gp) u' + (outEdges Gp u').length ≤ (wTargetsNat Gp).length := by
    rw [hlen_w]
    rw [start_succ, length_outAdj, ← length_outEdges] at hmono
    omega
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop, List.length_map, layerIntraOut]
    omega
  · intro k hk _
    have hk' : k < (outEdges Gp u').length := by
      simp only [List.length_take, List.length_drop] at hk; omega
    simp only [List.getElem_take, List.getElem_drop, List.getElem_map, layerIntraOut]
    have hget := wTargetsNat_getD hu' hk'
    have hidx : start (outAdj Gp) u' + k < (wTargetsNat Gp).length := by omega
    rw [List.getD_eq_getElem _ _ hidx, List.getD_eq_getElem _ _ hk'] at hget
    exact hget

/-! ## WordRAM inner loops -/

/-- Count inter-layer edges `e ∈ [lo, hi)` of `G` with `nextOff < mark[bG[e]]`, adding to `cur`. -/
wram_def layerCountVertex (bG, mark, lo, hi, nextOff, cur) {
  c := cur
  for e in lo .. hi {
    v := mem[bG + e]
    mv := mem[mark + v]
    if nextOff < mv {
      c := c + 1
    }
  }
  return c
}

def layerCountVertexSpec (w : ℕ) : Spec (List ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (bs, marks, lo, hi, nextOff, cur) args =>
    ⨆ (bG : ℕ) (mark : ℕ),
      ⌜args = [bG, mark, lo, hi, nextOff, cur] ∧
        lo ≤ hi ∧ hi ≤ bs.length ∧
        (∀ e, lo ≤ e → e < hi → bs.getD e 0 < marks.length) ∧
        cur + interCount bs marks lo hi nextOff < 2 ^ w ∧
        nextOff < 2 ^ w ∧ 1 < 2 ^ w⌝ *
        Assn.list bG bs * Assn.list mark marks
  post := fun (bs, marks, lo, hi, nextOff, cur) args ret =>
    ⨆ (bG : ℕ) (mark : ℕ),
      ⌜args = [bG, mark, lo, hi, nextOff, cur] ∧
        ret = cur + interCount bs marks lo hi nextOff⌝ *
        Assn.list bG bs * Assn.list mark marks

attribute [local irreducible] interCount in
theorem layerCountVertex_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some layerCountVertex) :
    Meets w p f ((layerCountVertexSpec w).withCost fun x _ => 45 * (x.2.2.2.1 - x.2.2.1) + 20) := by
  sep_enter ⟨bs, marks, lo, hi, nextOff, cur⟩ with hlo hhi hlt hcur hno hw1
  sep_step
  sep_for (fun e (t : ℕ × ℕ) =>
    ⟨[bG, mark, lo, hi, nextOff, cur, cur + interCount bs marks lo e nextOff, e, t.1, t.2],
      lo ≤ e ∧ e ≤ hi,
      34 * (hi - e) + 6,
      [Assn.list bG bs, Assn.list mark marks]⟩) with t
  · have he_lo : lo ≤ e := hlo_1
    have he_lt : e < hi := hhi_1
    have hv_lt : bs[e]'(by omega) < marks.length := by
      have := hlt e he_lo he_lt
      rwa [List.getD_eq_getElem _ _ (by omega)] at this
    have hsucc := interCount_succ (bs := bs) (marks := marks) (nextOff := nextOff) he_lo
    have hmono := interCount_mono (bs := bs) (marks := marks) (nextOff := nextOff)
      (show lo ≤ e + 1 by omega) (show e + 1 ≤ hi by omega)
    have hget_b : bs.getD e 0 = bs[e]'(by omega) := List.getD_eq_getElem _ _ (by omega)
    have hget_m : marks.getD (bs.getD e 0) 0 = marks[bs[e]'(by omega)]'hv_lt := by
      rw [hget_b, List.getD_eq_getElem _ _ hv_lt]
    sep_step -- v := mem[bG + e]
    sep_step -- mv := mem[mark + v]
    have hmv_eq : mv = marks.getD (bs.getD e 0) 0 := by rw [hmv, hget_m]
    by_cases hgt : nextOff < marks.getD (bs.getD e 0) 0
    · simp only [hgt, ↓reduceIte] at hsucc
      have hc1 : cur + interCount bs marks lo e nextOff + 1 < 2 ^ w := by omega
      sep_step
      sep_run
    · simp only [hgt, ↓reduceIte, Nat.add_zero] at hsucc
      sep_step
      sep_run
  · sep_run
  · simp [interCount_self]

/-- Copy shifted intra-layer edges `e ∈ [lo, hi)` of `P` into `(bOut, wtOut)` starting at `cur`. -/
wram_def layerFillIntra (bP, wtP, bOut, wtOut, lo, hi, off, cur) {
  c := cur
  for e in lo .. hi {
    mem[bOut + c] := off + mem[bP + e]
    mem[wtOut + c] := mem[wtP + e]
    c := c + 1
  }
  return c
}

def layerFillIntraSpec (w : ℕ) :
    Spec (List ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (bsP, wtsP, bPref, wtPref, mOut, lo, hi, off, cur) args =>
    ⨆ (bP : ℕ) (wtP : ℕ) (bOut : ℕ) (wtOut : ℕ),
      ⌜args = [bP, wtP, bOut, wtOut, lo, hi, off, cur] ∧
        wtsP.length = bsP.length ∧
        bPref.length = cur ∧ wtPref.length = cur ∧
        lo ≤ hi ∧ hi ≤ bsP.length ∧
        cur + (hi - lo) ≤ mOut ∧ mOut < 2 ^ w ∧
        (∀ e, lo ≤ e → e < hi → off + bsP.getD e 0 < 2 ^ w) ∧
        off < 2 ^ w ∧ 1 < 2 ^ w⌝ *
        Assn.list bP bsP * Assn.list wtP wtsP *
        Assn.list bOut (bPref ++ List.replicate (mOut - cur) 0) *
        Assn.list wtOut (wtPref ++ List.replicate (mOut - cur) 0)
  post := fun (bsP, wtsP, bPref, wtPref, mOut, lo, hi, off, cur) args ret =>
    ⨆ (bP : ℕ) (wtP : ℕ) (bOut : ℕ) (wtOut : ℕ),
      ⌜args = [bP, wtP, bOut, wtOut, lo, hi, off, cur] ∧
        ret = cur + (hi - lo)⌝ *
        Assn.list bP bsP * Assn.list wtP wtsP *
        Assn.list bOut ((bPref ++ ((bsP.drop lo).take (hi - lo)).map (off + ·)) ++
          List.replicate (mOut - (cur + (hi - lo))) 0) *
        Assn.list wtOut ((wtPref ++ (wtsP.drop lo).take (hi - lo)) ++
          List.replicate (mOut - (cur + (hi - lo))) 0)

theorem layerFillIntra_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some layerFillIntra) :
    Meets w p f ((layerFillIntraSpec w).withCost fun x _ =>
      48 * (x.2.2.2.2.2.2.1 - x.2.2.2.2.2.1) + 20) := by
  sep_enter ⟨bsP, wtsP, bPref, wtPref, mOut, lo, hi, off, cur⟩
    with hwl hbl hwtl hlo hhi hcap hm hoff hofw hw1
  sep_step
  sep_for (fun e =>
    let bCur := bPref ++ ((bsP.drop lo).take (e - lo)).map (off + ·)
    let wCur := wtPref ++ (wtsP.drop lo).take (e - lo)
    ⟨[bP, wtP, bOut, wtOut, lo, hi, off, cur, cur + (e - lo), e],
      lo ≤ e ∧ e ≤ hi,
      36 * (hi - e) + 6,
      [Assn.list bP bsP, Assn.list wtP wtsP,
       Assn.list bOut (bCur ++ List.replicate (mOut - (cur + (e - lo))) 0),
       Assn.list wtOut (wCur ++ List.replicate (mOut - (cur + (e - lo))) 0)]⟩)
  · have he_lo : lo ≤ e := hlo_1
    have he_lt : e < hi := hhi_1
    have hoff_e : off + bsP[e]'(by omega) < 2 ^ w := by
      have := hoff e he_lo he_lt
      rwa [List.getD_eq_getElem _ _ (by omega)] at this
    have hbCur_len : (bPref ++ ((bsP.drop lo).take (e - lo)).map (off + ·)).length =
        cur + (e - lo) := by
      simp only [List.length_append, List.length_map, List.length_take, List.length_drop]
      omega
    have hwCur_len : (wtPref ++ (wtsP.drop lo).take (e - lo)).length = cur + (e - lo) := by
      simp only [List.length_append, List.length_take, List.length_drop]
      omega
    have hadd_e : lo + (e - lo) = e := by omega
    have htake_b : (bsP.drop lo).take (e + 1 - lo) =
        (bsP.drop lo).take (e - lo) ++ [bsP[e]'(by omega)] := by
      have hsub : e + 1 - lo = (e - lo) + 1 := by omega
      rw [hsub, List.take_add_one, List.getElem?_eq_getElem (by simp; omega)]
      simp only [List.getElem_drop, Option.toList_some, hadd_e]
    have htake_w : (wtsP.drop lo).take (e + 1 - lo) =
        (wtsP.drop lo).take (e - lo) ++ [wtsP[e]'(by omega)] := by
      have hsub : e + 1 - lo = (e - lo) + 1 := by omega
      rw [hsub, List.take_add_one, List.getElem?_eq_getElem (by simp; omega)]
      simp only [List.getElem_drop, Option.toList_some, hadd_e]
    sep_run
    · have hs := set_append_replicate
        (xs := bPref ++ ((bsP.drop lo).take (e - lo)).map (off + ·))
        (cap := mOut) (v := off + bsP[e]'(by omega)) (by omega)
      rw [hbCur_len] at hs
      rw [hs]
      simp only [htake_b, List.map_append, List.map_singleton, List.append_assoc,
        show cur + (e - lo) + 1 = cur + (e + 1 - lo) by omega]
    · have hs := set_append_replicate
        (xs := wtPref ++ (wtsP.drop lo).take (e - lo))
        (cap := mOut) (v := wtsP[e]'(by omega)) (by omega)
      rw [hwCur_len] at hs
      rw [hs]
      simp only [htake_w, List.append_assoc,
        show cur + (e - lo) + 1 = cur + (e + 1 - lo) by omega]
  · sep_run

/-- Append inter-layer edges `e ∈ [lo, hi)` of `G` with `nextOff < mark[bG[e]]` into `(bOut, wtOut)`. -/
wram_def layerFillInter (bG, wtG, mark, bOut, wtOut, lo, hi, nextOff, cur) {
  c := cur
  for e in lo .. hi {
    v := mem[bG + e]
    mv := mem[mark + v]
    if nextOff < mv {
      mem[bOut + c] := mv - 1
      mem[wtOut + c] := mem[wtG + e]
      c := c + 1
    }
  }
  return c
}

def layerFillInterSpec (w : ℕ) :
    Spec (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (bs, wts, marks, bPref, wtPref, mOut, lo, hi, nextOff, cur) args =>
    ⨆ (bG : ℕ) (wtG : ℕ) (mark : ℕ) (bOut : ℕ) (wtOut : ℕ),
      ⌜args = [bG, wtG, mark, bOut, wtOut, lo, hi, nextOff, cur] ∧
        wts.length = bs.length ∧
        bPref.length = cur ∧ wtPref.length = cur ∧
        lo ≤ hi ∧ hi ≤ bs.length ∧
        (∀ e, lo ≤ e → e < hi → bs.getD e 0 < marks.length) ∧
        cur + interCount bs marks lo hi nextOff ≤ mOut ∧ mOut < 2 ^ w ∧
        nextOff < 2 ^ w ∧ 1 < 2 ^ w⌝ *
        Assn.list bG bs * Assn.list wtG wts * Assn.list mark marks *
        Assn.list bOut (bPref ++ List.replicate (mOut - cur) 0) *
        Assn.list wtOut (wtPref ++ List.replicate (mOut - cur) 0)
  post := fun (bs, wts, marks, bPref, wtPref, mOut, lo, hi, nextOff, cur) args ret =>
    ⨆ (bG : ℕ) (wtG : ℕ) (mark : ℕ) (bOut : ℕ) (wtOut : ℕ),
      ⌜args = [bG, wtG, mark, bOut, wtOut, lo, hi, nextOff, cur] ∧
        ret = cur + interCount bs marks lo hi nextOff⌝ *
        Assn.list bG bs * Assn.list wtG wts * Assn.list mark marks *
        Assn.list bOut ((bPref ++ interTargets bs marks lo hi nextOff) ++
          List.replicate (mOut - (cur + interCount bs marks lo hi nextOff)) 0) *
        Assn.list wtOut ((wtPref ++ interWeights bs wts marks lo hi nextOff) ++
          List.replicate (mOut - (cur + interCount bs marks lo hi nextOff)) 0)

attribute [local irreducible] interCount interTargets interWeights in
theorem layerFillInter_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some layerFillInter) :
    Meets w p f ((layerFillInterSpec w).withCost fun x _ =>
      68 * (x.2.2.2.2.2.2.2.1 - x.2.2.2.2.2.2.1) + 25) := by
  sep_enter ⟨bs, wts, marks, bPref, wtPref, mOut, lo, hi, nextOff, cur⟩
    with hwl hbl hwtl hlo hhi hlt hcap hm hno hw1
  sep_step
  sep_for (fun e (t : ℕ × ℕ) =>
    let cnt := interCount bs marks lo e nextOff
    let bCur := bPref ++ interTargets bs marks lo e nextOff
    let wCur := wtPref ++ interWeights bs wts marks lo e nextOff
    ⟨[bG, wtG, mark, bOut, wtOut, lo, hi, nextOff, cur, cur + cnt, e, t.1, t.2],
      lo ≤ e ∧ e ≤ hi,
      54 * (hi - e) + 8,
      [Assn.list bG bs, Assn.list wtG wts, Assn.list mark marks,
       Assn.list bOut (bCur ++ List.replicate (mOut - (cur + cnt)) 0),
       Assn.list wtOut (wCur ++ List.replicate (mOut - (cur + cnt)) 0)]⟩) with t
  · have he_lo : lo ≤ e := hlo_1
    have he_lt : e < hi := hhi_1
    have hv_lt : bs[e]'(by omega) < marks.length := by
      have := hlt e he_lo he_lt
      rwa [List.getD_eq_getElem _ _ (by omega)] at this
    have hsucc_c := interCount_succ (bs := bs) (marks := marks) (nextOff := nextOff) he_lo
    have hsucc_t := interTargets_succ (bs := bs) (marks := marks) (nextOff := nextOff) he_lo
    have hsucc_w := interWeights_succ (bs := bs) (wts := wts) (marks := marks)
      (nextOff := nextOff) he_lo
    have hmono := interCount_mono (bs := bs) (marks := marks) (nextOff := nextOff)
      (show lo ≤ e + 1 by omega) (show e + 1 ≤ hi by omega)
    have hget_b : bs.getD e 0 = bs[e]'(by omega) := List.getD_eq_getElem _ _ (by omega)
    have hget_w : wts.getD e 0 = wts[e]'(by omega) := List.getD_eq_getElem _ _ (by omega)
    have hget_m : marks.getD (bs.getD e 0) 0 = marks[bs[e]'(by omega)]'hv_lt := by
      rw [hget_b, List.getD_eq_getElem _ _ hv_lt]
    have hbCur_len : (bPref ++ interTargets bs marks lo e nextOff).length =
        cur + interCount bs marks lo e nextOff := by
      rw [List.length_append, length_interTargets, hbl]
    have hwCur_len : (wtPref ++ interWeights bs wts marks lo e nextOff).length =
        cur + interCount bs marks lo e nextOff := by
      rw [List.length_append, length_interWeights, hwtl]
    sep_step -- v := mem[bG + e]
    sep_step -- mv := mem[mark + v]
    have hmv_eq : mv = marks.getD (bs.getD e 0) 0 := by rw [hmv, hget_m]
    by_cases hgt : nextOff < marks.getD (bs.getD e 0) 0
    · simp only [hgt, ↓reduceIte] at hsucc_c hsucc_t hsucc_w
      have hpos : 0 < mv := by omega
      have hcur_lt : cur + interCount bs marks lo e nextOff < mOut := by omega
      sep_step
      sep_run
      · have hs := set_append_replicate
          (xs := bPref ++ interTargets bs marks lo e nextOff)
          (cap := mOut) (v := mv - 1) (by omega)
        rw [hbCur_len] at hs
        rw [hs]
        simp only [hsucc_t, hsucc_c, hmv_eq, List.append_assoc, Nat.add_assoc]
      · have hs := set_append_replicate
          (xs := wtPref ++ interWeights bs wts marks lo e nextOff)
          (cap := mOut) (v := wts[e]'(by omega)) (by omega)
        rw [hwCur_len] at hs
        rw [hs]
        simp only [hsucc_w, hsucc_c, hget_w, List.append_assoc, Nat.add_assoc]
    · simp only [hgt, ↓reduceIte, Nat.add_zero, List.append_nil] at hsucc_c hsucc_t hsucc_w
      sep_step
      sep_run
  · sep_run
  · simp [interCount_self, interTargets_self]
  · simp [interCount_self, interWeights_self]
  · simp [interCount_self]

end NegSSSP.PathCover
