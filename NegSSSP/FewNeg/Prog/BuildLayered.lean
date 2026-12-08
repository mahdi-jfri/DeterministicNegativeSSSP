module

public import WordRAM.Sep.Tactic
public import WordRAM.Sep.CostSpec
public import WordRAM.Std.Adjacency
public import WordRAM.Syntax
public import NegSSSP.Wram.GraphLayout
public import NegSSSP.Wram.Compact
public import NegSSSP.FewNeg.Layered

/-!
# Building the `(k + 1)`-layer graph of Lemma 5.5 directly in CSR format

This file defines `csrLayeredGraph G k`, a CSR-ordered permutation of `layeredGraph G k`
(`SameGraph (csrLayeredGraph G k) (layeredGraph G k)`), and implements a direct three-level
word-RAM builder (`buildLayerVertex`, `buildLayer`, `buildLayeredGraph`) that constructs
`wadj oOut bOut wtOut (csrLayeredGraph G k)` from `wadj o b wt G` in
`O((k + 1) * (G.n + G.m + 1))` time and `((k + 1) * G.n + 1) + 2 * (k + 1) * G.m` cells, with no
auxiliary sorting or edge-filtering passes.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std
open NegSSSP.Wram

namespace NegSSSP.FewNeg

/-! ### CSR-ordered layered graph and `SameGraph` equivalence -/

/-- Outgoing `(head, weight)` edges of vertex `u` in layer `i` of the `(k + 1)`-layer graph:
nonnegative edges stay in layer `i`; negative edges go to layer `i + 1` when `i < k`. -/
def layerOutEdges (G : Graph) (k i u : ℕ) : List (ℕ × ℤ) :=
  (outEdges G u).filterMap fun vw =>
    if 0 ≤ vw.2 then some (i * G.n + vw.1, vw.2)
    else if i < k then some ((i + 1) * G.n + vw.1, vw.2)
    else none

/-- The `(k + 1)`-layer graph of Lemma 5.5 with edges grouped in CSR order by vertex `i * G.n + u`. -/
def csrLayeredGraph (G : Graph) (k : ℕ) : Graph where
  n := (k + 1) * G.n
  edges := (List.range (k + 1)).flatMap fun i =>
    (List.range G.n).flatMap fun u =>
      (layerOutEdges G k i u).map fun vw => (i * G.n + u, vw.1, vw.2)

theorem mem_csrLayeredGraph_edges {G : Graph} (hG : EdgesValid G) {k : ℕ} {e' : ℕ × ℕ × ℤ} :
    e' ∈ (csrLayeredGraph G k).edges ↔ e' ∈ (layeredGraph G k).edges := by
  rw [mem_layeredGraph_edges]
  simp only [csrLayeredGraph, layerOutEdges, List.mem_flatMap, List.mem_range, List.mem_map,
    List.mem_filterMap]
  constructor
  · rintro ⟨i, hi, u, hu, ⟨v', c⟩, ⟨⟨v, w⟩, hmem, hsome⟩, rfl⟩
    have he : (u, v, w) ∈ G.edges := mem_outEdges_iff.mp hmem
    by_cases hnn : 0 ≤ w
    · simp only [hnn, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsome
      rcases hsome with ⟨rfl, rfl⟩
      exact Or.inl ⟨i, hi, (u, v, w), he, hnn, rfl⟩
    · by_cases hik : i < k
      · simp only [hnn, hik, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsome
        rcases hsome with ⟨rfl, rfl⟩
        exact Or.inr ⟨i, hik, (u, v, w), he, show w < 0 by omega, rfl⟩
      · simp only [hnn, hik, ↓reduceIte, reduceCtorEq] at hsome
  · rintro (⟨i, hi, ⟨u, v, w⟩, he, hnn, rfl⟩ | ⟨i, hi, ⟨u, v, w⟩, he, hneg, rfl⟩)
    · have hlt := hG _ he
      dsimp only at hnn
      refine ⟨i, hi, u, hlt.1, (i * G.n + v, w), ⟨(v, w), mem_outEdges_iff.mpr he, ?_⟩, rfl⟩
      simp [hnn]
    · have hlt := hG _ he
      dsimp only at hneg
      refine ⟨i, by omega, u, hlt.1, ((i + 1) * G.n + v, w),
        ⟨(v, w), mem_outEdges_iff.mpr he, ?_⟩, rfl⟩
      have hnot : ¬ (0 : ℤ) ≤ w := by omega
      simp [hnot, hi]

private theorem nodup_filterMap_of_injOn {α β : Type*} {l : List α} {f : α → Option β}
    (hnd : l.Nodup) (hinj : ∀ a ∈ l, ∀ b ∈ l, ∀ c, f a = some c → f b = some c → a = b) :
    (l.filterMap f).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    have hrest := ih hnd.2 fun a ha b hb c hfa hfb =>
      hinj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb) c hfa hfb
    cases hfx : f x with
    | none => simp [hfx, hrest]
    | some y =>
      simp only [List.filterMap_cons, hfx, List.nodup_cons]
      refine ⟨fun hmem => ?_, hrest⟩
      rcases List.mem_filterMap.mp hmem with ⟨a, ha, hfa⟩
      have hxa : x = a := hinj x List.mem_cons_self a (List.mem_cons_of_mem _ ha) y hfx hfa
      exact hnd.1 (hxa ▸ ha)

private theorem nodup_csrLayeredGraph_edges {G : Graph} (hG : G.IsValid) (k : ℕ) :
    (csrLayeredGraph G k).edges.Nodup := by
  unfold csrLayeredGraph
  rw [List.nodup_flatMap]
  refine ⟨fun i hi => ?_, ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun u hu => ?_, ?_⟩
    · have hu' : u < G.n := List.mem_range.mp hu
      have hnd_out : (outEdges G u).Nodup := by
        have hnd_f : ((G.edges.filter fun e => decide (e.1 = u)).map fun e => (e.1, e.2.1)).Nodup :=
          hG.2.sublist ((List.filter_sublist).map _)
        have h1 : (outAdj G u).Nodup := by
          unfold outAdj outEdges
          rw [List.map_map]
          have hsub : (G.edges.filter fun e => decide (e.1 = u)).Nodup :=
            (List.Nodup.of_map _ hnd_f)
          refine (List.nodup_map_iff_inj_on hsub).mpr ?_
          intro e₁ he₁ e₂ he₂ hEq
          have h1u : e₁.1 = u := of_decide_eq_true (List.mem_filter.mp he₁).2
          have h2u : e₂.1 = u := of_decide_eq_true (List.mem_filter.mp he₂).2
          have hpair : (e₁.1, e₁.2.1) = (e₂.1, e₂.2.1) := Prod.ext (by omega) hEq
          exact (List.nodup_map_iff_inj_on hsub).mp hnd_f e₁ he₁ e₂ he₂ hpair
        exact List.Nodup.of_map Prod.fst h1
      have hnd_fm : (layerOutEdges G k i u).Nodup := by
        unfold layerOutEdges
        refine nodup_filterMap_of_injOn hnd_out fun a ha b hb c h1 h2 => ?_
        split_ifs at h1 h2 with hna hik hnb <;> try (cases h1; done)
        all_goals
          have hEq := h1.trans h2.symm
          simp only [Option.some.injEq, Prod.mk.injEq] at hEq
          rcases hEq with ⟨hEq1, hEq2⟩
          have ha_e := hG.1 _ (mem_outEdges_iff.mp ha)
          have hb_e := hG.1 _ (mem_outEdges_iff.mp hb)
          first
          | (have hmd : layerVertex G.n i a.1 % G.n = layerVertex G.n i b.1 % G.n := by
               unfold layerVertex; rw [hEq1]
             rw [layerVertex_mod ha_e.2, layerVertex_mod hb_e.2] at hmd
             exact Prod.ext hmd hEq2)
          | (have hmd : layerVertex G.n (i + 1) a.1 % G.n = layerVertex G.n (i + 1) b.1 % G.n := by
               unfold layerVertex; rw [hEq1]
             rw [layerVertex_mod ha_e.2, layerVertex_mod hb_e.2] at hmd
             exact Prod.ext hmd hEq2)
          | (have hdv : layerVertex G.n i a.1 / G.n = layerVertex G.n (i + 1) b.1 / G.n := by
               unfold layerVertex; rw [hEq1]
             rw [layerVertex_div ha_e.2, layerVertex_div hb_e.2] at hdv; omega)
          | (have hdv : layerVertex G.n (i + 1) a.1 / G.n = layerVertex G.n i b.1 / G.n := by
               unfold layerVertex; rw [hEq1]
             rw [layerVertex_div ha_e.2, layerVertex_div hb_e.2] at hdv; omega)
      refine hnd_fm.map fun p₁ p₂ h => ?_
      have h2 := (Prod.mk.inj h).2
      exact Prod.ext (Prod.mk.inj h2).1 (Prod.mk.inj h2).2
    · refine (List.nodup_range (n := G.n)).imp fun {u₁ u₂} hne x hx₁ hx₂ => ?_
      simp only [List.mem_map] at hx₁ hx₂
      rcases hx₁ with ⟨_, _, rfl⟩
      rcases hx₂ with ⟨_, _, hEq⟩
      have h1 : i * G.n + u₂ = i * G.n + u₁ := (Prod.mk.inj hEq).1
      omega
  · refine (List.nodup_range (n := k + 1)).imp fun {i₁ i₂} hne x hx₁ hx₂ => ?_
    simp only [List.mem_flatMap, List.mem_range, List.mem_map] at hx₁ hx₂
    rcases hx₁ with ⟨u₁, hu₁, _, _, rfl⟩
    rcases hx₂ with ⟨u₂, hu₂, _, _, hEq⟩
    have h1 : i₂ * G.n + u₂ = i₁ * G.n + u₁ := (Prod.mk.inj hEq).1
    have hdv : layerVertex G.n i₂ u₂ / G.n = layerVertex G.n i₁ u₁ / G.n := by
      unfold layerVertex; rw [h1]
    rw [layerVertex_div hu₂, layerVertex_div hu₁] at hdv
    exact hne hdv.symm

/-- `csrLayeredGraph G k` is an edge-permutation of `layeredGraph G k`. -/
theorem sameGraph_csrLayeredGraph {G : Graph} (hG : G.IsValid) (k : ℕ) :
    SameGraph (csrLayeredGraph G k) (layeredGraph G k) := by
  refine ⟨rfl, ?_⟩
  have hnd1 := nodup_csrLayeredGraph_edges hG k
  have hnd2 : (layeredGraph G k).edges.Nodup :=
    List.Nodup.of_map (fun e : ℕ × ℕ × ℤ => (e.1, e.2.1)) (layeredGraph_isValid hG k).2
  exact (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr fun e => mem_csrLayeredGraph_edges hG.1

/-! ### CSR identities for `csrLayeredGraph G k` -/

theorem outEdges_csrLayeredGraph {G : Graph} {k i u : ℕ} (hi : i < k + 1) (hu : u < G.n) :
    outEdges (csrLayeredGraph G k) (i * G.n + u) = layerOutEdges G k i u := by
  have hdisj : ∀ j u', u' < G.n → (j ≠ i ∨ u' ≠ u) →
      ((layerOutEdges G k j u').map fun vw => (j * G.n + u', vw.1, vw.2)).filter
        (fun e => decide (e.1 = i * G.n + u)) = [] := by
    intro j u' hu' hne
    rw [List.filter_eq_nil_iff]
    intro e he
    rcases List.mem_map.mp he with ⟨vw, _, rfl⟩
    simp only [decide_eq_true_eq]
    intro hEq
    have hdv : layerVertex G.n j u' / G.n = layerVertex G.n i u / G.n := by
      unfold layerVertex; rw [hEq]
    have hmd : layerVertex G.n j u' % G.n = layerVertex G.n i u % G.n := by
      unfold layerVertex; rw [hEq]
    rw [layerVertex_div hu', layerVertex_div hu] at hdv
    rw [layerVertex_mod hu', layerVertex_mod hu] at hmd
    rcases hne with h | h
    · exact h hdv
    · exact h hmd
  have hinner : ∀ j,
      ((List.range G.n).flatMap fun u' =>
        (layerOutEdges G k j u').map fun vw => (j * G.n + u', vw.1, vw.2)).filter
        (fun e => decide (e.1 = i * G.n + u)) =
      if j = i then (layerOutEdges G k i u).map fun vw => (i * G.n + u, vw.1, vw.2) else [] := by
    intro j
    rw [List.filter_flatMap]
    by_cases hji : j = i
    · subst hji
      simp only [↓reduceIte]
      have hsplit : List.range G.n = List.range u ++ u :: (List.range G.n).drop (u + 1) := by
        conv_lhs => rw [← List.take_append_drop u (List.range G.n)]
        rw [List.take_range, Nat.min_eq_left hu.le, List.drop_eq_getElem_cons (by simp; exact hu)]
        simp
      rw [hsplit, List.flatMap_append, List.flatMap_cons]
      have h1 : ((List.range u).flatMap fun u' =>
          ((layerOutEdges G k j u').map fun vw => (j * G.n + u', vw.1, vw.2)).filter
            (fun e => decide (e.1 = j * G.n + u))) = [] := by
        rw [List.flatMap_eq_nil_iff]; intro u' hu'
        have hu'lt : u' < u := List.mem_range.mp hu'
        exact hdisj j u' (by omega) (Or.inr (by omega))
      have h2 : (((List.range G.n).drop (u + 1)).flatMap fun u' =>
          ((layerOutEdges G k j u').map fun vw => (j * G.n + u', vw.1, vw.2)).filter
            (fun e => decide (e.1 = j * G.n + u))) = [] := by
        rw [List.flatMap_eq_nil_iff]; intro u' hu'
        obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hu'
        simp only [List.getElem_drop, List.getElem_range] at hget
        simp only [List.length_drop, List.length_range] at hidx
        exact hdisj j u' (by omega) (Or.inr (by omega))
      have hmid : ((layerOutEdges G k j u).map fun vw => (j * G.n + u, vw.1, vw.2)).filter
          (fun e => decide (e.1 = j * G.n + u)) =
          (layerOutEdges G k j u).map fun vw => (j * G.n + u, vw.1, vw.2) := by
        rw [List.filter_eq_self]; intro e he
        rcases List.mem_map.mp he with ⟨_, _, rfl⟩; simp
      rw [h1, h2, hmid, List.nil_append, List.append_nil]
    · simp only [hji, ↓reduceIte]
      rw [List.flatMap_eq_nil_iff]; intro u' hu'
      exact hdisj j u' (List.mem_range.mp hu') (Or.inl hji)
  unfold outEdges csrLayeredGraph
  rw [List.filter_flatMap]
  have hcongr : ((List.range (k + 1)).flatMap fun j =>
      ((List.range G.n).flatMap fun u' =>
        (layerOutEdges G k j u').map fun vw => (j * G.n + u', vw.1, vw.2)).filter
        (fun e => decide (e.1 = i * G.n + u))) =
      (List.range (k + 1)).flatMap fun j =>
        if j = i then (layerOutEdges G k i u).map fun vw => (i * G.n + u, vw.1, vw.2) else [] :=
    List.flatMap_congr fun j _ => hinner j
  rw [hcongr]
  have hsplit : List.range (k + 1) = List.range i ++ i :: (List.range (k + 1)).drop (i + 1) := by
    conv_lhs => rw [← List.take_append_drop i (List.range (k + 1))]
    rw [List.take_range, Nat.min_eq_left (by omega : i ≤ k + 1),
      List.drop_eq_getElem_cons (by simp; omega)]
    simp
  rw [hsplit, List.flatMap_append, List.flatMap_cons]
  have h1 : ((List.range i).flatMap fun j =>
      if j = i then (layerOutEdges G k i u).map fun vw => (i * G.n + u, vw.1, vw.2) else []) = [] := by
    rw [List.flatMap_eq_nil_iff]; intro j hj
    have := List.mem_range.mp hj; simp [show j ≠ i by omega]
  have h2 : (((List.range (k + 1)).drop (i + 1)).flatMap fun j =>
      if j = i then (layerOutEdges G k i u).map fun vw => (i * G.n + u, vw.1, vw.2) else []) = [] := by
    rw [List.flatMap_eq_nil_iff]; intro j hj
    obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hj
    simp only [List.getElem_drop, List.getElem_range] at hget
    simp [show j ≠ i by omega]
  rw [h1, h2, List.nil_append, List.append_nil]
  simp only [↓reduceIte, List.map_map]
  exact List.map_id _

/-- Number of edges emitted among the first `r` outgoing edges of `u` in layer `i`. -/
def layerKeptBefore (G : Graph) (k i u r : ℕ) : ℕ :=
  (((outEdges G u).take r).filterMap fun vw =>
    if 0 ≤ vw.2 then some (i * G.n + vw.1, vw.2)
    else if i < k then some ((i + 1) * G.n + vw.1, vw.2)
    else none).length

theorem layerKeptBefore_zero (G : Graph) (k i u : ℕ) : layerKeptBefore G k i u 0 = 0 := rfl

theorem layerKeptBefore_all {G : Graph} {k i u : ℕ} (hi : i < k + 1) (hu : u < G.n) :
    layerKeptBefore G k i u (outEdges G u).length =
      (outAdj (csrLayeredGraph G k) (i * G.n + u)).length := by
  unfold layerKeptBefore outAdj
  rw [List.take_length, outEdges_csrLayeredGraph hi hu, List.length_map]
  rfl

theorem layerKeptBefore_succ (G : Graph) (k i u r : ℕ) (hr : r < (outEdges G u).length) :
    layerKeptBefore G k i u (r + 1) = layerKeptBefore G k i u r +
      if 0 ≤ ((outEdges G u).getD r (0, 0)).2 ∨ i < k then 1 else 0 := by
  unfold layerKeptBefore
  rw [List.take_add_one, List.getElem?_eq_getElem hr, Option.toList_some, List.filterMap_append,
    List.length_append, List.getD_eq_getElem _ _ hr]
  simp only [List.filterMap_cons, List.filterMap_nil]
  split_ifs <;> simp <;> omega

theorem layerKeptBefore_le {G : Graph} {k i u r : ℕ} (hi : i < k + 1) (hu : u < G.n) :
    layerKeptBefore G k i u r ≤ (outAdj (csrLayeredGraph G k) (i * G.n + u)).length := by
  rw [← layerKeptBefore_all hi hu]
  unfold layerKeptBefore
  rw [List.take_length]
  exact ((List.take_sublist r (outEdges G u)).filterMap _).length_le

private theorem layer_emitted_getElem {G : Graph} (hG : G.IsValid) {k i u r : ℕ}
    (hi : i < k + 1) (hu : u < G.n) (hr : r < (outEdges G u).length)
    (hkeep : 0 ≤ ((outEdges G u).getD r (0, 0)).2 ∨ i < k) :
    let G' := csrLayeredGraph G k
    let vw := (outEdges G u).getD r (0, 0)
    let pos := start (outAdj G') (i * G.n + u) + layerKeptBefore G k i u r
    let tgt := if 0 ≤ vw.2 then i * G.n + vw.1 else (i + 1) * G.n + vw.1
    pos < G'.m ∧
      (targets G'.n (outAdj G')).getD pos 0 = tgt ∧
      (wTargets G').getD pos 0 = encInt vw.2 := by
  intro G' vw pos tgt
  have hsame := sameGraph_csrLayeredGraph hG k
  have hG' : EdgesValid G' := (hsame.isValid.mpr (layeredGraph_isValid hG k)).1
  have hvx : i * G.n + u < G'.n := layerVertex_lt hi hu
  let fn : ℕ × ℤ → Option (ℕ × ℤ) := fun p =>
    if 0 ≤ p.2 then some (i * G.n + p.1, p.2)
    else if i < k then some ((i + 1) * G.n + p.1, p.2)
    else none
  have hfn_vw : fn vw = some (tgt, vw.2) := by
    simp only [fn, tgt]
    by_cases h0 : 0 ≤ vw.2
    · simp [h0]
    · have hik : i < k := hkeep.resolve_left h0
      simp [h0, hik]
  have hsplit : outEdges G u = (outEdges G u).take r ++ vw :: (outEdges G u).drop (r + 1) := by
    rw [show vw = (outEdges G u)[r]'hr from List.getD_eq_getElem _ _ hr,
      ← List.drop_eq_getElem_cons hr, List.take_append_drop]
  have hoe : outEdges G' (i * G.n + u) =
      ((outEdges G u).take r).filterMap fn ++ (tgt, vw.2) :: ((outEdges G u).drop (r + 1)).filterMap fn := by
    rw [outEdges_csrLayeredGraph hi hu]
    change (outEdges G u).filterMap fn = _
    conv_lhs => rw [hsplit]
    rw [List.filterMap_append, List.filterMap_cons, hfn_vw]
  have hkb_lt : layerKeptBefore G k i u r < (outEdges G' (i * G.n + u)).length := by
    rw [hoe, layerKeptBefore]; simp [fn]
  have hpos_lt : pos < G'.m := by
    have h1 : start (outAdj G') (i * G.n + u + 1) ≤ G'.m := by
      have := start_mono (outAdj G') (show i * G.n + u + 1 ≤ G'.n by omega)
      rwa [start_outAdj_n hG'] at this
    rw [start_succ, length_outAdj, ← length_outEdges] at h1
    change start (outAdj G') (i * G.n + u) + layerKeptBefore G k i u r < G'.m
    omega
  refine ⟨hpos_lt, ?_, ?_⟩
  · change (targets G'.n (outAdj G')).getD (start (outAdj G') (i * G.n + u) + layerKeptBefore G k i u r) 0 = _
    rw [targets_outAdj_getD (G := G') hvx hkb_lt, hoe]
    have hl : (((outEdges G u).take r).filterMap fn).length = layerKeptBefore G k i u r := rfl
    rw [List.getD_append_right _ _ _ _ (le_of_eq hl), hl, Nat.sub_self]; rfl
  · change (wTargets G').getD (start (outAdj G') (i * G.n + u) + layerKeptBefore G k i u r) 0 = _
    rw [wTargets_getD (G := G') hvx hkb_lt, hoe]
    have hl : (((outEdges G u).take r).filterMap fn).length = layerKeptBefore G k i u r := rfl
    rw [List.getD_append_right _ _ _ _ (le_of_eq hl), hl, Nat.sub_self]; rfl

/-! ### Step 1: Inner loop (`buildLayerVertex`) -/

/-- Emit all outgoing edges of vertex `u` in layer `i` (`base = i * n`, `nextBase = (i + 1) * n`,
`isLast = 1` iff `i = k`) into `bOut, wtOut` starting at `cur`, returning the updated cursor. -/
wram_def buildLayerVertex (b, wt, bOut, wtOut, lo, hi, base, nextBase, isLast, cur) {
  c := cur
  for e in lo .. hi {
    v := mem[b + e]
    w0 := mem[wt + e]
    if w0 % 2 == 0 {
      mem[bOut + c] := base + v
      mem[wtOut + c] := w0
      c := c + 1
    } else {
      if isLast == 0 {
        mem[bOut + c] := nextBase + v
        mem[wtOut + c] := w0
        c := c + 1
      }
    }
  }
  return c
}

def buildLayerVertexSpec (w : ℕ) : Spec (Graph × ℕ × ℕ × ℕ) where
  pre := fun (G, k, i, u) args => ⨆ (b : ℕ) (wt : ℕ) (bOut : ℕ) (wtOut : ℕ),
    let G' := csrLayeredGraph G k
    let M := (k + 1) * G.m
    let p0 := start (outAdj G') (i * G.n + u)
    ⌜args = [b, wt, bOut, wtOut, start (outAdj G) u, start (outAdj G) (u + 1),
        i * G.n, (i + 1) * G.n, if i = k then 1 else 0, p0] ∧
      G.IsValid ∧ i < k + 1 ∧ u < G.n ∧ 2 < 2 ^ w ∧
      (k + 1) * G.n < 2 ^ w ∧ (k + 1) * G.m < 2 ^ w⌝ *
      Assn.list b (targets G.n (outAdj G)) *
      Assn.list wt (wTargets G) *
      Assn.list bOut ((targets G'.n (outAdj G')).take p0 ++ List.replicate (M - p0) 0) *
      Assn.list wtOut ((wTargets G').take p0 ++ List.replicate (M - p0) 0)
  post := fun (G, k, i, u) args v => ⨆ (b : ℕ) (wt : ℕ) (bOut : ℕ) (wtOut : ℕ),
    let G' := csrLayeredGraph G k
    let M := (k + 1) * G.m
    let p0 := start (outAdj G') (i * G.n + u)
    let p1 := start (outAdj G') (i * G.n + u + 1)
    ⌜args = [b, wt, bOut, wtOut, start (outAdj G) u, start (outAdj G) (u + 1),
        i * G.n, (i + 1) * G.n, if i = k then 1 else 0, p0] ∧ v = p1⌝ *
      Assn.list b (targets G.n (outAdj G)) *
      Assn.list wt (wTargets G) *
      Assn.list bOut ((targets G'.n (outAdj G')).take p1 ++ List.replicate (M - p1) 0) *
      Assn.list wtOut ((wTargets G').take p1 ++ List.replicate (M - p1) 0)

theorem buildLayerVertex_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some buildLayerVertex) :
    Meets w p f ((buildLayerVertexSpec w).withCost fun x _ => 80 * x.1.outDeg x.2.2.2 + 25) := by
  sep_enter ⟨G, k, i, u⟩ with hG hi hu hw hn' hm'
  set G' := csrLayeredGraph G k
  set M := (k + 1) * G.m
  have hsame := sameGraph_csrLayeredGraph hG k
  have hG'valid : G'.IsValid := hsame.isValid.mpr (layeredGraph_isValid hG k)
  have hG'ev : EdgesValid G' := hG'valid.1
  have hm'_le : G'.m ≤ M := by rw [hsame.m]; exact layeredGraph_m_le G k
  have htlen : (targets G.n (outAdj G)).length = G.m := length_targets_outAdj hG.1
  have hwlen : (wTargets G).length = G.m := length_wTargets_eq hG.1
  have htlen' : (targets G'.n (outAdj G')).length = G'.m := length_targets_outAdj hG'ev
  have hwlen' : (wTargets G').length = G'.m := length_wTargets_eq hG'ev
  have hsu1_le : start (outAdj G) (u + 1) ≤ G.m := by
    have := start_mono (outAdj G) (show u + 1 ≤ G.n by omega)
    rwa [start_outAdj_n hG.1] at this
  have hsu_le : start (outAdj G) u ≤ start (outAdj G) (u + 1) := start_mono (outAdj G) (by omega)
  have hdeg : start (outAdj G) (u + 1) - start (outAdj G) u = G.outDeg u := by
    rw [start_succ, length_outAdj]; omega
  have hvx : i * G.n + u < G'.n := layerVertex_lt hi hu
  have hp1_le : start (outAdj G') (i * G.n + u + 1) ≤ G'.m := by
    have := start_mono (outAdj G') (show i * G.n + u + 1 ≤ G'.n by omega)
    rwa [start_outAdj_n hG'ev] at this
  have hkb0 : layerKeptBefore G k i u (start (outAdj G) u - start (outAdj G) u) = 0 := by
    rw [Nat.sub_self]; rfl
  sep_step
  sep_for (fun e (t : ℕ × ℕ) =>
      let pos := start (outAdj G') (i * G.n + u) + layerKeptBefore G k i u (e - start (outAdj G) u)
      ⟨[b, wt, bOut, wtOut, start (outAdj G) u, start (outAdj G) (u + 1),
        i * G.n, (i + 1) * G.n, if i = k then 1 else 0, start (outAdj G') (i * G.n + u),
        pos, e, t.1, t.2],
       start (outAdj G) u ≤ e ∧ e ≤ start (outAdj G) (u + 1),
       70 * (start (outAdj G) (u + 1) - e) + 5,
       [Assn.list b (targets G.n (outAdj G)),
        Assn.list wt (wTargets G),
        Assn.list bOut ((targets G'.n (outAdj G')).take pos ++ List.replicate (M - pos) 0),
        Assn.list wtOut ((wTargets G').take pos ++ List.replicate (M - pos) 0)]⟩)
    with ⟨v, w0⟩
  · set r := e - start (outAdj G) u
    have hr : r < (outEdges G u).length := by
      rw [start_succ, length_outAdj] at hhi; rw [length_outEdges]; omega
    have hkr : start (outAdj G) u + r = e := by omega
    have hr1 : e + 1 - start (outAdj G) u = r + 1 := by omega
    set vw := (outEdges G u).getD r (0, 0)
    have hmem_e : (u, vw.1, vw.2) ∈ G.edges := by
      rw [← mem_outEdges_iff]; simp only [vw, List.getD_eq_getElem _ _ hr]; exact List.getElem_mem hr
    have hv_lt : vw.1 < G.n := (hG.1 _ hmem_e).2
    have hv_get : (targets G.n (outAdj G))[e]'(by omega) = vw.1 := by
      rw [← List.getD_eq_getElem _ 0 (by omega), ← hkr]; exact targets_outAdj_getD hu hr
    have hw_get : (wTargets G)[e]'(by omega) = encInt vw.2 := by
      rw [← List.getD_eq_getElem _ 0 (by omega), ← hkr]; exact wTargets_getD hu hr
    have hkb_succ := layerKeptBefore_succ G k i u r hr
    have hkb_le : layerKeptBefore G k i u r ≤ (outAdj G' (i * G.n + u)).length :=
      layerKeptBefore_le hi hu
    have hpos_le : start (outAdj G') (i * G.n + u) + layerKeptBefore G k i u r ≤ G'.m := by
      rw [start_succ] at hp1_le; omega
    sep_step
    have hv_eq : v_1 = vw.1 := by rw [hv_1]; exact hv_get
    subst hv_eq
    sep_step
    have hw0_eq : w0_1 = encInt vw.2 := by rw [hw0_1]; exact hw_get
    subst hw0_eq
    sep_step
    · -- `encInt vw.2 % 2 = 0`, i.e., `0 ≤ vw.2` (intralayer edge)
      have hnn : 0 ≤ vw.2 := (encInt_mod_two_eq_zero_iff vw.2).mp hcond
      obtain ⟨hpos_lt, ht_get, hw_get'⟩ := layer_emitted_getElem hG hi hu hr (Or.inl hnn)
      have hpos_lt' : start (outAdj G') (i * G.n + u) + layerKeptBefore G k i u r < G'.m := hpos_lt
      have htgt_lt : i * G.n + vw.1 < 2 ^ w :=
        lt_of_lt_of_le (layerVertex_lt hi hv_lt) (le_of_lt hn')
      have hpos_b : start (outAdj G') (i * G.n + u) + layerKeptBefore G k i u r <
          ((targets G'.n (outAdj G')).take
            (start (outAdj G') (i * G.n + u) + layerKeptBefore G k i u r) ++
            List.replicate (M - (start (outAdj G') (i * G.n + u) + layerKeptBefore G k i u r)) 0).length := by
        simp [htlen']; omega
      have hpos_w : start (outAdj G') (i * G.n + u) + layerKeptBefore G k i u r <
          ((wTargets G').take
            (start (outAdj G') (i * G.n + u) + layerKeptBefore G k i u r) ++
            List.replicate (M - (start (outAdj G') (i * G.n + u) + layerKeptBefore G k i u r)) 0).length := by
        simp [hwlen']; omega
      have hkb_eq : layerKeptBefore G k i u (e + 1 - start (outAdj G) u) =
          layerKeptBefore G k i u r + 1 := by
        rw [hr1, hkb_succ]
        have hor : 0 ≤ ((outEdges G u).getD r (0, 0)).2 ∨ i < k := Or.inl hnn
        simp only [hor, ↓reduceIte]
      sep_run
      · rw [hkb_eq, ← Nat.add_assoc]
        refine set_take_append_rep (by omega) (by omega) ?_
        rw [← List.getD_eq_getElem _ 0 (by omega)]
        have hnn' : 0 ≤ ((outEdges G u).getD r (0, 0)).2 := hnn
        simp only [hnn', ↓reduceIte] at ht_get
        exact ht_get
      · rw [hkb_eq, ← Nat.add_assoc]
        refine set_take_append_rep (by omega) (by omega) ?_
        rw [← List.getD_eq_getElem _ 0 (by omega)]; exact hw_get'
    · -- `encInt vw.2 % 2 ≠ 0`, i.e., `vw.2 < 0`
      have hneg : vw.2 < 0 := (encInt_mod_two_eq_one_iff vw.2).mp (by omega)
      have hnot_nn : ¬ (0 : ℤ) ≤ vw.2 := by omega
      sep_step
      · -- `isLast = 0`, i.e., `i < k` (interlayer edge to layer `i + 1`)
        have hik : i < k := by split_ifs at hcond_1 with hik; omega
        obtain ⟨hpos_lt, ht_get, hw_get'⟩ := layer_emitted_getElem hG hi hu hr (Or.inr hik)
        have hpos_lt' : start (outAdj G') (i * G.n + u) + layerKeptBefore G k i u r < G'.m := hpos_lt
        have htgt_lt : (i + 1) * G.n + vw.1 < 2 ^ w :=
          lt_of_lt_of_le (layerVertex_lt (by omega) hv_lt) (le_of_lt hn')
        have hpos_b : start (outAdj G') (i * G.n + u) + layerKeptBefore G k i u r <
            ((targets G'.n (outAdj G')).take
              (start (outAdj G') (i * G.n + u) + layerKeptBefore G k i u r) ++
              List.replicate (M - (start (outAdj G') (i * G.n + u) + layerKeptBefore G k i u r)) 0).length := by
          simp [htlen']; omega
        have hpos_w : start (outAdj G') (i * G.n + u) + layerKeptBefore G k i u r <
            ((wTargets G').take
              (start (outAdj G') (i * G.n + u) + layerKeptBefore G k i u r) ++
              List.replicate (M - (start (outAdj G') (i * G.n + u) + layerKeptBefore G k i u r)) 0).length := by
          simp [hwlen']; omega
        have hkb_eq : layerKeptBefore G k i u (e + 1 - start (outAdj G) u) =
            layerKeptBefore G k i u r + 1 := by
          rw [hr1, hkb_succ]
          have hor : 0 ≤ ((outEdges G u).getD r (0, 0)).2 ∨ i < k := Or.inr hik
          simp only [hor, ↓reduceIte]
        sep_run
        · rw [hkb_eq, ← Nat.add_assoc]
          refine set_take_append_rep (by omega) (by omega) ?_
          rw [← List.getD_eq_getElem _ 0 (by omega)]
          have hnot_nn' : ¬ 0 ≤ ((outEdges G u).getD r (0, 0)).2 := hnot_nn
          simp only [hnot_nn', ↓reduceIte] at ht_get
          exact ht_get
        · rw [hkb_eq, ← Nat.add_assoc]
          refine set_take_append_rep (by omega) (by omega) ?_
          rw [← List.getD_eq_getElem _ 0 (by omega)]; exact hw_get'
      · -- `isLast ≠ 0`, i.e., `i = k` (drop negative edge in last layer)
        have hik : i = k := by split_ifs at hcond_1 with hik <;> omega
        have hkb_eq : layerKeptBefore G k i u (e + 1 - start (outAdj G) u) =
            layerKeptBefore G k i u r := by
          rw [hr1, hkb_succ]
          have hfalse : ¬ (0 ≤ ((outEdges G u).getD r (0, 0)).2 ∨ i < k) := by
            intro h; rcases h with h | h; exact hnot_nn h; omega
          simp only [hfalse, ↓reduceIte, Nat.add_zero]
        sep_run
        · rw [hkb_eq]
        · rw [hkb_eq]
  · have hfin : start (outAdj G') (i * G.n + u) +
        layerKeptBefore G k i u (start (outAdj G) (u + 1) - start (outAdj G) u) =
        start (outAdj G') (i * G.n + u + 1) := by
      rw [hdeg, ← length_outEdges, layerKeptBefore_all hi hu, start_succ]
    rw [hfin]
    sep_run
  · rw [hkb0, Nat.add_zero]
  · rw [hkb0, Nat.add_zero]

/-! ### Step 2: Layer loop (`buildLayer`) -/

/-- Build one layer `i` (vertices `base .. base + n - 1`) of `csrLayeredGraph G k`. -/
wram_def buildLayer (vtxP : ℕ) (o, b, wt, oOut, bOut, wtOut, n, base, nextBase, isLast, cur) {
  c := cur
  for u in 0 .. n {
    mem[oOut + base + u] := c
    lo := mem[o + u]
    hi := mem[o + u + 1]
    c := vtxP(b, wt, bOut, wtOut, lo, hi, base, nextBase, isLast, c)
  }
  return c
}

def buildLayerSpec (w : ℕ) : Spec (Graph × ℕ × ℕ) where
  pre := fun (G, k, i) args => ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (oOut : ℕ) (bOut : ℕ) (wtOut : ℕ),
    let G' := csrLayeredGraph G k
    let M := (k + 1) * G.m
    let p0 := start (outAdj G') (i * G.n)
    ⌜args = [o, b, wt, oOut, bOut, wtOut, G.n, i * G.n, (i + 1) * G.n,
        if i = k then 1 else 0, p0] ∧
      G.IsValid ∧ i < k + 1 ∧ 2 < 2 ^ w ∧ (k + 1) * G.n < 2 ^ w ∧ (k + 1) * G.m < 2 ^ w⌝ *
      wadj o b wt G *
      Assn.list oOut ((offsets G'.n (outAdj G')).take (i * G.n) ++
        List.replicate (G'.n + 1 - i * G.n) 0) *
      Assn.list bOut ((targets G'.n (outAdj G')).take p0 ++ List.replicate (M - p0) 0) *
      Assn.list wtOut ((wTargets G').take p0 ++ List.replicate (M - p0) 0)
  post := fun (G, k, i) args v => ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (oOut : ℕ) (bOut : ℕ) (wtOut : ℕ),
    let G' := csrLayeredGraph G k
    let M := (k + 1) * G.m
    let p0 := start (outAdj G') (i * G.n)
    let p1 := start (outAdj G') ((i + 1) * G.n)
    ⌜args = [o, b, wt, oOut, bOut, wtOut, G.n, i * G.n, (i + 1) * G.n,
        if i = k then 1 else 0, p0] ∧ v = p1⌝ *
      wadj o b wt G *
      Assn.list oOut ((offsets G'.n (outAdj G')).take ((i + 1) * G.n) ++
        List.replicate (G'.n + 1 - (i + 1) * G.n) 0) *
      Assn.list bOut ((targets G'.n (outAdj G')).take p1 ++ List.replicate (M - p1) 0) *
      Assn.list wtOut ((wTargets G').take p1 ++ List.replicate (M - p1) 0)

theorem buildLayer_meets {w : ℕ} {p : Program} {f vtxP : ℕ}
    (hp : p.procs[f]? = some (buildLayer vtxP))
    (hvtx : Meets w p vtxP ((buildLayerVertexSpec w).withCost fun x _ => 80 * x.1.outDeg x.2.2.2 + 25)) :
    Meets w p f ((buildLayerSpec w).withCost fun x _ => 85 * x.1.m + 75 * x.1.n + 35) := by
  sep_enter ⟨G, k, i⟩ with hG hi hw hn' hm'
  set G' := csrLayeredGraph G k
  set M := (k + 1) * G.m
  have hwadj : wadj o b wt G =
      Assn.list o (offsets G.n (outAdj G)) * Assn.list b (targets G.n (outAdj G)) *
        Assn.list wt (wTargets G) := rfl
  sep_apply hwadj
  sep_step
  sep_for (fun u (t : ℕ × ℕ) =>
      let pos := start (outAdj G') (i * G.n + u)
      ⟨[o, b, wt, oOut, bOut, wtOut, G.n, i * G.n, (i + 1) * G.n,
        if i = k then 1 else 0, start (outAdj G') (i * G.n), pos, u, t.1, t.2],
       u ≤ G.n, 85 * (G.m - start (outAdj G) u) + 65 * (G.n - u) + 5,
       [Assn.list o (offsets G.n (outAdj G)),
        Assn.list b (targets G.n (outAdj G)),
        Assn.list wt (wTargets G),
        Assn.list oOut ((offsets G'.n (outAdj G')).take (i * G.n + u) ++
          List.replicate (G'.n + 1 - (i * G.n + u)) 0),
        Assn.list bOut ((targets G'.n (outAdj G')).take pos ++ List.replicate (M - pos) 0),
        Assn.list wtOut ((wTargets G').take pos ++ List.replicate (M - pos) 0)]⟩)
    with ⟨lo, hi_r⟩
  · have hlo_get : (offsets G.n (outAdj G))[u]'(by simp; omega) = start (outAdj G) u := by
      simp [offsets]
    have hhi_get : (offsets G.n (outAdj G))[u + 1]'(by simp; omega) = start (outAdj G) (u + 1) := by
      simp [offsets]
    have hsu_succ : start (outAdj G) (u + 1) = start (outAdj G) u + G.outDeg u := by
      rw [start_succ, length_outAdj]
    have hsu1_le : start (outAdj G) (u + 1) ≤ G.m := by
      have := start_mono (outAdj G) (show u + 1 ≤ G.n by omega)
      rwa [start_outAdj_n hG.1] at this
    have hvx : i * G.n + u < G'.n := layerVertex_lt hi hhi
    have hoff_len : i * G.n + u < ((offsets G'.n (outAdj G')).take (i * G.n + u) ++
        List.replicate (G'.n + 1 - (i * G.n + u)) 0).length := by
      simp; omega
    sep_step
    have hset_off : ((offsets G'.n (outAdj G')).take (i * G.n + u) ++
          List.replicate (G'.n + 1 - (i * G.n + u)) 0).set (i * G.n + u)
          (start (outAdj G') (i * G.n + u)) =
        (offsets G'.n (outAdj G')).take (i * G.n + u + 1) ++
          List.replicate (G'.n + 1 - (i * G.n + u + 1)) 0 :=
      set_offsets_step (by omega)
    sep_apply (congrArg (Assn.list oOut) hset_off)
    sep_step
    have hlo_eq : lo_1 = start (outAdj G) u := by rw [hlo_1]; exact hlo_get
    subst hlo_eq
    sep_step
    have hhi_eq : hi_1 = start (outAdj G) (u + 1) := by rw [hhi_1]; exact hhi_get
    subst hhi_eq
    sep_step from (G, k, i, u)
  · have hadd : i * G.n + G.n = (i + 1) * G.n := by ring
    rw [hadd]
    sep_run
    rw [hwadj]; sep_entail
    rw [start_outAdj_n hG.1]; omega

/-! ### Step 3: Outer loop (`buildLayeredGraph`) -/

/-- Build `wadj oOut bOut wtOut (csrLayeredGraph G k)` from `wadj o b wt G` in
`O((k + 1) * (G.n + G.m + 1))` time, returning `(csrLayeredGraph G k).m`. -/
wram_def buildLayeredGraph (layerP : ℕ) (o, b, wt, oOut, bOut, wtOut, n, k) {
  c := 0
  base := 0
  for i in 0 .. k + 1 {
    nextBase := base + n
    isLast := (i == k)
    c := layerP(o, b, wt, oOut, bOut, wtOut, n, base, nextBase, isLast, c)
    base := nextBase
  }
  mem[oOut + base] := c
  return c
}

def buildLayeredGraphSpec (w : ℕ) : Spec (Graph × ℕ) where
  pre := fun (G, k) args => ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (oOut : ℕ) (bOut : ℕ) (wtOut : ℕ),
    let M := (k + 1) * G.m
    ⌜args = [o, b, wt, oOut, bOut, wtOut, G.n, k] ∧ G.IsValid ∧
      2 < 2 ^ w ∧ (k + 1) * G.n < 2 ^ w ∧ (k + 1) * G.m < 2 ^ w ∧ k + 1 < 2 ^ w⌝ *
      wadj o b wt G *
      Assn.list oOut (List.replicate ((k + 1) * G.n + 1) 0) *
      Assn.list bOut (List.replicate M 0) *
      Assn.list wtOut (List.replicate M 0)
  post := fun (G, k) args v => ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (oOut : ℕ) (bOut : ℕ) (wtOut : ℕ),
    ⌜args = [o, b, wt, oOut, bOut, wtOut, G.n, k] ∧ v = (csrLayeredGraph G k).m⌝ *
      wadj o b wt G * wadj oOut bOut wtOut (csrLayeredGraph G k) * Assn.gc

theorem buildLayeredGraph_meets {w : ℕ} {p : Program} {f layerP : ℕ}
    (hp : p.procs[f]? = some (buildLayeredGraph layerP))
    (hlay : Meets w p layerP ((buildLayerSpec w).withCost fun x _ => 85 * x.1.m + 75 * x.1.n + 35)) :
    Meets w p f ((buildLayeredGraphSpec w).withCost fun x _ =>
      100 * (x.2 + 1) * (x.1.n + x.1.m + 1) + 50) := by
  sep_enter ⟨G, k⟩ with hG hw hn' hm' hk1
  set G' := csrLayeredGraph G k
  set M := (k + 1) * G.m
  have hsame := sameGraph_csrLayeredGraph hG k
  have hG'ev : EdgesValid G' := (hsame.isValid.mpr (layeredGraph_isValid hG k)).1
  have hm'_le : G'.m ≤ M := by rw [hsame.m]; exact layeredGraph_m_le G k
  have htlen' : (targets G'.n (outAdj G')).length = G'.m := length_targets_outAdj hG'ev
  have hwlen' : (wTargets G').length = G'.m := length_wTargets_eq hG'ev
  have h0s : (0 : ℕ) = start (outAdj G') (0 * G.n) := by simp [start_zero]
  have h0o : List.replicate ((k + 1) * G.n + 1) 0 =
      (offsets G'.n (outAdj G')).take (0 * G.n) ++ List.replicate (G'.n + 1 - 0 * G.n) 0 := by
    simp [G', csrLayeredGraph]
  have h0b : List.replicate M 0 =
      (targets G'.n (outAdj G')).take (start (outAdj G') (0 * G.n)) ++
        List.replicate (M - start (outAdj G') (0 * G.n)) 0 := by simp [start_zero]
  have h0w : List.replicate M 0 =
      (wTargets G').take (start (outAdj G') (0 * G.n)) ++
        List.replicate (M - start (outAdj G') (0 * G.n)) 0 := by simp [start_zero]
  sep_apply (congrArg (Assn.list oOut) h0o)
  sep_apply (congrArg (Assn.list bOut) h0b)
  sep_apply (congrArg (Assn.list wtOut) h0w)
  sep_step; sep_step
  sep_for (fun i (t : ℕ × ℕ) =>
      let pos := start (outAdj G') (i * G.n)
      ⟨[o, b, wt, oOut, bOut, wtOut, G.n, k, pos, i * G.n, i, t.1, t.2],
       i ≤ k + 1, (85 * G.m + 75 * G.n + 80) * (k + 1 - i) + 20,
       [wadj o b wt G,
        Assn.list oOut ((offsets G'.n (outAdj G')).take (i * G.n) ++
          List.replicate (G'.n + 1 - i * G.n) 0),
        Assn.list bOut ((targets G'.n (outAdj G')).take pos ++ List.replicate (M - pos) 0),
        Assn.list wtOut ((wTargets G').take pos ++ List.replicate (M - pos) 0)]⟩)
    with ⟨nextBase, isLast⟩
  · have hnb_eq : i * G.n + G.n = (i + 1) * G.n := by ring
    have hnb_lt : (i + 1) * G.n < 2 ^ w :=
      lt_of_le_of_lt (Nat.mul_le_mul_right G.n hhi) hn'
    sep_step
    have hnb_1 : nextBase_1 = (i + 1) * G.n := by rw [hnextBase_1]; exact hnb_eq
    subst hnb_1
    sep_step
    sep_step from (G, k, i)
    sep_run
  · have hstart_fin : start (outAdj G') ((k + 1) * G.n) = G'.m := start_outAdj_n hG'ev
    have hgn'_eq : (k + 1) * G.n = G'.n := rfl
    have hoff_fin : ((offsets G'.n (outAdj G')).take ((k + 1) * G.n) ++
          List.replicate (G'.n + 1 - (k + 1) * G.n) 0).set ((k + 1) * G.n)
          (start (outAdj G') ((k + 1) * G.n)) =
        offsets G'.n (outAdj G') := by
      rw [hgn'_eq]
      have h1 := set_offsets_step (G' := G') (u := G'.n) le_rfl
      have h2 : (offsets G'.n (outAdj G')).take (G'.n + 1) ++
            List.replicate (G'.n + 1 - (G'.n + 1)) 0 =
          offsets G'.n (outAdj G') := by
        rw [Nat.sub_self, List.replicate_zero, List.append_nil, ← length_offsets_outAdj G',
          List.take_length]
      exact h1.trans h2
    have htake_b : (targets G'.n (outAdj G')).take (start (outAdj G') ((k + 1) * G.n)) ++
          List.replicate (M - start (outAdj G') ((k + 1) * G.n)) 0 =
        targets G'.n (outAdj G') ++ List.replicate (M - G'.m) 0 := by
      rw [hstart_fin, ← htlen', List.take_length]
    have htake_w : (wTargets G').take (start (outAdj G') ((k + 1) * G.n)) ++
          List.replicate (M - start (outAdj G') ((k + 1) * G.n)) 0 =
        wTargets G' ++ List.replicate (M - G'.m) 0 := by
      rw [hstart_fin, ← hwlen', List.take_length]
    sep_step
    sep_apply (congrArg (Assn.list oOut) hoff_fin)
    sep_apply (congrArg (Assn.list bOut) htake_b)
    sep_apply (congrArg (Assn.list wtOut) htake_w)
    sep_apply Assn.list_append bOut (targets G'.n (outAdj G')) (List.replicate (M - G'.m) 0)
    sep_apply Assn.list_append wtOut (wTargets G') (List.replicate (M - G'.m) 0)
    have hwadj' : Assn.list oOut (offsets G'.n (outAdj G')) *
          Assn.list bOut (targets G'.n (outAdj G')) * Assn.list wtOut (wTargets G') =
        wadj oOut bOut wtOut G' := rfl
    sep_run
    · rw [← hwadj']
      sep_entail

end NegSSSP.FewNeg
