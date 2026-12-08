module

public import WordRAM.Sep.Tactic
public import WordRAM.Sep.CostSpec
public import WordRAM.Std.Adjacency
public import WordRAM.Syntax
public import WordRAM.Module
public import NegSSSP.Wram.GraphLayout

/-!
# General CSR edge compaction (`wadjCompact`)

This file defines CSR-aligned edge masks `edgeMask G P` and implements a general `O(n + m + 1)`
CSR compaction primitive `wadjCompact`: given `wadj o b wt G` and a `0/1` mask array `keep` of
length `G.m` agreeing with a predicate `P : ℕ → ℕ → ℤ → Bool`, it writes
`wadj oOut bOut wtOut (filterEdges G P)` into `n + 1 + 2 * G.m` output cells and returns
`(filterEdges G P).m`.

It also exports list-prefix update lemmas (`set_take_append_rep`, `set_offsets_step`) reused by
other linear-time CSR graph constructions.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace NegSSSP.Wram

/-! ### Edge masks aligned with CSR order -/

/-- The `0/1` edge-keep mask of predicate `P` on `G`'s edges in CSR order. -/
def edgeMask (G : Graph) (P : ℕ → ℕ → ℤ → Bool) : List ℕ :=
  (List.range G.n).flatMap fun u =>
    (outEdges G u).map fun vw => if P u vw.1 vw.2 then 1 else 0

private theorem length_edgeMask_aux (G : Graph) (P : ℕ → ℕ → ℤ → Bool) (k : ℕ) :
    ((List.range k).flatMap fun u =>
      (outEdges G u).map fun vw => if P u vw.1 vw.2 then 1 else 0).length =
      start (outAdj G) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append, ih,
      start_succ]
    simp

theorem length_edgeMask (G : Graph) (P : ℕ → ℕ → ℤ → Bool) :
    (edgeMask G P).length = start (outAdj G) G.n :=
  length_edgeMask_aux G P G.n

theorem length_edgeMask_eq {G : Graph} (hG : EdgesValid G) (P : ℕ → ℕ → ℤ → Bool) :
    (edgeMask G P).length = G.m := by
  rw [length_edgeMask, start_outAdj_n hG]

theorem edgeMask_getD {G : Graph} (P : ℕ → ℕ → ℤ → Bool) {u r : ℕ}
    (hu : u < G.n) (hr : r < (outEdges G u).length) :
    (edgeMask G P).getD (start (outAdj G) u + r) 0 =
      if P u ((outEdges G u).getD r (0, 0)).1 ((outEdges G u).getD r (0, 0)).2 then 1 else 0 := by
  have haux : ∀ k, u < k →
      ((List.range k).flatMap fun z =>
        (outEdges G z).map fun vw => if P z vw.1 vw.2 then 1 else 0).getD
        (start (outAdj G) u + r) 0 =
        if P u ((outEdges G u).getD r (0, 0)).1 ((outEdges G u).getD r (0, 0)).2 then 1 else 0 := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
      · have hlt : start (outAdj G) u + r <
            ((List.range k).flatMap fun z =>
              (outEdges G z).map fun vw => if P z vw.1 vw.2 then 1 else 0).length := by
          rw [length_edgeMask_aux]
          have h1 := start_mono (outAdj G) (show u + 1 ≤ k by omega)
          rw [start_succ, length_outAdj] at h1; rw [length_outEdges] at hr; omega
        rw [List.getD_append _ _ _ _ hlt, ih hk]
      · rw [List.getD_append_right _ _ _ _ (by rw [length_edgeMask_aux]; omega),
          length_edgeMask_aux, Nat.add_sub_cancel_left]
        rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hr), List.getElem_map,
          List.getD_eq_getElem _ _ hr]
  exact haux G.n hu

/-- Number of kept edges among the first `r` outgoing edges of vertex `u`. -/
def keptBefore (G : Graph) (P : ℕ → ℕ → ℤ → Bool) (u r : ℕ) : ℕ :=
  (((outEdges G u).take r).filter fun vw => P u vw.1 vw.2).length

theorem keptBefore_zero (G : Graph) (P : ℕ → ℕ → ℤ → Bool) (u : ℕ) :
    keptBefore G P u 0 = 0 := rfl

theorem keptBefore_all (G : Graph) (P : ℕ → ℕ → ℤ → Bool) (u : ℕ) :
    keptBefore G P u (outEdges G u).length = (outAdj (filterEdges G P) u).length := by
  unfold keptBefore
  rw [List.take_length]
  simp [outAdj, outEdges_filterEdges]

theorem keptBefore_succ (G : Graph) (P : ℕ → ℕ → ℤ → Bool) {u r : ℕ}
    (hr : r < (outEdges G u).length) :
    keptBefore G P u (r + 1) = keptBefore G P u r +
      if P u ((outEdges G u).getD r (0, 0)).1 ((outEdges G u).getD r (0, 0)).2 then 1 else 0 := by
  simp only [keptBefore, List.take_add_one, List.getElem?_eq_getElem hr, Option.toList_some,
    List.filter_append, List.length_append, List.getD_eq_getElem _ _ hr]
  cases h : P u ((outEdges G u)[r]'hr).1 ((outEdges G u)[r]'hr).2 <;> simp [h]

theorem keptBefore_le (G : Graph) (P : ℕ → ℕ → ℤ → Bool) (u r : ℕ) :
    keptBefore G P u r ≤ (outAdj (filterEdges G P) u).length := by
  rw [← keptBefore_all, keptBefore, keptBefore, List.take_length]
  exact ((List.take_sublist r (outEdges G u)).filter _).length_le

theorem filterEdges_m_le (G : Graph) (P : ℕ → ℕ → ℤ → Bool) : (filterEdges G P).m ≤ G.m :=
  List.length_filter_le _ G.edges

private theorem start_filterEdges_le (G : Graph) (P : ℕ → ℕ → ℤ → Bool) (k : ℕ) :
    start (outAdj (filterEdges G P)) k ≤ start (outAdj G) k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [start_succ, start_succ]
    have hle : (outAdj (filterEdges G P) k).length ≤ (outAdj G k).length := by
      simp only [outAdj, List.length_map, outEdges_filterEdges]
      exact List.length_filter_le _ _
    omega

private theorem kept_getElem {G : Graph} (hG : EdgesValid G) (P : ℕ → ℕ → ℤ → Bool)
    {u r : ℕ} (hu : u < G.n) (hr : r < (outEdges G u).length)
    (hp : P u ((outEdges G u).getD r (0, 0)).1 ((outEdges G u).getD r (0, 0)).2 = true) :
    let G' := filterEdges G P
    let pos := start (outAdj G') u + keptBefore G P u r
    pos < G'.m ∧
      (targets G'.n (outAdj G')).getD pos 0 = ((outEdges G u).getD r (0, 0)).1 ∧
      (wTargets G').getD pos 0 = encInt ((outEdges G u).getD r (0, 0)).2 := by
  intro G' pos
  have hG' := edgesValid_filterEdges hG P
  have hsplit : outEdges G u = (outEdges G u).take r ++
      (outEdges G u).getD r (0, 0) :: (outEdges G u).drop (r + 1) := by
    rw [List.getD_eq_getElem _ _ hr, ← List.drop_eq_getElem_cons hr, List.take_append_drop]
  have hfe : outEdges G' u =
      (((outEdges G u).take r).filter fun vw => P u vw.1 vw.2) ++
      (outEdges G u).getD r (0, 0) ::
        (((outEdges G u).drop (r + 1)).filter fun vw => P u vw.1 vw.2) := by
    conv_lhs => rw [outEdges_filterEdges, hsplit]
    simp only [List.filter_append, List.filter_cons, hp, ↓reduceIte]
  have hkb_lt : keptBefore G P u r < (outEdges G' u).length := by
    rw [hfe, keptBefore]; simp
  have hpos_lt : pos < G'.m := by
    have h1 : start (outAdj G') (u + 1) ≤ G'.m := by
      have := start_mono (outAdj G') (show u + 1 ≤ G'.n by exact hu)
      rwa [start_outAdj_n hG'] at this
    rw [start_succ, length_outAdj, ← length_outEdges] at h1
    change start (outAdj G') u + keptBefore G P u r < G'.m
    omega
  refine ⟨hpos_lt, ?_, ?_⟩
  · change (targets G'.n (outAdj G')).getD (start (outAdj G') u + keptBefore G P u r) 0 = _
    rw [targets_outAdj_getD (G := G') hu hkb_lt, hfe]
    have hl : (((outEdges G u).take r).filter fun vw => P u vw.1 vw.2).length =
        keptBefore G P u r := rfl
    rw [List.getD_append_right _ _ _ _ (le_of_eq hl), hl, Nat.sub_self]; rfl
  · change (wTargets G').getD (start (outAdj G') u + keptBefore G P u r) 0 = _
    rw [wTargets_getD (G := G') hu hkb_lt, hfe]
    have hl : (((outEdges G u).take r).filter fun vw => P u vw.1 vw.2).length =
        keptBefore G P u r := rfl
    rw [List.getD_append_right _ _ _ _ (le_of_eq hl), hl, Nat.sub_self]; rfl

/-- Updating position `pos` of `xs.take pos ++ replicate (M - pos) 0` with `xs[pos]` extends the
filled prefix by one. -/
theorem set_take_append_rep {xs : List ℕ} {M pos v : ℕ}
    (hxs : xs.length ≤ M) (hpos : pos < xs.length) (hv : xs[pos]'hpos = v) :
    (xs.take pos ++ List.replicate (M - pos) 0).set pos v =
      xs.take (pos + 1) ++ List.replicate (M - (pos + 1)) 0 := by
  have h1 : xs.take (pos + 1) = xs.take pos ++ [v] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hpos, hv]; simp
  have hrem : M - pos = 1 + (M - (pos + 1)) := by omega
  rw [h1, hrem, List.replicate_add]
  have htk : (xs.take pos).length = pos := by simp; omega
  rw [List.set_append_right _ _ (by omega), htk, Nat.sub_self]
  simp [List.append_assoc]

/-- Updating position `u` of `(offsets G'.n (outAdj G')).take u ++ replicate (G'.n + 1 - u) 0`
with `start (outAdj G') u` extends the filled prefix of `offsets` by one. -/
theorem set_offsets_step {G' : Graph} {u : ℕ} (hu : u ≤ G'.n) :
    ((offsets G'.n (outAdj G')).take u ++ List.replicate (G'.n + 1 - u) 0).set u
        (start (outAdj G') u) =
      (offsets G'.n (outAdj G')).take (u + 1) ++ List.replicate (G'.n + 1 - (u + 1)) 0 := by
  have h1 : (offsets G'.n (outAdj G')).take (u + 1) =
      (offsets G'.n (outAdj G')).take u ++ [start (outAdj G') u] := by
    rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega)]
    simp [offsets]
  have hrem : G'.n + 1 - u = 1 + (G'.n + 1 - (u + 1)) := by omega
  rw [h1, hrem, List.replicate_add]
  have htk : ((offsets G'.n (outAdj G')).take u).length = u := by simp; omega
  rw [List.set_append_right _ _ (by omega), htk, Nat.sub_self]
  simp [List.append_assoc]

/-! ### General CSR compaction (`wadjCompact`) -/

/-- Inner loop of `wadjCompact`: copy kept edges in `[lo, hi)` to `bOut, wtOut` starting at `cur`,
returning the updated cursor `cur`. -/
wram_def wadjCompactVertex (b, wt, keep, bOut, wtOut, lo, hi, cur) {
  c := cur
  for k in lo .. hi {
    f := mem[keep + k]
    if f {
      mem[bOut + c] := mem[b + k]
      mem[wtOut + c] := mem[wt + k]
      c := c + 1
    }
  }
  return c
}

def wadjCompactVertexSpec : Spec (Graph × (ℕ → ℕ → ℤ → Bool) × ℕ) where
  pre := fun (G, P, u) args => ⨆ (b : ℕ) (wt : ℕ) (keep : ℕ) (bOut : ℕ) (wtOut : ℕ),
    ⌜args = [b, wt, keep, bOut, wtOut, start (outAdj G) u, start (outAdj G) (u + 1),
        start (outAdj (filterEdges G P)) u] ∧
      EdgesValid G ∧ u < G.n⌝ *
      Assn.list b (targets G.n (outAdj G)) *
      Assn.list wt (wTargets G) *
      Assn.list keep (edgeMask G P) *
      Assn.list bOut ((targets G.n (outAdj (filterEdges G P))).take
        (start (outAdj (filterEdges G P)) u) ++
        List.replicate (G.m - start (outAdj (filterEdges G P)) u) 0) *
      Assn.list wtOut ((wTargets (filterEdges G P)).take
        (start (outAdj (filterEdges G P)) u) ++
        List.replicate (G.m - start (outAdj (filterEdges G P)) u) 0)
  post := fun (G, P, u) args v => ⨆ (b : ℕ) (wt : ℕ) (keep : ℕ) (bOut : ℕ) (wtOut : ℕ),
    ⌜args = [b, wt, keep, bOut, wtOut, start (outAdj G) u, start (outAdj G) (u + 1),
        start (outAdj (filterEdges G P)) u] ∧
      v = start (outAdj (filterEdges G P)) (u + 1)⌝ *
      Assn.list b (targets G.n (outAdj G)) *
      Assn.list wt (wTargets G) *
      Assn.list keep (edgeMask G P) *
      Assn.list bOut ((targets G.n (outAdj (filterEdges G P))).take
        (start (outAdj (filterEdges G P)) (u + 1)) ++
        List.replicate (G.m - start (outAdj (filterEdges G P)) (u + 1)) 0) *
      Assn.list wtOut ((wTargets (filterEdges G P)).take
        (start (outAdj (filterEdges G P)) (u + 1)) ++
        List.replicate (G.m - start (outAdj (filterEdges G P)) (u + 1)) 0)

theorem wadjCompactVertex_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some wadjCompactVertex) :
    Meets w p f (wadjCompactVertexSpec.withCost fun x _ => 55 * x.1.outDeg x.2.2 + 25) := by
  sep_enter ⟨G, P, u⟩ with hG hu
  set G' := filterEdges G P with hG'_def
  have hG' : EdgesValid G' := edgesValid_filterEdges hG P
  have hm_le : G'.m ≤ G.m := filterEdges_m_le G P
  have htlen : (targets G.n (outAdj G)).length = G.m := length_targets_outAdj hG
  have hwlen : (wTargets G).length = G.m := length_wTargets_eq hG
  have hklen : (edgeMask G P).length = G.m := length_edgeMask_eq hG P
  have htlen' : (targets G.n (outAdj G')).length = G'.m := length_targets_outAdj hG'
  have hwlen' : (wTargets G').length = G'.m := length_wTargets_eq hG'
  have hsu1_le : start (outAdj G) (u + 1) ≤ G.m := by
    have := start_mono (outAdj G) (show u + 1 ≤ G.n by omega)
    rwa [start_outAdj_n hG] at this
  have hsu_le : start (outAdj G) u ≤ start (outAdj G) (u + 1) := start_mono (outAdj G) (by omega)
  have hsu1'_le : start (outAdj G') (u + 1) ≤ G'.m := by
    have := start_mono (outAdj G') (show u + 1 ≤ G'.n by exact hu)
    rwa [start_outAdj_n hG'] at this
  have hdeg : start (outAdj G) (u + 1) - start (outAdj G) u = G.outDeg u := by
    rw [start_succ, length_outAdj]; omega
  sep_step
  have h0b : start (outAdj G') u =
      start (outAdj G') u + keptBefore G P u (start (outAdj G) u - start (outAdj G) u) := by
    simp [keptBefore_zero]
  sep_for (fun k (fv : ℕ) =>
      let pos := start (outAdj G') u + keptBefore G P u (k - start (outAdj G) u)
      ⟨[b, wt, keep, bOut, wtOut, start (outAdj G) u, start (outAdj G) (u + 1),
        start (outAdj G') u, pos, k, fv],
       start (outAdj G) u ≤ k ∧ k ≤ start (outAdj G) (u + 1),
       45 * (start (outAdj G) (u + 1) - k) + 5,
       [Assn.list b (targets G.n (outAdj G)),
        Assn.list wt (wTargets G),
        Assn.list keep (edgeMask G P),
        Assn.list bOut ((targets G.n (outAdj G')).take pos ++ List.replicate (G.m - pos) 0),
        Assn.list wtOut ((wTargets G').take pos ++ List.replicate (G.m - pos) 0)]⟩)
    with fv
  · set r := k - start (outAdj G) u with hr_def
    have hr : r < (outEdges G u).length := by
      rw [start_succ, length_outAdj] at hhi; rw [length_outEdges]; omega
    have hkr : start (outAdj G) u + r = k := by omega
    have hr_succ : k + 1 - start (outAdj G) u = r + 1 := by omega
    have hkb_le : keptBefore G P u r ≤ (outAdj G' u).length := keptBefore_le G P u r
    have hpos_le : start (outAdj G') u + keptBefore G P u r ≤ G'.m := by
      have := start_succ (outAdj G') u; omega
    have hfk : (edgeMask G P)[k]'(by omega) =
        if P u ((outEdges G u).getD r (0, 0)).1 ((outEdges G u).getD r (0, 0)).2 then 1 else 0 := by
      rw [← List.getD_eq_getElem _ 0 (by omega), ← hkr]
      exact edgeMask_getD P hu hr
    sep_step
    have hkeq : f_1 =
        if P u ((outEdges G u).getD r (0, 0)).1 ((outEdges G u).getD r (0, 0)).2 then 1 else 0 := by
      rw [hf_1]; exact hfk
    cases hP : P u ((outEdges G u).getD r (0, 0)).1 ((outEdges G u).getD r (0, 0)).2
    · rw [hP] at hkeq; simp only [Bool.false_eq_true, ↓reduceIte] at hkeq
      subst hkeq
      have hkb_s : keptBefore G P u (r + 1) = keptBefore G P u r := by
        rw [keptBefore_succ G P hr, hP]; simp
      sep_run
      all_goals (simp only [hr_succ, hkb_s])
    · rw [hP] at hkeq; simp only [↓reduceIte] at hkeq
      subst hkeq
      have hkb_s : keptBefore G P u (r + 1) = keptBefore G P u r + 1 := by
        rw [keptBefore_succ G P hr, hP]; simp
      obtain ⟨hpos_lt, hbt, hwt_eq⟩ := kept_getElem hG P hu hr hP
      have hpos_lt' : start (outAdj G') u + keptBefore G P u r < G'.m := hpos_lt
      have hbt' : (targets G.n (outAdj G'))[start (outAdj G') u + keptBefore G P u r]'(by rw [htlen']; exact hpos_lt') =
          ((outEdges G u).getD r (0, 0)).1 := by
        rw [← List.getD_eq_getElem _ 0 (by rw [htlen']; exact hpos_lt')]; exact hbt
      have hwt' : (wTargets G')[start (outAdj G') u + keptBefore G P u r]'(by rw [hwlen']; exact hpos_lt') =
          encInt ((outEdges G u).getD r (0, 0)).2 := by
        rw [← List.getD_eq_getElem _ 0 (by rw [hwlen']; exact hpos_lt')]; exact hwt_eq
      have hblen : start (outAdj G') u + keptBefore G P u r <
          ((targets G.n (outAdj G')).take (start (outAdj G') u + keptBefore G P u r) ++
            List.replicate (G.m - (start (outAdj G') u + keptBefore G P u r)) 0).length := by
        rw [List.length_append, List.length_take, htlen', Nat.min_eq_left hpos_lt'.le,
          List.length_replicate]; omega
      have hwlen_out : start (outAdj G') u + keptBefore G P u r <
          ((wTargets G').take (start (outAdj G') u + keptBefore G P u r) ++
            List.replicate (G.m - (start (outAdj G') u + keptBefore G P u r)) 0).length := by
        rw [List.length_append, List.length_take, hwlen', Nat.min_eq_left hpos_lt'.le,
          List.length_replicate]; omega
      have hb_get : (targets G.n (outAdj G))[k]'(by omega) = ((outEdges G u).getD r (0, 0)).1 := by
        rw [← List.getD_eq_getElem _ 0 (by omega), ← hkr]; exact targets_outAdj_getD hu hr
      have hw_get : (wTargets G)[k]'(by omega) = encInt ((outEdges G u).getD r (0, 0)).2 := by
        rw [← List.getD_eq_getElem _ 0 (by omega), ← hkr]; exact wTargets_getD hu hr
      have hpos_fit : start (outAdj G') u + keptBefore G P u r + 1 ≤ start (outAdj G) (u + 1) := by
        have h1 : keptBefore G P u (r + 1) ≤ (outAdj G' u).length := keptBefore_le G P u (r + 1)
        have h2 : start (outAdj G') (u + 1) ≤ start (outAdj G) (u + 1) := start_filterEdges_le G P (u + 1)
        rw [start_succ] at h2
        omega
      sep_words
      sep_run
      · rw [hb_get, hr_succ, hkb_s, ← Nat.add_assoc]
        exact set_take_append_rep (by rw [htlen']; omega) (by rw [htlen']; exact hpos_lt') hbt'
      · rw [hw_get, hr_succ, hkb_s, ← Nat.add_assoc]
        exact set_take_append_rep (by rw [hwlen']; omega) (by rw [hwlen']; exact hpos_lt') hwt'
      · rw [hr_succ, hkb_s]; omega
  · have hdone : start (outAdj G') u +
        keptBefore G P u (start (outAdj G) (u + 1) - start (outAdj G) u) =
        start (outAdj G') (u + 1) := by
      rw [hdeg, ← length_outEdges, keptBefore_all, start_succ]
    sep_run
    · rw [hdone]
    · rw [hdone]
  · rw [← h0b]
  · rw [← h0b]

/-- Compact a CSR graph `wadj o b wt G` using a `0/1` edge mask `keep` into `n + 1 + 2 * m` cells:
* `oOut` (`n + 1` cells),
* `bOut` (`m` cells, first `m'` hold `targets`),
* `wtOut` (`m` cells, first `m'` hold `wTargets`),
returning `m' = (filterEdges G P).m`. -/
wram_def wadjCompact (compVP : ℕ) (o, b, wt, keep, oOut, bOut, wtOut, n) {
  cur := 0
  for u in 0 .. n {
    mem[oOut + u] := cur
    lo := mem[o + u]
    hi := mem[o + u + 1]
    cur := compVP(b, wt, keep, bOut, wtOut, lo, hi, cur)
  }
  mem[oOut + n] := cur
  return cur
}

def wadjCompactSpec : Spec (Graph × (ℕ → ℕ → ℤ → Bool)) where
  pre := fun (G, P) args => ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (keep : ℕ) (oOut : ℕ) (bOut : ℕ) (wtOut : ℕ),
    ⌜args = [o, b, wt, keep, oOut, bOut, wtOut, G.n] ∧ EdgesValid G⌝ *
      wadj o b wt G * Assn.list keep (edgeMask G P) *
      Assn.list oOut (List.replicate (G.n + 1) 0) *
      Assn.list bOut (List.replicate G.m 0) *
      Assn.list wtOut (List.replicate G.m 0)
  post := fun (G, P) args v => ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (keep : ℕ) (oOut : ℕ) (bOut : ℕ) (wtOut : ℕ),
    ⌜args = [o, b, wt, keep, oOut, bOut, wtOut, G.n] ∧ v = (filterEdges G P).m⌝ *
      wadj o b wt G * Assn.list keep (edgeMask G P) *
      wadj oOut bOut wtOut (filterEdges G P)

theorem wadjCompact_meets {w : ℕ} {p : Program} {f compVP : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some (wadjCompact compVP))
    (hvp : Meets w p compVP (wadjCompactVertexSpec.withCost fun x _ => 55 * x.1.outDeg x.2.2 + 25)) :
    Meets w p f (wadjCompactSpec.withCost fun x _ => 60 * x.1.m + 65 * x.1.n + 40) := by
  sep_enter ⟨G, P⟩ with hG
  set G' := filterEdges G P with hG'_def
  have hG' : EdgesValid G' := edgesValid_filterEdges hG P
  have hm_le : G'.m ≤ G.m := filterEdges_m_le G P
  have htlen' : (targets G.n (outAdj G')).length = G'.m := length_targets_outAdj hG'
  have hwlen' : (wTargets G').length = G'.m := length_wTargets_eq hG'
  have hwadj : wadj o b wt G =
      Assn.list o (offsets G.n (outAdj G)) * Assn.list b (targets G.n (outAdj G)) *
        Assn.list wt (wTargets G) := rfl
  sep_apply hwadj
  have h0o : List.replicate (G.n + 1) 0 =
      (offsets G.n (outAdj G')).take 0 ++ List.replicate (G.n + 1 - 0) 0 := by simp
  have h0b : List.replicate G.m 0 =
      (targets G.n (outAdj G')).take (start (outAdj G') 0) ++
        List.replicate (G.m - start (outAdj G') 0) 0 := by simp [start_zero]
  have h0w : List.replicate G.m 0 =
      (wTargets G').take (start (outAdj G') 0) ++
        List.replicate (G.m - start (outAdj G') 0) 0 := by simp [start_zero]
  sep_apply (congrArg (Assn.list oOut) h0o)
  sep_apply (congrArg (Assn.list bOut) h0b)
  sep_apply (congrArg (Assn.list wtOut) h0w)
  sep_step
  sep_for (fun u (t : ℕ × ℕ) =>
      ⟨[o, b, wt, keep, oOut, bOut, wtOut, G.n, start (outAdj G') u, u, t.1, t.2],
       u ≤ G.n,
       60 * (G.m - start (outAdj G) u) + 55 * (G.n - u) + 15,
       [Assn.list o (offsets G.n (outAdj G)),
        Assn.list b (targets G.n (outAdj G)),
        Assn.list wt (wTargets G),
        Assn.list keep (edgeMask G P),
        Assn.list oOut ((offsets G.n (outAdj G')).take u ++ List.replicate (G.n + 1 - u) 0),
        Assn.list bOut ((targets G.n (outAdj G')).take (start (outAdj G') u) ++
          List.replicate (G.m - start (outAdj G') u) 0),
        Assn.list wtOut ((wTargets G').take (start (outAdj G') u) ++
          List.replicate (G.m - start (outAdj G') u) 0)]⟩)
    with ⟨lo, hi⟩
  · have hlo_get : (offsets G.n (outAdj G))[u]'(by simp; omega) = start (outAdj G) u := by
      simp [offsets]
    have hhi_get : (offsets G.n (outAdj G))[u + 1]'(by simp; omega) = start (outAdj G) (u + 1) := by
      simp [offsets]
    have hsu_succ : start (outAdj G) (u + 1) = start (outAdj G) u + G.outDeg u := by
      rw [start_succ, length_outAdj]
    have hsu1_le : start (outAdj G) (u + 1) ≤ G.m := by
      have := start_mono (outAdj G) (show u + 1 ≤ G.n by omega)
      rwa [start_outAdj_n hG] at this
    have ho_len : u < ((offsets G.n (outAdj G')).take u ++ List.replicate (G.n + 1 - u) 0).length := by
      simp [length_offsets]; omega
    sep_step
    have hset_o := set_offsets_step (G' := G') (u := u) (by exact hhi.le)
    sep_apply (congrArg (Assn.list oOut) hset_o)
    sep_step
    have hlo_eq : lo_1 = start (outAdj G) u := by rw [hlo_1]; exact hlo_get
    subst hlo_eq
    sep_step
    have hhi_eq : hi_1 = start (outAdj G) (u + 1) := by rw [hhi_1]; exact hhi_get
    subst hhi_eq
    sep_step from (G, P, u)
  · have ho_len : G.n < ((offsets G.n (outAdj G')).take G.n ++ List.replicate (G.n + 1 - G.n) 0).length := by
      simp [length_offsets]
    sep_step
    have hset_o := set_offsets_step (G' := G') (u := G.n) le_rfl
    have hfin_o : (offsets G.n (outAdj G')).take (G.n + 1) ++
        List.replicate (G.n + 1 - (G.n + 1)) 0 = offsets G'.n (outAdj G') := by
      have hlen_o : (offsets G.n (outAdj G')).length = G.n + 1 := length_offsets _ _
      rw [List.take_of_length_le (le_of_eq hlen_o), Nat.sub_self, List.replicate_zero,
        List.append_nil]
      rfl
    sep_apply (congrArg (Assn.list oOut) (hset_o.trans hfin_o))
    have hstart' : start (outAdj G') G.n = G'.m := start_outAdj_n hG'
    have hfin_b : Assn.list bOut ((targets G.n (outAdj G')).take (start (outAdj G') G.n) ++
          List.replicate (G.m - start (outAdj G') G.n) 0) =
        Assn.list bOut (targets G'.n (outAdj G')) *
          Assn.list (bOut + G'.m) (List.replicate (G.m - G'.m) 0) := by
      rw [hstart', List.take_of_length_le (by rw [htlen']), Assn.list_append, htlen']; rfl
    have hfin_w : Assn.list wtOut ((wTargets G').take (start (outAdj G') G.n) ++
          List.replicate (G.m - start (outAdj G') G.n) 0) =
        Assn.list wtOut (wTargets G') *
          Assn.list (wtOut + G'.m) (List.replicate (G.m - G'.m) 0) := by
      rw [hstart', List.take_of_length_le (by rw [hwlen']), Assn.list_append, hwlen']
    sep_apply hfin_b
    sep_apply hfin_w
    sep_run
    rw [hwadj, wadj_eq]; sep_entail
    rw [start_outAdj_n hG]; omega

end NegSSSP.Wram
