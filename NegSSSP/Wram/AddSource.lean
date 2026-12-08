module

public import WordRAM.Std.Array
public import NegSSSP.Wram.Filter

/-!
# Adding a super-source (`addSourceSubset`, `addSource`, `graphGC`)

This file implements `O(n + m + 1)` Word RAM procedures for adding a super-source vertex `G.n`
with `0`-weight outgoing edges:

* `graphAddSourceSubset`: builds `addSourceSubset G S` (edges `(G.n, v, 0)` for `v < G.n` with
  `mask[v] ≠ 0`, used for Section 5.1's `G''`), returning `(addSourceSubset G S).m`.
* `graphAddSource`: builds `addSource G` (edges `(G.n, v, 0)` for all `v < G.n`, used for
  Lemma 5.2 and `G^C`), returning `G.m + G.n`.
* `graphGC`: builds `graphGC G comp = addSource (delInterSCC G comp)` (Section 5.1's `G^C`) by
  composing `graphFilterVP` (`mode = 1`) and `graphAddSource`, returning `(graphGC G comp).m`.

All procedures are packaged in `addSourceMod : Module String`, which depends on `WordRAM.Std.arrayMod`
(`copy`) and `filterMod` (`graphFilterVP`).
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace NegSSSP.Wram

/-! ### CSR identities for `addSourceSubset` and `addSource` -/

theorem m_addSourceSubset (G : Graph) (S : ℕ → Bool) :
    (addSourceSubset G S).m = G.m + ((List.range G.n).filter S).length := by
  simp [Graph.m, addSourceSubset]

theorem m_addSource (G : Graph) : (addSource G).m = G.m + G.n := by
  simp [Graph.m, addSource]

theorem start_addSourceSubset_le (G : Graph) (S : ℕ → Bool) {u : ℕ} (hu : u ≤ G.n) :
    start (outAdj (addSourceSubset G S)) u = start (outAdj G) u := by
  induction u with
  | zero => rfl
  | succ u ih =>
    rw [start_succ, start_succ, ih (by omega)]
    congr 1
    have hlt : u < G.n := by omega
    simp only [outAdj, outEdges_addSourceSubset_lt G S hlt]

theorem offsets_addSourceSubset {G : Graph} (hG : EdgesValid G) (S : ℕ → Bool) :
    offsets (addSourceSubset G S).n (outAdj (addSourceSubset G S)) =
      offsets G.n (outAdj G) ++ [(addSourceSubset G S).m] := by
  change offsets (G.n + 1) (outAdj (addSourceSubset G S)) = _
  unfold offsets
  rw [List.range_succ (n := G.n + 1), List.map_append, List.map_singleton]
  congr 1
  · apply List.map_congr_left; intro u hu
    rw [List.mem_range] at hu
    exact start_addSourceSubset_le G S (by omega)
  · congr 1
    exact start_outAdj_n (edgesValid_addSourceSubset hG S)

theorem targets_addSourceSubset {G : Graph} (hG : EdgesValid G) (S : ℕ → Bool) :
    targets (addSourceSubset G S).n (outAdj (addSourceSubset G S)) =
      targets G.n (outAdj G) ++ (List.range G.n).filter S := by
  change targets (G.n + 1) (outAdj (addSourceSubset G S)) = _
  unfold targets
  rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
  congr 1
  · apply List.flatMap_congr; intro u hu
    rw [List.mem_range] at hu
    simp only [outAdj, outEdges_addSourceSubset_lt G S hu]
  · simp [outAdj, outEdges_addSourceSubset_n hG S, Function.comp_def]

theorem wTargets_addSourceSubset {G : Graph} (hG : EdgesValid G) (S : ℕ → Bool) :
    wTargets (addSourceSubset G S) =
      wTargets G ++ List.replicate ((List.range G.n).filter S).length 0 := by
  unfold wTargets
  change (((List.range (G.n + 1)).flatMap fun u => outWts (addSourceSubset G S) u).map encInt) = _
  rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.map_append]
  congr 1
  · congr 1
    apply List.flatMap_congr; intro u hu
    rw [List.mem_range] at hu
    simp only [outWts, outEdges_addSourceSubset_lt G S hu]
  · simp only [outWts, outEdges_addSourceSubset_n hG S, List.map_map]
    have hconst : (((List.range G.n).filter S).map (encInt ∘ Prod.snd ∘ fun v => (v, (0 : ℤ)))) =
        ((List.range G.n).filter S).map (fun _ => 0) := by
      apply List.map_congr_left; intro _ _; rfl
    rw [hconst, List.map_const']

theorem offsets_addSource {G : Graph} (hG : EdgesValid G) :
    offsets (addSource G).n (outAdj (addSource G)) = offsets G.n (outAdj G) ++ [G.m + G.n] := by
  rw [addSource_eq_addSourceSubset, offsets_addSourceSubset hG, ← addSource_eq_addSourceSubset,
    m_addSource]

theorem targets_addSource {G : Graph} (hG : EdgesValid G) :
    targets (addSource G).n (outAdj (addSource G)) = targets G.n (outAdj G) ++ List.range G.n := by
  rw [addSource_eq_addSourceSubset, targets_addSourceSubset hG]
  simp

theorem wTargets_addSource {G : Graph} (hG : EdgesValid G) :
    wTargets (addSource G) = wTargets G ++ List.replicate G.n 0 := by
  rw [addSource_eq_addSourceSubset, wTargets_addSourceSubset hG]
  simp

/-! ### Helper loops: `writeMaskTargets` and `writeRange` -/

/-- Append all `v ∈ [0, n)` with `mask[v] ≠ 0` to `dst[0 .. c)`, returning `c`. -/
wram_def writeMaskTargets (mask, dst, n) {
  c := 0
  for v in 0 .. n {
    f := mem[mask + v]
    if f {
      mem[dst + c] := v
      c := c + 1
    }
  }
  return c
}

def writeMaskTargetsSpec : Spec (List ℕ × (ℕ → Bool)) where
  pre := fun (mask, S) args => ⨆ (mAddr : ℕ) (dst : ℕ),
    ⌜args = [mAddr, dst, mask.length] ∧
      (∀ v < mask.length, mask.getD v 0 ≠ 0 ↔ S v = true)⌝ *
      Assn.list mAddr mask * Assn.list dst (List.replicate mask.length 0)
  post := fun (mask, S) args v => ⨆ (mAddr : ℕ) (dst : ℕ),
    ⌜args = [mAddr, dst, mask.length] ∧ v = ((List.range mask.length).filter S).length⌝ *
      Assn.list mAddr mask * Assn.list dst ((List.range mask.length).filter S)

theorem writeMaskTargets_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some writeMaskTargets) :
    Meets w p f (writeMaskTargetsSpec.withCost fun x _ => 45 * x.1.length + 20) := by
  sep_enter ⟨mask, S⟩ with hS
  set n := mask.length with hn_def
  sep_step
  have h0 : List.replicate n 0 =
      ((List.range 0).filter S) ++ List.replicate (n - ((List.range 0).filter S).length) 0 := by
    simp
  sep_apply (congrArg (Assn.list dst) h0)
  sep_for (fun v (fv : ℕ) =>
      let kept := (List.range v).filter S
      ⟨[mAddr, dst, n, kept.length, v, fv], v ≤ n, 35 * (n - v) + 5,
       [Assn.list mAddr mask,
        Assn.list dst (kept ++ List.replicate (n - kept.length) 0)]⟩)
    with fv
  · have hkl : ((List.range v).filter S).length ≤ v := by
      have := List.length_filter_le S (List.range v); simpa using this
    have hstep_range : (List.range (v + 1)).filter S =
        (List.range v).filter S ++ if S v then [v] else [] := by
      rw [List.range_succ, List.filter_append]
      cases h : S v <;> simp [h]
    have hfv_get : mask[v]'(by omega) = mask.getD v 0 := (List.getD_eq_getElem _ 0 (by omega)).symm
    sep_step
    by_cases hSv : S v = true
    · have hne : mask[v]'(by omega) ≠ 0 := by rw [hfv_get]; exact (hS v hhi).mpr hSv
      have hlen_dst : ((List.range v).filter S).length <
          ((List.range v).filter S ++ List.replicate (n - ((List.range v).filter S).length) 0).length := by
        simp; omega
      have hstep_eq : (List.range (v + 1)).filter S = (List.range v).filter S ++ [v] := by
        rw [hstep_range, hSv]; simp
      have hstep_len : ((List.range (v + 1)).filter S).length = ((List.range v).filter S).length + 1 := by
        rw [hstep_eq]; simp
      sep_words
      sep_run
      rw [hstep_eq]
      have hrem : n - ((List.range v).filter S).length =
          1 + (n - (((List.range v).filter S).length + 1)) := by omega
      rw [hrem, List.replicate_add, List.set_append_right _ _ le_rfl, Nat.sub_self]
      simp [List.append_assoc]
    · have heq0 : mask[v]'(by omega) = 0 := by
        rw [hfv_get]; by_contra hc; exact hSv ((hS v hhi).mp hc)
      have hSf : S v = false := Bool.eq_false_iff.mpr hSv
      have hstep_eq : (List.range (v + 1)).filter S = (List.range v).filter S := by
        rw [hstep_range, hSf]; simp
      sep_run
  · have hfin : Assn.list dst ((List.range n).filter S ++
          List.replicate (n - ((List.range n).filter S).length) 0) =
        Assn.list dst ((List.range n).filter S) *
          Assn.list (dst + ((List.range n).filter S).length)
            (List.replicate (n - ((List.range n).filter S).length) 0) := by
      rw [Assn.list_append]
    sep_apply hfin
    sep_run

/-- Write `[0, 1, ..., n - 1]` into `dst[0 .. n)`. -/
wram_def writeRange (dst, n) {
  for v in 0 .. n {
    mem[dst + v] := v
  }
  return 0
}

def writeRangeSpec : Spec ℕ where
  pre := fun n args => ⨆ (dst : ℕ),
    ⌜args = [dst, n]⌝ * Assn.list dst (List.replicate n 0)
  post := fun n args v => ⨆ (dst : ℕ),
    ⌜args = [dst, n] ∧ v = 0⌝ * Assn.list dst (List.range n)

theorem writeRange_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some writeRange) :
    Meets w p f (writeRangeSpec.withCost fun n _ => 25 * n + 15) := by
  sep_enter n
  have h0 : List.replicate n 0 = (List.range n).take 0 ++ List.replicate (n - 0) 0 := by simp
  sep_apply (congrArg (Assn.list dst) h0)
  sep_for fun v => ⟨[dst, n, v], v ≤ n, 15 * (n - v) + 5,
      [Assn.list dst ((List.range n).take v ++ List.replicate (n - v) 0)]⟩
  · have hlen : v < ((List.range n).take v ++ List.replicate (n - v) 0).length := by simp; omega
    sep_run
    exact set_take_append_rep (by simp) (by simp; exact hhi) (by simp)
  · sep_run

/-! ### `graphAddSourceSubset`, `graphAddSource`, and `graphGC` -/

/-- Space consumed by `graphAddSourceSubset` and `graphAddSource` on a graph of `n` vertices and
`m` edges. -/
def addSourceSpace (n m : ℕ) : ℕ := 3 * n + 2 + 2 * m

/-- Build `addSourceSubset G S` in `addSourceSpace G.n G.m = 3 * n + 2 + 2 * m` tank cells at `h`:
* `oOut = h` (`n + 2` cells),
* `bOut = h + n + 2` (`m + n` cells),
* `wtOut = h + 2 * n + 2 + m` (`m + n` cells),
returning `(addSourceSubset G S).m`. -/
wram_def graphAddSourceSubset (copyP wmaskP : ℕ) (o, b, wt, mask, n, m, h) {
  x := copyP(o, h, n + 1)
  x := copyP(b, h + n + 2, m)
  x := copyP(wt, h + 2 * n + 2 + m, m)
  d := wmaskP(mask, h + n + 2 + m, n)
  mem[h + n + 1] := m + d
  return m + d
}

def graphAddSourceSubsetSpec (w : ℕ) : Spec (Graph × List ℕ × (ℕ → Bool) × ℕ) where
  pre := fun (G, mask, S, r) args => ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (mAddr : ℕ) (h : ℕ),
    ⌜args = [o, b, wt, mAddr, G.n, G.m, h] ∧ EdgesValid G ∧
      mask.length = G.n ∧ (∀ v < G.n, mask.getD v 0 ≠ 0 ↔ S v = true) ∧
      1 < 2 ^ w ∧ h + addSourceSpace G.n G.m < 2 ^ w⌝ *
      wadj o b wt G * Assn.list mAddr mask * Assn.tank h (addSourceSpace G.n G.m + r)
  post := fun (G, mask, S, r) args v => ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (mAddr : ℕ) (h : ℕ),
    ⌜args = [o, b, wt, mAddr, G.n, G.m, h] ∧ v = (addSourceSubset G S).m⌝ *
      wadj o b wt G * Assn.list mAddr mask *
      wadj h (h + G.n + 2) (h + 2 * G.n + 2 + G.m) (addSourceSubset G S) *
      Assn.tank (h + addSourceSpace G.n G.m) r

theorem graphAddSourceSubset_meets {w : ℕ} {p : Program} {f copyP wmaskP : ℕ}
    (hp : p.procs[f]? = some (graphAddSourceSubset copyP wmaskP))
    (hcopy : Meets w p copyP ((copySpec w).withCost fun x _ => 17 * x.1.length + 10))
    (hmask : Meets w p wmaskP (writeMaskTargetsSpec.withCost fun x _ => 45 * x.1.length + 20)) :
    Meets w p f ((graphAddSourceSubsetSpec w).withCost fun x _ =>
      75 * x.1.n + 45 * x.1.m + 140) := by
  sep_enter ⟨G, mask, S, r⟩ with hG hmlen hS hw hfit
  have hsp : addSourceSpace G.n G.m + r =
      ((G.n + 1 + 1) + ((G.m + G.n) + (G.m + G.n))) + r := by
    unfold addSourceSpace; omega
  sep_apply (congrArg (Assn.tank h) hsp)
  sep_apply Assn.tank_take h ((G.n + 1 + 1) + ((G.m + G.n) + (G.m + G.n))) r
  sep_apply list_replicate_split h (G.n + 1 + 1) ((G.m + G.n) + (G.m + G.n))
  sep_apply list_replicate_split h (G.n + 1) 1
  sep_apply list_replicate_split (h + (G.n + 1 + 1)) (G.m + G.n) (G.m + G.n)
  sep_apply list_replicate_split (h + (G.n + 1 + 1)) G.m G.n
  sep_apply list_replicate_split (h + (G.n + 1 + 1) + (G.m + G.n)) G.m G.n
  have hwadj : wadj o b wt G =
      Assn.list o (offsets G.n (outAdj G)) * Assn.list b (targets G.n (outAdj G)) *
        Assn.list wt (wTargets G) := rfl
  sep_apply hwadj
  have htlen : (targets G.n (outAdj G)).length = G.m := length_targets_outAdj hG
  have hwlen : (wTargets G).length = G.m := length_wTargets_eq hG
  have hS' : ∀ v < mask.length, mask.getD v 0 ≠ 0 ↔ S v = true := by rw [hmlen]; exact hS
  sep_step from (offsets G.n (outAdj G), List.replicate (G.n + 1) 0)
  sep_step from (targets G.n (outAdj G), List.replicate G.m 0)
  sep_step from (wTargets G, List.replicate G.m 0)
  sep_step from (mask, S)
  set d := ((List.range G.n).filter S).length with hd_def
  have hd_le : d ≤ G.n := by
    have := List.length_filter_le S (List.range G.n); simpa [hd_def] using this
  have hmd_fit : G.m + d < 2 ^ w := by unfold addSourceSpace at hfit; omega
  have hpt : Assn.list (h + (G.n + 1)) (List.replicate 1 0) = (h + (G.n + 1)) ↦ 0 := by
    simp [Assn.list]
  sep_apply hpt
  sep_step
  have hwt_split : List.replicate G.n 0 = List.replicate d 0 ++ List.replicate (G.n - d) 0 := by
    rw [← List.replicate_add, Nat.add_sub_cancel' hd_le]
  sep_apply (congrArg (Assn.list (h + (G.n + 1 + 1) + (G.m + G.n) + G.m)) hwt_split)
  sep_apply (Assn.list_append (h + (G.n + 1 + 1) + (G.m + G.n) + G.m)
    (List.replicate d 0) (List.replicate (G.n - d) 0))
  have ho_eq : Assn.list h (offsets (addSourceSubset G S).n (outAdj (addSourceSubset G S))) =
      Assn.list h (offsets G.n (outAdj G)) * ((h + (G.n + 1)) ↦ (G.m + d)) := by
    rw [offsets_addSourceSubset hG S, Assn.list_append, length_offsets, m_addSourceSubset]
    simp [Assn.list, hd_def]
  have hb_eq : Assn.list (h + G.n + 2) (targets (addSourceSubset G S).n (outAdj (addSourceSubset G S))) =
      Assn.list (h + G.n + 2) (targets G.n (outAdj G)) *
        Assn.list (h + G.n + 2 + G.m) ((List.range G.n).filter S) := by
    rw [targets_addSourceSubset hG S, Assn.list_append, htlen]
  have hw_eq : Assn.list (h + 2 * G.n + 2 + G.m) (wTargets (addSourceSubset G S)) =
      Assn.list (h + 2 * G.n + 2 + G.m) (wTargets G) *
        Assn.list (h + 2 * G.n + 2 + G.m + G.m) (List.replicate d 0) := by
    rw [wTargets_addSourceSubset hG S, Assn.list_append, hwlen]
  have ha1 : h + (G.n + 1 + 1) + (G.m + G.n) + G.m = h + 2 * G.n + 2 + G.m + G.m := by omega
  sep_run
  · rw [hwadj, wadj_eq, ho_eq, hb_eq, hw_eq, hd, hmlen, ha1]; sep_entail
  · rw [hd, hmlen, m_addSourceSubset]

/-- Build `addSource G` in `addSourceSpace G.n G.m = 3 * n + 2 + 2 * m` tank cells at `h`:
* `oOut = h` (`n + 2` cells),
* `bOut = h + n + 2` (`m + n` cells),
* `wtOut = h + 2 * n + 2 + m` (`m + n` cells),
returning `(addSource G).m = G.m + G.n`. -/
wram_def graphAddSource (copyP wrangeP : ℕ) (o, b, wt, n, m, h) {
  x := copyP(o, h, n + 1)
  x := copyP(b, h + n + 2, m)
  x := copyP(wt, h + 2 * n + 2 + m, m)
  x := wrangeP(h + n + 2 + m, n)
  mem[h + n + 1] := m + n
  return m + n
}

def graphAddSourceSpec (w : ℕ) : Spec (Graph × ℕ) where
  pre := fun (G, r) args => ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (h : ℕ),
    ⌜args = [o, b, wt, G.n, G.m, h] ∧ EdgesValid G ∧
      1 < 2 ^ w ∧ h + addSourceSpace G.n G.m < 2 ^ w⌝ *
      wadj o b wt G * Assn.tank h (addSourceSpace G.n G.m + r)
  post := fun (G, r) args v => ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (h : ℕ),
    ⌜args = [o, b, wt, G.n, G.m, h] ∧ v = (addSource G).m⌝ *
      wadj o b wt G *
      wadj h (h + G.n + 2) (h + 2 * G.n + 2 + G.m) (addSource G) *
      Assn.tank (h + addSourceSpace G.n G.m) r

theorem graphAddSource_meets {w : ℕ} {p : Program} {f copyP wrangeP : ℕ}
    (hp : p.procs[f]? = some (graphAddSource copyP wrangeP))
    (hcopy : Meets w p copyP ((copySpec w).withCost fun x _ => 17 * x.1.length + 10))
    (hrange : Meets w p wrangeP (writeRangeSpec.withCost fun n _ => 25 * n + 15)) :
    Meets w p f ((graphAddSourceSpec w).withCost fun x _ =>
      55 * x.1.n + 45 * x.1.m + 140) := by
  sep_enter ⟨G, r⟩ with hG hw hfit
  have hsp : addSourceSpace G.n G.m + r =
      ((G.n + 1 + 1) + ((G.m + G.n) + (G.m + G.n))) + r := by
    unfold addSourceSpace; omega
  sep_apply (congrArg (Assn.tank h) hsp)
  sep_apply Assn.tank_take h ((G.n + 1 + 1) + ((G.m + G.n) + (G.m + G.n))) r
  sep_apply list_replicate_split h (G.n + 1 + 1) ((G.m + G.n) + (G.m + G.n))
  sep_apply list_replicate_split h (G.n + 1) 1
  sep_apply list_replicate_split (h + (G.n + 1 + 1)) (G.m + G.n) (G.m + G.n)
  sep_apply list_replicate_split (h + (G.n + 1 + 1)) G.m G.n
  sep_apply list_replicate_split (h + (G.n + 1 + 1) + (G.m + G.n)) G.m G.n
  have hwadj : wadj o b wt G =
      Assn.list o (offsets G.n (outAdj G)) * Assn.list b (targets G.n (outAdj G)) *
        Assn.list wt (wTargets G) := rfl
  sep_apply hwadj
  have htlen : (targets G.n (outAdj G)).length = G.m := length_targets_outAdj hG
  have hwlen : (wTargets G).length = G.m := length_wTargets_eq hG
  sep_step from (offsets G.n (outAdj G), List.replicate (G.n + 1) 0)
  sep_step from (targets G.n (outAdj G), List.replicate G.m 0)
  sep_step from (wTargets G, List.replicate G.m 0)
  sep_step from G.n
  have hpt : Assn.list (h + (G.n + 1)) (List.replicate 1 0) = (h + (G.n + 1)) ↦ 0 := by
    simp [Assn.list]
  sep_apply hpt
  sep_step
  have ho_eq : Assn.list h (offsets (addSource G).n (outAdj (addSource G))) =
      Assn.list h (offsets G.n (outAdj G)) * ((h + (G.n + 1)) ↦ (G.m + G.n)) := by
    rw [offsets_addSource hG, Assn.list_append, length_offsets]
    simp [Assn.list]
  have hb_eq : Assn.list (h + G.n + 2) (targets (addSource G).n (outAdj (addSource G))) =
      Assn.list (h + G.n + 2) (targets G.n (outAdj G)) *
        Assn.list (h + G.n + 2 + G.m) (List.range G.n) := by
    rw [targets_addSource hG, Assn.list_append, htlen]
  have hw_eq : Assn.list (h + 2 * G.n + 2 + G.m) (wTargets (addSource G)) =
      Assn.list (h + 2 * G.n + 2 + G.m) (wTargets G) *
        Assn.list (h + 2 * G.n + 2 + G.m + G.m) (List.replicate G.n 0) := by
    rw [wTargets_addSource hG, Assn.list_append, hwlen]
  have ha1 : h + (G.n + 1 + 1) + (G.m + G.n) + G.m = h + 2 * G.n + 2 + G.m + G.m := by omega
  sep_run
  · rw [hwadj, wadj_eq, ho_eq, hb_eq, hw_eq, ha1]; sep_entail
  · rw [m_addSource]

/-- Space consumed by `graphGC` on a graph of `n` vertices and `m` edges. -/
def gcSpace (n m : ℕ) : ℕ := filterSpace n m + addSourceSpace n m

/-- Build `G^C = graphGC G comp = addSource (delInterSCC G comp)` (Section 5.1) in
`gcSpace G.n G.m = 4 * n + 3 + 5 * m` tank cells at `h`:
* `oGC = h + filterSpace n m` (`n + 2` cells),
* `bGC = h + filterSpace n m + n + 2` (`m2` cells),
* `wtGC = h + filterSpace n m + n + 2 + m2` (`m2` cells),
returning `m2 = (graphGC G comp).m`. -/
wram_def graphGCProc (filtP addSrcP : ℕ) (o, b, wt, comp, n, m, h) {
  m1 := filtP(o, b, wt, comp, n, m, 1, h)
  h2 := h + n + 1 + 3 * m
  m2 := addSrcP(h + m, h + n + 1 + m, h + n + 1 + 2 * m, n, m1, h2)
  return m2
}

def graphGCSpec (w : ℕ) : Spec (Graph × List ℕ × ℕ) where
  pre := fun (G, comp, r) args => ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (cAddr : ℕ) (h : ℕ),
    ⌜args = [o, b, wt, cAddr, G.n, G.m, h] ∧ EdgesValid G ∧
      comp.length = G.n ∧ 1 < 2 ^ w ∧ h + gcSpace G.n G.m < 2 ^ w⌝ *
      wadj o b wt G * Assn.list cAddr comp * Assn.tank h (gcSpace G.n G.m + r)
  post := fun (G, comp, r) args v => ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (cAddr : ℕ) (h : ℕ),
    let GC := graphGC G fun u => comp.getD u 0
    let h2 := h + filterSpace G.n G.m
    ⌜args = [o, b, wt, cAddr, G.n, G.m, h] ∧ v = GC.m⌝ *
      wadj o b wt G * Assn.list cAddr comp *
      wadj h2 (h2 + G.n + 2) (h2 + G.n + 2 + GC.m) GC *
      Assn.tank (h + gcSpace G.n G.m) r

theorem graphGCProc_meets {w : ℕ} {p : Program} {f filtP addSrcP : ℕ}
    (hp : p.procs[f]? = some (graphGCProc filtP addSrcP))
    (hfilt : Meets w p filtP ((graphDelInterSCCSpec w).withCost fun x _ =>
      130 * x.1.m + 135 * x.1.n + 120))
    (hadd : Meets w p addSrcP ((graphAddSourceSpec w).withCost fun x _ =>
      55 * x.1.n + 45 * x.1.m + 140)) :
    Meets w p f ((graphGCSpec w).withCost fun x _ =>
      195 * x.1.n + 180 * x.1.m + 310) := by
  sep_enter ⟨G, comp, r⟩ with hG hclen hw hfit
  set G1 := delInterSCC G fun u => comp.getD u 0 with hG1_def
  have hG1 : EdgesValid G1 := edgesValid_filterEdges hG _
  have hm1_le : G1.m ≤ G.m := filterEdges_m_le G _
  have hGn1 : G1.n = G.n := rfl
  have hsp1 : gcSpace G.n G.m + r = filterSpace G.n G.m + (addSourceSpace G.n G.m + r) := by
    unfold gcSpace; omega
  sep_apply (congrArg (Assn.tank h) hsp1)
  have hfit1 : h + filterSpace G.n G.m < 2 ^ w := by unfold gcSpace at hfit; omega
  sep_step from (G, comp, addSourceSpace G.n G.m + r)
  have hsp2 : addSourceSpace G.n G.m + r =
      addSourceSpace G1.n G1.m + (2 * (G.m - G1.m) + r) := by
    unfold addSourceSpace; rw [hGn1]; omega
  sep_apply (congrArg (Assn.tank (h + filterSpace G.n G.m)) hsp2)
  have hfit2 : h + filterSpace G.n G.m + addSourceSpace G1.n G1.m < 2 ^ w := by
    unfold gcSpace at hfit; unfold addSourceSpace at hfit ⊢; rw [hGn1]; omega
  have hfit_h2 : h + G.n + 1 + 3 * G.m < 2 ^ w := by unfold filterSpace at hfit1; omega
  have h3 : 3 < 2 ^ w := by unfold gcSpace filterSpace addSourceSpace at hfit; omega
  sep_step
  have hh2_eq : h2 = h + filterSpace G.n G.m := by unfold filterSpace; omega
  subst hh2_eq
  sep_step from (G1, 2 * (G.m - G1.m) + r)
  sep_apply Assn.tank_take (h + filterSpace G.n G.m + addSourceSpace G1.n G1.m)
    (2 * (G.m - G1.m)) r
  have hwt_addr : h + filterSpace G.n G.m + 2 * G.n + 2 + G1.m =
      h + filterSpace G.n G.m + G.n + 2 + (addSource G1).m := by
    rw [m_addSource, hGn1]; omega
  sep_run
  · unfold graphGC; rw [← hG1_def, hGn1, hwt_addr]; sep_entail
  · exact hm2

/-! ### Module -/

/-- The super-source constructions module (`addSourceSubset`, `addSource`, `graphGC`).
Depends on `WordRAM.Std.arrayMod` (`copy`) and `filterMod` (`graphFilterVP`). -/
def addSourceMod : Module String := ⟨[
  ("writeMaskTargets", fun _ => writeMaskTargets),
  ("writeRange", fun _ => writeRange),
  ("graphAddSourceSubset", fun idx => graphAddSourceSubset (idx "copy") (idx "writeMaskTargets")),
  ("graphAddSource", fun idx => graphAddSource (idx "copy") (idx "writeRange")),
  ("graphGC", fun idx => graphGCProc (idx "graphFilterVP") (idx "graphAddSource"))
]⟩

theorem addSourceMod_noRand : addSourceMod.NoRand := by wram_no_rand

/-- Every procedure of `addSourceMod` meets its specification in `O(n + m + 1)` time. -/
theorem addSourceMod_meets {w : ℕ} {p : Program} {idx : String → ℕ} (hw : 1 < 2 ^ w)
    (hp : addSourceMod.Placed p idx) (ha : arrayMod.Placed p idx)
    (hf : filterMod.Placed p idx) :
    MeetsO w p (idx "graphAddSourceSubset") (graphAddSourceSubsetSpec w)
      (fun x _ => x.1.n + x.1.m + 1) ∧
    MeetsO w p (idx "graphAddSource") (graphAddSourceSpec w)
      (fun x _ => x.1.n + x.1.m + 1) ∧
    MeetsO w p (idx "graphGC") (graphGCSpec w)
      (fun x _ => x.1.n + x.1.m + 1) := by
  have hwm := hp.get (n := "writeMaskTargets") (b := fun _ => writeMaskTargets)
    (by simp [addSourceMod])
  have hwr := hp.get (n := "writeRange") (b := fun _ => writeRange) (by simp [addSourceMod])
  have hss := hp.get (n := "graphAddSourceSubset")
    (b := fun idx => graphAddSourceSubset (idx "copy") (idx "writeMaskTargets"))
    (by simp [addSourceMod])
  have has := hp.get (n := "graphAddSource")
    (b := fun idx => graphAddSource (idx "copy") (idx "writeRange"))
    (by simp [addSourceMod])
  have hgc := hp.get (n := "graphGC")
    (b := fun idx => graphGCProc (idx "graphFilterVP") (idx "graphAddSource"))
    (by simp [addSourceMod])
  have hcopy := copy_meets (w := w) (ha.get (n := "copy") (b := fun _ => copy) (by simp [arrayMod]))
  have hcv := hf.get (n := "wadjCompactVertex") (b := fun _ => wadjCompactVertex)
    (by simp [filterMod])
  have hc := hf.get (n := "wadjCompact") (b := fun idx => wadjCompact (idx "wadjCompactVertex"))
    (by simp [filterMod])
  have hfvi := hf.get (n := "fillMaskVertexPairInner") (b := fun _ => fillMaskVertexPairInner)
    (by simp [filterMod])
  have hfv := hf.get (n := "fillMaskVertexPair")
    (b := fun idx => fillMaskVertexPair (idx "fillMaskVertexPairInner")) (by simp [filterMod])
  have hgvp := hf.get (n := "graphFilterVP")
    (b := fun idx => graphFilterVP (idx "fillMaskVertexPair") (idx "wadjCompact"))
    (by simp [filterMod])
  have haddM := graphAddSource_meets has hcopy (writeRange_meets hw hwr)
  have hdelM := graphDelInterSCC_meets hgvp
    (fillMaskVertexPair_meets hw hfv (fillMaskVertexPairInner_meets hw hfvi))
    (wadjCompact_meets hw hc (wadjCompactVertex_meets hw hcv))
  exact ⟨
    MeetsO.of_meets (graphAddSourceSubset_meets hss hcopy (writeMaskTargets_meets hw hwm))
      ⟨140, fun _ => by dsimp; wr_omega⟩,
    MeetsO.of_meets haddM ⟨140, fun _ => by dsimp; wr_omega⟩,
    MeetsO.of_meets (graphGCProc_meets hgc hdelM haddM) ⟨310, fun _ => by dsimp; wr_omega⟩
  ⟩

end NegSSSP.Wram
