module

public import WordRAM.Sep.Tactic
public import WordRAM.Sep.CostSpec
public import WordRAM.Std.Adjacency
public import WordRAM.Syntax
public import WordRAM.Module
public import NegSSSP.Wram.Compact
public import NegSSSP.Reduction.Prog.IsolatedMath
import NegSSSP.Graph.Degree

/-!
# Isolated-vertex compaction and output writing on the word RAM

This file implements the `O(n + m + 1)` word-RAM procedures for removing isolated vertices before
running the Lemma 5.2 reduction (so that the compacted graph has at most `2m + 1` vertices and no
`n · polylog(n)` term arises on sparse graphs) and for writing the final output in the
`IsSSSPAnswer` format of `NegSSSP/Statement/Main.lean`:

* `markActive`: scans `oOut` and `oIn` to compute `oldToNewList G s` and `activeVerts G s`,
  returning `n' = (activeVerts G s).length ≤ 2 * G.m + 1`, in `O(n + 1)` steps.
* `buildCompactGraph` (with helper `copyCompactVertex`): builds `wadj` of `compactGraph G s`
  directly from `wadj` of `G` in `O(n' + m + 1)` steps.
* `writeDistOutput`: maps distances `(reached, dist)` on `compactGraph G s` back to all `G.n`
  vertices and writes `0 :: ws.flatten` (`encodeInt` or `[2, 0]` per vertex) at `outBuf`, in
  `O(n + 1)` steps.
* `writeCycleOutput`: maps a simple cycle `c` of `compactGraph G s` back to `G` via `activeVerts`
  and writes `1 :: c.length :: c_G` at `outBuf`, in `O(c.length + 1)` steps.

All procedures are packaged in `isolatedMod : Module String`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std
open NegSSSP NegSSSP.Graph NegSSSP.Wram

namespace NegSSSP.Reduction

/-! ## Step 1: `markActive` -/

/-- Mark active vertices (`v = s ∨ outDeg v > 0 ∨ inDeg v > 0`), filling `oldToNewArr` with
`oldToNewList G s` and `newToOldArr[0 .. n' - 1]` with `activeVerts G s`, returning `n'`. -/
wram_def markActive (oOut, oIn, otn, nto, n, s) {
  cnt := 0
  for v in 0 .. n {
    lo1 := mem[oOut + v]
    hi1 := mem[oOut + v + 1]
    lo2 := mem[oIn + v]
    hi2 := mem[oIn + v + 1]
    act := (v == s) + (lo1 < hi1) + (lo2 < hi2)
    if act {
      mem[otn + v] := cnt + 1
      mem[nto + cnt] := v
      cnt := cnt + 1
    }
  }
  return cnt
}

def markActiveSpec (w : ℕ) : Spec (Graph × ℕ) where
  pre := fun (G, s) args => ⨆ (oOut : ℕ) (oIn : ℕ) (otn : ℕ) (nto : ℕ),
    ⌜args = [oOut, oIn, otn, nto, G.n, s] ∧ G.IsValid ∧ s < G.n ∧ G.n + 3 < 2 ^ w⌝ *
      Assn.list oOut (offsets G.n (outAdj G)) *
      Assn.list oIn (offsets G.n (outAdj G.reverse)) *
      Assn.list otn (List.replicate G.n 0) *
      Assn.list nto (List.replicate G.n 0)
  post := fun (G, s) args v => ⨆ (oOut : ℕ) (oIn : ℕ) (otn : ℕ) (nto : ℕ),
    ⌜args = [oOut, oIn, otn, nto, G.n, s] ∧ v = (activeVerts G s).length⌝ *
      Assn.list oOut (offsets G.n (outAdj G)) *
      Assn.list oIn (offsets G.n (outAdj G.reverse)) *
      Assn.list otn (oldToNewList G s) *
      Assn.list nto (activeVerts G s ++ List.replicate (G.n - (activeVerts G s).length) 0)

@[simp, sep_len] theorem length_oldToNewList (G : Graph) (s : ℕ) :
    (oldToNewList G s).length = G.n := by
  simp [oldToNewList]

private theorem activeCountBefore_le (G : Graph) (s k : ℕ) :
    activeCountBefore G s k ≤ k := by
  unfold activeCountBefore
  calc ((List.range k).filter (isActiveVert G s)).length
      ≤ (List.range k).length := List.length_filter_le _ _
    _ = k := List.length_range

private theorem activeCountBefore_le_length (G : Graph) (s : ℕ) {k : ℕ} (hk : k ≤ G.n) :
    activeCountBefore G s k ≤ (activeVerts G s).length := by
  have hsplit : List.range G.n = List.range k ++ (List.range G.n).drop k := by
    conv_lhs => rw [← List.take_append_drop k (List.range G.n)]
    rw [List.take_range, Nat.min_eq_left hk]
  unfold activeCountBefore activeVerts
  conv_rhs => rw [hsplit]
  rw [List.filter_append, List.length_append]
  omega

theorem markActive_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some markActive) :
    Meets w p f ((markActiveSpec w).withCost fun x _ => 90 * x.1.n + 30) := by
  sep_enter ⟨G, s⟩ with hG hs hw
  have h0o : List.replicate G.n 0 =
      (oldToNewList G s).take 0 ++ List.replicate (G.n - 0) 0 := by simp
  have h0n : List.replicate G.n 0 =
      (activeVerts G s).take (activeCountBefore G s 0) ++
        List.replicate (G.n - activeCountBefore G s 0) 0 := by
    simp [activeCountBefore]
  sep_apply (congrArg (Assn.list otn) h0o)
  sep_apply (congrArg (Assn.list nto) h0n)
  sep_step
  have hcnt0 : (0 : ℕ) = activeCountBefore G s 0 := rfl
  sep_for (fun v (t : ℕ × ℕ × ℕ × ℕ × ℕ) =>
      let c := activeCountBefore G s v
      ⟨[oOut, oIn, otn, nto, G.n, s, c, v, t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2],
       v ≤ G.n,
       80 * (G.n - v) + 5,
       [Assn.list oOut (offsets G.n (outAdj G)),
        Assn.list oIn (offsets G.n (outAdj G.reverse)),
        Assn.list otn ((oldToNewList G s).take v ++ List.replicate (G.n - v) 0),
        Assn.list nto ((activeVerts G s).take c ++ List.replicate (G.n - c) 0)]⟩)
    with ⟨lo1, hi1, lo2, hi2, act⟩
  · have hrev_len : (offsets G.n (outAdj G.reverse)).length = G.n + 1 :=
      length_offsets G.n (outAdj G.reverse)
    have hlo1 : (offsets G.n (outAdj G))[v]'(by simp; omega) = start (outAdj G) v := by
      simp [offsets]
    have hhi1 : (offsets G.n (outAdj G))[v + 1]'(by simp; omega) =
        start (outAdj G) v + G.outDeg v := by
      simp [offsets, start_succ, length_outAdj]
    have hlo2 : (offsets G.n (outAdj G.reverse))[v]'(by omega) =
        start (outAdj G.reverse) v := by
      simp [offsets]
    have hhi2 : (offsets G.n (outAdj G.reverse))[v + 1]'(by omega) =
        start (outAdj G.reverse) v + G.inDeg v := by
      simp [offsets, start_succ, length_outAdj, Graph.outDeg_reverse]
    have hc_le_v : activeCountBefore G s v ≤ v := activeCountBefore_le G s v
    have hc_le_len : activeCountBefore G s v ≤ (activeVerts G s).length :=
      activeCountBefore_le_length G s hhi.le
    have hact_iff :
        (if v = s then 1 else 0) +
          (if start (outAdj G) v < start (outAdj G) v + G.outDeg v then 1 else 0) +
          (if start (outAdj G.reverse) v < start (outAdj G.reverse) v + G.inDeg v then 1 else 0) ≠ 0 ↔
        isActiveVert G s v = true := by
      unfold isActiveVert
      simp only [decide_eq_true_eq]
      split_ifs <;> omega
    sep_step
    have h1 : lo1_1 = start (outAdj G) v := by rw [hlo1_1]; exact hlo1
    subst h1
    sep_step
    have h2 : hi1_1 = start (outAdj G) v + G.outDeg v := by rw [hhi1_1]; exact hhi1
    subst h2
    sep_step
    have h3 : lo2_1 = start (outAdj G.reverse) v := by rw [hlo2_1]; exact hlo2
    subst h3
    sep_step
    have h4 : hi2_1 = start (outAdj G.reverse) v + G.inDeg v := by rw [hhi2_1]; exact hhi2
    subst h4
    have hact_fit1 :
        (if v = s then 1 else 0) +
          (if start (outAdj G) v < start (outAdj G) v + G.outDeg v then 1 else 0) < 2 ^ w := by
      split_ifs <;> omega
    have hact_fit2 :
        ((if v = s then 1 else 0) +
          (if start (outAdj G) v < start (outAdj G) v + G.outDeg v then 1 else 0)) +
          (if start (outAdj G.reverse) v < start (outAdj G.reverse) v + G.inDeg v then 1 else 0) <
        2 ^ w := by
      split_ifs <;> omega
    sep_step
    cases ha : isActiveVert G s v
    · have hact0 : act_1 = 0 := by
        by_contra hne
        rw [hact_1] at hne
        have := hact_iff.mp hne
        rw [ha] at this; exact Bool.false_ne_true this
      have hc_succ : activeCountBefore G s (v + 1) = activeCountBefore G s v := by
        rw [activeCountBefore_succ, ha]; simp
      have hotn_next : (oldToNewList G s).take v ++ List.replicate (G.n - v) 0 =
          (oldToNewList G s).take (v + 1) ++ List.replicate (G.n - (v + 1)) 0 := by
        have hget : (oldToNewList G s)[v]'(by simp; exact hhi) = 0 := by
          simp [oldToNewList, ha]
        have h1 : (oldToNewList G s).take (v + 1) = (oldToNewList G s).take v ++ [0] := by
          rw [List.take_add_one, List.getElem?_eq_getElem (by simp; exact hhi), hget]; simp
        have hrem : G.n - v = 1 + (G.n - (v + 1)) := by omega
        rw [h1, hrem, List.replicate_add]
        simp [List.append_assoc]
      sep_run
      rw [hc_succ]
    · have hact_ne : act_1 ≠ 0 := by
        rw [hact_1]; exact hact_iff.mpr ha
      have hc_succ : activeCountBefore G s (v + 1) = activeCountBefore G s v + 1 := by
        rw [activeCountBefore_succ, ha]; simp
      have hc_lt_av : activeCountBefore G s v < (activeVerts G s).length :=
        oldToNew_lt hhi ha
      have hav_get : (activeVerts G s)[activeCountBefore G s v]'hc_lt_av = v :=
        activeVerts_getElem_oldToNew hhi ha
      have hotn_get : (oldToNewList G s)[v]'(by simp; exact hhi) =
          activeCountBefore G s v + 1 := by
        simp [oldToNewList, ha]
      have hotn_len : v < ((oldToNewList G s).take v ++ List.replicate (G.n - v) 0).length := by
        simp; omega
      have hnto_len : activeCountBefore G s v <
          ((activeVerts G s).take (activeCountBefore G s v) ++
            List.replicate (G.n - activeCountBefore G s v) 0).length := by
        rw [List.length_append, List.length_take, Nat.min_eq_left hc_le_len,
          List.length_replicate]; omega
      sep_run
      · exact set_take_append_rep (by simp) (by simp; exact hhi) hotn_get
      · rw [hc_succ]
        exact set_take_append_rep (activeVerts_length_le_n G s) hc_lt_av hav_get
  · sep_run
    rw [activeCountBefore_n, List.take_length]

theorem markActive_meetsO {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some markActive) :
    MeetsO w p f (markActiveSpec w) fun x _ => x.1.n + 1 :=
  MeetsO.of_meets (markActive_meets hp) ⟨90, fun _ => by dsimp; wr_omega⟩

/-! ## Step 2: `buildCompactGraph` -/

/-- Copy outgoing edges of vertex `u` in `[lo, hi)` into `bOut, wtOut` starting at `cur`,
remapping each head `v` to `otn[v] - 1`. -/
wram_def copyCompactVertex (b, wt, otn, bOut, wtOut, lo, hi, cur) {
  c := cur
  for k in lo .. hi {
    v := mem[b + k]
    vn := mem[otn + v] - 1
    mem[bOut + c] := vn
    mem[wtOut + c] := mem[wt + k]
    c := c + 1
  }
  return c
}

/-- Outer loop building `wadj oOut bOut wtOut (compactGraph G s)` in `O(n' + m + 1)`. -/
wram_def buildCompactGraph (innerP : ℕ) (o, b, wt, otn, nto, oOut, bOut, wtOut, n') {
  cur := 0
  for i in 0 .. n' {
    mem[oOut + i] := cur
    u := mem[nto + i]
    lo := mem[o + u]
    hi := mem[o + u + 1]
    cur := innerP(b, wt, otn, bOut, wtOut, lo, hi, cur)
  }
  mem[oOut + n'] := cur
  return cur
}

def copyCompactVertexSpec (w : ℕ) : Spec (Graph × ℕ × ℕ) where
  pre := fun (G, s, i) args => ⨆ (b : ℕ) (wt : ℕ) (otn : ℕ) (bOut : ℕ) (wtOut : ℕ),
    let u := (activeVerts G s).getD i 0
    let G' := compactGraph G s
    ⌜args = [b, wt, otn, bOut, wtOut, start (outAdj G) u, start (outAdj G) (u + 1),
        start (outAdj G') i] ∧ G.IsValid ∧ i < G'.n ∧ G.m < 2 ^ w⌝ *
      Assn.list b (targets G.n (outAdj G)) *
      Assn.list wt (wTargets G) *
      Assn.list otn (oldToNewList G s) *
      Assn.list bOut ((targets G'.n (outAdj G')).take (start (outAdj G') i) ++
        List.replicate (G.m - start (outAdj G') i) 0) *
      Assn.list wtOut ((wTargets G').take (start (outAdj G') i) ++
        List.replicate (G.m - start (outAdj G') i) 0)
  post := fun (G, s, i) args v => ⨆ (b : ℕ) (wt : ℕ) (otn : ℕ) (bOut : ℕ) (wtOut : ℕ),
    let u := (activeVerts G s).getD i 0
    let G' := compactGraph G s
    ⌜args = [b, wt, otn, bOut, wtOut, start (outAdj G) u, start (outAdj G) (u + 1),
        start (outAdj G') i] ∧ v = start (outAdj G') (i + 1)⌝ *
      Assn.list b (targets G.n (outAdj G)) *
      Assn.list wt (wTargets G) *
      Assn.list otn (oldToNewList G s) *
      Assn.list bOut ((targets G'.n (outAdj G')).take (start (outAdj G') (i + 1)) ++
        List.replicate (G.m - start (outAdj G') (i + 1)) 0) *
      Assn.list wtOut ((wTargets G').take (start (outAdj G') (i + 1)) ++
        List.replicate (G.m - start (outAdj G') (i + 1)) 0)

theorem copyCompactVertex_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some copyCompactVertex) :
    Meets w p f ((copyCompactVertexSpec w).withCost fun x _ =>
      65 * x.1.outDeg ((activeVerts x.1 x.2.1).getD x.2.2 0) + 25) := by
  sep_enter ⟨G, s, i⟩ with hG hi hm_lt
  set G' := compactGraph G s with hG'_def
  set u := (activeVerts G s).getD i 0 with hu_def
  have hG' : G'.IsValid := compactGraph_isValid hG s
  have hm' : G'.m = G.m := compactGraph_m hG s
  have hu_lt : u < G.n := by
    rw [hu_def, List.getD_eq_getElem _ _ hi]; exact activeVerts_lt hi
  have hout' : outEdges G' i = (outEdges G u).map fun vw => (oldToNew G s vw.1, vw.2) :=
    outEdges_compactGraph G s hi
  have hdeg_eq : (outAdj G' i).length = G.outDeg u := by
    rw [length_outAdj, ← length_outEdges, hout', List.length_map, length_outEdges]
  have htlen : (targets G.n (outAdj G)).length = G.m := length_targets_outAdj hG.1
  have hwlen : (wTargets G).length = G.m := length_wTargets_eq hG.1
  have htlen' : (targets G'.n (outAdj G')).length = G.m := by
    rw [length_targets_outAdj hG'.1, hm']
  have hwlen' : (wTargets G').length = G.m := by
    rw [length_wTargets_eq hG'.1, hm']
  have hsu1_le : start (outAdj G) (u + 1) ≤ G.m := by
    have := start_mono (outAdj G) (show u + 1 ≤ G.n by omega)
    rwa [start_outAdj_n hG.1] at this
  have hsu_le : start (outAdj G) u ≤ start (outAdj G) (u + 1) := start_mono (outAdj G) (by omega)
  have hsi1_le : start (outAdj G') (i + 1) ≤ G.m := by
    have := start_mono (outAdj G') (show i + 1 ≤ G'.n by exact hi)
    rwa [start_outAdj_n hG'.1, hm'] at this
  have hdeg : start (outAdj G) (u + 1) - start (outAdj G) u = G.outDeg u := by
    rw [start_succ, length_outAdj]; omega
  sep_step
  sep_for (fun k (t : ℕ × ℕ) =>
      let pos := start (outAdj G') i + (k - start (outAdj G) u)
      ⟨[b, wt, otn, bOut, wtOut, start (outAdj G) u, start (outAdj G) (u + 1),
        start (outAdj G') i, pos, k, t.1, t.2],
       start (outAdj G) u ≤ k ∧ k ≤ start (outAdj G) (u + 1),
       55 * (start (outAdj G) (u + 1) - k) + 5,
       [Assn.list b (targets G.n (outAdj G)),
        Assn.list wt (wTargets G),
        Assn.list otn (oldToNewList G s),
        Assn.list bOut ((targets G'.n (outAdj G')).take pos ++ List.replicate (G.m - pos) 0),
        Assn.list wtOut ((wTargets G').take pos ++ List.replicate (G.m - pos) 0)]⟩)
    with ⟨v, vn⟩
  · set r := k - start (outAdj G) u
    have hr : r < (outEdges G u).length := by
      rw [start_succ, length_outAdj] at hhi; rw [length_outEdges]; omega
    have hkr : start (outAdj G) u + r = k := by omega
    set vw := (outEdges G u).getD r (0, 0)
    have hmem_e : (u, vw.1, vw.2) ∈ G.edges := by
      rw [← mem_outEdges_iff]; simp only [vw, List.getD_eq_getElem _ _ hr]; exact List.getElem_mem hr
    have hv_lt : vw.1 < G.n := (hG.1 _ hmem_e).2
    have hv_act : isActiveVert G s vw.1 = true := (isActive_of_adj (s := s) ⟨vw.2, hmem_e⟩).2
    have hv_get : (targets G.n (outAdj G))[k]'(by omega) = vw.1 := by
      rw [← List.getD_eq_getElem _ 0 (by omega), ← hkr]; exact targets_outAdj_getD hu_lt hr
    have hw_get : (wTargets G)[k]'(by omega) = encInt vw.2 := by
      rw [← List.getD_eq_getElem _ 0 (by omega), ← hkr]; exact wTargets_getD hu_lt hr
    have hotn_get : (oldToNewList G s)[vw.1]'(by simp; exact hv_lt) = oldToNew G s vw.1 + 1 := by
      simp [oldToNewList, hv_act, oldToNew]
    have hpos_lt : start (outAdj G') i + r < G.m := by
      rw [start_succ, hdeg_eq] at hsi1_le; rw [length_outEdges] at hr; omega
    have hr' : r < (outEdges G' i).length := by rw [hout', List.length_map]; exact hr
    have hb'_get : (targets G'.n (outAdj G'))[start (outAdj G') i + r]'(by rw [htlen']; exact hpos_lt) =
        oldToNew G s vw.1 := by
      rw [← List.getD_eq_getElem _ 0 (by rw [htlen']; exact hpos_lt),
        targets_outAdj_getD (G := G') hi hr', hout',
        List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hr), List.getElem_map]
      simp only [vw, List.getD_eq_getElem _ _ hr]
    have hw'_get : (wTargets G')[start (outAdj G') i + r]'(by rw [hwlen']; exact hpos_lt) =
        encInt vw.2 := by
      rw [← List.getD_eq_getElem _ 0 (by rw [hwlen']; exact hpos_lt),
        wTargets_getD (G := G') hi hr', hout',
        List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hr), List.getElem_map]
      simp only [vw, List.getD_eq_getElem _ _ hr]
    have hblen : start (outAdj G') i + r <
        ((targets G'.n (outAdj G')).take (start (outAdj G') i + r) ++
          List.replicate (G.m - (start (outAdj G') i + r)) 0).length := by
      rw [List.length_append, List.length_take, htlen', Nat.min_eq_left hpos_lt.le,
        List.length_replicate]; omega
    have hwlen_o : start (outAdj G') i + r <
        ((wTargets G').take (start (outAdj G') i + r) ++
          List.replicate (G.m - (start (outAdj G') i + r)) 0).length := by
      rw [List.length_append, List.length_take, hwlen', Nat.min_eq_left hpos_lt.le,
        List.length_replicate]; omega
    sep_step
    have hv_eq : v_1 = vw.1 := by rw [hv_1]; exact hv_get
    subst hv_eq
    sep_step
    have hvn_eq : vn_1 = oldToNew G s vw.1 := by rw [hvn_1, hotn_get]; omega
    subst hvn_eq
    have hc_next_lt : start (outAdj G') i + r + 1 < 2 ^ w := by omega
    sep_words
    sep_run
    · rw [show start (outAdj G') i + (k + 1 - start (outAdj G) u) = start (outAdj G') i + r + 1 by omega]
      exact set_take_append_rep (by rw [htlen']) (by rw [htlen']; exact hpos_lt) hb'_get
    · rw [hw_get, show start (outAdj G') i + (k + 1 - start (outAdj G) u) = start (outAdj G') i + r + 1 by omega]
      exact set_take_append_rep (by rw [hwlen']) (by rw [hwlen']; exact hpos_lt) hw'_get
  · have hdone : start (outAdj G') i + (start (outAdj G) (u + 1) - start (outAdj G) u) =
        start (outAdj G') (i + 1) := by
      rw [hdeg, start_succ, hdeg_eq]
    sep_run
    all_goals rw [hdone]

def buildCompactGraphSpec : Spec (Graph × ℕ) where
  pre := fun (G, s) args => ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (otn : ℕ) (nto : ℕ)
      (oOut : ℕ) (bOut : ℕ) (wtOut : ℕ),
    let n' := (activeVerts G s).length
    ⌜args = [o, b, wt, otn, nto, oOut, bOut, wtOut, n'] ∧ G.IsValid⌝ *
      wadj o b wt G *
      Assn.list otn (oldToNewList G s) *
      Assn.list nto (activeVerts G s ++ List.replicate (G.n - n') 0) *
      Assn.list oOut (List.replicate (n' + 1) 0) *
      Assn.list bOut (List.replicate G.m 0) *
      Assn.list wtOut (List.replicate G.m 0)
  post := fun (G, s) args v => ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (otn : ℕ) (nto : ℕ)
      (oOut : ℕ) (bOut : ℕ) (wtOut : ℕ),
    let n' := (activeVerts G s).length
    ⌜args = [o, b, wt, otn, nto, oOut, bOut, wtOut, n'] ∧ v = G.m⌝ *
      wadj o b wt G *
      Assn.list otn (oldToNewList G s) *
      Assn.list nto (activeVerts G s ++ List.replicate (G.n - n') 0) *
      wadj oOut bOut wtOut (compactGraph G s)

theorem buildCompactGraph_meets {w : ℕ} {p : Program} {f innerP : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some (buildCompactGraph innerP))
    (hin : Meets w p innerP ((copyCompactVertexSpec w).withCost fun x _ =>
      65 * x.1.outDeg ((activeVerts x.1 x.2.1).getD x.2.2 0) + 25)) :
    Meets w p f (buildCompactGraphSpec.withCost fun x _ =>
      70 * x.1.m + 75 * (activeVerts x.1 x.2).length + 40) := by
  sep_enter ⟨G, s⟩ with hG
  set G' := compactGraph G s with hG'_def
  set n' := (activeVerts G s).length with hn'_def
  have hG' : G'.IsValid := compactGraph_isValid hG s
  have hm' : G'.m = G.m := compactGraph_m hG s
  have htlen' : (targets G'.n (outAdj G')).length = G.m := by
    rw [length_targets_outAdj hG'.1, hm']
  have hwlen' : (wTargets G').length = G.m := by
    rw [length_wTargets_eq hG'.1, hm']
  have hwadj : wadj o b wt G =
      Assn.list o (offsets G.n (outAdj G)) * Assn.list b (targets G.n (outAdj G)) *
        Assn.list wt (wTargets G) := rfl
  sep_apply hwadj
  have h0o : List.replicate (n' + 1) 0 =
      (offsets n' (outAdj G')).take 0 ++ List.replicate (n' + 1 - 0) 0 := by simp
  have h0b : List.replicate G.m 0 =
      (targets n' (outAdj G')).take (start (outAdj G') 0) ++
        List.replicate (G.m - start (outAdj G') 0) 0 := by simp [start_zero]
  have h0w : List.replicate G.m 0 =
      (wTargets G').take (start (outAdj G') 0) ++
        List.replicate (G.m - start (outAdj G') 0) 0 := by simp [start_zero]
  sep_apply (congrArg (Assn.list oOut) h0o)
  sep_apply (congrArg (Assn.list bOut) h0b)
  sep_apply (congrArg (Assn.list wtOut) h0w)
  sep_step
  sep_for (fun i (t : ℕ × ℕ × ℕ) =>
      ⟨[o, b, wt, otn, nto, oOut, bOut, wtOut, n', start (outAdj G') i, i, t.1, t.2.1, t.2.2],
       i ≤ n',
       70 * (G.m - start (outAdj G') i) + 65 * (n' - i) + 15,
       [Assn.list o (offsets G.n (outAdj G)),
        Assn.list b (targets G.n (outAdj G)),
        Assn.list wt (wTargets G),
        Assn.list otn (oldToNewList G s),
        Assn.list nto (activeVerts G s ++ List.replicate (G.n - n') 0),
        Assn.list oOut ((offsets n' (outAdj G')).take i ++ List.replicate (n' + 1 - i) 0),
        Assn.list bOut ((targets n' (outAdj G')).take (start (outAdj G') i) ++
          List.replicate (G.m - start (outAdj G') i) 0),
        Assn.list wtOut ((wTargets G').take (start (outAdj G') i) ++
          List.replicate (G.m - start (outAdj G') i) 0)]⟩)
    with ⟨u, lo, hi⟩
  · have hu_lt : (activeVerts G s).getD i 0 < G.n := by
      rw [List.getD_eq_getElem _ _ hhi]; exact activeVerts_lt hhi
    have hnto_get : (activeVerts G s ++ List.replicate (G.n - n') 0)[i]'(by simp; omega) =
        (activeVerts G s).getD i 0 := by
      rw [List.getElem_append_left hhi, List.getD_eq_getElem _ _ hhi]
    have hlo_get : (offsets G.n (outAdj G))[(activeVerts G s).getD i 0]'(by
          rw [length_offsets_outAdj]; exact Nat.lt_succ_of_lt hu_lt) =
        start (outAdj G) ((activeVerts G s).getD i 0) := by simp [offsets]
    have hhi_get : (offsets G.n (outAdj G))[(activeVerts G s).getD i 0 + 1]'(by
          rw [length_offsets_outAdj]; exact Nat.succ_lt_succ hu_lt) =
        start (outAdj G) ((activeVerts G s).getD i 0 + 1) := by simp [offsets]
    have hdeg_eq : (outAdj G' i).length = G.outDeg ((activeVerts G s).getD i 0) := by
      rw [length_outAdj, ← length_outEdges, outEdges_compactGraph G s hhi,
        List.length_map, length_outEdges]
    have hsi_succ : start (outAdj G') (i + 1) =
        start (outAdj G') i + G.outDeg ((activeVerts G s).getD i 0) := by
      rw [start_succ, hdeg_eq]
    have hsi1_le : start (outAdj G') (i + 1) ≤ G.m := by
      have := start_mono (outAdj G') (show i + 1 ≤ G'.n by exact hhi)
      rwa [start_outAdj_n hG'.1, hm'] at this
    have ho_len : i < ((offsets n' (outAdj G')).take i ++ List.replicate (n' + 1 - i) 0).length := by
      simp [length_offsets]; omega
    sep_step
    have hset_o := set_offsets_step (G' := G') (u := i) hhi.le
    sep_apply (congrArg (Assn.list oOut) hset_o)
    sep_step
    have hu_eq : u_1 = (activeVerts G s).getD i 0 := by rw [hu_1]; exact hnto_get
    subst hu_eq
    sep_step
    have hlo_eq : lo_1 = start (outAdj G) ((activeVerts G s).getD i 0) := by rw [hlo_1]; exact hlo_get
    subst hlo_eq
    sep_step
    have hhi_eq : hi_1 = start (outAdj G) ((activeVerts G s).getD i 0 + 1) := by rw [hhi_1]; exact hhi_get
    subst hhi_eq
    have hi_G' : i < (compactGraph G s).n := hhi
    sep_words
    have hm_lt : G.m < 2 ^ w := by
      have hmem : G.m ∈ offsets G.n (outAdj G) := by
        rw [← start_outAdj_n hG.1]
        exact List.mem_map.mpr ⟨G.n, List.mem_range.mpr (Nat.lt_succ_self G.n), rfl⟩
      exact hwords_1 G.m hmem
    sep_step from (G, s, i)
  · have ho_len : n' < ((offsets n' (outAdj G')).take n' ++ List.replicate (n' + 1 - n') 0).length := by
      simp [length_offsets]
    sep_step
    have hset_o := set_offsets_step (G' := G') (u := n') le_rfl
    have hfin_o : (offsets n' (outAdj G')).take (n' + 1) ++
        List.replicate (n' + 1 - (n' + 1)) 0 = offsets G'.n (outAdj G') := by
      have hlen_o : (offsets n' (outAdj G')).length = n' + 1 := length_offsets _ _
      rw [List.take_of_length_le (le_of_eq hlen_o), Nat.sub_self, List.replicate_zero,
        List.append_nil]; rfl
    sep_apply (congrArg (Assn.list oOut) (hset_o.trans hfin_o))
    have hstart' : start (outAdj G') n' = G.m := by
      change start (outAdj G') G'.n = G.m; rw [start_outAdj_n hG'.1, hm']
    have hfin_b : (targets n' (outAdj G')).take (start (outAdj G') n') ++
        List.replicate (G.m - start (outAdj G') n') 0 = targets G'.n (outAdj G') := by
      rw [hstart', Nat.sub_self, List.replicate_zero, List.append_nil,
        List.take_of_length_le (by exact le_of_eq htlen')]; rfl
    have hfin_w : (wTargets G').take (start (outAdj G') n') ++
        List.replicate (G.m - start (outAdj G') n') 0 = wTargets G' := by
      rw [hstart', Nat.sub_self, List.replicate_zero, List.append_nil,
        List.take_of_length_le (by exact le_of_eq hwlen')]
    sep_apply (congrArg (Assn.list bOut) hfin_b)
    sep_apply (congrArg (Assn.list wtOut) hfin_w)
    sep_run
    rw [hwadj, wadj_eq]; sep_entail

/-! ## Step 3: Output writers (`writeDistOutput` and `writeCycleOutput`) -/

/-- Write the distance output `0 :: ws.flatten` into `outBuf` (length `≥ 2 * n + 1`), using
`otn` (`oldToNewList G s`), `reached` and `dist` (arrays of length `n'` on `compactGraph G s`),
returning `2 * n + 1`. -/
wram_def writeDistOutput (zSignP zAbsP : ℕ) (otn, reached, dist, outBuf, n) {
  mem[outBuf] := 0
  for v in 0 .. n {
    off := outBuf + 1 + v + v
    idx := mem[otn + v]
    if idx == 0 {
      mem[off] := 2
      mem[off + 1] := 0
    } else {
      vn := idx - 1
      r := mem[reached + vn]
      if r == 0 {
        mem[off] := 2
        mem[off + 1] := 0
      } else {
        x := mem[dist + vn]
        sg := zSignP(x)
        mg := zAbsP(x)
        mem[off] := sg
        mem[off + 1] := mg
      }
    }
  }
  return 1 + n + n
}

/-- The two-word output entry for vertex `v < G.n` produced by `writeDistOutput`. -/
def distPairAt (otn reached dist : List ℕ) (v : ℕ) : List ℕ :=
  let idx := otn.getD v 0
  if idx = 0 then [2, 0]
  else
    let vn := idx - 1
    if reached.getD vn 0 = 0 then [2, 0]
    else encodeInt (decInt (dist.getD vn 0))

/-- Full distance output list produced by `writeDistOutput`. -/
def distOutputList (otn reached dist : List ℕ) (n : ℕ) : List ℕ :=
  0 :: ((List.range n).map (distPairAt otn reached dist)).flatten

theorem length_distPairAt (otn reached dists : List ℕ) (v : ℕ) :
    (distPairAt otn reached dists v).length = 2 := by
  unfold distPairAt
  dsimp only
  split_ifs
  · rfl
  · rfl
  · exact (encodeInt_to_encInt _).1

theorem length_flatten_distPairAt (otn reached dists : List ℕ) (k : ℕ) :
    (((List.range k).map (distPairAt otn reached dists)).flatten).length = 2 * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
      List.flatten_singleton, List.length_append, ih, length_distPairAt]
    omega

theorem length_distOutputList (otn reached dists : List ℕ) (n : ℕ) :
    (distOutputList otn reached dists n).length = 2 * n + 1 := by
  rw [distOutputList, List.length_cons, length_flatten_distPairAt]

/-- If `(reached, dist)` correctly represents the distances from `compactSource G s` in
`compactGraph G s`, then `distOutputList (oldToNewList G s) reached dist G.n` satisfies
`IsSSSPAnswer G s`. -/
theorem distOutputList_isSSSPAnswer {G : Graph} (hG : G.IsValid) {s : ℕ} (hs : s < G.n)
    {reached dist : List ℕ}
    (hdist : ∀ i < (compactGraph G s).n,
      if reached.getD i 0 = 0 then (compactGraph G s).dist (compactSource G s) i = ⊤
      else (compactGraph G s).dist (compactSource G s) i = ((decInt (dist.getD i 0) : ℝ) : EReal)) :
    IsSSSPAnswer G s (distOutputList (oldToNewList G s) reached dist G.n) := by
  refine Or.inl ⟨(List.range G.n).map (distPairAt (oldToNewList G s) reached dist), by simp, ?_, rfl⟩
  intro v hv
  have hget : ((List.range G.n).map (distPairAt (oldToNewList G s) reached dist)).getD v [] =
      distPairAt (oldToNewList G s) reached dist v := by
    rw [List.getD_eq_getElem _ _ (by simp; exact hv), List.getElem_map, List.getElem_range]
  rw [hget]
  have hotn : (oldToNewList G s).getD v 0 =
      if isActiveVert G s v then oldToNew G s v + 1 else 0 := by
    rw [List.getD_eq_getElem _ _ (by simp; exact hv)]
    simp [oldToNewList, oldToNew]
  unfold distPairAt
  rw [hotn]
  cases ha : isActiveVert G s v
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact Or.inr ⟨dist_eq_top_of_inactive ha, rfl⟩
  · simp only [↓reduceIte, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, Nat.add_sub_cancel]
    have hlt := oldToNew_lt hv ha
    have hd := hdist (oldToNew G s v) hlt
    rw [compactGraph_dist_eq hG hs hv ha] at hd
    split_ifs with hr
    · simp only [hr, ↓reduceIte] at hd
      exact Or.inr ⟨hd, rfl⟩
    · simp only [hr, ↓reduceIte] at hd
      exact Or.inl ⟨decInt (dist.getD (oldToNew G s v) 0), hd, rfl⟩

def writeDistOutputSpec (w : ℕ) : Spec (Graph × ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (G, s, reached, dists, buf) args => ⨆ (otn : ℕ) (rAddr : ℕ) (dAddr : ℕ) (outBuf : ℕ),
    ⌜args = [otn, rAddr, dAddr, outBuf, G.n] ∧
      reached.length = (activeVerts G s).length ∧ dists.length = (activeVerts G s).length ∧
      2 * G.n + 1 ≤ buf.length ∧ 2 < 2 ^ w ∧ outBuf + buf.length < 2 ^ w⌝ *
      Assn.list otn (oldToNewList G s) *
      Assn.list rAddr reached *
      Assn.list dAddr dists *
      Assn.list outBuf buf
  post := fun (G, s, reached, dists, buf) args v => ⨆ (otn : ℕ) (rAddr : ℕ) (dAddr : ℕ) (outBuf : ℕ),
    ⌜args = [otn, rAddr, dAddr, outBuf, G.n] ∧ v = 2 * G.n + 1⌝ *
      Assn.list otn (oldToNewList G s) *
      Assn.list rAddr reached *
      Assn.list dAddr dists *
      Assn.list outBuf (distOutputList (oldToNewList G s) reached dists G.n ++ buf.drop (2 * G.n + 1))

private theorem set_two_distOutput (otn reached dists buf : List ℕ) (v a b : ℕ)
    (hv : 2 * (v + 1) + 1 ≤ buf.length)
    (hpair : distPairAt otn reached dists v = [a, b]) :
    let pref := 0 :: ((List.range v).map (distPairAt otn reached dists)).flatten
    ((pref ++ buf.drop (2 * v + 1)).set (v + v + 1) a).set (v + v + 2) b =
      (0 :: ((List.range (v + 1)).map (distPairAt otn reached dists)).flatten) ++
        buf.drop (2 * (v + 1) + 1) := by
  intro pref
  have hplen : pref.length = 2 * v + 1 := by
    rw [show pref.length = (((List.range v).map (distPairAt otn reached dists)).flatten).length + 1 from rfl,
      length_flatten_distPairAt]
  have hnext : 0 :: ((List.range (v + 1)).map (distPairAt otn reached dists)).flatten =
      pref ++ [a, b] := by
    simp only [pref, List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
      List.flatten_singleton, hpair, List.cons_append]
  have hdrop : buf.drop (2 * v + 1) =
      buf[2 * v + 1]'(by omega) :: buf[2 * v + 2]'(by omega) :: buf.drop (2 * (v + 1) + 1) := by
    rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega)]
    rfl
  rw [hnext, hdrop, List.set_append_right _ _ (by omega), hplen,
    show v + v + 1 - (2 * v + 1) = 0 by omega]
  simp only [List.set_cons_zero]
  rw [List.set_append_right _ _ (by omega), hplen,
    show v + v + 2 - (2 * v + 1) = 1 by omega]
  simp [List.append_assoc]

theorem writeDistOutput_meets {w : ℕ} {p : Program} {f zSignP zAbsP : ℕ}
    (hp : p.procs[f]? = some (writeDistOutput zSignP zAbsP))
    (hsg : Meets w p zSignP ((zSignSpec w).withCost fun _ _ => 10))
    (hmg : Meets w p zAbsP ((zAbsSpec w).withCost fun _ _ => 15)) :
    Meets w p f ((writeDistOutputSpec w).withCost fun x _ => 120 * x.1.n + 35) := by
  sep_enter ⟨G, s, reached, dists, buf⟩ with hrlen hdlen hblen hw hofit
  have h0 : buf.set 0 0 =
      (0 :: ((List.range 0).map (distPairAt (oldToNewList G s) reached dists)).flatten) ++
        buf.drop (2 * 0 + 1) := by
    cases buf with
    | nil => simp at hblen
    | cons _ rest => simp
  sep_step
  sep_apply (congrArg (Assn.list outBuf) h0)
  sep_for (fun v (t : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
      ⟨[otn, rAddr, dAddr, outBuf, G.n, v, t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1,
        t.2.2.2.2.2.1, t.2.2.2.2.2.2],
       v ≤ G.n,
       110 * (G.n - v) + 8,
       [Assn.list otn (oldToNewList G s),
        Assn.list rAddr reached,
        Assn.list dAddr dists,
        Assn.list outBuf ((0 :: ((List.range v).map (distPairAt (oldToNewList G s) reached dists)).flatten) ++
          buf.drop (2 * v + 1))]⟩)
    with ⟨off, idx, vn, r, x, sg, mg⟩
  · have hlen_cur : ((0 :: ((List.range v).map (distPairAt (oldToNewList G s) reached dists)).flatten) ++
        buf.drop (2 * v + 1)).length = buf.length := by
      rw [List.length_append, List.length_cons, length_flatten_distPairAt, List.length_drop]; omega
    have hotn_get : (oldToNewList G s)[v]'(by simp; exact hhi) = (oldToNewList G s).getD v 0 :=
      (List.getD_eq_getElem _ _ (by simp; exact hhi)).symm
    have hidx_le : (oldToNewList G s).getD v 0 ≤ (activeVerts G s).length := by
      rw [List.getD_eq_getElem _ _ (by simp; exact hhi)]
      simp only [oldToNewList, List.getElem_map, List.getElem_range]
      split_ifs with ha
      · exact oldToNew_lt hhi ha
      · omega
    sep_step
    subst hoff_1
    sep_step
    have hidx_eq : idx_1 = (oldToNewList G s).getD v 0 := by rw [hidx_1]; exact hotn_get
    subst hidx_eq
    sep_step
    · -- idx = 0
      have hpair : distPairAt (oldToNewList G s) reached dists v = [2, 0] := by
        unfold distPairAt; simp only [hcond, ↓reduceIte]
      sep_run
      exact set_two_distOutput (oldToNewList G s) reached dists buf v 2 0 (by omega) hpair
    · -- idx ≠ 0
      have hvn_lt : (oldToNewList G s).getD v 0 - 1 < (activeVerts G s).length := by omega
      sep_step
      subst hvn_1
      sep_step
      have hr_eq : r_1 = reached.getD ((oldToNewList G s).getD v 0 - 1) 0 := by
        rw [hr_1, ← List.getD_eq_getElem _ 0 (by omega)]
      subst hr_eq
      sep_step
      · -- reached = 0
        have hpair : distPairAt (oldToNewList G s) reached dists v = [2, 0] := by
          unfold distPairAt; simp only [hcond, ↓reduceIte, hcond_1]
        sep_run
        exact set_two_distOutput (oldToNewList G s) reached dists buf v 2 0 (by omega) hpair
      · -- reached ≠ 0
        sep_step
        have hx_eq : x_1 = dists.getD ((oldToNewList G s).getD v 0 - 1) 0 := by
          rw [hx_1, ← List.getD_eq_getElem _ 0 (by omega)]
        subst hx_eq
        set z := decInt (dists.getD ((oldToNewList G s).getD v 0 - 1) 0)
        have hx_enc : dists.getD ((oldToNewList G s).getD v 0 - 1) 0 = encInt z :=
          (encInt_decInt _).symm
        sep_step from z
        sep_step from z
        have hpair : distPairAt (oldToNewList G s) reached dists v =
            [(encodeInt z).getD 0 0, z.natAbs] := by
          unfold distPairAt
          simp only [hcond, ↓reduceIte, hcond_1]
          change encodeInt z = [(encodeInt z).getD 0 0, z.natAbs]
          unfold encodeInt
          split_ifs
          · simp; omega
          · simp
        sep_run
        rw [hsg_1]
        exact set_two_distOutput (oldToNewList G s) reached dists buf v
          ((encodeInt z).getD 0 0) z.natAbs (by omega) hpair
  · sep_run

/-- Write the negative-cycle output `1 :: k :: c.map nto` into `outBuf` (length `≥ k + 2`),
returning `k + 2`. -/
wram_def writeCycleOutput (nto, cyc, outBuf, k) {
  mem[outBuf] := 1
  mem[outBuf + 1] := k
  for i in 0 .. k {
    u := mem[cyc + i]
    mem[outBuf + 2 + i] := mem[nto + u]
  }
  return 2 + k
}

def writeCycleOutputSpec (w : ℕ) : Spec (Graph × ℕ × List ℕ × List ℕ) where
  pre := fun (G, s, cyc, buf) args => ⨆ (nto : ℕ) (cAddr : ℕ) (outBuf : ℕ),
    let n' := (activeVerts G s).length
    ⌜args = [nto, cAddr, outBuf, cyc.length] ∧
      (∀ u ∈ cyc, u < n') ∧ cyc.length + 2 ≤ buf.length ∧
      1 < 2 ^ w ∧ outBuf + buf.length < 2 ^ w⌝ *
      Assn.list nto (activeVerts G s ++ List.replicate (G.n - n') 0) *
      Assn.list cAddr cyc *
      Assn.list outBuf buf
  post := fun (G, s, cyc, buf) args v => ⨆ (nto : ℕ) (cAddr : ℕ) (outBuf : ℕ),
    let n' := (activeVerts G s).length
    let lifted := cyc.map fun i => (activeVerts G s).getD i 0
    ⌜args = [nto, cAddr, outBuf, cyc.length] ∧ v = cyc.length + 2⌝ *
      Assn.list nto (activeVerts G s ++ List.replicate (G.n - n') 0) *
      Assn.list cAddr cyc *
      Assn.list outBuf (1 :: cyc.length :: lifted ++ buf.drop (cyc.length + 2))

theorem writeCycleOutput_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some writeCycleOutput) :
    Meets w p f ((writeCycleOutputSpec w).withCost fun x _ => 45 * x.2.2.1.length + 35) := by
  sep_enter ⟨G, s, cyc, buf⟩ with hclt hblen hw hofit
  set lifted := cyc.map fun i => (activeVerts G s).getD i 0
  have hllen : lifted.length = cyc.length := by simp [lifted]
  have h0 : (buf.set 0 1).set 1 cyc.length =
      (1 :: cyc.length :: lifted.take 0) ++ buf.drop (0 + 2) := by
    rcases buf with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · simp at hblen
    · simp at hblen
    · simp
  sep_step
  sep_step
  sep_apply (congrArg (Assn.list outBuf) h0)
  sep_for (fun i (u : ℕ) =>
      ⟨[nto, cAddr, outBuf, cyc.length, i, u],
       i ≤ cyc.length,
       35 * (cyc.length - i) + 8,
       [Assn.list nto (activeVerts G s ++ List.replicate (G.n - (activeVerts G s).length) 0),
        Assn.list cAddr cyc,
        Assn.list outBuf ((1 :: cyc.length :: lifted.take i) ++ buf.drop (i + 2))]⟩)
    with u
  · have hlen_cur : ((1 :: cyc.length :: lifted.take i) ++ buf.drop (i + 2)).length = buf.length := by
      simp [hllen]; omega
    have hu_lt : cyc[i]'hhi < (activeVerts G s).length := hclt _ (List.getElem_mem hhi)
    have hnto_get : (activeVerts G s ++ List.replicate (G.n - (activeVerts G s).length) 0)[cyc[i]'hhi]'(by
          simp; have := activeVerts_length_le_n G s; omega) =
        (activeVerts G s).getD (cyc[i]'hhi) 0 := by
      rw [List.getElem_append_left hu_lt, List.getD_eq_getElem _ _ hu_lt]
    sep_step
    sep_run
    rw [hnto_get]
    have hpref_len : (1 :: cyc.length :: lifted.take i).length = i + 2 := by
      simp [hllen]; omega
    have htake : 1 :: cyc.length :: lifted.take (i + 1) =
        (1 :: cyc.length :: lifted.take i) ++ [(activeVerts G s).getD (cyc[i]'hhi) 0] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]
      simp [lifted]
    have hdrop : buf.drop (i + 2) = buf[i + 2]'(by omega) :: buf.drop (i + 1 + 2) :=
      List.drop_eq_getElem_cons (by omega)
    rw [htake, List.set_append_right _ _ (by omega), hpref_len, Nat.sub_self, hdrop]
    simp only [List.set_cons_zero, List.append_assoc, List.singleton_append]
  · sep_run
    rw [← hllen, List.take_length]

/-! ## Module -/

/-- The isolated-vertex compaction and output-writing module. Depends on `signedIntMod`
(`zSign`, `zAbs`). -/
def isolatedMod : Module String := ⟨[
  ("markActive", fun _ => markActive),
  ("copyCompactVertex", fun _ => copyCompactVertex),
  ("buildCompactGraph", fun idx => buildCompactGraph (idx "copyCompactVertex")),
  ("writeDistOutput", fun idx => writeDistOutput (idx "zSign") (idx "zAbs")),
  ("writeCycleOutput", fun _ => writeCycleOutput)
]⟩

theorem isolatedMod_noRand : isolatedMod.NoRand := by wram_no_rand

theorem isolatedMod_meets {w : ℕ} {p : Program} {idx : String → ℕ} (hw : 1 < 2 ^ w)
    (hp : isolatedMod.Placed p idx) (hs : signedIntMod.Placed p idx) :
    MeetsO w p (idx "markActive") (markActiveSpec w) (fun x _ => x.1.n + 1) ∧
    MeetsO w p (idx "buildCompactGraph") buildCompactGraphSpec
      (fun x _ => (activeVerts x.1 x.2).length + x.1.m + 1) ∧
    MeetsO w p (idx "writeDistOutput") (writeDistOutputSpec w) (fun x _ => x.1.n + 1) ∧
    MeetsO w p (idx "writeCycleOutput") (writeCycleOutputSpec w) (fun x _ => x.2.2.1.length + 1) := by
  have hm := hp.get (n := "markActive") (b := fun _ => markActive) (by simp [isolatedMod])
  have hcv := hp.get (n := "copyCompactVertex") (b := fun _ => copyCompactVertex)
    (by simp [isolatedMod])
  have hbc := hp.get (n := "buildCompactGraph")
    (b := fun idx => buildCompactGraph (idx "copyCompactVertex")) (by simp [isolatedMod])
  have hwd := hp.get (n := "writeDistOutput")
    (b := fun idx => writeDistOutput (idx "zSign") (idx "zAbs")) (by simp [isolatedMod])
  have hwc := hp.get (n := "writeCycleOutput") (b := fun _ => writeCycleOutput)
    (by simp [isolatedMod])
  have hsg := hs.get (n := "zSign") (b := fun _ => zSign) (by simp [signedIntMod])
  have hmg := hs.get (n := "zAbs") (b := fun _ => zAbs) (by simp [signedIntMod])
  exact ⟨
    markActive_meetsO hm,
    MeetsO.of_meets (buildCompactGraph_meets hw hbc (copyCompactVertex_meets hw hcv))
      ⟨75, fun _ => by dsimp; wr_omega⟩,
    MeetsO.of_meets (writeDistOutput_meets hwd (zSign_meets hsg) (zAbs_meets hmg))
      ⟨120, fun _ => by dsimp; wr_omega⟩,
    MeetsO.of_meets (writeCycleOutput_meets hwc) ⟨45, fun _ => by dsimp; wr_omega⟩
  ⟩

end NegSSSP.Reduction
