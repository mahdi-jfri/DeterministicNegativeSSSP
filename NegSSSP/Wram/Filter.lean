module

public import NegSSSP.Wram.Compact

/-!
# Edge-filtering graph constructions (`induce`, `delInterSCC`, `nonnegEdges`, `negEdges`, `filterWeightLe`)

Built on top of `wadjCompact` (`NegSSSP/Wram/Compact.lean`), this file provides `O(n + m + 1)`
edge-mask fillers and full tank-allocating graph builders:

* `graphFilterVP` (`mode = 0` → `graphInduceSpec`): builds `G.induce A` given an indicator array
  for `A : Finset ℕ`.
* `graphFilterVP` (`mode = 1` → `graphDelInterSCCSpec`): builds `delInterSCC G comp` (deleting
  inter-SCC edges, Section 5.1) given a component array `comp`.
* `graphFilterSign`: builds `nonnegEdges G` (`flag = 0`) or `negEdges G` (`flag = 1`, Lemma 5.5).
* `graphFilterWeightLe`: builds `filterWeightLe G B` (edges with weight `≤ B`, Footnote 5 of
  Definition 5.1).

All procedures (including `wadjCompactVertex` and `wadjCompact`) are packaged in
`filterMod : Module String`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace NegSSSP.Wram

/-! ### Edge-mask fillers for specific constructions -/

/-- Fill edge mask for vertex-pair predicates `f(arr[u], arr[v])`:
* `mode = 0`: `arr[u] ≠ 0 ∧ arr[v] ≠ 0` (for `G.induce A`),
* `mode = 1`: `arr[u] = arr[v]` (for `delInterSCC G comp`). -/
wram_def fillMaskVertexPairInner (b, arr, keep, lo, hi, au, mode) {
  for k in lo .. hi {
    v := mem[b + k]
    av := mem[arr + v]
    if mode == 0 {
      if au {
        if av {
          mem[keep + k] := 1
        } else {
          mem[keep + k] := 0
        }
      } else {
        mem[keep + k] := 0
      }
    } else {
      mem[keep + k] := (au == av)
    }
  }
  return 0
}

/-- Outer loop filling `edgeMask G P` for `mode = 0` (`induce`) or `mode = 1` (`delInterSCC`). -/
wram_def fillMaskVertexPair (innerP : ℕ) (o, b, arr, keep, n, mode) {
  for u in 0 .. n {
    au := mem[arr + u]
    lo := mem[o + u]
    hi := mem[o + u + 1]
    x := innerP(b, arr, keep, lo, hi, au, mode)
  }
  return 0
}

/-- Vertex-pair predicate parameterized by `mode`:
`mode = 0` tests `arr[u] ≠ 0 ∧ arr[v] ≠ 0` (`induce`), `mode ≠ 0` tests `arr[u] = arr[v]` (`delInterSCC`). -/
def vpPred (arr : List ℕ) (mode : ℕ) (u v : ℕ) (_ : ℤ) : Bool :=
  if mode = 0 then decide (arr.getD u 0 ≠ 0 ∧ arr.getD v 0 ≠ 0)
  else decide (arr.getD u 0 = arr.getD v 0)

def fillMaskVertexPairInnerSpec : Spec (Graph × List ℕ × ℕ × ℕ) where
  pre := fun (G, arr, mode, u) args => ⨆ (b : ℕ) (aAddr : ℕ) (kAddr : ℕ),
    ⌜args = [b, aAddr, kAddr, start (outAdj G) u, start (outAdj G) (u + 1), arr.getD u 0, mode] ∧
      EdgesValid G ∧ arr.length = G.n ∧ u < G.n⌝ *
      Assn.list b (targets G.n (outAdj G)) *
      Assn.list aAddr arr *
      Assn.list kAddr ((edgeMask G (vpPred arr mode)).take (start (outAdj G) u) ++
        List.replicate (G.m - start (outAdj G) u) 0)
  post := fun (G, arr, mode, u) args v => ⨆ (b : ℕ) (aAddr : ℕ) (kAddr : ℕ),
    ⌜args = [b, aAddr, kAddr, start (outAdj G) u, start (outAdj G) (u + 1), arr.getD u 0, mode] ∧
      v = 0⌝ *
      Assn.list b (targets G.n (outAdj G)) *
      Assn.list aAddr arr *
      Assn.list kAddr ((edgeMask G (vpPred arr mode)).take (start (outAdj G) (u + 1)) ++
        List.replicate (G.m - start (outAdj G) (u + 1)) 0)

theorem fillMaskVertexPairInner_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some fillMaskVertexPairInner) :
    Meets w p f (fillMaskVertexPairInnerSpec.withCost fun x _ => 55 * x.1.outDeg x.2.2.2 + 20) := by
  sep_enter ⟨G, arr, mode, u⟩ with hG halen hu
  set P := vpPred arr mode with hP_def
  have htlen : (targets G.n (outAdj G)).length = G.m := length_targets_outAdj hG
  have hmlen : (edgeMask G P).length = G.m := length_edgeMask_eq hG P
  have hsu1_le : start (outAdj G) (u + 1) ≤ G.m := by
    have := start_mono (outAdj G) (show u + 1 ≤ G.n by omega)
    rwa [start_outAdj_n hG] at this
  have hsu_le : start (outAdj G) u ≤ start (outAdj G) (u + 1) := start_mono (outAdj G) (by omega)
  have hdeg : start (outAdj G) (u + 1) - start (outAdj G) u = G.outDeg u := by
    rw [start_succ, length_outAdj]; omega
  sep_for (fun k (t : ℕ × ℕ) =>
      ⟨[b, aAddr, kAddr, start (outAdj G) u, start (outAdj G) (u + 1), arr.getD u 0, mode,
        k, t.1, t.2],
       start (outAdj G) u ≤ k ∧ k ≤ start (outAdj G) (u + 1),
       45 * (start (outAdj G) (u + 1) - k) + 5,
       [Assn.list b (targets G.n (outAdj G)),
        Assn.list aAddr arr,
        Assn.list kAddr ((edgeMask G P).take k ++ List.replicate (G.m - k) 0)]⟩)
    with ⟨v, av⟩
  · set r := k - start (outAdj G) u
    have hr : r < (outEdges G u).length := by
      rw [start_succ, length_outAdj] at hhi; rw [length_outEdges]; omega
    have hkr : start (outAdj G) u + r = k := by omega
    set vw := (outEdges G u).getD r (0, 0)
    have hmem_e : (u, vw.1, vw.2) ∈ G.edges := by
      rw [← mem_outEdges_iff]; simp only [vw, List.getD_eq_getElem _ _ hr]; exact List.getElem_mem hr
    have hv_lt : vw.1 < G.n := (hG _ hmem_e).2
    have hv_get : (targets G.n (outAdj G))[k]'(by omega) = vw.1 := by
      rw [← List.getD_eq_getElem _ 0 (by omega), ← hkr]; exact targets_outAdj_getD hu hr
    have hk_lt : k < ((edgeMask G P).take k ++ List.replicate (G.m - k) 0).length := by
      simp [hmlen]; omega
    have hmk : (edgeMask G P)[k]'(by omega) = if P u vw.1 vw.2 then 1 else 0 := by
      rw [← List.getD_eq_getElem _ 0 (by omega), ← hkr]; exact edgeMask_getD P hu hr
    sep_step
    have hv_eq : v_1 = vw.1 := by rw [hv_1]; exact hv_get
    subst hv_eq
    sep_step
    have hav_eq : av_1 = arr.getD vw.1 0 := by
      rw [hav_1, ← List.getD_eq_getElem _ 0 (by omega)]
    subst hav_eq
    sep_run
    · refine set_take_append_rep (by rw [hmlen]) (by rw [hmlen]; omega) ?_
      rw [hmk]; simp only [P, vpPred, hcond, ↓reduceIte, decide_eq_true_eq]
      rw [ite_eq_left_iff.mpr fun h => absurd ⟨hcond_1, hcond_2⟩ h]
    · refine set_take_append_rep (by rw [hmlen]) (by rw [hmlen]; omega) ?_
      rw [hmk]; simp only [P, vpPred, hcond, ↓reduceIte, decide_eq_true_eq]
      rw [ite_eq_right_iff.mpr fun h => absurd hcond_2 h.2]
    · refine set_take_append_rep (by rw [hmlen]) (by rw [hmlen]; omega) ?_
      rw [hmk]; simp only [P, vpPred, hcond, ↓reduceIte, decide_eq_true_eq]
      rw [ite_eq_right_iff.mpr fun h => absurd hcond_1 h.1]
    · refine set_take_append_rep (by rw [hmlen]) (by rw [hmlen]; omega) ?_
      rw [hmk]; simp only [P, vpPred, hcond, ↓reduceIte, decide_eq_true_eq]
  · sep_run

def fillMaskVertexPairSpec : Spec (Graph × List ℕ × ℕ) where
  pre := fun (G, arr, mode) args => ⨆ (o : ℕ) (b : ℕ) (aAddr : ℕ) (kAddr : ℕ),
    ⌜args = [o, b, aAddr, kAddr, G.n, mode] ∧ EdgesValid G ∧ arr.length = G.n⌝ *
      Assn.adj o b G.n (outAdj G) * Assn.list aAddr arr * Assn.list kAddr (List.replicate G.m 0)
  post := fun (G, arr, mode) args v => ⨆ (o : ℕ) (b : ℕ) (aAddr : ℕ) (kAddr : ℕ),
    ⌜args = [o, b, aAddr, kAddr, G.n, mode] ∧ v = 0⌝ *
      Assn.adj o b G.n (outAdj G) * Assn.list aAddr arr *
      Assn.list kAddr (edgeMask G (vpPred arr mode))

theorem fillMaskVertexPair_meets {w : ℕ} {p : Program} {f innerP : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some (fillMaskVertexPair innerP))
    (hin : Meets w p innerP (fillMaskVertexPairInnerSpec.withCost fun x _ => 55 * x.1.outDeg x.2.2.2 + 20)) :
    Meets w p f (fillMaskVertexPairSpec.withCost fun x _ => 60 * x.1.m + 60 * x.1.n + 30) := by
  sep_enter ⟨G, arr, mode⟩ with hG halen
  have hadj : Assn.adj o b G.n (outAdj G) =
      Assn.list o (offsets G.n (outAdj G)) * Assn.list b (targets G.n (outAdj G)) := rfl
  sep_apply hadj
  have hmlen : (edgeMask G (vpPred arr mode)).length = G.m := length_edgeMask_eq hG _
  have h0 : List.replicate G.m 0 =
      (edgeMask G (vpPred arr mode)).take (start (outAdj G) 0) ++
        List.replicate (G.m - start (outAdj G) 0) 0 := by simp [start_zero]
  sep_apply (congrArg (Assn.list kAddr) h0)
  sep_for (fun u (t : ℕ × ℕ × ℕ × ℕ) =>
      ⟨[o, b, aAddr, kAddr, G.n, mode, u, t.1, t.2.1, t.2.2.1, t.2.2.2],
       u ≤ G.n,
       60 * (G.m - start (outAdj G) u) + 50 * (G.n - u) + 5,
       [Assn.list o (offsets G.n (outAdj G)),
        Assn.list b (targets G.n (outAdj G)),
        Assn.list aAddr arr,
        Assn.list kAddr ((edgeMask G (vpPred arr mode)).take (start (outAdj G) u) ++
          List.replicate (G.m - start (outAdj G) u) 0)]⟩)
    with ⟨au, lo, hi, x⟩
  · have hlo_get : (offsets G.n (outAdj G))[u]'(by simp; omega) = start (outAdj G) u := by
      simp [offsets]
    have hhi_get : (offsets G.n (outAdj G))[u + 1]'(by simp; omega) = start (outAdj G) (u + 1) := by
      simp [offsets]
    have hsu_succ : start (outAdj G) (u + 1) = start (outAdj G) u + G.outDeg u := by
      rw [start_succ, length_outAdj]
    have hsu1_le : start (outAdj G) (u + 1) ≤ G.m := by
      have := start_mono (outAdj G) (show u + 1 ≤ G.n by omega)
      rwa [start_outAdj_n hG] at this
    have hau_get : arr[u]'(by omega) = arr.getD u 0 := (List.getD_eq_getElem _ 0 (by omega)).symm
    sep_step
    sep_step
    have hlo_eq : lo_1 = start (outAdj G) u := by rw [hlo_1]; exact hlo_get
    subst hlo_eq
    sep_step
    have hhi_eq : hi_1 = start (outAdj G) (u + 1) := by rw [hhi_1]; exact hhi_get
    subst hhi_eq
    sep_step from (G, arr, mode, u)
  · sep_run
    · rw [start_outAdj_n hG]; simp [hmlen]
    · rw [hadj]; sep_entail
      rw [start_outAdj_n hG]; omega

/-- Fill edge mask for weight sign: `flag = 0` keeps `w ≥ 0` (`nonnegEdges`),
`flag = 1` keeps `w < 0` (`negEdges`). -/
wram_def fillMaskSign (wt, keep, m, flag) {
  for k in 0 .. m {
    mem[keep + k] := (mem[wt + k] % 2 == flag)
  }
  return 0
}

/-- Weight-sign predicate: `flag = 0` tests `0 ≤ w`, `flag ≠ 0` tests `w < 0`. -/
def signPred (flag : ℕ) (_ _ : ℕ) (w : ℤ) : Bool :=
  if flag = 0 then decide (0 ≤ w) else decide (w < 0)

private theorem edgeMask_signPred_eq (G : Graph) {flag : ℕ} (hf : flag = 0 ∨ flag = 1) :
    edgeMask G (signPred flag) = (wTargets G).map fun x => if x % 2 = flag then 1 else 0 := by
  simp only [edgeMask, wTargets, outWts, List.map_flatMap]
  apply List.flatMap_congr; intro u _
  rw [List.map_map, List.map_map]
  apply List.map_congr_left; intro vw _
  simp only [Function.comp_apply, signPred]
  rcases hf with rfl | rfl
  · simp only [↓reduceIte, decide_eq_true_eq]
    by_cases h : 0 ≤ vw.2
    · simp only [h, ↓reduceIte, (encInt_mod_two_eq_zero_iff vw.2).mpr h]
    · simp only [h, ↓reduceIte, mt (encInt_mod_two_eq_zero_iff vw.2).mp h]
  · simp only [Nat.one_ne_zero, ↓reduceIte, decide_eq_true_eq]
    by_cases h : vw.2 < 0
    · simp only [h, ↓reduceIte, (encInt_mod_two_eq_one_iff vw.2).mpr h]
    · simp only [h, ↓reduceIte, mt (encInt_mod_two_eq_one_iff vw.2).mp h]

def fillMaskSignSpec (w : ℕ) : Spec (Graph × ℕ) where
  pre := fun (G, flag) args => ⨆ (wt : ℕ) (kAddr : ℕ),
    ⌜args = [wt, kAddr, G.m, flag] ∧ EdgesValid G ∧ (flag = 0 ∨ flag = 1) ∧ 2 < 2 ^ w⌝ *
      Assn.list wt (wTargets G) * Assn.list kAddr (List.replicate G.m 0)
  post := fun (G, flag) args v => ⨆ (wt : ℕ) (kAddr : ℕ),
    ⌜args = [wt, kAddr, G.m, flag] ∧ v = 0⌝ *
      Assn.list wt (wTargets G) * Assn.list kAddr (edgeMask G (signPred flag))

theorem fillMaskSign_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some fillMaskSign) :
    Meets w p f ((fillMaskSignSpec w).withCost fun x _ => 35 * x.1.m + 15) := by
  sep_enter ⟨G, flag⟩ with hG hfl hw
  have hlen : (wTargets G).length = G.m := length_wTargets_eq hG
  let fn : ℕ → ℕ := fun x => if x % 2 = flag then 1 else 0
  have h0 : List.replicate G.m 0 = ((wTargets G).map fn).take 0 ++ List.replicate (G.m - 0) 0 := by
    simp
  sep_apply (congrArg (Assn.list kAddr) h0)
  sep_for fun k => ⟨[wt, kAddr, G.m, flag, k], k ≤ G.m, 25 * (G.m - k) + 5,
      [Assn.list wt (wTargets G),
       Assn.list kAddr (((wTargets G).map fn).take k ++ List.replicate (G.m - k) 0)]⟩
  · have hkl : k < (((wTargets G).map fn).take k ++ List.replicate (G.m - k) 0).length := by
      simp [hlen]; omega
    sep_run
    have h1 : (((wTargets G).map fn).take k ++ List.replicate (G.m - k) 0).set k
        (fn ((wTargets G)[k]'(by omega))) =
        ((wTargets G).map fn).take (k + 1) ++ List.replicate (G.m - (k + 1)) 0 := by
      have ht : ((wTargets G).map fn).take (k + 1) =
          ((wTargets G).map fn).take k ++ [fn ((wTargets G)[k]'(by omega))] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by simp [hlen]; exact hhi)]; simp
      have hr : G.m - k = 1 + (G.m - (k + 1)) := by omega
      rw [ht, hr, List.replicate_add]
      have htk : (((wTargets G).map fn).take k).length = k := by simp [hlen]; omega
      rw [List.set_append_right _ _ (by omega), htk, Nat.sub_self]; simp [List.append_assoc]
    exact h1
  · sep_run
    rw [edgeMask_signPred_eq G hfl]; simp [fn, hlen]

/-- Fill edge mask for `w ≤ B` (`filterWeightLe G B`) using `zLe`. -/
wram_def fillMaskWeightLe (zLeP : ℕ) (wt, keep, m, encB) {
  for k in 0 .. m {
    x := mem[wt + k]
    r := zLeP(x, encB)
    mem[keep + k] := r
  }
  return 0
}

private theorem edgeMask_weightLe_eq (G : Graph) (B : ℤ) :
    edgeMask G (fun _ _ w => decide (w ≤ B)) =
      (wTargets G).map fun x => if decInt x ≤ B then 1 else 0 := by
  simp only [edgeMask, wTargets, outWts, List.map_flatMap]
  apply List.flatMap_congr; intro u _
  rw [List.map_map, List.map_map]
  apply List.map_congr_left; intro vw _
  simp only [Function.comp_apply, decInt_encInt, decide_eq_true_eq]

def fillMaskWeightLeSpec (w : ℕ) : Spec (Graph × ℤ) where
  pre := fun (G, B) args => ⨆ (wt : ℕ) (kAddr : ℕ),
    ⌜args = [wt, kAddr, G.m, encInt B] ∧ EdgesValid G ∧ 2 < 2 ^ w⌝ *
      Assn.list wt (wTargets G) * Assn.list kAddr (List.replicate G.m 0)
  post := fun (G, B) args v => ⨆ (wt : ℕ) (kAddr : ℕ),
    ⌜args = [wt, kAddr, G.m, encInt B] ∧ v = 0⌝ *
      Assn.list wt (wTargets G) * Assn.list kAddr (edgeMask G fun _ _ c => decide (c ≤ B))

theorem fillMaskWeightLe_meets {w : ℕ} {p : Program} {f zLeP : ℕ}
    (hp : p.procs[f]? = some (fillMaskWeightLe zLeP))
    (hle : Meets w p zLeP ((zLeSpec w).withCost fun _ _ => 35)) :
    Meets w p f ((fillMaskWeightLeSpec w).withCost fun x _ => 75 * x.1.m + 20) := by
  sep_enter ⟨G, B⟩ with hG hw
  have hlen : (wTargets G).length = G.m := length_wTargets_eq hG
  let fn : ℕ → ℕ := fun x => if decInt x ≤ B then 1 else 0
  have h0 : List.replicate G.m 0 = ((wTargets G).map fn).take 0 ++ List.replicate (G.m - 0) 0 := by
    simp
  sep_apply (congrArg (Assn.list kAddr) h0)
  sep_for (fun k (t : ℕ × ℕ) =>
      ⟨[wt, kAddr, G.m, encInt B, k, t.1, t.2], k ≤ G.m, 65 * (G.m - k) + 5,
       [Assn.list wt (wTargets G),
        Assn.list kAddr (((wTargets G).map fn).take k ++ List.replicate (G.m - k) 0)]⟩)
    with ⟨x, r⟩
  · have hkl : k < (((wTargets G).map fn).take k ++ List.replicate (G.m - k) 0).length := by
      simp [hlen]; omega
    sep_step
    have hx_enc : x_1 = encInt (decInt ((wTargets G)[k]'(by omega))) := by
      rw [hx_1, encInt_decInt]
    sep_step from (decInt ((wTargets G)[k]'(by omega)), B)
    sep_run
    rw [hr_1]
    have ht : ((wTargets G).map fn).take (k + 1) =
        ((wTargets G).map fn).take k ++ [fn ((wTargets G)[k]'(by omega))] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by simp [hlen]; exact hhi)]; simp
    have hrem : G.m - k = 1 + (G.m - (k + 1)) := by omega
    rw [ht, hrem, List.replicate_add]
    have htk : (((wTargets G).map fn).take k).length = k := by simp [hlen]; omega
    rw [List.set_append_right _ _ (by omega), htk, Nat.sub_self]; simp [List.append_assoc, fn]
  · sep_run
    rw [edgeMask_weightLe_eq G B]; simp [fn, hlen]

/-! ### High-level wrappers: `graphInduce`, `graphDelInterSCC`, `graphFilterSign`, `graphFilterWeightLe` -/

/-- Space consumed by the edge-filtering graph builders on a graph of `n` vertices and `m` edges. -/
def filterSpace (n m : ℕ) : ℕ := n + 1 + 3 * m

/-- Build `G.induce A` (when `mode = 0`, `arr` is indicator of `A`) or `delInterSCC G comp`
(when `mode = 1`, `arr` is `comp`) in `n + 1 + 3 * m` tank cells at `h`:
* `keep` (scratch) at `h` (`m` cells),
* `oOut = h + m` (`n + 1` cells),
* `bOut = h + n + 1 + m` (`m` cells),
* `wtOut = h + n + 1 + 2 * m` (`m` cells),
returning `m'`, the edge count of the filtered graph. -/
wram_def graphFilterVP (fillP compP : ℕ) (o, b, wt, arr, n, m, mode, h) {
  x := fillP(o, b, arr, h, n, mode)
  m2 := compP(o, b, wt, h, h + m, h + m + n + 1, h + m + n + 1 + m, n)
  return m2
}

def graphInduceSpec (w : ℕ) : Spec (Graph × Finset ℕ × List ℕ × ℕ) where
  pre := fun (G, A, inA, r) args => ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (aAddr : ℕ) (h : ℕ),
    ⌜args = [o, b, wt, aAddr, G.n, G.m, 0, h] ∧ EdgesValid G ∧
      inA.length = G.n ∧ (∀ v < G.n, inA.getD v 0 ≠ 0 ↔ v ∈ A) ∧
      h + filterSpace G.n G.m < 2 ^ w⌝ *
      wadj o b wt G * Assn.list aAddr inA * Assn.tank h (filterSpace G.n G.m + r)
  post := fun (G, A, inA, r) args v => ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (aAddr : ℕ) (h : ℕ),
    ⌜args = [o, b, wt, aAddr, G.n, G.m, 0, h] ∧ v = (G.induce A).m⌝ *
      wadj o b wt G * Assn.list aAddr inA *
      wadj (h + G.m) (h + G.n + 1 + G.m) (h + G.n + 1 + 2 * G.m) (G.induce A) *
      Assn.tank (h + filterSpace G.n G.m) r

def graphDelInterSCCSpec (w : ℕ) : Spec (Graph × List ℕ × ℕ) where
  pre := fun (G, comp, r) args => ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (cAddr : ℕ) (h : ℕ),
    ⌜args = [o, b, wt, cAddr, G.n, G.m, 1, h] ∧ EdgesValid G ∧
      comp.length = G.n ∧ h + filterSpace G.n G.m < 2 ^ w⌝ *
      wadj o b wt G * Assn.list cAddr comp * Assn.tank h (filterSpace G.n G.m + r)
  post := fun (G, comp, r) args v => ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (cAddr : ℕ) (h : ℕ),
    ⌜args = [o, b, wt, cAddr, G.n, G.m, 1, h] ∧ v = (delInterSCC G fun u => comp.getD u 0).m⌝ *
      wadj o b wt G * Assn.list cAddr comp *
      wadj (h + G.m) (h + G.n + 1 + G.m) (h + G.n + 1 + 2 * G.m)
        (delInterSCC G fun u => comp.getD u 0) *
      Assn.tank (h + filterSpace G.n G.m) r

private theorem filterEdges_congr_valid {G : Graph} (hG : EdgesValid G)
    {P Q : ℕ → ℕ → ℤ → Bool}
    (h : ∀ u < G.n, ∀ v < G.n, ∀ c, P u v c = Q u v c) :
    filterEdges G P = filterEdges G Q := by
  unfold filterEdges; congr 1
  apply List.filter_congr; intro e he
  exact h e.1 (hG e he).1 e.2.1 (hG e he).2 e.2.2

theorem graphInduce_meets {w : ℕ} {p : Program} {f fillP compP : ℕ}
    (hp : p.procs[f]? = some (graphFilterVP fillP compP))
    (hfill : Meets w p fillP (fillMaskVertexPairSpec.withCost fun x _ => 60 * x.1.m + 60 * x.1.n + 30))
    (hcomp : Meets w p compP (wadjCompactSpec.withCost fun x _ => 60 * x.1.m + 65 * x.1.n + 40)) :
    Meets w p f ((graphInduceSpec w).withCost fun x _ => 130 * x.1.m + 135 * x.1.n + 120) := by
  sep_enter ⟨G, A, inA, r⟩ with hG halen hinA hfit
  have hsp : filterSpace G.n G.m + r = (G.m + (G.n + 1 + (G.m + G.m))) + r := by
    unfold filterSpace; omega
  sep_apply (congrArg (Assn.tank h) hsp)
  sep_apply Assn.tank_take h (G.m + (G.n + 1 + (G.m + G.m))) r
  sep_apply list_replicate_split h G.m (G.n + 1 + (G.m + G.m))
  sep_apply list_replicate_split (h + G.m) (G.n + 1) (G.m + G.m)
  sep_apply list_replicate_split (h + G.m + (G.n + 1)) G.m G.m
  have hwadj : wadj o b wt G = Assn.adj o b G.n (outAdj G) * Assn.list wt (wTargets G) := rfl
  sep_apply hwadj
  sep_step from (G, inA, 0)
  sep_apply hwadj.symm
  sep_step from (G, vpPred inA 0)
  have heq_G : filterEdges G (vpPred inA 0) = G.induce A := by
    rw [induce_eq_filterEdges]
    refine filterEdges_congr_valid hG fun u hu v hv _ => ?_
    simp only [vpPred, ↓reduceIte, decide_eq_decide]
    rw [hinA u hu, hinA v hv]
  rw [heq_G]
  sep_run

theorem graphDelInterSCC_meets {w : ℕ} {p : Program} {f fillP compP : ℕ}
    (hp : p.procs[f]? = some (graphFilterVP fillP compP))
    (hfill : Meets w p fillP (fillMaskVertexPairSpec.withCost fun x _ => 60 * x.1.m + 60 * x.1.n + 30))
    (hcomp : Meets w p compP (wadjCompactSpec.withCost fun x _ => 60 * x.1.m + 65 * x.1.n + 40)) :
    Meets w p f ((graphDelInterSCCSpec w).withCost fun x _ => 130 * x.1.m + 135 * x.1.n + 120) := by
  sep_enter ⟨G, comp, r⟩ with hG hclen hfit
  have hsp : filterSpace G.n G.m + r = (G.m + (G.n + 1 + (G.m + G.m))) + r := by
    unfold filterSpace; omega
  sep_apply (congrArg (Assn.tank h) hsp)
  sep_apply Assn.tank_take h (G.m + (G.n + 1 + (G.m + G.m))) r
  sep_apply list_replicate_split h G.m (G.n + 1 + (G.m + G.m))
  sep_apply list_replicate_split (h + G.m) (G.n + 1) (G.m + G.m)
  sep_apply list_replicate_split (h + G.m + (G.n + 1)) G.m G.m
  have hwadj : wadj o b wt G = Assn.adj o b G.n (outAdj G) * Assn.list wt (wTargets G) := rfl
  sep_apply hwadj
  sep_step from (G, comp, 1)
  sep_apply hwadj.symm
  sep_step from (G, vpPred comp 1)
  have heq_G : filterEdges G (vpPred comp 1) = delInterSCC G (fun u => comp.getD u 0) := by
    unfold delInterSCC
    refine filterEdges_congr_valid hG fun u _ v _ _ => ?_
    simp [vpPred]
  rw [heq_G]
  sep_run

/-- Build `nonnegEdges G` (`flag = 0`) or `negEdges G` (`flag = 1`) in `filterSpace G.n G.m`
tank cells at `h`. -/
wram_def graphFilterSign (fillP compP : ℕ) (o, b, wt, n, m, flag, h) {
  x := fillP(wt, h, m, flag)
  m2 := compP(o, b, wt, h, h + m, h + m + n + 1, h + m + n + 1 + m, n)
  return m2
}

def graphFilterSignSpec (w : ℕ) : Spec (Graph × ℕ × ℕ) where
  pre := fun (G, flag, r) args => ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (h : ℕ),
    ⌜args = [o, b, wt, G.n, G.m, flag, h] ∧ EdgesValid G ∧
      (flag = 0 ∨ flag = 1) ∧ 2 < 2 ^ w ∧ h + filterSpace G.n G.m < 2 ^ w⌝ *
      wadj o b wt G * Assn.tank h (filterSpace G.n G.m + r)
  post := fun (G, flag, r) args v => ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (h : ℕ),
    let G' := if flag = 0 then nonnegEdges G else negEdges G
    ⌜args = [o, b, wt, G.n, G.m, flag, h] ∧ v = G'.m⌝ *
      wadj o b wt G *
      wadj (h + G.m) (h + G.n + 1 + G.m) (h + G.n + 1 + 2 * G.m) G' *
      Assn.tank (h + filterSpace G.n G.m) r

theorem graphFilterSign_meets {w : ℕ} {p : Program} {f fillP compP : ℕ}
    (hp : p.procs[f]? = some (graphFilterSign fillP compP))
    (hfill : Meets w p fillP ((fillMaskSignSpec w).withCost fun x _ => 35 * x.1.m + 15))
    (hcomp : Meets w p compP (wadjCompactSpec.withCost fun x _ => 60 * x.1.m + 65 * x.1.n + 40)) :
    Meets w p f ((graphFilterSignSpec w).withCost fun x _ => 105 * x.1.m + 75 * x.1.n + 110) := by
  sep_enter ⟨G, flag, r⟩ with hG hfl hw hfit
  have hsp : filterSpace G.n G.m + r = (G.m + (G.n + 1 + (G.m + G.m))) + r := by
    unfold filterSpace; omega
  sep_apply (congrArg (Assn.tank h) hsp)
  sep_apply Assn.tank_take h (G.m + (G.n + 1 + (G.m + G.m))) r
  sep_apply list_replicate_split h G.m (G.n + 1 + (G.m + G.m))
  sep_apply list_replicate_split (h + G.m) (G.n + 1) (G.m + G.m)
  sep_apply list_replicate_split (h + G.m + (G.n + 1)) G.m G.m
  have hwadj : wadj o b wt G = Assn.adj o b G.n (outAdj G) * Assn.list wt (wTargets G) := rfl
  sep_apply hwadj
  sep_step from (G, flag)
  sep_apply hwadj.symm
  sep_step from (G, signPred flag)
  have heq_G : filterEdges G (signPred flag) = if flag = 0 then nonnegEdges G else negEdges G := by
    rcases hfl with rfl | rfl <;> rfl
  rw [heq_G]
  sep_run

/-- Build `filterWeightLe G B` in `filterSpace G.n G.m` tank cells at `h`. -/
wram_def graphFilterWeightLe (fillP compP : ℕ) (o, b, wt, n, m, encB, h) {
  x := fillP(wt, h, m, encB)
  m2 := compP(o, b, wt, h, h + m, h + m + n + 1, h + m + n + 1 + m, n)
  return m2
}

def graphFilterWeightLeSpec (w : ℕ) : Spec (Graph × ℤ × ℕ) where
  pre := fun (G, B, r) args => ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (h : ℕ),
    ⌜args = [o, b, wt, G.n, G.m, encInt B, h] ∧ EdgesValid G ∧
      2 < 2 ^ w ∧ h + filterSpace G.n G.m < 2 ^ w⌝ *
      wadj o b wt G * Assn.tank h (filterSpace G.n G.m + r)
  post := fun (G, B, r) args v => ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (h : ℕ),
    ⌜args = [o, b, wt, G.n, G.m, encInt B, h] ∧ v = (filterWeightLe G B).m⌝ *
      wadj o b wt G *
      wadj (h + G.m) (h + G.n + 1 + G.m) (h + G.n + 1 + 2 * G.m) (filterWeightLe G B) *
      Assn.tank (h + filterSpace G.n G.m) r

theorem graphFilterWeightLe_meets {w : ℕ} {p : Program} {f fillP compP : ℕ}
    (hp : p.procs[f]? = some (graphFilterWeightLe fillP compP))
    (hfill : Meets w p fillP ((fillMaskWeightLeSpec w).withCost fun x _ => 75 * x.1.m + 20))
    (hcomp : Meets w p compP (wadjCompactSpec.withCost fun x _ => 60 * x.1.m + 65 * x.1.n + 40)) :
    Meets w p f ((graphFilterWeightLeSpec w).withCost fun x _ => 145 * x.1.m + 75 * x.1.n + 120) := by
  sep_enter ⟨G, B, r⟩ with hG hw hfit
  have hsp : filterSpace G.n G.m + r = (G.m + (G.n + 1 + (G.m + G.m))) + r := by
    unfold filterSpace; omega
  sep_apply (congrArg (Assn.tank h) hsp)
  sep_apply Assn.tank_take h (G.m + (G.n + 1 + (G.m + G.m))) r
  sep_apply list_replicate_split h G.m (G.n + 1 + (G.m + G.m))
  sep_apply list_replicate_split (h + G.m) (G.n + 1) (G.m + G.m)
  sep_apply list_replicate_split (h + G.m + (G.n + 1)) G.m G.m
  have hwadj : wadj o b wt G = Assn.adj o b G.n (outAdj G) * Assn.list wt (wTargets G) := rfl
  sep_apply hwadj
  sep_step from (G, B)
  sep_apply hwadj.symm
  sep_step from (G, fun _ _ c => decide (c ≤ B))
  sep_run
  exact hm2

/-! ### Module -/

/-- The edge-filtering graph constructions module. Depends on `signedIntMod` (`zLe`). -/
def filterMod : Module String := ⟨[
  ("wadjCompactVertex", fun _ => wadjCompactVertex),
  ("wadjCompact", fun idx => wadjCompact (idx "wadjCompactVertex")),
  ("fillMaskVertexPairInner", fun _ => fillMaskVertexPairInner),
  ("fillMaskVertexPair", fun idx => fillMaskVertexPair (idx "fillMaskVertexPairInner")),
  ("fillMaskSign", fun _ => fillMaskSign),
  ("fillMaskWeightLe", fun idx => fillMaskWeightLe (idx "zLe")),
  ("graphFilterVP", fun idx => graphFilterVP (idx "fillMaskVertexPair") (idx "wadjCompact")),
  ("graphFilterSign", fun idx => graphFilterSign (idx "fillMaskSign") (idx "wadjCompact")),
  ("graphFilterWeightLe", fun idx => graphFilterWeightLe (idx "fillMaskWeightLe") (idx "wadjCompact"))
]⟩

theorem filterMod_noRand : filterMod.NoRand := by wram_no_rand

/-- Every procedure of `filterMod` meets its specification in `O(n + m + 1)` time. -/
theorem filterMod_meets {w : ℕ} {p : Program} {idx : String → ℕ} (hw : 1 < 2 ^ w)
    (hp : filterMod.Placed p idx) (hs : signedIntMod.Placed p idx) :
    MeetsO w p (idx "wadjCompact") wadjCompactSpec (fun x _ => x.1.n + x.1.m + 1) ∧
    MeetsO w p (idx "graphFilterVP") (graphInduceSpec w) (fun x _ => x.1.n + x.1.m + 1) ∧
    MeetsO w p (idx "graphFilterVP") (graphDelInterSCCSpec w) (fun x _ => x.1.n + x.1.m + 1) ∧
    MeetsO w p (idx "graphFilterSign") (graphFilterSignSpec w) (fun x _ => x.1.n + x.1.m + 1) ∧
    MeetsO w p (idx "graphFilterWeightLe") (graphFilterWeightLeSpec w)
      (fun x _ => x.1.n + x.1.m + 1) := by
  have hcv := hp.get (n := "wadjCompactVertex") (b := fun _ => wadjCompactVertex)
    (by simp [filterMod])
  have hc := hp.get (n := "wadjCompact") (b := fun idx => wadjCompact (idx "wadjCompactVertex"))
    (by simp [filterMod])
  have hfvi := hp.get (n := "fillMaskVertexPairInner") (b := fun _ => fillMaskVertexPairInner)
    (by simp [filterMod])
  have hfv := hp.get (n := "fillMaskVertexPair")
    (b := fun idx => fillMaskVertexPair (idx "fillMaskVertexPairInner")) (by simp [filterMod])
  have hfs := hp.get (n := "fillMaskSign") (b := fun _ => fillMaskSign) (by simp [filterMod])
  have hfw := hp.get (n := "fillMaskWeightLe") (b := fun idx => fillMaskWeightLe (idx "zLe"))
    (by simp [filterMod])
  have hgvp := hp.get (n := "graphFilterVP")
    (b := fun idx => graphFilterVP (idx "fillMaskVertexPair") (idx "wadjCompact"))
    (by simp [filterMod])
  have hgs := hp.get (n := "graphFilterSign")
    (b := fun idx => graphFilterSign (idx "fillMaskSign") (idx "wadjCompact"))
    (by simp [filterMod])
  have hgw := hp.get (n := "graphFilterWeightLe")
    (b := fun idx => graphFilterWeightLe (idx "fillMaskWeightLe") (idx "wadjCompact"))
    (by simp [filterMod])
  have hle := hs.get (n := "zLe") (b := fun _ => zLe) (by simp [signedIntMod])
  have hcM := wadjCompact_meets hw hc (wadjCompactVertex_meets hw hcv)
  have hfvM := fillMaskVertexPair_meets hw hfv (fillMaskVertexPairInner_meets hw hfvi)
  have hfsM : Meets w p (idx "fillMaskSign")
      ((fillMaskSignSpec w).withCost fun x _ => 35 * x.1.m + 15) :=
    fillMaskSign_meets hfs
  have hfwM : Meets w p (idx "fillMaskWeightLe")
      ((fillMaskWeightLeSpec w).withCost fun x _ => 75 * x.1.m + 20) :=
    fillMaskWeightLe_meets hfw (zLe_meets hle)
  exact ⟨
    MeetsO.of_meets hcM ⟨65, fun _ => by dsimp; wr_omega⟩,
    MeetsO.of_meets (graphInduce_meets hgvp hfvM hcM) ⟨135, fun _ => by dsimp; wr_omega⟩,
    MeetsO.of_meets (graphDelInterSCC_meets hgvp hfvM hcM) ⟨135, fun _ => by dsimp; wr_omega⟩,
    MeetsO.of_meets (graphFilterSign_meets hgs hfsM hcM) ⟨110, fun _ => by dsimp; wr_omega⟩,
    MeetsO.of_meets (graphFilterWeightLe_meets hgw hfwM hcM) ⟨145, fun _ => by dsimp; wr_omega⟩
  ⟩

end NegSSSP.Wram
