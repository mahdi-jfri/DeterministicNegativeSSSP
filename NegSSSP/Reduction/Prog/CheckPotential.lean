module

public import WordRAM.Sep.Tactic
public import WordRAM.Sep.CostSpec
public import WordRAM.Std.Adjacency
public import WordRAM.Syntax
public import WordRAM.Module
public import NegSSSP.Wram.GraphLayout
public import NegSSSP.Reduction.Scale

/-!
# Linear-time potential verification (`checkPotential`) on the word RAM

This file implements `checkPot` (with inner helper `checkPotVertex`), verifying in `O(n + m + 1)`
time whether a `(reached, dists)` array pair represents a valid finite potential on `H`:

* every vertex `v < H.n` has `reached[v] ≠ 0`, and
* every edge `(u, v, w)` of `H` satisfies `dists[v] ≤ dists[u] + w`.

When `(reached, dists)` represents `d : ℕ → Option ℤ`, `checkPot` returns `1` iff
`NegSSSP.Reduction.checkPotential H d = true`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std
open NegSSSP NegSSSP.Graph NegSSSP.Wram

namespace NegSSSP.Reduction

/-! ## Representation predicate for `ℕ → Option ℤ` -/

/-- `(reached, dists)` represents `d : ℕ → Option ℤ` on vertices `0, …, n - 1`:
`reached[v] = 0` iff `d v = none`, and when `d v = some z`, `reached[v] ≠ 0` and
`dists[v] = encInt z`. -/
def RepresentsDistOpt (n : ℕ) (d : ℕ → Option ℤ) (reached dists : List ℕ) : Prop :=
  reached.length = n ∧ dists.length = n ∧
  ∀ v < n, match d v with
    | none => reached.getD v 0 = 0
    | some z => reached.getD v 0 ≠ 0 ∧ dists.getD v 0 = encInt z

/-! ## Inner edge check: `checkPotVertex` -/

/-- Check `dists[v] ≤ dists[u] + w` for every outgoing edge of `u` in `[lo, hi)`.
Returns `1` if all hold, `0` otherwise. -/
wram_def checkPotVertex (zAddP zLeP : ℕ) (b, wt, dists, du, lo, hi) {
  ok := 1
  for k in lo .. hi {
    v := mem[b + k]
    dv := mem[dists + v]
    w0 := mem[wt + k]
    rhs := zAddP(du, w0)
    le := zLeP(dv, rhs)
    if le == 0 {
      ok := 0
    }
  }
  return ok
}

/-- Boolean test that all first `r` outgoing edges of `u` satisfy `d(v) ≤ d(u) + w`. -/
def vertexEdgesOkPrefix (H : Graph) (d : ℕ → ℤ) (u r : ℕ) : Bool :=
  ((outEdges H u).take r).all fun vw => decide (d vw.1 ≤ d u + vw.2)

/-- Boolean test that all outgoing edges of `u` satisfy `d(v) ≤ d(u) + w`. -/
def vertexEdgesOk (H : Graph) (d : ℕ → ℤ) (u : ℕ) : Bool :=
  (outEdges H u).all fun vw => decide (d vw.1 ≤ d u + vw.2)

private theorem vertexEdgesOkPrefix_zero (H : Graph) (d : ℕ → ℤ) (u : ℕ) :
    vertexEdgesOkPrefix H d u 0 = true := rfl

private theorem vertexEdgesOkPrefix_all (H : Graph) (d : ℕ → ℤ) (u : ℕ) :
    vertexEdgesOkPrefix H d u (outEdges H u).length = vertexEdgesOk H d u := by
  unfold vertexEdgesOkPrefix vertexEdgesOk; rw [List.take_length]

private theorem vertexEdgesOkPrefix_succ (H : Graph) (d : ℕ → ℤ) {u r : ℕ}
    (hr : r < (outEdges H u).length) :
    vertexEdgesOkPrefix H d u (r + 1) =
      (vertexEdgesOkPrefix H d u r &&
        decide (d ((outEdges H u).getD r (0, 0)).1 ≤
          d u + ((outEdges H u).getD r (0, 0)).2)) := by
  simp only [vertexEdgesOkPrefix, List.take_add_one, List.getElem?_eq_getElem hr,
    Option.toList_some, List.all_append, List.all_cons, List.all_nil, Bool.and_true,
    List.getD_eq_getElem _ _ hr]

def checkPotVertexSpec (w : ℕ) : Spec (Graph × (ℕ → ℤ) × List ℕ × ℕ) where
  pre := fun (H, df, dists, u) args => ⨆ (b : ℕ) (wt : ℕ) (dAddr : ℕ),
    ⌜args = [b, wt, dAddr, encInt (df u), start (outAdj H) u, start (outAdj H) (u + 1)] ∧
      EdgesValid H ∧ u < H.n ∧ dists.length = H.n ∧
      (∀ v < H.n, dists.getD v 0 = encInt (df v)) ∧
      (∀ e ∈ H.edges, encInt (df e.1 + e.2.2) < 2 ^ w) ∧ 2 < 2 ^ w⌝ *
      Assn.list b (targets H.n (outAdj H)) *
      Assn.list wt (wTargets H) *
      Assn.list dAddr dists
  post := fun (H, df, dists, u) args v => ⨆ (b : ℕ) (wt : ℕ) (dAddr : ℕ),
    ⌜args = [b, wt, dAddr, encInt (df u), start (outAdj H) u, start (outAdj H) (u + 1)] ∧
      v = if vertexEdgesOk H df u then 1 else 0⌝ *
      Assn.list b (targets H.n (outAdj H)) *
      Assn.list wt (wTargets H) *
      Assn.list dAddr dists

theorem checkPotVertex_meets {w : ℕ} {p : Program} {f zAddP zLeP : ℕ}
    (hp : p.procs[f]? = some (checkPotVertex zAddP zLeP))
    (hadd : Meets w p zAddP ((zAddSpec w).withCost fun _ _ => 35))
    (hle : Meets w p zLeP ((zLeSpec w).withCost fun _ _ => 35)) :
    Meets w p f ((checkPotVertexSpec w).withCost fun x _ => 145 * x.1.outDeg x.2.2.2 + 25) := by
  sep_enter ⟨H, df, dists, u⟩ with hH hu hdlen hdeq hfits hw
  have htlen : (targets H.n (outAdj H)).length = H.m := length_targets_outAdj hH
  have hwlen : (wTargets H).length = H.m := length_wTargets_eq hH
  have hsu1_le : start (outAdj H) (u + 1) ≤ H.m := by
    have := start_mono (outAdj H) (show u + 1 ≤ H.n by omega)
    rwa [start_outAdj_n hH] at this
  have hsu_le : start (outAdj H) u ≤ start (outAdj H) (u + 1) := start_mono (outAdj H) (by omega)
  have hdeg : start (outAdj H) (u + 1) - start (outAdj H) u = H.outDeg u := by
    rw [start_succ, length_outAdj]; omega
  sep_step
  sep_for (fun k (t : ℕ × ℕ × ℕ × ℕ × ℕ) =>
      ⟨[b, wt, dAddr, encInt (df u), start (outAdj H) u, start (outAdj H) (u + 1),
        if vertexEdgesOkPrefix H df u (k - start (outAdj H) u) then 1 else 0,
        k, t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2],
       start (outAdj H) u ≤ k ∧ k ≤ start (outAdj H) (u + 1),
       135 * (start (outAdj H) (u + 1) - k) + 5,
       [Assn.list b (targets H.n (outAdj H)),
        Assn.list wt (wTargets H),
        Assn.list dAddr dists]⟩)
    with ⟨v, dv, w0, rhs, le⟩
  · set r := k - start (outAdj H) u
    have hr : r < (outEdges H u).length := by
      rw [start_succ, length_outAdj] at hhi; rw [length_outEdges]; omega
    have hkr : start (outAdj H) u + r = k := by omega
    have hr_succ : k + 1 - start (outAdj H) u = r + 1 := by omega
    set vw := (outEdges H u).getD r (0, 0)
    have hmem_e : (u, vw.1, vw.2) ∈ H.edges := by
      rw [← mem_outEdges_iff]; simp only [vw, List.getD_eq_getElem _ _ hr]; exact List.getElem_mem hr
    have hv_lt : vw.1 < H.n := (hH _ hmem_e).2
    have hv_get : (targets H.n (outAdj H))[k]'(by omega) = vw.1 := by
      rw [← List.getD_eq_getElem _ 0 (by omega), ← hkr]; exact targets_outAdj_getD hu hr
    have hw_get : (wTargets H)[k]'(by omega) = encInt vw.2 := by
      rw [← List.getD_eq_getElem _ 0 (by omega), ← hkr]; exact wTargets_getD hu hr
    have hfit_e : encInt (df u + vw.2) < 2 ^ w := hfits _ hmem_e
    sep_step
    have hv_eq : v_1 = vw.1 := by rw [hv_1]; exact hv_get
    subst hv_eq
    sep_step
    have hdv_eq : dv_1 = encInt (df vw.1) := by
      rw [hdv_1, ← List.getD_eq_getElem _ 0 (by omega), hdeq vw.1 hv_lt]
    subst hdv_eq
    sep_step
    have hw0_eq : w0_1 = encInt vw.2 := by rw [hw0_1]; exact hw_get
    subst hw0_eq
    sep_step from (df u, vw.2)
    sep_step from (df vw.1, df u + vw.2)
    have hstep := vertexEdgesOkPrefix_succ H df hr
    sep_run
    · rw [hr_succ, hstep]
      have hnot : ¬ (df vw.1 ≤ df u + vw.2) := by
        intro hle'; rw [hle_1] at hcond; simp only [hle', ↓reduceIte] at hcond; omega
      change (0 : ℕ) = if (vertexEdgesOkPrefix H df u r && decide (df vw.1 ≤ df u + vw.2)) = true then 1 else 0
      simp only [hnot, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    · rw [hr_succ, hstep]
      have hle' : df vw.1 ≤ df u + vw.2 := by
        by_contra hnot; rw [hle_1] at hcond; simp only [hnot, ↓reduceIte] at hcond; exact hcond rfl
      change (if vertexEdgesOkPrefix H df u r = true then 1 else 0) =
        if (vertexEdgesOkPrefix H df u r && decide (df vw.1 ≤ df u + vw.2)) = true then 1 else 0
      simp only [hle', decide_true, Bool.and_true]
  · have hdone : start (outAdj H) (u + 1) - start (outAdj H) u = (outEdges H u).length := by
      rw [hdeg, length_outEdges]
    sep_run
    rw [hdone, vertexEdgesOkPrefix_all]
  · simp [vertexEdgesOkPrefix_zero]

/-! ## Outer procedure: `checkPot` -/

/-- Verify `checkPotential H d` on `(reached, dists)` in `O(n + m + 1)` steps.
Returns `1` if `checkPotential H d = true`, `0` otherwise. -/
wram_def checkPot (cpvP : ℕ) (o, b, wt, reached, dists, n) {
  for v in 0 .. n {
    r := mem[reached + v]
    if r == 0 {
      return 0
    }
  }
  ok := 1
  for u in 0 .. n {
    du := mem[dists + u]
    lo := mem[o + u]
    hi := mem[o + u + 1]
    uok := cpvP(b, wt, dists, du, lo, hi)
    if uok == 0 {
      ok := 0
    }
  }
  return ok
}

/-- Prefix check across vertices `0, …, k - 1` of `vertexEdgesOk`. -/
def allEdgesOkPrefix (H : Graph) (df : ℕ → ℤ) (k : ℕ) : Bool :=
  (List.range k).all (vertexEdgesOk H df)

private theorem allEdgesOkPrefix_succ (H : Graph) (df : ℕ → ℤ) (k : ℕ) :
    allEdgesOkPrefix H df (k + 1) = (allEdgesOkPrefix H df k && vertexEdgesOk H df k) := by
  simp [allEdgesOkPrefix, List.range_succ]

private theorem allEdgesOkPrefix_n_eq_true_iff {H : Graph} (hH : EdgesValid H) (df : ℕ → ℤ) :
    allEdgesOkPrefix H df H.n = true ↔ ∀ e ∈ H.edges, df e.2.1 ≤ df e.1 + e.2.2 := by
  simp only [allEdgesOkPrefix, vertexEdgesOk, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · intro h e he
    exact h e.1 (hH e he).1 (e.2.1, e.2.2) (mem_outEdges_iff.mpr he)
  · intro h u _ vw hvw
    exact h (u, vw.1, vw.2) (mem_outEdges_iff.mp hvw)

def checkPotSpec (w : ℕ) : Spec (Graph × (ℕ → Option ℤ) × List ℕ × List ℕ) where
  pre := fun (H, d, reached, dists) args => ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (rAddr : ℕ) (dAddr : ℕ),
    ⌜args = [o, b, wt, rAddr, dAddr, H.n] ∧ EdgesValid H ∧
      RepresentsDistOpt H.n d reached dists ∧
      (∀ e ∈ H.edges, ∀ du, d e.1 = some du → encInt (du + e.2.2) < 2 ^ w) ∧ 2 < 2 ^ w⌝ *
      wadj o b wt H * Assn.list rAddr reached * Assn.list dAddr dists
  post := fun (H, d, reached, dists) args v => ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (rAddr : ℕ) (dAddr : ℕ),
    ⌜args = [o, b, wt, rAddr, dAddr, H.n] ∧ v = if checkPotential H d then 1 else 0⌝ *
      wadj o b wt H * Assn.list rAddr reached * Assn.list dAddr dists

theorem checkPot_meets {w : ℕ} {p : Program} {f cpvP : ℕ}
    (hp : p.procs[f]? = some (checkPot cpvP))
    (hcpv : Meets w p cpvP ((checkPotVertexSpec w).withCost fun x _ => 145 * x.1.outDeg x.2.2.2 + 25)) :
    Meets w p f ((checkPotSpec w).withCost fun x _ => 150 * x.1.m + 100 * x.1.n + 45) := by
  sep_enter ⟨H, d, reached, dists⟩ with hH hrep hfits hw
  obtain ⟨hrlen, hdlen, hrepv⟩ := hrep
  have hwadj : wadj o b wt H =
      Assn.list o (offsets H.n (outAdj H)) * Assn.list b (targets H.n (outAdj H)) *
        Assn.list wt (wTargets H) := rfl
  sep_apply hwadj
  sep_for (fun v (r : ℕ) =>
      ⟨[o, b, wt, rAddr, dAddr, H.n, v, r, 0, 0, 0, 0, 0, 0],
       v ≤ H.n ∧ ∀ x < v, (d x).isSome = true,
       150 * H.m + 20 * (H.n - v) + 70 * H.n + 30,
       [Assn.list o (offsets H.n (outAdj H)),
        Assn.list b (targets H.n (outAdj H)),
        Assn.list wt (wTargets H),
        Assn.list rAddr reached,
        Assn.list dAddr dists]⟩) with r
  · sep_step
    have hr_get : reached[v]'(by omega) = reached.getD v 0 :=
      (List.getD_eq_getElem _ 0 (by omega)).symm
    have hv_rep := hrepv v hhi
    sep_step
    · -- reached[v] = 0 → d v = none → checkPotential H d = false
      rw [hr_get] at hcond
      have hnone : d v = none := by
        cases hdv : d v with
        | none => rfl
        | some z => rw [hdv] at hv_rep; exact absurd hcond hv_rep.1
      have hchk_false : checkPotential H d = false := by
        cases hc : checkPotential H d with
        | false => rfl
        | true =>
          have hall := ((checkPotential_eq_true_iff H d).mp hc).1 v hhi
          rw [hnone] at hall; simp at hall
      sep_run
      rw [hwadj]; sep_entail
    · -- reached[v] ≠ 0 → (d v).isSome = true
      rw [hr_get] at hcond
      have hsome : (d v).isSome = true := by
        cases hdv : d v with
        | none => rw [hdv] at hv_rep; exact absurd hv_rep hcond
        | some z => rfl
      sep_run
      intro x hx
      rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hlt | rfl
      · exact hinv_1 x hlt
      · exact hsome
  · -- All vertices have `(d v).isSome = true`
    let df : ℕ → ℤ := fun v => (d v).getD 0
    have hd_some : ∀ v < H.n, d v = some (df v) := by
      intro v hv
      have hs := hinv_1 v hv
      cases hdv : d v with
      | none => rw [hdv] at hs; simp at hs
      | some z => simp [df, hdv]
    have hdeq : ∀ v < H.n, dists.getD v 0 = encInt (df v) := by
      intro v hv
      have hr := hrepv v hv
      rw [hd_some v hv] at hr
      exact hr.2
    have hfits_df : ∀ e ∈ H.edges, encInt (df e.1 + e.2.2) < 2 ^ w :=
      fun e he => hfits e he (df e.1) (hd_some e.1 (hH e he).1)
    sep_step
    sep_for (fun u (t : ℕ × ℕ × ℕ × ℕ) =>
        ⟨[o, b, wt, rAddr, dAddr, H.n, H.n, r,
          if allEdgesOkPrefix H df u then 1 else 0, u, t.1, t.2.1, t.2.2.1, t.2.2.2],
         u ≤ H.n,
         150 * (H.m - start (outAdj H) u) + 60 * (H.n - u) + 8,
         [Assn.list o (offsets H.n (outAdj H)),
          Assn.list b (targets H.n (outAdj H)),
          Assn.list wt (wTargets H),
          Assn.list rAddr reached,
          Assn.list dAddr dists]⟩)
      with ⟨du, lo, hi, uok⟩
    · have hlo_get : (offsets H.n (outAdj H))[u]'(by simp; omega) = start (outAdj H) u := by
        simp [offsets]
      have hhi_get : (offsets H.n (outAdj H))[u + 1]'(by simp; omega) = start (outAdj H) (u + 1) := by
        simp [offsets]
      have hsu_succ : start (outAdj H) (u + 1) = start (outAdj H) u + H.outDeg u := by
        rw [start_succ, length_outAdj]
      have hsu1_le : start (outAdj H) (u + 1) ≤ H.m := by
        have := start_mono (outAdj H) (show u + 1 ≤ H.n by omega)
        rwa [start_outAdj_n hH] at this
      have hdu_get : dists[u]'(by omega) = encInt (df u) := by
        rw [← List.getD_eq_getElem _ 0 (by omega), hdeq u hhi]
      sep_step
      sep_step
      have hlo_eq : lo_1 = start (outAdj H) u := by rw [hlo_1]; exact hlo_get
      subst hlo_eq
      sep_step
      have hhi_eq : hi_1 = start (outAdj H) (u + 1) := by rw [hhi_1]; exact hhi_get
      subst hhi_eq
      sep_step from (H, df, dists, u)
      have hstep := allEdgesOkPrefix_succ H df u
      sep_run
      · rw [hstep]
        have hf : vertexEdgesOk H df u = false := by
          cases hv : vertexEdgesOk H df u with
          | false => rfl
          | true => rw [hv] at huok_1; simp at huok_1; omega
        simp [hf]
      · rw [hstep]
        have ht : vertexEdgesOk H df u = true := by
          cases hv : vertexEdgesOk H df u with
          | true => rfl
          | false => rw [hv] at huok_1; simp at huok_1; omega
        simp [ht]
    · have hchk_iff : checkPotential H d = allEdgesOkPrefix H df H.n := by
        cases h1 : checkPotential H d <;> cases h2 : allEdgesOkPrefix H df H.n
        · rfl
        · exfalso
          have hedges := (allEdgesOkPrefix_n_eq_true_iff hH df).mp h2
          have htrue : checkPotential H d = true := by
            rw [checkPotential_eq_true_iff]
            exact ⟨hinv_1, fun e he => ⟨df e.1, df e.2.1, hd_some e.1 (hH e he).1,
              hd_some e.2.1 (hH e he).2, hedges e he⟩⟩
          rw [htrue] at h1; cases h1
        · exfalso
          obtain ⟨_, hedges⟩ := (checkPotential_eq_true_iff H d).mp h1
          have hall : allEdgesOkPrefix H df H.n = true := by
            rw [allEdgesOkPrefix_n_eq_true_iff hH df]
            intro e he
            obtain ⟨du, dv, hdu, hdv, hle⟩ := hedges e he
            rw [hd_some e.1 (hH e he).1] at hdu
            rw [hd_some e.2.1 (hH e he).2] at hdv
            have := Option.some.inj hdu; have := Option.some.inj hdv
            subst_vars; exact hle
          rw [hall] at h2; cases h2
        · rfl
      sep_run
      rw [hwadj]; sep_entail
      rw [start_outAdj_n hH]; omega

/-! ## Module -/

/-- The potential-verification module. Depends on `signedIntMod` (`zAdd`, `zLe`). -/
def checkPotMod : Module String := ⟨[
  ("checkPotVertex", fun idx => checkPotVertex (idx "zAdd") (idx "zLe")),
  ("checkPot", fun idx => checkPot (idx "checkPotVertex"))
]⟩

theorem checkPotMod_noRand : checkPotMod.NoRand := by wram_no_rand

end NegSSSP.Reduction
