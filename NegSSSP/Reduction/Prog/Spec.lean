module

public import WordRAM.Sep.CostSpec
public import NegSSSP.Spec.Programs
public import NegSSSP.Reduction.Main

import NegSSSP.Graph.Path
import NegSSSP.Graph.Dist
import NegSSSP.Graph.NegCycle
import NegSSSP.Graph.Potential
import NegSSSP.Graph.Restricted
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Program specification bridge and per-call reduction lemmas

This file bridges the mathematical model of Lemma 5.2 in `NegSSSP/Reduction/` (which takes
total black-box functions `rs`, `dij`, `fc`) to the word-RAM program layer (where each call to a
verified procedure returns some output satisfying `NegSSSP.Spec.restrictedSSSPSpec` or
`NegSSSP.Spec.nonnegSSSPSpec` at that call's input).

## Main definitions and lemmas

* `PolySpaceBounded space S E`: polynomial space bound `∀ n m, space n m ≤ S * (n + m + 2) ^ E`
  on the restricted SSSP solver's free-memory footprint.
* `scaleCall_isPreRestricted`: `trimHeavyEdges (buildScaleGraph G W)` always satisfies
  `NegSSSP.Spec.IsPreRestricted`.
* `checkedScale_of_par_some` / `checkedScale_of_par_none`: per-call soundness and completeness
  of `checkedScale` for a single `par : ℕ → ℕ`.
* `scalingPotential_noNegCycle_of_ge3` / `scalingPotential_spt_of_ge3`: per-call correctness
  of `scalingPotential` and `scalingPosGraph` without needing a global `rs`.
* `findNegCycle_claim1`, `findNegCycle_claim2`, `findNegCycle_claim3`: per-call correctness of
  `findNegCycle` from `IsThreshold G₀ Mstar`, exact distances `φ` on `G₁`, and any simple cycle
  of `G₂`.
-/

@[expose] public section

open WordRAM WordRAM.Sep
open NegSSSP NegSSSP.Graph NegSSSP.Wram NegSSSP.Spec

namespace NegSSSP.Reduction

/-! ## Polynomial space bound and `IsPreRestricted` helpers -/

/-- Polynomial upper bound on the free-memory space of a restricted SSSP solver. -/
def PolySpaceBounded (space : ℕ → ℕ → ℕ) (S E : ℕ) : Prop :=
  ∀ n m, space n m ≤ S * (n + m + 2) ^ E

theorem isRestricted_iff_isPreRestricted (H : Graph) (s : ℕ) :
    H.IsRestricted s ↔
      IsPreRestricted H s ∧ (∀ c, H.IsCycle c → (c.length : ℤ) ≤ H.cycleWeight c) := by
  unfold Graph.IsRestricted IsPreRestricted
  tauto

theorem isPreRestricted_of_isRestricted {H : Graph} {s : ℕ} (h : H.IsRestricted s) :
    IsPreRestricted H s :=
  (isRestricted_iff_isPreRestricted H s).mp h |>.1

/-! ## Per-call properties of `scaleCall`, `checkedScale`, `scalingPotential`, `findNegCycle` -/

/-- `trimHeavyEdges (buildScaleGraph G W)` is always valid and `IsPreRestricted` at source `G.n`,
even when `G` contains a negative cycle. -/
theorem scaleCall_isPreRestricted {G : Graph} (hG : G.IsValid) {W : ℕ} (hW : 0 < W)
    (hw : ∀ e ∈ G.edges, -(3 * (W : ℤ)) < e.2.2) :
    let H := trimHeavyEdges (buildScaleGraph G W)
    H.IsValid ∧ IsPreRestricted H G.n ∧ H.n = G.n + 1 ∧ H.m ≤ G.m + G.n ∧
      H.maxWeight ≤ H.n := by
  have hspec := scaleCall_spec hG hW hw
  dsimp only [scaleCall] at hspec
  refine ⟨hspec.1, ⟨hspec.2.2.2.2.2, hspec.2.2.2.2.1, ?_⟩, hspec.2.1, hspec.2.2.1, ?_⟩
  · intro v hv hne
    have hv' : v < G.n := by rw [hspec.2.1] at hv; omega
    have hedge : (G.n, v, (0 : ℤ)) ∈ (buildScaleGraph G W).edges :=
      addSource_source_edge (scaleEdgeWeights G W) hv'
    exact List.mem_filter.mpr ⟨hedge, by simp⟩
  · refine Graph.maxWeight_le fun e he => ?_
    have hb := hspec.2.2.2.2.2 e he
    have hn_pos : 1 ≤ (trimHeavyEdges (buildScaleGraph G W)).n := by rw [hspec.2.1]; omega
    omega

/-- Example showing that `trimHeavyEdges (buildScaleGraph G₀ W)` can satisfy `IsPreRestricted`
without satisfying `IsRestricted`: on the 1-vertex negative-loop graph `G = ⟨1, [(0, 0, -1)]⟩`,
`H_trim = trimHeavyEdges (buildScaleGraph (scaleWeights G 4) 2)` is valid and `IsPreRestricted 1`,
but contains the negative self-loop `(0, 0, -1)` and therefore fails `IsRestricted 1`. -/
theorem negLoop_scaleCall_not_isRestricted :
    let G : Graph := ⟨1, [(0, 0, -1)]⟩
    let G₀ := scaleWeights G 4
    let H := trimHeavyEdges (buildScaleGraph G₀ 2)
    G.IsValid ∧ H.IsValid ∧ IsPreRestricted H 1 ∧ ¬ H.IsRestricted 1 := by
  intro G G₀ H
  have hG : G.IsValid := by unfold Graph.IsValid G; decide
  have hG₀ : G₀.IsValid := scaleWeights_isValid hG 4
  have hlow : ∀ e ∈ G₀.edges, -(3 * ((2 : ℕ) : ℤ)) < e.2.2 := by
    intro e he
    simp [G₀, G, scaleWeights] at he
    rcases he with rfl
    decide
  have hpre := scaleCall_isPreRestricted hG₀ (by omega : 0 < 2) hlow
  refine ⟨hG, hpre.1, hpre.2.1, fun hrest => ?_⟩
  have hloop : (0, 0, (-1 : ℤ)) ∈ H.edges := by
    simp [H, trimHeavyEdges, filterEdgesLe, buildScaleGraph, addSource, scaleEdgeWeights,
      G₀, G, scaleWeights, ceilDiv]
  have hcyc : H.IsCycle [0] := by
    refine ⟨by simp, by simp, ?_, ?_⟩
    · intro v hv; simp at hv; subst hv; rw [hpre.2.2.1]; omega
    · simp only [List.take, List.cons_append, List.nil_append, List.isChain_pair]
      exact ⟨-1, hloop⟩
  have hcw : H.cycleWeight [0] = -1 := by
    rw [Graph.cycleWeight, show [0] ++ [0].take 1 = [0, 0] from rfl, Graph.weight_pair]
    exact hpre.1.wt_eq_of_mem hloop
  have hge := hrest.2.1 [0] hcyc
  simp only [List.length_singleton, Nat.cast_one] at hge
  omega

/-- Per-call success of `checkedScale`: holds unconditionally for ANY parent function `par`. -/
theorem checkedScale_of_par_some {G : Graph} (hG : G.IsValid) {W : ℕ} (hW : 0 < W)
    (hw : ∀ e ∈ G.edges, -(3 * (W : ℤ)) < e.2.2) (par : ℕ → ℕ)
    (hchk : checkPotential (buildScaleGraph G W)
      (treeDist (trimHeavyEdges (buildScaleGraph G W)) G.n par) = true) :
    let φ : ℕ → ℤ := fun v =>
      (W : ℤ) * (treeDist (trimHeavyEdges (buildScaleGraph G W)) G.n par v).getD 0
    (∀ e ∈ (G.adjust φ).edges, -(2 * (W : ℤ)) < e.2.2) ∧
    (∀ v < G.n, -((G.n * W : ℕ) : ℤ) ≤ φ v ∧ φ v ≤ 0) := by
  have hres : checkedScale (fun _ _ => par) G W =
      some (fun v => (W : ℤ) * (treeDist (trimHeavyEdges (buildScaleGraph G W)) G.n par v).getD 0) := by
    unfold checkedScale
    simp [hchk]
  exact checkedScale_some hG hW hw hres

/-- Per-call failure of `checkedScale`: if `par` is an SPT whenever `H_trim` is restricted,
and `checkPotential` returns `false`, then `G` contains a negative cycle. -/
theorem checkedScale_of_par_none {G : Graph} (hG : G.IsValid) {W : ℕ} (hW : 0 < W)
    (hw : ∀ e ∈ G.edges, -(3 * (W : ℤ)) < e.2.2) (par : ℕ → ℕ)
    (hpar : (trimHeavyEdges (buildScaleGraph G W)).IsRestricted G.n →
      (trimHeavyEdges (buildScaleGraph G W)).IsSPT G.n par)
    (hchk : checkPotential (buildScaleGraph G W)
      (treeDist (trimHeavyEdges (buildScaleGraph G W)) G.n par) = false) :
    HasNegCycle G := by
  classical
  obtain ⟨rs₀, hrs₀⟩ := exists_restrictedSolver
  set H_trim := trimHeavyEdges (buildScaleGraph G W)
  let rs : Graph → ℕ → (ℕ → ℕ) := fun H s => if H = H_trim ∧ s = G.n then par else rs₀ H s
  have hrs : IsRestrictedSolver rs := by
    intro H s hH hR
    dsimp only [rs]
    split_ifs with heq
    · rcases heq with ⟨rfl, rfl⟩
      exact hpar hR
    · exact hrs₀ H s hH hR
  have hres : checkedScale rs G W = none := by
    unfold checkedScale
    have heq : rs H_trim G.n = par := by simp [rs]
    change (if checkPotential (buildScaleGraph G W) (treeDist H_trim G.n (rs H_trim G.n)) then _ else none) = none
    rw [heq, hchk]
    rfl
  exact checkedScale_none_hasNegCycle hrs hG hW hw hres

/-- Per-call termination of `scalingPotential`: if `(scaleWeights G (4 * G.n)).adjust Φ` has
all edge weights `≥ -3`, then `G` has no negative cycle. -/
theorem scalingPotential_noNegCycle_of_ge3 {G : Graph} (hG : G.IsValid) {Φ : ℕ → ℤ}
    (hge3 : ∀ e ∈ ((scaleWeights G (4 * G.n)).adjust Φ).edges, (-3 : ℤ) ≤ e.2.2) :
    ¬ HasNegCycle G := by
  intro hneg
  obtain ⟨c, hc⟩ := (hasNegCycle_iff_exists_isNegCycle G).mp hneg
  obtain ⟨hcyc, hnd, hcw⟩ := Graph.isNegCycle_iff.mp hc
  have hclen_pos : 1 ≤ c.length := by
    cases c with | nil => exact absurd rfl hcyc.1 | cons _ _ => simp
  have hclen_le : c.length ≤ G.n := by
    obtain ⟨v, _, hp⟩ := Graph.isCycle_iff.mp hcyc
    have hsub : c.toFinset ⊆ Finset.range G.n := by
      intro x hx
      rw [List.mem_toFinset] at hx
      exact Finset.mem_range.mpr (hp.2.1 x (List.mem_append_left [v] hx))
    calc c.length = c.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
      _ ≤ (Finset.range G.n).card := Finset.card_le_card hsub
      _ = G.n := Finset.card_range G.n
  set G₀ := scaleWeights G (4 * G.n)
  have hcyc_G₀ : G₀.IsCycle c := (scaleWeights_isCycle_iff G (4 * G.n) c).mpr hcyc
  have hcyc_adj : (G₀.adjust Φ).IsCycle c := (Graph.isCycle_adjust Φ).mpr hcyc_G₀
  have hcw_adj : (G₀.adjust Φ).cycleWeight c = ((4 * G.n : ℕ) : ℤ) * G.cycleWeight c := by
    rw [Graph.cycleWeight_adjust Φ hcyc_G₀, cycleWeight_scaleWeights hG (4 * G.n) hcyc]
  have hcw_ge := cycleWeight_ge_of_edges_ge hge3 hcyc_adj
  rw [hcw_adj] at hcw_ge
  push_cast at hcw_ge
  nlinarith

/-- Per-call SPT theorem of `scalingPotential` ([BCF23, `thm:sssp-correctness`]):
if `(scaleWeights G (4 * G.n)).adjust Φ` has all edge weights `≥ -3`, then any shortest-path
tree of `scalingPosGraph G Φ` from `s` is also a shortest-path tree of `G` from `s`. -/
theorem scalingPotential_spt_of_ge3 {G : Graph} (hG : G.IsValid) {Φ : ℕ → ℤ}
    (hge3 : ∀ e ∈ ((scaleWeights G (4 * G.n)).adjust Φ).edges, (-3 : ℤ) ≤ e.2.2)
    {s : ℕ} {par : ℕ → ℕ} (hspt : (scalingPosGraph G Φ).IsSPT s par) :
    G.IsSPT s par := by
  have hno : ¬ HasNegCycle G := scalingPotential_noNegCycle_of_ge3 hG hge3
  set G₀ := scaleWeights G (4 * G.n)
  set G_L := G₀.adjust Φ
  intro v hr
  have hr_star : (scalingPosGraph G Φ).Reaches s v := by
    rcases hr with ⟨p, hp⟩
    refine ⟨p, ?_⟩
    unfold scalingPosGraph
    rwa [Graph.isPathFromTo_posPart, Graph.isPathFromTo_adjust, scaleWeights_isPathFromTo_iff]
  obtain ⟨p, hp_star, hp_nd, hp_dist, hp_par⟩ := hspt v hr_star
  have hp_GL : G_L.IsPathFromTo s v p := Graph.isPathFromTo_posPart.mp hp_star
  have hp_G₀ : G₀.IsPathFromTo s v p := (Graph.isPathFromTo_adjust Φ).mp hp_GL
  have hp_G : G.IsPathFromTo s v p := (scaleWeights_isPathFromTo_iff G (4 * G.n) s v p).mp hp_G₀
  refine ⟨p, hp_G, hp_nd, ?_, hp_par⟩
  have hno_simp : ∀ c, ¬ G.IsNegCycle c := fun c hc =>
    hno ((hasNegCycle_iff_exists_isNegCycle G).mpr ⟨c, hc⟩)
  obtain ⟨q, hq_G, hq_nd, hq_dist⟩ := Graph.exists_simple_shortest_of_no_negCycle hno_simp hr
  have hq_len : q.length ≤ G.n := hq_G.1.length_le_of_nodup hq_nd
  have hn_pos : 1 ≤ G.n := by
    have : 1 ≤ q.length := by cases q with | nil => exact absurd rfl hq_G.1.1 | cons _ _ => simp
    omega
  have hq_G₀ : G₀.IsPathFromTo s v q := (scaleWeights_isPathFromTo_iff G (4 * G.n) s v q).mpr hq_G
  have hq_GL : G_L.IsPathFromTo s v q := (Graph.isPathFromTo_adjust Φ).mpr hq_G₀
  have hq_star : (scalingPosGraph G Φ).IsPathFromTo s v q := Graph.isPathFromTo_posPart.mpr hq_GL
  have hp_le_q_star : G_L.posPart.weight p ≤ G_L.posPart.weight q := by
    have h1 := Graph.dist_le_weight hq_star
    rw [← hp_dist, EReal.coe_le_coe_iff] at h1
    exact_mod_cast h1
  have hp_GL_le : G_L.weight p ≤ G_L.posPart.weight p := Graph.weight_le_posPart G_L p
  have hq_star_le : G_L.posPart.weight q ≤ G_L.weight q + ((q.length - 1 : ℕ) : ℤ) * 3 :=
    posPart_weight_le (by omega) (fun e he => by have := hge3 e he; omega) hq_GL.1
  have hp_GL_eq : G_L.weight p = ((4 * G.n : ℕ) : ℤ) * G.weight p + Φ s - Φ v := by
    rw [Graph.weight_adjust Φ hp_G₀, weight_scaleWeights hG (4 * G.n) hp_G.1]
  have hq_GL_eq : G_L.weight q = ((4 * G.n : ℕ) : ℤ) * G.weight q + Φ s - Φ v := by
    rw [Graph.weight_adjust Φ hq_G₀, weight_scaleWeights hG (4 * G.n) hq_G.1]
  have hp_le_q : G.weight p ≤ G.weight q := by
    by_contra hgt
    have h1 : ((4 * G.n : ℕ) : ℤ) * (G.weight p - G.weight q) ≤ ((q.length - 1 : ℕ) : ℤ) * 3 := by
      linarith
    have h2 : ((q.length - 1 : ℕ) : ℤ) ≤ (G.n : ℤ) - 1 := by omega
    push_cast at h1
    nlinarith
  have hq_le_p : G.weight q ≤ G.weight p := by
    have h1 := Graph.dist_le_weight hp_G
    rw [← hq_dist, EReal.coe_le_coe_iff] at h1
    exact_mod_cast h1
  have heq : G.weight p = G.weight q := by omega
  rw [heq, hq_dist]

/-! ## Per-call correctness of `findNegCycle` (Claims 1–3) -/

/-- Per-call version of `findNegCycle` correctness ([BCF23, `lem:reduction-to-threshold`]):
given valid `G` with a negative cycle, `Mstar` satisfying `IsThreshold G₀ Mstar` for
`G₀ = scaleWeights G (G.n ^ 3 + 1)`, and `φ` giving the exact distances from `G.n` in
`G₁ = addSource (shiftWeights G₀ Mstar)`, the filtered graph `G₂ = filterEdgesLe (G_sh.adjust φ) G.n`
contains a cycle, and EVERY simple cycle of `G₂` is a simple negative cycle of `G`. -/
theorem findNegCycle_perCall {G : Graph} (hG : G.IsValid) (hneg : HasNegCycle G)
    {Mstar : ℕ} (hth : IsThreshold (scaleWeights G (G.n ^ 3 + 1)) Mstar)
    {φ : ℕ → ℤ}
    (hφ : ∀ v < (addSource (shiftWeights (scaleWeights G (G.n ^ 3 + 1)) (Mstar : ℤ))).n,
      (addSource (shiftWeights (scaleWeights G (G.n ^ 3 + 1)) (Mstar : ℤ))).dist G.n v =
        ((φ v : ℝ) : EReal)) :
    let G₀ := scaleWeights G (G.n ^ 3 + 1)
    let G_sh := shiftWeights G₀ (Mstar : ℤ)
    let G_adj := G_sh.adjust φ
    let G₂ := filterEdgesLe G_adj (G.n : ℤ)
    (∃ c₀, G₂.IsCycle c₀) ∧
    (∀ c, G₂.IsCycle c → c.Nodup → G.IsNegCycle c) ∧
    (∀ v < G.n, -((G.n * G_sh.maxWeight : ℕ) : ℤ) ≤ φ v ∧ φ v ≤ 0) := by
  set G₀ := scaleWeights G (G.n ^ 3 + 1)
  have hG₀_val : G₀.IsValid := scaleWeights_isValid hG _
  set G_sh := shiftWeights G₀ (Mstar : ℤ)
  have hGsh_val : G_sh.IsValid := shiftWeights_isValid hG₀_val (Mstar : ℤ)
  have hGsh_no : ¬ HasNegCycle G_sh := hth.1
  set G₁ := addSource G_sh
  have hG₁_val : G₁.IsValid := addSource_isValid hGsh_val
  have hG₁_no : ¬ HasNegCycle G₁ := fun h => hGsh_no ((hasNegCycle_addSource_iff hGsh_val).mp h)
  -- Claim 1: `1 ≤ G.n` and `G.n ^ 2 < Mstar`
  have hclaim1 : 1 ≤ G.n ∧ G.n ^ 2 < Mstar := by
    obtain ⟨c, hc⟩ := (hasNegCycle_iff_exists_isNegCycle G).mp hneg
    obtain ⟨hcyc, hnd, hcw⟩ := Graph.isNegCycle_iff.mp hc
    have hclen_pos : 1 ≤ c.length := by
      cases c with | nil => exact absurd rfl hcyc.1 | cons _ _ => simp
    have hclen_le : c.length ≤ G.n := hcyc.length_le_of_nodup hnd
    have hcyc_G₀ : G₀.IsCycle c := (scaleWeights_isCycle_iff G _ c).mpr hcyc
    have hcyc_Gsh : G_sh.IsCycle c := (shiftWeights_isCycle_iff G₀ (Mstar : ℤ) c).mpr hcyc_G₀
    have hge0 : 0 ≤ G_sh.cycleWeight c := by
      by_contra hlt; exact hGsh_no ⟨c, hcyc_Gsh, by omega⟩
    rw [cycleWeight_shiftWeights hG₀_val (Mstar : ℤ) hcyc_G₀,
      cycleWeight_scaleWeights hG (G.n ^ 3 + 1) hcyc] at hge0
    have hcw_le : G.cycleWeight c ≤ -1 := by omega
    have h1 : ((G.n ^ 3 + 1 : ℕ) : ℤ) ≤ (c.length : ℤ) * (Mstar : ℤ) := by
      have : ((G.n ^ 3 + 1 : ℕ) : ℤ) * G.cycleWeight c ≤ -((G.n ^ 3 + 1 : ℕ) : ℤ) := by nlinarith
      linarith
    have h2 : (c.length : ℤ) * (Mstar : ℤ) ≤ (G.n : ℤ) * (Mstar : ℤ) := by
      have : (c.length : ℤ) ≤ (G.n : ℤ) := by exact_mod_cast hclen_le
      nlinarith
    have h3 : (G.n : ℤ) ^ 3 < (G.n : ℤ) * (Mstar : ℤ) := by push_cast at h1; linarith
    have hn_pos : 1 ≤ G.n := by omega
    have hlt_int : (G.n : ℤ) ^ 2 < (Mstar : ℤ) := by
      by_contra hle
      have : (G.n : ℤ) * (Mstar : ℤ) ≤ (G.n : ℤ) * (G.n : ℤ) ^ 2 := by nlinarith
      nlinarith
    exact ⟨hn_pos, by exact_mod_cast hlt_int⟩
  have hn_lt_Mstar : G.n < Mstar := by
    have : G.n ≤ G.n ^ 2 := by nlinarith [hclaim1.1]
    omega
  set G_adj := G_sh.adjust φ
  have hGadj_val : G_adj.IsValid := hGsh_val.adjust φ
  have hGadj_nn : G_adj.IsNonneg := by
    intro e he
    rcases List.mem_map.mp he with ⟨⟨u, v, w⟩, hmem, rfl⟩
    dsimp only
    have hu_lt : u < G₁.n := by
      have := (hGsh_val.1 _ hmem).1; simp only [G₁, addSource] at *; omega
    have hv_lt : v < G₁.n := by
      have := (hGsh_val.1 _ hmem).2; simp only [G₁, addSource] at *; omega
    have hadj₁ : G₁.Adj u v := ⟨w, List.mem_append_left _ hmem⟩
    have htri := dist_triangle_int hG₁_val (hφ u hu_lt) (hφ v hv_lt) hadj₁
    have hwt₁ : G₁.wt u v = w := hG₁_val.wt_eq_of_mem (List.mem_append_left _ hmem)
    omega
  set G₂ := filterEdgesLe G_adj (G.n : ℤ)
  refine ⟨?_, ?_, ?_⟩
  · -- Claim 2: `G₂` has a cycle
    have hneg_prev : HasNegCycle (shiftWeights G₀ ((Mstar - 1 : ℕ) : ℤ)) :=
      hth.2 (Mstar - 1) (by omega)
    obtain ⟨c₀, hc₀⟩ := (hasNegCycle_iff_exists_isNegCycle _).mp hneg_prev
    obtain ⟨hc₀_cyc, hc₀_nd, hc₀_neg⟩ := Graph.isNegCycle_iff.mp hc₀
    have hc₀_G₀ : G₀.IsCycle c₀ := (shiftWeights_isCycle_iff G₀ _ c₀).mp hc₀_cyc
    have hc₀_len : c₀.length ≤ G.n := hc₀_G₀.length_le_of_nodup hc₀_nd
    rw [cycleWeight_shiftWeights hG₀_val _ hc₀_G₀] at hc₀_neg
    have hc₀_Gsh : G_sh.IsCycle c₀ := (shiftWeights_isCycle_iff G₀ (Mstar : ℤ) c₀).mpr hc₀_G₀
    have hc₀_Gadj : G_adj.IsCycle c₀ := (Graph.isCycle_adjust φ).mpr hc₀_Gsh
    have hc₀_wt_le : G_adj.cycleWeight c₀ ≤ (G.n : ℤ) := by
      rw [Graph.cycleWeight_adjust φ hc₀_Gsh, cycleWeight_shiftWeights hG₀_val (Mstar : ℤ) hc₀_G₀]
      have hM : ((Mstar - 1 : ℕ) : ℤ) + 1 = (Mstar : ℤ) := by omega
      have : (c₀.length : ℤ) * (Mstar : ℤ) =
          (c₀.length : ℤ) * ((Mstar - 1 : ℕ) : ℤ) + (c₀.length : ℤ) := by rw [← hM]; ring
      omega
    obtain ⟨v, hv, hp_adj⟩ := Graph.isCycle_iff.mp hc₀_Gadj
    rw [Graph.cycleWeight_eq hv] at hc₀_wt_le
    have hp_G₂ : G₂.IsPath (c₀ ++ [v]) :=
      filterEdgesLe_isPath_of_le hp_adj fun e he =>
        le_trans (Graph.wt_le_weight_of_isNonneg hGadj_nn he) hc₀_wt_le
    exact ⟨c₀, Graph.isCycle_iff.mpr ⟨v, hv, hp_G₂⟩⟩
  · -- Claim 3: any simple cycle of `G₂` is a simple negative cycle of `G`
    intro c hc_G₂ hc_nd
    have hc_Gadj : G_adj.IsCycle c := filterEdgesLe_isCycle_imp hc_G₂
    have hc_Gsh : G_sh.IsCycle c := (Graph.isCycle_adjust φ).mp hc_Gadj
    have hc_G₀ : G₀.IsCycle c := (shiftWeights_isCycle_iff G₀ (Mstar : ℤ) c).mp hc_Gsh
    have hc_G : G.IsCycle c := (scaleWeights_isCycle_iff G _ c).mp hc_G₀
    have hc_len_pos : 1 ≤ c.length := by
      cases hceq : c with | nil => exact absurd hceq hc_G.1 | cons _ _ => simp
    have hcw_le : G₂.cycleWeight c ≤ (c.length : ℤ) * (G.n : ℤ) :=
      cycleWeight_le_of_edges_le (fun e he => by simpa [G₂, filterEdgesLe] using (List.mem_filter.mp he).2) hc_G₂
    have hcw_eq : G₂.cycleWeight c =
        ((G.n ^ 3 + 1 : ℕ) : ℤ) * G.cycleWeight c + (c.length : ℤ) * (Mstar : ℤ) := by
      rw [cycleWeight_filterEdgesLe hGadj_val hc_G₂, Graph.cycleWeight_adjust φ hc_Gsh,
        cycleWeight_shiftWeights hG₀_val (Mstar : ℤ) hc_G₀,
        cycleWeight_scaleWeights hG (G.n ^ 3 + 1) hc_G]
    rw [hcw_eq] at hcw_le
    have hneg_G : G.cycleWeight c < 0 := by
      have h1 : (c.length : ℤ) * (G.n : ℤ) < (c.length : ℤ) * (Mstar : ℤ) := by
        have hlt : (G.n : ℤ) < (Mstar : ℤ) := by exact_mod_cast hn_lt_Mstar
        have hpos : (0 : ℤ) < (c.length : ℤ) := by exact_mod_cast hc_len_pos
        nlinarith
      have h2 : ((G.n ^ 3 + 1 : ℕ) : ℤ) * G.cycleWeight c < 0 := by linarith
      have hpos : (0 : ℤ) < ((G.n ^ 3 + 1 : ℕ) : ℤ) := by positivity
      nlinarith
    exact Graph.isNegCycle_iff.mpr ⟨hc_G, hc_nd, hneg_G⟩
  · -- Bounds on `φ v` for `v < G.n`
    intro v hv
    have hv₁ : v < G₁.n := by simp [G₁, addSource, G_sh, shiftWeights, G₀, scaleWeights]; omega
    have hr : G₁.Reaches G.n v := addSource_reaches_all hGsh_val hv₁
    obtain ⟨p, hp, hnd, hdist⟩ := Graph.exists_simple_shortest_of_no_negCycle
      (fun c hc => hG₁_no ((hasNegCycle_iff_exists_isNegCycle G₁).mpr ⟨c, hc⟩)) hr
    have hφ_eq : φ v = G₁.weight p := by
      rw [hφ v hv₁] at hdist
      exact_mod_cast hdist.symm
    have hφ_le0 : φ v ≤ 0 := by
      have hedge : (G.n, v, (0 : ℤ)) ∈ G₁.edges := addSource_source_edge G_sh hv
      have hp2 := hG₁_val.isPathFromTo_pair ⟨0, hedge⟩
      have h1 := Graph.dist_le_weight hp2
      have hw2 : G₁.weight [G.n, v] = 0 := by
        rw [Graph.weight_pair, hG₁_val.wt_eq_of_mem hedge]
      rw [hw2, hφ v hv₁] at h1
      exact_mod_cast h1
    have hplen : p.length ≤ G.n + 1 := hp.1.length_le_of_nodup hnd
    have hG₁_max : G₁.maxWeight = G_sh.maxWeight := addSource_maxWeight G_sh
    have hge := weight_ge_of_edges_ge (B := -(G_sh.maxWeight : ℤ))
      (fun e he => by have := (abs_le_maxWeight he).1; omega) hp.1
    have hstep : p.length - 1 ≤ G.n := by omega
    have hmul_le : (p.length - 1) * G_sh.maxWeight ≤ G.n * G_sh.maxWeight :=
      Nat.mul_le_mul_right G_sh.maxWeight hstep
    have hneg_le : -((G.n * G_sh.maxWeight : ℕ) : ℤ) ≤
        ((p.length - 1 : ℕ) : ℤ) * -(G_sh.maxWeight : ℤ) := by
      have h1 : ((p.length - 1 : ℕ) : ℤ) * -(G_sh.maxWeight : ℤ) =
          -(((p.length - 1) * G_sh.maxWeight : ℕ) : ℤ) := by push_cast; ring
      rw [h1]
      exact_mod_cast (Int.neg_le_neg (Int.ofNat_le.mpr hmul_le))
    have hlo : -((G.n * G_sh.maxWeight : ℕ) : ℤ) ≤ φ v := by omega
    exact ⟨hlo, hφ_le0⟩

end NegSSSP.Reduction
