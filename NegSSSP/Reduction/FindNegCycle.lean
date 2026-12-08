module

public import NegSSSP.Reduction.Threshold

import NegSSSP.Graph.Path
import NegSSSP.Graph.Dist
import NegSSSP.Graph.NegCycle
import NegSSSP.Graph.Potential
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deterministic negative-cycle finding ([BCF23, Section 5.1, `alg:find-negative-cycle`])

This file formalizes `FindNegCycle` ([BCF23, `alg:find-negative-cycle`,
`lem:reduction-to-threshold`]) using our deterministic `slowThreshold` and `scalingSSSP`,
together with `simplifyCycle` to return a simple negative cycle (`Graph.IsNegCycle`).

Note on [BCF23]'s proof of `lem:reduction-to-threshold` (Claim 2):
[BCF23] claims that a simple cycle `C` of *minimum weight* in `G` survives in `G_2`, asserting
`w_0(C) + (M* - 1)|C| < 0` from the minimality of `M*`. That holds for a cycle of minimum
*mean* weight (equivalently, any simple negative cycle of `G_0^{+(M* - 1)}`), not necessarily
a cycle of minimum total weight. Here we prove Claim 2 directly by taking a simple negative
cycle of `G_0^{+(M* - 1)}`, which exists by `IsThreshold G_0 M*` and `M* ≥ 1`.
-/

@[expose] public section

namespace NegSSSP.Reduction

open NegSSSP
open NegSSSP.Graph

/-- Deterministic negative-cycle finder ([BCF23, `alg:find-negative-cycle`], deterministic):
given `G` containing a negative cycle, returns `(c, calls, maxW, G1_pos, G2)` where `c` is a
simple negative cycle of `G`, `calls` is the exact list of `(H, s_H)` arguments passed to `rs`,
`maxW` bounds edge weights across all intermediate graphs, and `G2` is the graph passed to
`findCycle`. -/
def findNegCycle (rs : Graph → ℕ → (ℕ → ℕ)) (dij : Graph → ℕ → (ℕ → ℕ))
    (findCycle : Graph → Option (List ℕ)) (G : Graph) :
    List ℕ × List (Graph × ℕ) × ℕ :=
  let G₀ := scaleWeights G (G.n ^ 3 + 1)
  let (Mstar, calls_th, maxW_th) := slowThreshold rs G₀
  let G_sh := shiftWeights G₀ (Mstar : ℤ)
  let G₁ := addSource G_sh
  let (d_opt, calls_sp, maxW_sp) := scalingSSSP rs dij G₁ G.n
  let φ : ℕ → ℤ := match d_opt with
    | some d => fun v => (d v).getD 0
    | none => fun _ => 0
  let G_adj := G_sh.adjust φ
  let G₂ := filterEdgesLe G_adj (G.n : ℤ)
  let cyc := match findCycle G₂ with
    | some c => simplifyCycle c
    | none => []
  (cyc, calls_th ++ calls_sp, max maxW_th (max maxW_sp (max G₁.maxWeight G_adj.maxWeight)))

/-- The auxiliary graph `G₂` constructed inside `findNegCycle` and passed to `findCycle`. -/
def findNegCycleGraph2 (rs : Graph → ℕ → (ℕ → ℕ)) (dij : Graph → ℕ → (ℕ → ℕ)) (G : Graph) :
    Graph :=
  let G₀ := scaleWeights G (G.n ^ 3 + 1)
  let Mstar := (slowThreshold rs G₀).1
  let G_sh := shiftWeights G₀ (Mstar : ℤ)
  let G₁ := addSource G_sh
  let d_opt := (scalingSSSP rs dij G₁ G.n).1
  let φ : ℕ → ℤ := match d_opt with
    | some d => fun v => (d v).getD 0
    | none => fun _ => 0
  filterEdgesLe (G_sh.adjust φ) (G.n : ℤ)

end NegSSSP.Reduction

/-! ## Proofs -/

public section

namespace NegSSSP.Reduction

open NegSSSP
open NegSSSP.Graph

/-! ### Helper lemmas -/

private theorem minNegWeight_shiftWeights_le (G : Graph) (M : ℕ) :
    minNegWeight (shiftWeights G (M : ℤ)) ≤ minNegWeight G := by
  refine minNegWeight_le fun e he => ?_
  rcases List.mem_map.mp he with ⟨e', he', rfl⟩
  dsimp only
  have := neg_minNegWeight_le he'
  omega

/-! ### Correctness of `findNegCycle` ([BCF23, `lem:reduction-to-threshold`]) -/

/-- **Correctness of `findNegCycle` ([BCF23, `lem:reduction-to-threshold`], deterministic)**:
for every valid graph `G` that contains a negative cycle, `findNegCycle` returns a simple
negative cycle `c` (`G.IsNegCycle c`). -/
theorem findNegCycle_isNegCycle {rs : Graph → ℕ → (ℕ → ℕ)} {dij : Graph → ℕ → (ℕ → ℕ)}
    {fc : Graph → Option (List ℕ)}
    (hrs : IsRestrictedSolver rs) (hdij : IsDijkstra dij) (hfc : IsCycleFinder fc)
    {G : Graph} (hG : G.IsValid) (hneg : HasNegCycle G) :
    G.IsNegCycle (findNegCycle rs dij fc G).1 := by
  unfold findNegCycle
  dsimp only
  set G₀ := scaleWeights G (G.n ^ 3 + 1)
  have hG₀_val : G₀.IsValid := scaleWeights_isValid hG _
  have hth_spec := slowThreshold_spec hrs hG₀_val
  set Mstar := (slowThreshold rs G₀).1
  have hth : IsThreshold G₀ Mstar := hth_spec.1
  set G_sh := shiftWeights G₀ (Mstar : ℤ)
  have hGsh_val : G_sh.IsValid := shiftWeights_isValid hG₀_val (Mstar : ℤ)
  have hGsh_no : ¬ HasNegCycle G_sh := hth.1
  set G₁ := addSource G_sh
  have hG₁_val : G₁.IsValid := addSource_isValid hGsh_val
  have hG₁_no : ¬ HasNegCycle G₁ := fun h => hGsh_no ((hasNegCycle_addSource_iff hGsh_val).mp h)
  have hs₁_lt : G.n < G₁.n := by
    simp [G₁, addSource, G_sh, shiftWeights, G₀, scaleWeights]
  -- Claim 1: `G.n ^ 2 < Mstar` (and `1 ≤ G.n`, hence `G.n < Mstar` and `1 ≤ Mstar`)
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
  -- `scalingSSSP rs dij G₁ G.n` succeeds because `G₁` has no negative cycles
  have hsp_ne_none : (scalingSSSP rs dij G₁ G.n).1 ≠ none :=
    fun h => hG₁_no ((scalingSSSP_none_iff hrs hG₁_val G.n).mp h)
  obtain ⟨d, hd_eq⟩ := Option.ne_none_iff_exists'.mp hsp_ne_none
  rw [hd_eq]
  dsimp only
  have hd_spec := (scalingSSSP_some hrs hdij hG₁_val hs₁_lt hd_eq).2
  set φ : ℕ → ℤ := fun v => (d v).getD 0
  have hφ_dist : ∀ v < G₁.n, G₁.dist G.n v = ((φ v : ℝ) : EReal) := by
    intro v hv
    have hr : G₁.Reaches G.n v := addSource_reaches_all hGsh_val hv
    obtain ⟨z, hz⟩ := Graph.exists_int_dist_of_no_negCycle
      (fun c hc => hG₁_no ((hasNegCycle_iff_exists_isNegCycle G₁).mpr ⟨c, hc⟩)) hr
    have hm := hd_spec v hv
    cases hdv : d v with
    | none =>
      rw [hdv] at hm
      rw [hm] at hz
      exact absurd hz.symm (EReal.coe_ne_top _)
    | some z' =>
      rw [hdv] at hm
      dsimp only [φ]
      rw [hdv]
      exact hm
  -- `G_sh.adjust φ` has all nonnegative weights ([BCF23, `cor:johnson-non`])
  set G_adj := G_sh.adjust φ
  have hGadj_val : G_adj.IsValid := hGsh_val.adjust φ
  have hGadj_nn : G_adj.IsNonneg := by
    intro e he
    rcases List.mem_map.mp he with ⟨⟨u, v, w⟩, hmem, rfl⟩
    dsimp only
    have hu_lt : u < G₁.n := by
      have := (hGsh_val.1 _ hmem).1
      simp only [G₁, addSource] at *; omega
    have hv_lt : v < G₁.n := by
      have := (hGsh_val.1 _ hmem).2
      simp only [G₁, addSource] at *; omega
    have hadj₁ : G₁.Adj u v := ⟨w, List.mem_append_left _ hmem⟩
    have htri := dist_triangle_int hG₁_val (hφ_dist u hu_lt) (hφ_dist v hv_lt) hadj₁
    have hwt₁ : G₁.wt u v = w := hG₁_val.wt_eq_of_mem (List.mem_append_left _ hmem)
    omega
  -- Claim 2: `G₂ = filterEdgesLe G_adj G.n` contains a cycle (from a simple negative cycle of
  -- `G₀^{+(Mstar - 1)}`)
  set G₂ := filterEdgesLe G_adj (G.n : ℤ)
  have hG₂_val : G₂.IsValid := filterEdgesLe_isValid hGadj_val (G.n : ℤ)
  have hG₂_has_cyc : ∃ c₀, G₂.IsCycle c₀ := by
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
          (c₀.length : ℤ) * ((Mstar - 1 : ℕ) : ℤ) + (c₀.length : ℤ) := by
        rw [← hM]; ring
      omega
    obtain ⟨v, hv, hp_adj⟩ := Graph.isCycle_iff.mp hc₀_Gadj
    rw [Graph.cycleWeight_eq hv] at hc₀_wt_le
    have hp_G₂ : G₂.IsPath (c₀ ++ [v]) := by
      refine filterEdgesLe_isPath_of_le hp_adj fun e he => ?_
      exact le_trans (Graph.wt_le_weight_of_isNonneg hGadj_nn he) hc₀_wt_le
    exact ⟨c₀, Graph.isCycle_iff.mpr ⟨v, hv, hp_G₂⟩⟩
  -- `findCycle G₂` must return `some c'` with `G₂.IsCycle c'`
  have hfc_spec : match fc G₂ with | some c => G₂.IsCycle c | none => ∀ c, ¬ G₂.IsCycle c := by
    unfold IsCycleFinder at hfc
    exact hfc G₂ hG₂_val
  cases hfc_res : fc G₂ with
  | none =>
    rw [hfc_res] at hfc_spec
    obtain ⟨c₀, hc₀⟩ := hG₂_has_cyc
    exact absurd hc₀ (hfc_spec c₀)
  | some c' =>
    rw [hfc_res] at hfc_spec
    dsimp only
    obtain ⟨hc_nd, hc_G₂⟩ := simplifyCycle_spec hfc_spec
    set c := simplifyCycle c'
    -- Claim 3: any cycle `c` in `G₂` has negative weight in `G`
    have hc_Gadj : G_adj.IsCycle c := filterEdgesLe_isCycle_imp hc_G₂
    have hc_Gsh : G_sh.IsCycle c := (Graph.isCycle_adjust φ).mp hc_Gadj
    have hc_G₀ : G₀.IsCycle c := (shiftWeights_isCycle_iff G₀ (Mstar : ℤ) c).mp hc_Gsh
    have hc_G : G.IsCycle c := (scaleWeights_isCycle_iff G _ c).mp hc_G₀
    have hc_len_pos : 1 ≤ c.length := by
      cases hceq : c with | nil => exact absurd hceq hc_G.1 | cons _ _ => simp
    have hcw_le : G₂.cycleWeight c ≤ (c.length : ℤ) * (G.n : ℤ) := by
      refine cycleWeight_le_of_edges_le (fun e he => ?_) hc_G₂
      exact by simpa [G₂, filterEdgesLe] using (List.mem_filter.mp he).2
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

/-! ### Call count, call size, and intermediate weight bounds of `findNegCycle` -/

private theorem scalingIterCount_mono' {a b : ℕ} (h : a ≤ b) :
    scalingIterCount a ≤ scalingIterCount b := by
  unfold scalingIterCount
  have := Nat.log_mono_right (b := 2) h
  omega

private theorem thresholdIterCount_mono {a b : ℕ} (h : a ≤ b) :
    thresholdIterCount a ≤ thresholdIterCount b := by
  unfold thresholdIterCount
  have := Nat.log_mono_right (b := 2) h
  omega

private theorem scalingSSSP_calls_eq (rs : Graph → ℕ → (ℕ → ℕ)) (dij : Graph → ℕ → (ℕ → ℕ))
    (G : Graph) (s : ℕ) :
    (scalingSSSP rs dij G s).2.1 = (scalingPotential rs G).2.1 := by
  unfold scalingSSSP
  rcases scalingPotential rs G with ⟨res, calls, maxW⟩
  cases res <;> rfl

private theorem scalingSSSP_maxW_eq (rs : Graph → ℕ → (ℕ → ℕ)) (dij : Graph → ℕ → (ℕ → ℕ))
    (G : Graph) (s : ℕ) :
    (scalingSSSP rs dij G s).2.2 = (scalingPotential rs G).2.2 := by
  unfold scalingSSSP
  rcases scalingPotential rs G with ⟨res, calls, maxW⟩
  cases res <;> rfl

private theorem findNegCycle_phi_bound {rs : Graph → ℕ → (ℕ → ℕ)} {dij : Graph → ℕ → (ℕ → ℕ)}
    (hrs : IsRestrictedSolver rs) (hdij : IsDijkstra dij)
    {G_sh : Graph} (hGsh_val : G_sh.IsValid) {W₂ : ℕ} (hGsh_max : G_sh.maxWeight ≤ W₂) :
    let G₁ := addSource G_sh
    let φ : ℕ → ℤ := match (scalingSSSP rs dij G₁ G_sh.n).1 with
      | some d => fun v => (d v).getD 0
      | none => fun _ => 0
    (G_sh.adjust φ).maxWeight ≤ (G_sh.n + 1) * W₂ := by
  intro G₁ φ
  have hG₁_val : G₁.IsValid := addSource_isValid hGsh_val
  have hG₁_max : G₁.maxWeight ≤ W₂ := by rw [addSource_maxWeight]; exact hGsh_max
  have hφ_bnd : ∀ v < G_sh.n, -((G_sh.n * W₂ : ℕ) : ℤ) ≤ φ v ∧ φ v ≤ 0 := by
    intro v hv
    cases hd_eq : (scalingSSSP rs dij G₁ G_sh.n).1 with
    | none =>
      simp only [φ, hd_eq]
      omega
    | some d =>
      simp only [φ, hd_eq]
      have hs₁_lt : G_sh.n < G₁.n := by simp [G₁, addSource]
      obtain ⟨hG₁_no, hd_spec⟩ := scalingSSSP_some hrs hdij hG₁_val hs₁_lt hd_eq
      have hv₁ : v < G₁.n := by simp [G₁, addSource]; omega
      have hr : G₁.Reaches G_sh.n v := addSource_reaches_all hGsh_val hv₁
      obtain ⟨p, hp, hnd, hdist⟩ := Graph.exists_simple_shortest_of_no_negCycle
        (fun c hc => hG₁_no ((hasNegCycle_iff_exists_isNegCycle G₁).mpr ⟨c, hc⟩)) hr
      have hm := hd_spec v hv₁
      cases hdv : d v with
      | none =>
        rw [hdv] at hm
        rw [hm] at hdist
        exact absurd hdist (EReal.coe_ne_top _)
      | some z =>
        rw [hdv] at hm
        dsimp only at hm
        simp only [Option.getD_some]
        have hz_eq : z = G₁.weight p := by
          rw [hm] at hdist
          exact_mod_cast hdist.symm
        have hz_le0 : z ≤ 0 := by
          have hedge := addSource_source_edge G_sh hv
          have hp2 := hG₁_val.isPathFromTo_pair ⟨0, hedge⟩
          have h1 := Graph.dist_le_weight hp2
          have hw2 : G₁.weight [G_sh.n, v] = 0 := by
            rw [Graph.weight_pair, hG₁_val.wt_eq_of_mem hedge]
          rw [hw2, hm] at h1
          exact_mod_cast h1
        have hplen : p.length ≤ G_sh.n + 1 := hp.1.length_le_of_nodup hnd
        have hge := weight_ge_of_edges_ge (B := -(W₂ : ℤ))
          (fun e he => by have := (abs_le_maxWeight he).1; omega) hp.1
        have hstep : p.length - 1 ≤ G_sh.n := by omega
        have hmul_le : (p.length - 1) * W₂ ≤ G_sh.n * W₂ := Nat.mul_le_mul_right W₂ hstep
        have hneg_le : -((G_sh.n * W₂ : ℕ) : ℤ) ≤ ((p.length - 1 : ℕ) : ℤ) * -(W₂ : ℤ) := by
          have h1 : ((p.length - 1 : ℕ) : ℤ) * -(W₂ : ℤ) = -(((p.length - 1) * W₂ : ℕ) : ℤ) := by
            push_cast; ring
          rw [h1]
          exact_mod_cast (Int.neg_le_neg (Int.ofNat_le.mpr hmul_le))
        omega
  have h1 := adjust_maxWeight_le_of_nonpos hGsh_val hφ_bnd
  have h2 : W₂ + G_sh.n * W₂ = (G_sh.n + 1) * W₂ := by ring
  omega

/-- Call count, call graph sizes, and polynomial intermediate weight bounds for `findNegCycle`
(and the graph `G₂` passed to `findCycle`). -/
theorem findNegCycle_bounds {rs : Graph → ℕ → (ℕ → ℕ)} {dij : Graph → ℕ → (ℕ → ℕ)}
    {fc : Graph → Option (List ℕ)}
    (hrs : IsRestrictedSolver rs) (hdij : IsDijkstra dij)
    {G : Graph} (hG : G.IsValid) :
    let out := findNegCycle rs dij fc G
    let W₀ := (G.n ^ 3 + 1) * G.maxWeight
    out.2.1.length ≤
      thresholdIterCount W₀ + 48 * scalingIterCount (192 * G.n) +
        scalingIterCount (4 * (G.n + 1) * W₀) ∧
    (∀ c ∈ out.2.1, c.1.IsValid ∧ c.1.n ≤ G.n + 2 ∧ c.1.m ≤ G.m + 2 * G.n + 1 ∧
      c.2 < c.1.n ∧ ∀ e ∈ c.1.edges, -1 ≤ e.2.2 ∧ e.2.2 ≤ c.1.n) ∧
    out.2.2 ≤
      (4 * G.n + 1) * (W₀ + (12 * G.n + 1) * W₀) + (4 * G.n + 12 * G.n * G.n) * 48 +
        8 * (G.n + 1) * W₀ + 12 * (G.n + 1) * (G.n + 1) * W₀ + 2 * (G.n + 1) * W₀ + 2 ∧
    (findNegCycleGraph2 rs dij G).IsValid ∧
    (findNegCycleGraph2 rs dij G).n = G.n ∧
    (findNegCycleGraph2 rs dij G).m ≤ G.m := by
  dsimp only [findNegCycle, findNegCycleGraph2]
  set W₀ := (G.n ^ 3 + 1) * G.maxWeight
  set G₀ := scaleWeights G (G.n ^ 3 + 1)
  have hG₀_val : G₀.IsValid := scaleWeights_isValid hG _
  have hG₀_n : G₀.n = G.n := rfl
  have hG₀_m : G₀.m = G.m := scaleWeights_m G _
  have hG₀_max : G₀.maxWeight ≤ W₀ := scaleWeights_maxWeight_le G _
  have hG₀_neg : minNegWeight G₀ ≤ W₀ := le_trans (minNegWeight_le_maxWeight G₀) hG₀_max
  have hth := slowThreshold_spec hrs hG₀_val
  set Mstar := (slowThreshold rs G₀).1
  have hMstar_le : Mstar ≤ W₀ := le_trans hth.2.1 hG₀_neg
  set G_sh := shiftWeights G₀ (Mstar : ℤ)
  have hGsh_val : G_sh.IsValid := shiftWeights_isValid hG₀_val (Mstar : ℤ)
  have hGsh_max : G_sh.maxWeight ≤ 2 * W₀ := by
    have h1 : G_sh.maxWeight ≤ G₀.maxWeight + Mstar := by
      simpa [G_sh] using shiftWeights_maxWeight_le G₀ (Mstar : ℤ)
    omega
  have hGsh_neg : minNegWeight G_sh ≤ W₀ :=
    le_trans (minNegWeight_shiftWeights_le G₀ Mstar) hG₀_neg
  set G₁ := addSource G_sh
  have hG₁_val : G₁.IsValid := addSource_isValid hGsh_val
  have hG₁_n : G₁.n = G.n + 1 := rfl
  have hG₁_m : G₁.m = G.m + G.n := by
    rw [show G₁ = addSource G_sh from rfl, addSource_m,
      show G_sh.m = G.m from by rw [shiftWeights_m, hG₀_m]]
    rfl
  have hG₁_max : G₁.maxWeight ≤ 2 * W₀ := by rw [addSource_maxWeight]; exact hGsh_max
  have hG₁_neg : minNegWeight G₁ ≤ W₀ := by rw [addSource_minNegWeight]; exact hGsh_neg
  have hpot₁ := scalingPotential_bounds hrs hG₁_val
  -- Bound `calls_th.length` and `calls_sp.length`
  have hlen_th : (slowThreshold rs G₀).2.1.length ≤
      thresholdIterCount W₀ + 48 * scalingIterCount (192 * G.n) := by
    have h1 := hth.2.2.1
    rw [hG₀_n] at h1
    exact le_trans h1 (Nat.add_le_add_right (thresholdIterCount_mono hG₀_neg) _)
  have hlen_sp : (scalingSSSP rs dij G₁ G.n).2.1.length ≤
      scalingIterCount (4 * (G.n + 1) * W₀) := by
    rw [scalingSSSP_calls_eq]
    have h1 := hpot₁.2.1
    split_ifs at h1 with h0
    · omega
    · rw [hG₁_n] at h1
      exact le_trans h1 (scalingIterCount_mono' (Nat.mul_le_mul_left _ hG₁_neg))
  -- Bound `maxW_th` and `maxW_sp`
  have hmax_th : (slowThreshold rs G₀).2.2 ≤
      (4 * G.n + 1) * (W₀ + (12 * G.n + 1) * W₀) + (4 * G.n + 12 * G.n * G.n) * 48 + 2 := by
    have h1 := hth.2.2.2.2
    rw [hG₀_n] at h1
    have h2 : G₀.maxWeight + (12 * G.n + 1) * minNegWeight G₀ ≤ W₀ + (12 * G.n + 1) * W₀ :=
      Nat.add_le_add hG₀_max (Nat.mul_le_mul_left _ hG₀_neg)
    have h3 : (4 * G.n + 1) * (G₀.maxWeight + (12 * G.n + 1) * minNegWeight G₀) ≤
        (4 * G.n + 1) * (W₀ + (12 * G.n + 1) * W₀) := Nat.mul_le_mul_left _ h2
    omega
  have hmax_sp : (scalingSSSP rs dij G₁ G.n).2.2 ≤
      8 * (G.n + 1) * W₀ + 12 * (G.n + 1) * (G.n + 1) * W₀ + 2 := by
    rw [scalingSSSP_maxW_eq]
    have h1 := hpot₁.2.2.2.1
    rw [hG₁_n] at h1
    have h2 : 4 * (G.n + 1) * G₁.maxWeight ≤ 8 * (G.n + 1) * W₀ := by
      have := Nat.mul_le_mul_left (4 * (G.n + 1)) hG₁_max
      linarith
    have h3 : 12 * (G.n + 1) * (G.n + 1) * minNegWeight G₁ ≤ 12 * (G.n + 1) * (G.n + 1) * W₀ :=
      Nat.mul_le_mul_left _ hG₁_neg
    omega
  -- Bound `(G_sh.adjust φ).maxWeight`
  set φ : ℕ → ℤ := match (scalingSSSP rs dij G₁ G.n).1 with
    | some d => fun v => (d v).getD 0
    | none => fun _ => 0
  have hGadj_max : (G_sh.adjust φ).maxWeight ≤ 2 * (G.n + 1) * W₀ := by
    have h := findNegCycle_phi_bound hrs hdij hGsh_val hGsh_max
    have heq : (G.n + 1) * (2 * W₀) = 2 * (G.n + 1) * W₀ := by ring
    exact le_trans h (le_of_eq heq)
  refine ⟨?_, ?_, ?_, filterEdgesLe_isValid (hGsh_val.adjust φ) _, rfl,
    le_trans (filterEdgesLe_m_le _ _) (by rw [adjust_m, shiftWeights_m, hG₀_m])⟩
  · rw [List.length_append]
    exact Nat.add_le_add hlen_th hlen_sp
  · intro c hc
    rcases List.mem_append.mp hc with h1 | h2
    · have hc1 := hth.2.2.2.1 c h1
      rw [hG₀_n, hG₀_m] at hc1
      exact ⟨hc1.1, by omega, by omega, hc1.2.2.2.2.1, hc1.2.2.2.2.2⟩
    · rw [scalingSSSP_calls_eq] at h2
      have hc2 := hpot₁.2.2.1 c h2
      rw [hG₁_n, hG₁_m] at hc2
      exact ⟨hc2.1, by omega, by omega, hc2.2.2.2.2.1, hc2.2.2.2.2.2⟩
  · have hG₁_le : G₁.maxWeight ≤ 2 * (G.n + 1) * W₀ := by
      have : 2 * W₀ ≤ 2 * (G.n + 1) * W₀ := by
        have := Nat.mul_le_mul_right W₀ (show 2 ≤ 2 * (G.n + 1) by omega)
        linarith
      omega
    have h1 : (slowThreshold rs G₀).2.2 ≤
        (4 * G.n + 1) * (W₀ + (12 * G.n + 1) * W₀) + (4 * G.n + 12 * G.n * G.n) * 48 +
          8 * (G.n + 1) * W₀ + 12 * (G.n + 1) * (G.n + 1) * W₀ + 2 * (G.n + 1) * W₀ + 2 :=
      le_trans hmax_th (by omega)
    have h2 : (scalingSSSP rs dij G₁ G.n).2.2 ≤
        (4 * G.n + 1) * (W₀ + (12 * G.n + 1) * W₀) + (4 * G.n + 12 * G.n * G.n) * 48 +
          8 * (G.n + 1) * W₀ + 12 * (G.n + 1) * (G.n + 1) * W₀ + 2 * (G.n + 1) * W₀ + 2 :=
      le_trans hmax_sp (by omega)
    have h3 : G₁.maxWeight ≤
        (4 * G.n + 1) * (W₀ + (12 * G.n + 1) * W₀) + (4 * G.n + 12 * G.n * G.n) * 48 +
          8 * (G.n + 1) * W₀ + 12 * (G.n + 1) * (G.n + 1) * W₀ + 2 * (G.n + 1) * W₀ + 2 :=
      le_trans hG₁_le (by omega)
    have h4 : (G_sh.adjust φ).maxWeight ≤
        (4 * G.n + 1) * (W₀ + (12 * G.n + 1) * W₀) + (4 * G.n + 12 * G.n * G.n) * 48 +
          8 * (G.n + 1) * W₀ + 12 * (G.n + 1) * (G.n + 1) * W₀ + 2 * (G.n + 1) * W₀ + 2 :=
      le_trans hGadj_max (by omega)
    exact max_le h1 (max_le h2 (max_le h3 h4))

end NegSSSP.Reduction
