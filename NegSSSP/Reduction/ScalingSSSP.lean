module

public import NegSSSP.Reduction.Scale
public import Mathlib.Data.Nat.Log

import NegSSSP.Graph.Path
import NegSSSP.Graph.Dist
import NegSSSP.Graph.NegCycle
import NegSSSP.Graph.Potential
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deterministic scaling SSSP algorithm and negative-cycle detection

This file formalizes the scaling algorithm of [BCF23, Section 4] (`alg:sssp`,
`thm:sssp-correctness`, `lem:sssp-termination`) made deterministic via `checkedScale`:

* `scalingLoop`: runs `L = 2 * (Nat.log 2 B₀ + 1)` checked scaling steps, driving the minimum
  edge weight from `-B₀` up to `≥ -3` (via the exact recurrence `B' = 2 * (B / 3) + 1`,
  satisfying `3 * (B' - 3) ≤ 2 * (B - 3)` and telescoping potential sum `∑ W_i ≤ 3 * B₀`),
  while recording the exact list of `(H, s_H)` calls passed to `rs` and the maximum
  intermediate weight `maxW`.
* `scalingPotential`: scales `G` by `4 * G.n` and invokes `scalingLoop`. If all steps pass,
  `G` has no negative cycle (`scalingPotential_some_noNegCycle`, [BCF23, `lem:sssp-termination`])
  and every shortest-path tree of `G* = ((scaleWeights G (4n))_Φ)_{≥0}` is a shortest-path tree
  of `G` (`scalingPotential_some_spt`, [BCF23, `thm:sssp-correctness`]). If any step fails, `G`
  has a negative cycle (`scalingPotential_none_hasNegCycle`).
* `scalingSSSP`: runs `scalingPotential`, Dijkstra `dij` on `G*`, and `treeDist` in `G`.
* `detectNegCycle`: exact deterministic negative-cycle detector
  (`detectNegCycle_eq_true_iff`, deterministic replacement for [BCF23, `cor:detect-negcycle`]).
-/

@[expose] public section

namespace NegSSSP.Reduction

open NegSSSP
open NegSSSP.Graph

/-- Number of checked scaling iterations sufficient to reduce a negative-weight bound `B` to
at most `3`. -/
def scalingIterCount (B : ℕ) : ℕ :=
  2 * (Nat.log 2 B + 1)

/-- The scaling loop: given `G` with all weights `≥ -B`, run at most `fuel` steps of
`checkedScale`, returning `(some Φ, calls, maxW)` if all steps succeed (where `Φ` is the
accumulated potential) or `(none, calls, maxW)` on failure. -/
def scalingLoop (rs : Graph → ℕ → (ℕ → ℕ)) :
    Graph → ℕ → ℕ → Option (ℕ → ℤ) × List (Graph × ℕ) × ℕ
  | G, _, 0 => (some (fun _ => 0), [], G.maxWeight)
  | G, B, fuel + 1 =>
    if B ≤ 3 then
      (some (fun _ => 0), [], G.maxWeight)
    else
      let W := B / 3 + 1
      let call := scaleCall G W
      let m0 := max G.maxWeight (buildScaleGraph G W).maxWeight
      match checkedScale rs G W with
      | none => (none, [call], m0)
      | some φ =>
        let G' := G.adjust φ
        let B' := 2 * (B / 3) + 1
        let (res, calls', m') := scalingLoop rs G' B' fuel
        (res.map (fun ψ v => φ v + ψ v), call :: calls', max m0 m')

/-- Compute a scaling potential `Φ` for `G₀ = scaleWeights G (4 * G.n)` so that `G₀.adjust Φ`
has all weights `≥ -3`, or return `none` certifying a negative cycle in `G`. Also returns the
exact list of `rs` calls and the maximum edge weight across all intermediate graphs. -/
def scalingPotential (rs : Graph → ℕ → (ℕ → ℕ)) (G : Graph) :
    Option (ℕ → ℤ) × List (Graph × ℕ) × ℕ :=
  let Wneg := minNegWeight G
  if Wneg = 0 then
    (some (fun _ => 0), [], G.maxWeight)
  else
    let G₀ := scaleWeights G (4 * G.n)
    let B₀ := 4 * G.n * Wneg
    scalingLoop rs G₀ B₀ (scalingIterCount B₀)

/-- Build the nonnegative graph `G* = ((scaleWeights G (4 * G.n)).adjust Φ).posPart` used by
Dijkstra at the end of `alg:sssp`. -/
def scalingPosGraph (G : Graph) (Φ : ℕ → ℤ) : Graph :=
  ((scaleWeights G (4 * G.n)).adjust Φ).posPart

/-- Deterministic scaling SSSP ([BCF23, `alg:sssp`]): computes distances from `s` in `G` via
`scalingPotential`, Dijkstra `dij` on `G*`, and `treeDist` in `G`, or returns `none` if `G`
contains a negative cycle. -/
def scalingSSSP (rs : Graph → ℕ → (ℕ → ℕ)) (dij : Graph → ℕ → (ℕ → ℕ))
    (G : Graph) (s : ℕ) : Option (ℕ → Option ℤ) × List (Graph × ℕ) × ℕ :=
  let (res, calls, maxW) := scalingPotential rs G
  match res with
  | none => (none, calls, maxW)
  | some Φ =>
    let Gstar := scalingPosGraph G Φ
    let par := dij Gstar s
    (some (treeDist G s par), calls, maxW)

/-- Exact deterministic negative-cycle detector (replaces [BCF23, `cor:detect-negcycle`]):
returns `true` iff `G` has a negative cycle, together with the `rs` call trace and intermediate
weight bound. -/
def detectNegCycle (rs : Graph → ℕ → (ℕ → ℕ)) (G : Graph) :
    Bool × List (Graph × ℕ) × ℕ :=
  let (res, calls, maxW) := scalingPotential rs G
  (res.isNone, calls, maxW)

end NegSSSP.Reduction

/-! ## Proofs -/

public section

namespace NegSSSP.Reduction

open NegSSSP
open NegSSSP.Graph

/-! ### Arithmetic of the scaling recurrence -/

private theorem scale_step_shrink (B : ℕ) (hB : ¬ B ≤ 3) :
    3 * (2 * (B / 3) + 1 - 3) ≤ 2 * (B - 3) := by
  omega

private theorem scale_step_telescope (B : ℕ) (hB : ¬ B ≤ 3) :
    (B / 3 + 1) + 3 * (2 * (B / 3) + 1) ≤ 3 * B := by
  omega

theorem pow_scalingIterCount (B : ℕ) :
    2 ^ scalingIterCount B * (B - 3) < 3 ^ scalingIterCount B := by
  unfold scalingIterCount
  set t := Nat.log 2 B + 1
  have ht : 1 ≤ t := Nat.succ_le_succ (Nat.zero_le _)
  have hBlt : B < 2 ^ t := Nat.lt_pow_succ_log_self (by decide) B
  have h1 : 2 ^ (2 * t) * (B - 3) < 2 ^ (2 * t) * 2 ^ t :=
    Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
  have h2 : 2 ^ (2 * t) * 2 ^ t = 8 ^ t := by
    rw [← Nat.pow_add, show 2 * t + t = 3 * t by omega, Nat.pow_mul]
  have h3 : 3 ^ (2 * t) = 9 ^ t := by
    rw [Nat.pow_mul]
  have h89 : 8 ^ t < 9 ^ t := Nat.pow_lt_pow_left (by decide) (by omega)
  omega

/-! ### Invariants of `scalingLoop` -/

/-- Combined correctness, call-count, call-spec, potential-bound, and weight-bound theorem for
`scalingLoop`. -/
theorem scalingLoop_spec {rs : Graph → ℕ → (ℕ → ℕ)} (hrs : IsRestrictedSolver rs)
    (G : Graph) (B fuel : ℕ) (hG : G.IsValid)
    (hB : ∀ e ∈ G.edges, -(B : ℤ) ≤ e.2.2) :
    let out := scalingLoop rs G B fuel
    out.2.1.length ≤ fuel ∧
    (∀ c ∈ out.2.1, c.1.IsValid ∧ c.1.n = G.n + 1 ∧ c.1.m ≤ G.m + G.n ∧
      c.2 = G.n ∧ c.2 < c.1.n ∧ ∀ e ∈ c.1.edges, -1 ≤ e.2.2 ∧ e.2.2 ≤ c.1.n) ∧
    out.2.2 ≤ G.maxWeight + 3 * G.n * B + 2 ∧
    (match out.1 with
     | none => HasNegCycle G
     | some Φ =>
       (∀ v < G.n, -((3 * G.n * B : ℕ) : ℤ) ≤ Φ v ∧ Φ v ≤ 0) ∧
       (2 ^ fuel * (B - 3) < 3 ^ fuel → ∀ e ∈ (G.adjust Φ).edges, (-3 : ℤ) ≤ e.2.2)) := by
  induction fuel generalizing G B with
  | zero =>
    dsimp only [scalingLoop]
    refine ⟨by simp, by simp, by omega, ?_⟩
    refine ⟨fun v _ => by omega, fun hlt => ?_⟩
    simp only [pow_zero, one_mul] at hlt
    rw [adjust_zero]
    intro e he
    have := hB e he
    omega
  | succ fuel ih =>
    dsimp only [scalingLoop]
    split_ifs with hBle
    · refine ⟨by simp, by simp, by dsimp only; omega, ?_⟩
      refine ⟨fun v _ => by dsimp only; omega, fun _ => ?_⟩
      rw [adjust_zero]
      intro e he
      have := hB e he
      omega
    · set W := B / 3 + 1
      have hW_pos : 0 < W := by omega
      have hW_low : ∀ e ∈ G.edges, -(3 * (W : ℤ)) < e.2.2 := by
        intro e he
        have := hB e he
        omega
      have hcall := scaleCall_spec hG hW_pos hW_low
      have hm0 : max G.maxWeight (buildScaleGraph G W).maxWeight ≤ G.maxWeight + 2 :=
        max_le (by omega) (buildScaleGraph_maxWeight_le G hW_pos)
      cases hcs : checkedScale rs G W with
      | none =>
        dsimp only
        refine ⟨by simp, ?_, by omega, checkedScale_none_hasNegCycle hrs hG hW_pos hW_low hcs⟩
        intro c hc
        simp only [List.mem_singleton] at hc
        subst hc
        exact hcall
      | some φ =>
        dsimp only
        obtain ⟨hφ_wt, hφ_bnd⟩ := checkedScale_some hG hW_pos hW_low hcs
        set G' := G.adjust φ
        set B' := 2 * (B / 3) + 1
        have hG'_val : G'.IsValid := hG.adjust φ
        have hG'_n : G'.n = G.n := rfl
        have hG'_m : G'.m = G.m := adjust_m G φ
        have hG'_low : ∀ e ∈ G'.edges, -(B' : ℤ) ≤ e.2.2 := by
          intro e he
          have := hφ_wt e he
          omega
        have hG'_max : G'.maxWeight ≤ G.maxWeight + G.n * W :=
          adjust_maxWeight_le_of_nonpos hG hφ_bnd
        have htele : W + 3 * B' ≤ 3 * B := scale_step_telescope B hBle
        have hih := ih G' B' hG'_val hG'_low
        rcases hih with ⟨hlen, hcalls, hmax, hres⟩
        refine ⟨by simp; omega, ?_, ?_, ?_⟩
        · intro c hc
          rcases List.mem_cons.mp hc with rfl | hc'
          · exact hcall
          · have h := hcalls c hc'
            rw [hG'_n, hG'_m] at h
            exact h
        · rw [hG'_n] at hmax
          have hmul : G.n * W + 3 * G.n * B' ≤ 3 * G.n * B := by
            have : G.n * (W + 3 * B') ≤ G.n * (3 * B) := Nat.mul_le_mul_left G.n htele
            linarith
          have h1 : max G.maxWeight (buildScaleGraph G W).maxWeight ≤ G.maxWeight + 3 * G.n * B + 2 :=
            le_trans hm0 (by omega)
          have h2 : (scalingLoop rs G' B' fuel).2.2 ≤ G.maxWeight + 3 * G.n * B + 2 := by omega
          exact max_le h1 h2
        · cases hrec : (scalingLoop rs G' B' fuel).1 with
          | none =>
            rw [hrec] at hres
            simp only [Option.map_none]
            exact (hasNegCycle_adjust_iff G φ).mp hres
          | some ψ =>
            rw [hrec] at hres
            simp only [Option.map_some]
            obtain ⟨hψ_bnd, hψ_wt⟩ := hres
            constructor
            · intro v hv
              have h1 := hφ_bnd v hv
              have h2 := hψ_bnd v hv
              have hmul : G.n * W + 3 * G.n * B' ≤ 3 * G.n * B := by
                have : G.n * (W + 3 * B') ≤ G.n * (3 * B) := Nat.mul_le_mul_left G.n htele
                linarith
              push_cast at h1 h2 ⊢
              constructor <;> nlinarith
            · intro hlt
              have hshrink := scale_step_shrink B hBle
              have hlt' : 2 ^ fuel * (B' - 3) < 3 ^ fuel := by
                have hstep : 3 * (2 ^ fuel * (B' - 3)) ≤ 2 ^ (fuel + 1) * (B - 3) := by
                  calc 3 * (2 ^ fuel * (B' - 3))
                      = 2 ^ fuel * (3 * (B' - 3)) := by ring
                    _ ≤ 2 ^ fuel * (2 * (B - 3)) := Nat.mul_le_mul_left _ hshrink
                    _ = 2 ^ (fuel + 1) * (B - 3) := by rw [pow_succ]; ring
                have h3 : 3 ^ (fuel + 1) = 3 * 3 ^ fuel := by rw [pow_succ]; ring
                omega
              rw [← adjust_adjust]
              exact hψ_wt hlt'

/-! ### Correctness and bounds of `scalingPotential` -/

private theorem scaled_low_bound (G : Graph) :
    ∀ e ∈ (scaleWeights G (4 * G.n)).edges,
      -((4 * G.n * minNegWeight G : ℕ) : ℤ) ≤ e.2.2 := by
  intro e he
  have h1 := neg_minNegWeight_le he
  have h2 := scaleWeights_minNegWeight_le G (4 * G.n)
  omega

/-- If `scalingPotential rs G` succeeds with `some Φ`, then `G` has no negative cycle
([BCF23, `lem:sssp-termination`]). -/
theorem scalingPotential_some_noNegCycle {rs : Graph → ℕ → (ℕ → ℕ)} (hrs : IsRestrictedSolver rs)
    {G : Graph} (hG : G.IsValid) {Φ : ℕ → ℤ}
    (hres : (scalingPotential rs G).1 = some Φ) : ¬ HasNegCycle G := by
  unfold scalingPotential at hres
  dsimp only at hres
  split_ifs at hres with hW0
  · exact noNegCycle_of_isNonneg (isNonneg_of_minNegWeight_eq_zero hW0)
  · set G₀ := scaleWeights G (4 * G.n)
    set B₀ := 4 * G.n * minNegWeight G
    have hG₀_val : G₀.IsValid := scaleWeights_isValid hG (4 * G.n)
    have hG₀_low : ∀ e ∈ G₀.edges, -(B₀ : ℤ) ≤ e.2.2 := scaled_low_bound G
    have hspec := (scalingLoop_spec hrs G₀ B₀ (scalingIterCount B₀) hG₀_val hG₀_low).2.2.2
    rw [hres] at hspec
    have hge3 : ∀ e ∈ (G₀.adjust Φ).edges, (-3 : ℤ) ≤ e.2.2 :=
      hspec.2 (pow_scalingIterCount B₀)
    intro hneg
    obtain ⟨c, hc⟩ := (hasNegCycle_iff_exists_isNegCycle G).mp hneg
    obtain ⟨hcyc, hnd, hcw⟩ := Graph.isNegCycle_iff.mp hc
    have hclen_pos : 1 ≤ c.length := by
      cases c with | nil => exact absurd rfl hcyc.1 | cons _ _ => simp
    have hclen_le : c.length ≤ G.n := by
      obtain ⟨v, hv, hp⟩ := Graph.isCycle_iff.mp hcyc
      have hsub : c.toFinset ⊆ Finset.range G.n := by
        intro x hx
        rw [List.mem_toFinset] at hx
        exact Finset.mem_range.mpr (hp.2.1 x (List.mem_append_left [v] hx))
      calc c.length = c.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
        _ ≤ (Finset.range G.n).card := Finset.card_le_card hsub
        _ = G.n := Finset.card_range G.n
    have hcyc_G₀ : G₀.IsCycle c := (scaleWeights_isCycle_iff G (4 * G.n) c).mpr hcyc
    have hcyc_adj : (G₀.adjust Φ).IsCycle c := Graph.isCycle_adjust Φ |>.mpr hcyc_G₀
    have hcw_adj : (G₀.adjust Φ).cycleWeight c = ((4 * G.n : ℕ) : ℤ) * G.cycleWeight c := by
      rw [Graph.cycleWeight_adjust Φ hcyc_G₀, cycleWeight_scaleWeights hG (4 * G.n) hcyc]
    have hcw_ge := cycleWeight_ge_of_edges_ge hge3 hcyc_adj
    rw [hcw_adj] at hcw_ge
    push_cast at hcw_ge
    nlinarith

/-- If `scalingPotential rs G` fails (`none`), then `G` has a negative cycle. -/
theorem scalingPotential_none_hasNegCycle {rs : Graph → ℕ → (ℕ → ℕ)} (hrs : IsRestrictedSolver rs)
    {G : Graph} (hG : G.IsValid)
    (hres : (scalingPotential rs G).1 = none) : HasNegCycle G := by
  unfold scalingPotential at hres
  dsimp only at hres
  split_ifs at hres with hW0
  have hn_pos : 0 < G.n := by
    by_contra h0
    have hn0 : G.n = 0 := by omega
    have hemp : G.edges = [] := by
      cases h : G.edges with
      | nil => rfl
      | cons e _ =>
        have := (hG.1 e (by simp [h])).1; omega
    have : minNegWeight G = 0 := by simp [minNegWeight, hemp]
    exact hW0 this
  set G₀ := scaleWeights G (4 * G.n)
  set B₀ := 4 * G.n * minNegWeight G
  have hG₀_val : G₀.IsValid := scaleWeights_isValid hG (4 * G.n)
  have hG₀_low : ∀ e ∈ G₀.edges, -(B₀ : ℤ) ≤ e.2.2 := scaled_low_bound G
  have hspec := (scalingLoop_spec hrs G₀ B₀ (scalingIterCount B₀) hG₀_val hG₀_low).2.2.2
  rw [hres] at hspec
  exact (hasNegCycle_scaleWeights_iff hG (by omega : 0 < 4 * G.n)).mp hspec

/-- If `scalingPotential rs G` succeeds with `some Φ`, then every edge of
`(scaleWeights G (4 * G.n)).adjust Φ` has weight at least `-3`. -/
theorem scalingPotential_some_edges_ge {rs : Graph → ℕ → (ℕ → ℕ)} (hrs : IsRestrictedSolver rs)
    {G : Graph} (hG : G.IsValid) {Φ : ℕ → ℤ}
    (hres : (scalingPotential rs G).1 = some Φ) :
    ∀ e ∈ ((scaleWeights G (4 * G.n)).adjust Φ).edges, (-3 : ℤ) ≤ e.2.2 := by
  unfold scalingPotential at hres
  dsimp only at hres
  split_ifs at hres with hW0
  · simp only [Option.some.injEq] at hres
    subst hres
    rw [adjust_zero]
    intro e he
    rcases List.mem_map.mp he with ⟨e', he', rfl⟩
    dsimp only
    have hnn := isNonneg_of_minNegWeight_eq_zero hW0 e' he'
    nlinarith
  · set G₀ := scaleWeights G (4 * G.n)
    set B₀ := 4 * G.n * minNegWeight G
    have hG₀_val : G₀.IsValid := scaleWeights_isValid hG (4 * G.n)
    have hG₀_low : ∀ e ∈ G₀.edges, -(B₀ : ℤ) ≤ e.2.2 := scaled_low_bound G
    have hspec := (scalingLoop_spec hrs G₀ B₀ (scalingIterCount B₀) hG₀_val hG₀_low).2.2.2
    rw [hres] at hspec
    exact hspec.2 (pow_scalingIterCount B₀)

/-- **Correctness of the scaling algorithm ([BCF23, `thm:sssp-correctness`])**:
if `scalingPotential rs G` succeeds with `some Φ`, then any shortest-path tree of
`scalingPosGraph G Φ` from `s` is also a shortest-path tree of `G` from `s`. -/
theorem scalingPotential_some_spt {rs : Graph → ℕ → (ℕ → ℕ)} (hrs : IsRestrictedSolver rs)
    {G : Graph} (hG : G.IsValid) {Φ : ℕ → ℤ}
    (hres : (scalingPotential rs G).1 = some Φ)
    {s : ℕ} {par : ℕ → ℕ} (hspt : (scalingPosGraph G Φ).IsSPT s par) :
    G.IsSPT s par := by
  have hno : ¬ HasNegCycle G := scalingPotential_some_noNegCycle hrs hG hres
  have hge3 : ∀ e ∈ ((scaleWeights G (4 * G.n)).adjust Φ).edges, (-3 : ℤ) ≤ e.2.2 :=
    scalingPotential_some_edges_ge hrs hG hres
  set G₀ := scaleWeights G (4 * G.n)
  set G_L := G₀.adjust Φ
  have hG₀_val : G₀.IsValid := scaleWeights_isValid hG (4 * G.n)
  have hGL_val : G_L.IsValid := hG₀_val.adjust Φ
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
  -- Compare `p` with a simple shortest path `q` from `s` to `v` in `G`
  have hno_simp : ∀ c, ¬ G.IsNegCycle c := fun c hc =>
    hno ((hasNegCycle_iff_exists_isNegCycle G).mpr ⟨c, hc⟩)
  obtain ⟨q, hq_G, hq_nd, hq_dist⟩ := Graph.exists_simple_shortest_of_no_negCycle hno_simp hr
  have hq_len : q.length ≤ G.n := hq_G.1.length_le_of_nodup hq_nd
  have hn_pos : 1 ≤ G.n := by
    have : 1 ≤ q.length := by cases q with | nil => exact absurd rfl hq_G.1.1 | cons _ _ => simp
    omega
  have hq_G₀ : G₀.IsPathFromTo s v q := (scaleWeights_isPathFromTo_iff G (4 * G.n) s v q).mpr hq_G
  have hq_GL : G_L.IsPathFromTo s v q := (Graph.isPathFromTo_adjust Φ).mpr hq_G₀
  have hq_star : (scalingPosGraph G Φ).IsPathFromTo s v q :=
    Graph.isPathFromTo_posPart.mpr hq_GL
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
    have hdiff : 1 ≤ G.weight p - G.weight q := by omega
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

/-- Call count, call specification, and intermediate weight bounds for `scalingPotential`. -/
theorem scalingPotential_bounds {rs : Graph → ℕ → (ℕ → ℕ)} (hrs : IsRestrictedSolver rs)
    {G : Graph} (hG : G.IsValid) :
    let out := scalingPotential rs G
    (minNegWeight G = 0 → out.2.1 = []) ∧
    out.2.1.length ≤ (if minNegWeight G = 0 then 0 else scalingIterCount (4 * G.n * minNegWeight G)) ∧
    (∀ c ∈ out.2.1, c.1.IsValid ∧ c.1.n = G.n + 1 ∧ c.1.m ≤ G.m + G.n ∧
      c.2 = G.n ∧ c.2 < c.1.n ∧ ∀ e ∈ c.1.edges, -1 ≤ e.2.2 ∧ e.2.2 ≤ c.1.n) ∧
    out.2.2 ≤ 4 * G.n * G.maxWeight + 12 * G.n * G.n * minNegWeight G + 2 ∧
    (∀ Φ, out.1 = some Φ →
      (scalingPosGraph G Φ).maxWeight ≤ 4 * G.n * G.maxWeight + 12 * G.n * G.n * minNegWeight G) := by
  dsimp only [scalingPotential]
  split_ifs with hW0
  · refine ⟨fun _ => rfl, by simp, by simp, ?_, fun Φ hΦ => ?_⟩
    · have : G.maxWeight ≤ 4 * G.n * G.maxWeight + 12 * G.n * G.n * minNegWeight G + 2 := by
        by_cases hn : G.n = 0
        · have hemp : G.edges = [] := by
            cases h : G.edges with
            | nil => rfl
            | cons e _ => have := (hG.1 e (by simp [h])).1; omega
          have hm0 : G.maxWeight = 0 := by simp [Graph.maxWeight, hemp]
          omega
        · have h1 : 1 ≤ G.n := by omega
          have h2 : G.maxWeight ≤ 4 * G.n * G.maxWeight := by nlinarith
          omega
      exact this
    · simp only [Option.some.injEq] at hΦ
      subst hΦ
      unfold scalingPosGraph
      rw [adjust_zero]
      exact le_trans (Graph.maxWeight_posPart_le _) (le_trans (scaleWeights_maxWeight_le G (4 * G.n)) (by omega))
  · set G₀ := scaleWeights G (4 * G.n)
    set B₀ := 4 * G.n * minNegWeight G
    have hG₀_val : G₀.IsValid := scaleWeights_isValid hG (4 * G.n)
    have hG₀_low : ∀ e ∈ G₀.edges, -(B₀ : ℤ) ≤ e.2.2 := scaled_low_bound G
    have hspec := scalingLoop_spec hrs G₀ B₀ (scalingIterCount B₀) hG₀_val hG₀_low
    rcases hspec with ⟨hlen, hcalls, hmax, hres⟩
    have hG₀_max : G₀.maxWeight ≤ 4 * G.n * G.maxWeight := scaleWeights_maxWeight_le G (4 * G.n)
    have hG₀_n : G₀.n = G.n := rfl
    have hG₀_m : G₀.m = G.m := scaleWeights_m G (4 * G.n)
    refine ⟨fun h => absurd h hW0, hlen, ?_, ?_, fun Φ hΦ => ?_⟩
    · intro c hc
      have h := hcalls c hc
      rw [hG₀_n, hG₀_m] at h
      exact h
    · rw [hG₀_n] at hmax
      have : 3 * G.n * B₀ = 12 * G.n * G.n * minNegWeight G := by dsimp [B₀]; ring
      omega
    · rw [hΦ] at hres
      have hΦ_bnd := hres.1
      unfold scalingPosGraph
      change (G₀.adjust Φ).posPart.maxWeight ≤ _
      have h1 : (G₀.adjust Φ).posPart.maxWeight ≤ (G₀.adjust Φ).maxWeight := Graph.maxWeight_posPart_le _
      have h2 : (G₀.adjust Φ).maxWeight ≤ G₀.maxWeight + 3 * G.n * B₀ :=
        adjust_maxWeight_le_of_nonpos hG₀_val hΦ_bnd
      have : 3 * G.n * B₀ = 12 * G.n * G.n * minNegWeight G := by dsimp [B₀]; ring
      omega

/-! ### Correctness of `scalingSSSP` and `detectNegCycle` -/

/-- Exactness of `detectNegCycle`: `(detectNegCycle rs G).1 = true ↔ HasNegCycle G`. -/
theorem detectNegCycle_eq_true_iff {rs : Graph → ℕ → (ℕ → ℕ)} (hrs : IsRestrictedSolver rs)
    {G : Graph} (hG : G.IsValid) :
    (detectNegCycle rs G).1 = true ↔ HasNegCycle G := by
  unfold detectNegCycle
  dsimp only
  cases h : (scalingPotential rs G).1 with
  | none =>
    simp only [Option.isNone_none, true_iff]
    exact scalingPotential_none_hasNegCycle hrs hG h
  | some Φ =>
    simp only [Option.isNone_some, Bool.false_eq_true, false_iff]
    exact scalingPotential_some_noNegCycle hrs hG h

/-- If `scalingSSSP` returns `some d`, then `G` has no negative cycle and `d v` is the exact
distance `G.dist s v` for every `v < G.n`. -/
theorem scalingSSSP_some {rs : Graph → ℕ → (ℕ → ℕ)} {dij : Graph → ℕ → (ℕ → ℕ)}
    (hrs : IsRestrictedSolver rs) (hdij : IsDijkstra dij)
    {G : Graph} (hG : G.IsValid) {s : ℕ} (hs : s < G.n) {d : ℕ → Option ℤ}
    (hres : (scalingSSSP rs dij G s).1 = some d) :
    ¬ HasNegCycle G ∧
    ∀ v < G.n, match d v with
      | some z => G.dist s v = ((z : ℝ) : EReal)
      | none => G.dist s v = ⊤ := by
  unfold scalingSSSP at hres
  dsimp only at hres
  cases hp : (scalingPotential rs G).1 with
  | none => rw [hp] at hres; simp at hres
  | some Φ =>
    rw [hp] at hres
    simp only [Option.some.injEq] at hres
    subst hres
    have hno := scalingPotential_some_noNegCycle hrs hG hp
    have hGstar_val : (scalingPosGraph G Φ).IsValid :=
      ((scaleWeights_isValid hG (4 * G.n)).adjust Φ).posPart
    have hGstar_nn : (scalingPosGraph G Φ).IsNonneg := Graph.isNonneg_posPart _
    have hspt_star : (scalingPosGraph G Φ).IsSPT s (dij (scalingPosGraph G Φ) s) := by
      unfold IsDijkstra at hdij
      exact hdij (scalingPosGraph G Φ) s hGstar_val hGstar_nn hs
    have hspt_G : G.IsSPT s (dij (scalingPosGraph G Φ) s) :=
      scalingPotential_some_spt hrs hG hp hspt_star
    exact ⟨hno, fun v hv => treeDist_eq_dist_of_isSPT hs hspt_G hv⟩

/-- `scalingSSSP` returns `none` iff `G` has a negative cycle. -/
theorem scalingSSSP_none_iff {rs : Graph → ℕ → (ℕ → ℕ)} {dij : Graph → ℕ → (ℕ → ℕ)}
    (hrs : IsRestrictedSolver rs) {G : Graph} (hG : G.IsValid) (s : ℕ) :
    (scalingSSSP rs dij G s).1 = none ↔ HasNegCycle G := by
  unfold scalingSSSP
  dsimp only
  cases hp : (scalingPotential rs G).1 with
  | none =>
    simp only [true_iff]
    exact scalingPotential_none_hasNegCycle hrs hG hp
  | some Φ =>
    simp only [reduceCtorEq, false_iff]
    exact scalingPotential_some_noNegCycle hrs hG hp

end NegSSSP.Reduction
