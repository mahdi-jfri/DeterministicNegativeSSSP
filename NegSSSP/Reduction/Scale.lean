module

public import NegSSSP.Reduction.GraphOps
public import NegSSSP.Reduction.PathDist
public import NegSSSP.Reduction.Transform

import NegSSSP.Graph.Path
import NegSSSP.Graph.Dist
import NegSSSP.Graph.NegCycle
import NegSSSP.Graph.Restricted
import NegSSSP.Graph.SPT
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Black-box interfaces, Footnote 5 (heavy-edge deletion), and deterministic `Scale`

This file defines the black-box interfaces for the reduction:

* `IsRestrictedSolver rs`: a restricted SSSP solver (Definition 5.1).
* `IsDijkstra dij`: Dijkstra's algorithm on nonnegative graphs.
* `IsCycleFinder fc`: directed cycle search.

It proves non-vacuity (`exists_restrictedSolver`, `exists_dijkstra`, `exists_cycleFinder`),
formalizes Footnote 5 of Definition 5.1 (deleting edges of weight `> n`
preserves restrictedness and shortest paths from `s`, whereas capping at `n` does not), and
implements and verifies deterministic `checkedScale` ([BCF23, Section 4, `lem:scale`,
`alg:scale`], made deterministic by verifying the tree distances from `rs`).
-/

@[expose] public section

namespace NegSSSP.Reduction

open NegSSSP
open NegSSSP.Graph

/-! ## Black-box specifications -/

/-- Specification of a restricted SSSP solver (Definition 5.1): on any valid restricted instance
`(H, s)`, it returns a shortest-path tree of `H` from `s`. Its output on other inputs is
arbitrary. -/
def IsRestrictedSolver (rs : Graph → ℕ → (ℕ → ℕ)) : Prop :=
  ∀ (H : Graph) (s : ℕ), H.IsValid → H.IsRestricted s → H.IsSPT s (rs H s)

/-- Specification of Dijkstra's algorithm: on any valid graph `G` with nonnegative weights and
`s < G.n`, it returns a shortest-path tree of `G` from `s`. -/
def IsDijkstra (dij : Graph → ℕ → (ℕ → ℕ)) : Prop :=
  ∀ (G : Graph) (s : ℕ), G.IsValid → G.IsNonneg → s < G.n → G.IsSPT s (dij G s)

/-- Specification of a directed cycle finder: on any valid graph `G`, it returns `some c` with
`G.IsCycle c` if `G` has a cycle, and `none` if `G` is acyclic. -/
def IsCycleFinder (fc : Graph → Option (List ℕ)) : Prop :=
  ∀ (G : Graph), G.IsValid →
    match fc G with
    | some c => G.IsCycle c
    | none => ∀ c, ¬ G.IsCycle c

/-! ## Integer ceiling division and scaling graph construction -/

/-- Integer ceiling division `⌈w / W⌉` for `w : ℤ` and `W : ℕ` (`W > 0`), using Euclidean
division (`O(1)`). -/
def ceilDiv (w : ℤ) (W : ℕ) : ℤ :=
  (w + (W : ℤ) - 1) / (W : ℤ)

/-- Replace each edge weight `w` of `G` by `⌈w / W⌉ + 1` (`O(m)`). -/
def scaleEdgeWeights (G : Graph) (W : ℕ) : Graph :=
  ⟨G.n, G.edges.map fun e => (e.1, e.2.1, ceilDiv e.2.2 W + 1)⟩

/-- Build the full scaling graph `H_full`: weights `⌈w / W⌉ + 1` plus artificial source `G.n`
with weight-`0` edges to `0, …, G.n - 1` (`O(m + n)`). -/
def buildScaleGraph (G : Graph) (W : ℕ) : Graph :=
  addSource (scaleEdgeWeights G W)

/-- Delete edges of weight strictly greater than `H.n` (Footnote 5 of Definition 5.1; `O(m)`). -/
def trimHeavyEdges (H : Graph) : Graph :=
  filterEdgesLe H (H.n : ℤ)

/-- Check that `d` assigns a finite distance to every vertex `< H.n` and satisfies the triangle
inequality `d(v) ≤ d(u) + w_H(u, v)` on every edge of `H` (`O(m + n)`). -/
def checkPotential (H : Graph) (d : ℕ → Option ℤ) : Bool :=
  (List.range H.n).all (fun v => (d v).isSome) &&
    H.edges.all fun e =>
      match d e.1, d e.2.1 with
      | some du, some dv => decide (dv ≤ du + e.2.2)
      | _, _ => false

/-- The `(H_trim, s_H)` instance passed to `rs` by `checkedScale`. -/
def scaleCall (G : Graph) (W : ℕ) : Graph × ℕ :=
  (trimHeavyEdges (buildScaleGraph G W), G.n)

/-- Deterministic checked one-step scaling ([BCF23, `alg:scale`], made deterministic):
build `H_full`, delete edges of weight `> H_full.n` to obtain `H_trim`, run `rs H_trim G.n`,
compute `d = treeDist H_trim G.n par`, verify `checkPotential H_full d`, and return
`φ(v) = W * d(v)` on success or `none` (certifying a negative cycle in `G`) on failure. -/
def checkedScale (rs : Graph → ℕ → (ℕ → ℕ)) (G : Graph) (W : ℕ) : Option (ℕ → ℤ) :=
  let H_full := buildScaleGraph G W
  let H_trim := trimHeavyEdges H_full
  let par := rs H_trim G.n
  let d := treeDist H_trim G.n par
  if checkPotential H_full d then
    some fun v => (W : ℤ) * (d v).getD 0
  else
    none

end NegSSSP.Reduction

/-! ## Proofs -/

public section

namespace NegSSSP.Reduction

open NegSSSP
open NegSSSP.Graph

/-! ### Non-vacuity of the black-box interfaces -/

theorem noNegCycle_of_isRestricted {H : Graph} {s : ℕ} (hr : H.IsRestricted s) :
    ¬ HasNegCycle H := by
  rintro ⟨c, hc, hw⟩
  have hge := hr.2.1 c hc
  have hpos : 1 ≤ c.length := by
    cases c with
    | nil => exact absurd rfl hc.1
    | cons _ _ => simp
  omega

theorem noNegCycle_of_isNonneg {G : Graph} (hnn : G.IsNonneg) :
    ¬ HasNegCycle G := by
  rw [hasNegCycle_iff_exists_isNegCycle]
  rintro ⟨c, hc⟩
  exact Graph.no_negCycle_of_isNonneg hnn c hc

/-- Existence of a restricted SSSP solver (non-vacuity of `IsRestrictedSolver`). -/
theorem exists_restrictedSolver : ∃ rs, IsRestrictedSolver rs := by
  classical
  refine ⟨fun H s => if h : H.IsRestricted s then h.exists_isSPT.choose else fun _ => 0, ?_⟩
  intro H s _ hr
  dsimp only
  rw [dite_eq_left_of_eq_true (eq_true hr)]
  exact hr.exists_isSPT.choose_spec

/-- Existence of a Dijkstra SPT oracle (non-vacuity of `IsDijkstra`). -/
theorem exists_dijkstra : ∃ dij, IsDijkstra dij := by
  classical
  refine ⟨fun G s => if h : G.IsNonneg then
      (Graph.exists_isSPT_of_no_negCycle (Graph.no_negCycle_of_isNonneg h) s).choose
    else fun _ => 0, ?_⟩
  intro G s _ hnn _
  dsimp only
  rw [dite_eq_left_of_eq_true (eq_true hnn)]
  exact (Graph.exists_isSPT_of_no_negCycle (Graph.no_negCycle_of_isNonneg hnn) s).choose_spec

/-- Existence of a directed cycle finder (non-vacuity of `IsCycleFinder`). -/
theorem exists_cycleFinder : ∃ fc, IsCycleFinder fc := by
  classical
  refine ⟨fun G => if h : ∃ c, G.IsCycle c then some h.choose else none, ?_⟩
  intro G _
  dsimp only
  by_cases h : ∃ c, G.IsCycle c
  · rw [dite_eq_left_of_eq_true (eq_true h)]
    exact h.choose_spec
  · rw [dite_eq_right_of_eq_false (eq_false h)]
    intro c hc
    exact h ⟨c, hc⟩

/-! ### Properties of `ceilDiv` -/

theorem le_mul_ceilDiv (w : ℤ) {W : ℕ} (hW : 0 < W) :
    w ≤ (W : ℤ) * ceilDiv w W := by
  unfold ceilDiv
  have hW' : (0 : ℤ) < (W : ℤ) := by omega
  have hdiv := Int.mul_ediv_add_emod (w + (W : ℤ) - 1) (W : ℤ)
  have hmod_lt : (w + (W : ℤ) - 1) % (W : ℤ) < (W : ℤ) := Int.emod_lt_of_pos _ hW'
  linarith

theorem mul_ceilDiv_lt (w : ℤ) {W : ℕ} (hW : 0 < W) :
    (W : ℤ) * ceilDiv w W < w + (W : ℤ) := by
  unfold ceilDiv
  have hW' : (0 : ℤ) < (W : ℤ) := by omega
  have hdiv := Int.mul_ediv_add_emod (w + (W : ℤ) - 1) (W : ℤ)
  have hmod_ge : 0 ≤ (w + (W : ℤ) - 1) % (W : ℤ) := Int.emod_nonneg _ (by omega)
  linarith

theorem ceilDiv_ge_neg_two {w : ℤ} {W : ℕ} (hW : 0 < W) (hw : -(3 * (W : ℤ)) < w) :
    -2 ≤ ceilDiv w W := by
  have h := le_mul_ceilDiv w hW
  nlinarith

theorem ceilDiv_natAbs_le (w : ℤ) {W : ℕ} (hW : 0 < W) :
    (ceilDiv w W).natAbs ≤ w.natAbs + 1 := by
  have h1 := le_mul_ceilDiv w hW
  have h2 := mul_ceilDiv_lt w hW
  have hW' : (1 : ℤ) ≤ (W : ℤ) := by omega
  have hwa : -(w.natAbs : ℤ) ≤ w ∧ w ≤ (w.natAbs : ℤ) := by omega
  have hlo : -(w.natAbs : ℤ) - 1 ≤ ceilDiv w W := by nlinarith
  have hhi : ceilDiv w W ≤ (w.natAbs : ℤ) + 1 := by nlinarith
  omega

/-! ### Footnote 5 of Definition 5.1: deleting heavy edges vs capping -/

/-- **Footnote 5 of Definition 5.1 (restrictedness)**: if `H` satisfies all conditions of a
restricted graph except the upper bound `≤ H.n` on edge weights, then deleting all edges of
weight `> H.n` yields a restricted graph `trimHeavyEdges H`. -/
theorem trimHeavyEdges_isRestricted {H : Graph} (hH : H.IsValid) {s : ℕ}
    (hge : ∀ e ∈ H.edges, -1 ≤ e.2.2)
    (hcyc : ∀ c, H.IsCycle c → (c.length : ℤ) ≤ H.cycleWeight c)
    (hs : s < H.n) (hsrc : ∀ v < H.n, v ≠ s → (s, v, 0) ∈ H.edges) :
    (trimHeavyEdges H).IsRestricted s := by
  refine ⟨?_, ?_, hs, ?_⟩
  · intro e he
    have hmem := List.mem_filter.mp he
    exact ⟨hge e hmem.1, by simpa [trimHeavyEdges, filterEdgesLe] using hmem.2⟩
  · intro c hc
    have hcH : H.IsCycle c := filterEdgesLe_isCycle_imp hc
    unfold trimHeavyEdges
    rw [cycleWeight_filterEdgesLe hH hc]
    exact hcyc c hcH
  · intro v hv hvs
    exact List.mem_filter.mpr ⟨hsrc v hv hvs, by simp⟩

/-- **Footnote 5 of Definition 5.1 (distances)**: under the same hypotheses, every edge of
weight `> H.n` lies on no shortest path from `s`, so `trimHeavyEdges H` has the exact same
distances from `s` as `H`. -/
theorem trimHeavyEdges_dist_eq {H : Graph} (hH : H.IsValid) {s : ℕ}
    (hge : ∀ e ∈ H.edges, -1 ≤ e.2.2)
    (hcyc : ∀ c, H.IsCycle c → (c.length : ℤ) ≤ H.cycleWeight c)
    (hs : s < H.n) (hsrc : ∀ v < H.n, v ≠ s → (s, v, 0) ∈ H.edges)
    {v : ℕ} (hv : v < H.n) :
    (trimHeavyEdges H).dist s v = H.dist s v := by
  have htrim_val : (trimHeavyEdges H).IsValid := filterEdgesLe_isValid hH (H.n : ℤ)
  have hno : ¬ HasNegCycle H := by
    rintro ⟨c, hc, hw⟩
    have := hcyc c hc
    have hpos : 1 ≤ c.length := by
      cases c with | nil => exact absurd rfl hc.1 | cons _ _ => simp
    omega
  apply le_antisymm
  · refine le_iInf₂ fun p hp => ?_
    have hno_simp : ∀ c, ¬ H.IsNegCycle c := fun c hc =>
      hno ((hasNegCycle_iff_exists_isNegCycle H).mpr ⟨c, hc⟩)
    obtain ⟨q, hq, hqnd, hqw⟩ : ∃ q, H.IsPathFromTo s v q ∧ q.Nodup ∧ H.weight q ≤ H.weight p := by
      rcases Graph.exists_simple_or_negCycle hp with ⟨q, hq, hqnd, hqw, _⟩ | ⟨c, hc, _⟩
      · exact ⟨q, hq, hqnd, hqw⟩
      · exact absurd hc (hno_simp c)
    by_cases hall : ∀ e ∈ q.zip q.tail, H.wt e.1 e.2 ≤ (H.n : ℤ)
    · have hq_trim : (trimHeavyEdges H).IsPathFromTo s v q :=
        ⟨filterEdgesLe_isPath_of_le hq.1 hall, hq.2⟩
      have h1 := Graph.dist_le_weight hq_trim
      have hwq : (trimHeavyEdges H).weight q = H.weight q :=
        weight_filterEdgesLe hH (B := (H.n : ℤ)) hq_trim.1
      rw [hwq] at h1
      exact le_trans h1 (by rw [EReal.coe_le_coe_iff]; exact_mod_cast hqw)
    · -- Some edge of `q` has weight `> H.n`; since `q` is simple (`q.length ≤ H.n`) and all
      -- other edges have weight `≥ -1`, `H.weight q > 0 ≥ (trimHeavyEdges H).dist s v`.
      push Not at hall
      obtain ⟨e₀, he₀_mem, he₀_gt⟩ := hall
      have hqlen : q.length ≤ H.n := hq.1.length_le_of_nodup hqnd
      have hq_pos : 0 < H.weight q := by
        -- Sum of `q.zip q.tail`: one element `> H.n`, all others `≥ -1`, length `≤ H.n - 1`
        have hstep : ∀ l : List (ℕ × ℕ),
            (∀ x ∈ l, -1 ≤ H.wt x.1 x.2) →
            (∃ x ∈ l, (H.n : ℤ) < H.wt x.1 x.2) →
            (H.n : ℤ) + 1 - ((l.length - 1 : ℕ) : ℤ) ≤ (l.map fun x => H.wt x.1 x.2).sum := by
          intro l
          induction l with
          | nil => rintro _ ⟨_, hm, _⟩; simp at hm
          | cons a r ih =>
            intro hlow ⟨x, hx, hgt⟩
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_sub_cancel]
            rcases List.mem_cons.mp hx with rfl | hxr
            · have hr_sum : -((r.length : ℤ)) ≤ (r.map fun y => H.wt y.1 y.2).sum := by
                have hlow_r : ∀ y ∈ r, -1 ≤ H.wt y.1 y.2 := fun y hy => hlow y (by simp [hy])
                clear ih hgt hx hlow
                induction r with
                | nil => simp
                | cons b bs ihr =>
                  simp only [List.map_cons, List.sum_cons, List.length_cons]
                  have hb := hlow_r b (by simp)
                  have hrest := ihr (fun y hy => hlow_r y (List.mem_cons_of_mem b hy))
                  push_cast
                  linarith
              omega
            · have ha := hlow a (by simp)
              have hih := ih (fun y hy => hlow y (by simp [hy])) ⟨x, hxr, hgt⟩
              have hr_pos : 1 ≤ r.length := by
                cases r with | nil => simp at hxr | cons _ _ => simp
              omega
        have hzip_low : ∀ x ∈ q.zip q.tail, -1 ≤ H.wt x.1 x.2 := by
          intro x hx
          have hadj : H.Adj x.1 x.2 := by
            -- every consecutive pair of a chain is adjacent
            have hch := hq.1.2.2
            clear hq hqnd hqw hqlen he₀_mem he₀_gt
            induction q with
            | nil => simp at hx
            | cons a r ihq =>
              cases r with
              | nil => simp at hx
              | cons b r' =>
                simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons] at hx
                have h1 := List.isChain_cons_cons.mp hch
                rcases hx with rfl | hx'
                · exact h1.1
                · exact ihq hx' h1.2
          exact hge _ (Graph.mem_edges_wt_of_adj hadj)
        have hlb := hstep (q.zip q.tail) hzip_low ⟨e₀, he₀_mem, he₀_gt⟩
        have hziplen : (q.zip q.tail).length = q.length - 1 := by simp
        rw [hziplen] at hlb
        change (H.n : ℤ) + 1 - ((q.length - 1 - 1 : ℕ) : ℤ) ≤ H.weight q at hlb
        omega
      have htrim_le0 : (trimHeavyEdges H).dist s v ≤ ((0 : ℝ) : EReal) := by
        by_cases hvs : v = s
        · subst hvs; exact Graph.dist_self_le_zero hs
        · have hedge : (s, v, (0 : ℤ)) ∈ (trimHeavyEdges H).edges :=
            List.mem_filter.mpr ⟨hsrc v hv hvs, by simp⟩
          have hp2 := htrim_val.isPathFromTo_pair ⟨0, hedge⟩
          have hd := Graph.dist_le_weight hp2
          have hw2 : (trimHeavyEdges H).weight [s, v] = 0 := by
            rw [Graph.weight_pair, htrim_val.wt_eq_of_mem hedge]
          rw [hw2] at hd
          simpa using hd
      exact le_trans htrim_le0 (by rw [EReal.coe_le_coe_iff]; exact_mod_cast (by omega : (0 : ℤ) ≤ H.weight p))
  · refine le_iInf₂ fun p hp => ?_
    have hpH : H.IsPathFromTo s v p := filterEdgesLe_isPathFromTo_imp hp
    have h1 := Graph.dist_le_weight hpH
    rwa [← weight_filterEdgesLe hH hp.1] at h1

/-- **Footnote 5 of Definition 5.1 (SPT equivalence)**: any shortest-path tree of
`trimHeavyEdges H` from `s` is also a shortest-path tree of `H` from `s`. -/
theorem trimHeavyEdges_isSPT_to_full {H : Graph} (hH : H.IsValid) {s : ℕ}
    (hge : ∀ e ∈ H.edges, -1 ≤ e.2.2)
    (hcyc : ∀ c, H.IsCycle c → (c.length : ℤ) ≤ H.cycleWeight c)
    (hs : s < H.n) (hsrc : ∀ v < H.n, v ≠ s → (s, v, 0) ∈ H.edges)
    {par : ℕ → ℕ} (hspt : (trimHeavyEdges H).IsSPT s par) :
    H.IsSPT s par := by
  have htrim_val : (trimHeavyEdges H).IsValid := filterEdgesLe_isValid hH (H.n : ℤ)
  intro v hr
  have hv : v < H.n := by
    rcases hr with ⟨p, hp⟩
    have hmem : v ∈ p := List.mem_of_getLast? hp.2.2
    exact hp.1.2.1 v hmem
  have hr_trim : (trimHeavyEdges H).Reaches s v := by
    by_cases hvs : v = s
    · subst hvs; exact Graph.reaches_refl hs
    · have hedge : (s, v, (0 : ℤ)) ∈ (trimHeavyEdges H).edges :=
        List.mem_filter.mpr ⟨hsrc v hv hvs, by simp⟩
      exact htrim_val.reaches_of_adj ⟨0, hedge⟩
  obtain ⟨p, hp, hnd, hdist, hpar⟩ := hspt v hr_trim
  refine ⟨p, filterEdgesLe_isPathFromTo_imp hp, hnd, ?_, hpar⟩
  rw [← weight_filterEdgesLe hH (B := (H.n : ℤ)) hp.1]
  change (((trimHeavyEdges H).weight p : ℝ) : EReal) = H.dist s v
  rw [hdist]
  exact trimHeavyEdges_dist_eq hH hge hcyc hs hsrc hv

/-- Counterexample showing why Footnote 5 of Definition 5.1 must *delete* edges of weight `> n`
rather than *cap* them at `n`: on a `4`-vertex graph with source `3` and cycle
`0 → 1 → 2 → 0` of weights `-1, -1, 5` (mean `3/3 = 1`), capping weight `5` to `n = 4` drops
the cycle weight to `2 < 3` (mean `2/3 < 1`), violating `IsRestricted`. -/
theorem capping_not_restricted_example :
    let H : Graph := ⟨4, [(0, 1, -1), (1, 2, -1), (2, 0, 5), (3, 0, 0), (3, 1, 0), (3, 2, 0)]⟩
    let H_cap : Graph := ⟨H.n, H.edges.map fun e => (e.1, e.2.1, min e.2.2 (H.n : ℤ))⟩
    H.IsValid ∧ ¬ H_cap.IsRestricted 3 := by
  refine ⟨by unfold Graph.IsValid; decide, fun hr => ?_⟩
  have hcyc : (⟨4, [(0, 1, -1), (1, 2, -1), (2, 0, 4), (3, 0, 0), (3, 1, 0), (3, 2, 0)]⟩ : Graph).IsCycle
      [0, 1, 2] := by
    refine ⟨by simp, ⟨by simp, by decide, ?_⟩⟩
    simp only [List.take, List.cons_append, List.nil_append, List.isChain_cons_cons,
      List.isChain_singleton, and_true]
    exact ⟨⟨-1, by simp⟩, ⟨-1, by simp⟩, ⟨4, by simp⟩⟩
  have hcap_eq :
      (⟨4, List.map (fun e : ℕ × ℕ × ℤ => (e.1, e.2.1, min e.2.2 ((4 : ℕ) : ℤ)))
        [(0, 1, -1), (1, 2, -1), (2, 0, 5), (3, 0, 0), (3, 1, 0), (3, 2, 0)]⟩ : Graph) =
      ⟨4, [(0, 1, -1), (1, 2, -1), (2, 0, 4), (3, 0, 0), (3, 1, 0), (3, 2, 0)]⟩ := rfl
  dsimp only at hr
  rw [hcap_eq] at hr
  have hle := hr.2.1 [0, 1, 2] hcyc
  have hwt : (⟨4, [(0, 1, -1), (1, 2, -1), (2, 0, 4), (3, 0, 0), (3, 1, 0), (3, 2, 0)]⟩ : Graph).cycleWeight
      [0, 1, 2] = 2 := by decide
  change (3 : ℤ) ≤ _ at hle
  rw [hwt] at hle
  omega

/-! ### Properties of `scaleEdgeWeights`, `buildScaleGraph`, and `checkPotential` -/

theorem scaleEdgeWeights_isValid {G : Graph} (hG : G.IsValid) (W : ℕ) :
    (scaleEdgeWeights G W).IsValid := by
  refine ⟨?_, ?_⟩
  · intro e he
    rcases List.mem_map.mp he with ⟨e', he', rfl⟩
    exact hG.1 e' he'
  · have hmap : ((scaleEdgeWeights G W).edges.map fun e => (e.1, e.2.1)) =
        (G.edges.map fun e => (e.1, e.2.1)) := by
      simp [scaleEdgeWeights, List.map_map, Function.comp_def]
    rw [hmap]
    exact hG.2

theorem scaleEdgeWeights_m (G : Graph) (W : ℕ) : (scaleEdgeWeights G W).m = G.m := by
  simp [Graph.m, scaleEdgeWeights]

theorem scaleEdgeWeights_adj_iff (G : Graph) (W : ℕ) (u v : ℕ) :
    (scaleEdgeWeights G W).Adj u v ↔ G.Adj u v := by
  simp only [Graph.Adj, scaleEdgeWeights, List.mem_map]
  constructor
  · rintro ⟨c, ⟨a, b, w⟩, hm, heq⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl, _⟩
    exact ⟨w, hm⟩
  · rintro ⟨w, hm⟩
    exact ⟨ceilDiv w W + 1, (u, v, w), hm, rfl⟩

theorem scaleEdgeWeights_isPath_iff (G : Graph) (W : ℕ) (p : List ℕ) :
    (scaleEdgeWeights G W).IsPath p ↔ G.IsPath p := by
  have hch : p.IsChain (scaleEdgeWeights G W).Adj ↔ p.IsChain G.Adj := by
    induction p with
    | nil => simp
    | cons a r ih =>
      cases r with
      | nil => simp
      | cons b r' => simp only [List.isChain_cons_cons, scaleEdgeWeights_adj_iff, ih]
  unfold Graph.IsPath
  rw [hch]
  rfl

theorem scaleEdgeWeights_isCycle_iff (G : Graph) (W : ℕ) (c : List ℕ) :
    (scaleEdgeWeights G W).IsCycle c ↔ G.IsCycle c := by
  simp [Graph.IsCycle, scaleEdgeWeights_isPath_iff]

theorem scaleEdgeWeights_wt {G : Graph} (hG : G.IsValid) (W : ℕ) {u v : ℕ} (h : G.Adj u v) :
    (scaleEdgeWeights G W).wt u v = ceilDiv (G.wt u v) W + 1 := by
  have hm := Graph.mem_edges_wt_of_adj h
  exact (scaleEdgeWeights_isValid hG W).wt_eq_of_mem
    (List.mem_map.mpr ⟨(u, v, G.wt u v), hm, rfl⟩)

theorem weight_scaleEdgeWeights_ge {G : Graph} (hG : G.IsValid) {W : ℕ} (hW : 0 < W)
    {p : List ℕ} (hp : G.IsPath p) :
    G.weight p + ((p.length - 1 : ℕ) : ℤ) * (W : ℤ) ≤
      (W : ℤ) * (scaleEdgeWeights G W).weight p := by
  rcases p with _ | ⟨a, rest⟩
  · exact absurd rfl hp.1
  · induction rest generalizing a with
    | nil => simp [Graph.weight_singleton]
    | cons b r ih =>
      have hch := List.isChain_cons_cons.mp hp.2.2
      have hsub : G.IsPath (b :: r) :=
        ⟨by simp, fun x hx => hp.2.1 x (List.mem_cons_of_mem a hx), hch.2⟩
      have hih := ih b hsub
      have hcd := le_mul_ceilDiv (G.wt a b) hW
      rw [Graph.weight_cons_cons, Graph.weight_cons_cons, scaleEdgeWeights_wt hG W hch.1]
      simp only [List.length_cons, Nat.add_sub_cancel] at hih ⊢
      push_cast
      linarith

theorem cycleWeight_scaleEdgeWeights_ge {G : Graph} (hG : G.IsValid) {W : ℕ} (hW : 0 < W)
    {c : List ℕ} (hc : G.IsCycle c) :
    G.cycleWeight c + (c.length : ℤ) * (W : ℤ) ≤
      (W : ℤ) * (scaleEdgeWeights G W).cycleWeight c := by
  obtain ⟨v, hv, hp⟩ := Graph.isCycle_iff.mp hc
  rw [Graph.cycleWeight_eq hv, Graph.cycleWeight_eq hv]
  have h := weight_scaleEdgeWeights_ge hG hW hp
  simpa using h

theorem buildScaleGraph_isValid {G : Graph} (hG : G.IsValid) (W : ℕ) :
    (buildScaleGraph G W).IsValid :=
  addSource_isValid (scaleEdgeWeights_isValid hG W)

theorem buildScaleGraph_edges_ge {G : Graph} {W : ℕ} (hW : 0 < W)
    (hw : ∀ e ∈ G.edges, -(3 * (W : ℤ)) < e.2.2) :
    ∀ e ∈ (buildScaleGraph G W).edges, -1 ≤ e.2.2 := by
  intro e he
  rcases List.mem_append.mp he with h1 | h2
  · rcases List.mem_map.mp h1 with ⟨e', he', rfl⟩
    dsimp only
    have := ceilDiv_ge_neg_two hW (hw e' he')
    omega
  · rcases List.mem_map.mp h2 with ⟨v, _, rfl⟩
    simp

theorem buildScaleGraph_maxWeight_le (G : Graph) {W : ℕ} (hW : 0 < W) :
    (buildScaleGraph G W).maxWeight ≤ G.maxWeight + 2 := by
  rw [buildScaleGraph, addSource_maxWeight]
  refine maxWeight_le fun e he => ?_
  rcases List.mem_map.mp he with ⟨e', he', rfl⟩
  dsimp only
  have h1 := ceilDiv_natAbs_le e'.2.2 hW
  have h2 := natAbs_le_maxWeight he'
  omega

theorem checkPotential_eq_true_iff (H : Graph) (d : ℕ → Option ℤ) :
    checkPotential H d = true ↔
      (∀ v < H.n, (d v).isSome = true) ∧
      (∀ e ∈ H.edges, ∃ du dv, d e.1 = some du ∧ d e.2.1 = some dv ∧ dv ≤ du + e.2.2) := by
  unfold checkPotential
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨hall, hedges⟩
    refine ⟨hall, fun e he => ?_⟩
    have h := hedges e he
    cases h1 : d e.1 with
    | none => simp [h1] at h
    | some du =>
      cases h2 : d e.2.1 with
      | none => simp [h1, h2] at h
      | some dv =>
        rw [h1, h2] at h
        simp only [decide_eq_true_eq] at h
        exact ⟨du, dv, rfl, rfl, h⟩
  · rintro ⟨hall, hedges⟩
    refine ⟨hall, fun e he => ?_⟩
    obtain ⟨du, dv, h1, h2, hle⟩ := hedges e he
    rw [h1, h2]
    simpa using hle

/-! ### Correctness and size bounds of `checkedScale` ([BCF23] `lem:scale`, `alg:scale`) -/

/-- Exact size and weight specification of the single `(H_trim, s_H)` call made by
`checkedScale rs G W`. -/
theorem scaleCall_spec {G : Graph} (hG : G.IsValid) {W : ℕ} (hW : 0 < W)
    (hw : ∀ e ∈ G.edges, -(3 * (W : ℤ)) < e.2.2) :
    let (H, s) := scaleCall G W
    H.IsValid ∧ H.n = G.n + 1 ∧ H.m ≤ G.m + G.n ∧ s = G.n ∧ s < H.n ∧
      (∀ e ∈ H.edges, -1 ≤ e.2.2 ∧ e.2.2 ≤ H.n) := by
  dsimp only [scaleCall]
  have hfull_val := buildScaleGraph_isValid hG W
  refine ⟨filterEdgesLe_isValid hfull_val _, rfl, ?_, rfl, by simp [trimHeavyEdges, filterEdgesLe, buildScaleGraph, addSource, scaleEdgeWeights], ?_⟩
  · calc (trimHeavyEdges (buildScaleGraph G W)).m
        ≤ (buildScaleGraph G W).m := filterEdgesLe_m_le _ _
      _ = G.m + G.n := by rw [buildScaleGraph, addSource_m, scaleEdgeWeights_m]; rfl
  · intro e he
    have hmem := List.mem_filter.mp he
    exact ⟨buildScaleGraph_edges_ge hW hw e hmem.1, by simpa [trimHeavyEdges, filterEdgesLe] using hmem.2⟩

/-- **Deterministic One-Step Scaling (success branch; [BCF23, `lem:scale`])**:
whenever `checkedScale rs G W` returns `some φ`, the adjusted graph `G_φ` has all edge weights
strictly greater than `-2W`, and the potential satisfies `-nW ≤ φ(v) ≤ 0` for all `v < G.n`.
This holds unconditionally (even if `G` contains a negative cycle or `rs` is arbitrary). -/
theorem checkedScale_some {rs : Graph → ℕ → (ℕ → ℕ)} {G : Graph} (hG : G.IsValid)
    {W : ℕ} (hW : 0 < W) (hw : ∀ e ∈ G.edges, -(3 * (W : ℤ)) < e.2.2)
    {φ : ℕ → ℤ} (hres : checkedScale rs G W = some φ) :
    (∀ e ∈ (G.adjust φ).edges, -(2 * (W : ℤ)) < e.2.2) ∧
    (∀ v < G.n, -((G.n * W : ℕ) : ℤ) ≤ φ v ∧ φ v ≤ 0) := by
  unfold checkedScale at hres
  dsimp only at hres
  split_ifs at hres with hchk
  simp only [Option.some.injEq] at hres
  subst hres
  set H_full := buildScaleGraph G W
  set H_trim := trimHeavyEdges H_full
  set par := rs H_trim G.n
  set d := treeDist H_trim G.n par
  obtain ⟨hall, hedges⟩ := (checkPotential_eq_true_iff H_full d).mp hchk
  have htrim_val : H_trim.IsValid := filterEdgesLe_isValid (buildScaleGraph_isValid hG W) _
  have hs_lt : G.n < H_trim.n := by
    simp [H_trim, trimHeavyEdges, filterEdgesLe, H_full, buildScaleGraph, addSource, scaleEdgeWeights]
  have hd_src : d G.n = some 0 := treeDist_self hs_lt par
  constructor
  · intro e he
    rcases List.mem_map.mp he with ⟨⟨u, v, c⟩, hmem, rfl⟩
    dsimp only
    have he_full : (u, v, ceilDiv c W + 1) ∈ H_full.edges :=
      List.mem_append_left _ (List.mem_map.mpr ⟨(u, v, c), hmem, rfl⟩)
    obtain ⟨du, dv, hdu, hdv, htri⟩ := hedges _ he_full
    dsimp only at hdu hdv htri
    rw [hdu, hdv]
    simp only [Option.getD_some]
    have hlt := mul_ceilDiv_lt c hW
    nlinarith
  · intro v hv
    have hsrc_edge : (G.n, v, (0 : ℤ)) ∈ H_full.edges :=
      addSource_source_edge (scaleEdgeWeights G W) hv
    obtain ⟨ds, dv, hds, hdv, htri⟩ := hedges _ hsrc_edge
    dsimp only at hds hdv htri
    rw [hd_src] at hds
    have hds0 : ds = 0 := (Option.some.inj hds).symm
    subst hds0
    dsimp only
    rw [hdv]
    simp only [Option.getD_some]
    have htrim_ge : ∀ e ∈ H_trim.edges, (-1 : ℤ) ≤ e.2.2 := fun e he =>
      buildScaleGraph_edges_ge hW hw e (List.mem_of_mem_filter he)
    have hdv_ge := treeDist_ge_of_edges_ge hs_lt par htrim_ge (by omega) hdv
    have hn_eq : H_trim.n - 1 = G.n := by
      simp [H_trim, trimHeavyEdges, filterEdgesLe, H_full, buildScaleGraph, addSource, scaleEdgeWeights]
    rw [hn_eq] at hdv_ge
    push_cast
    constructor <;> nlinarith

/-- **Deterministic One-Step Scaling (failure branch)**: if `rs` is a valid restricted SSSP
solver and `checkedScale rs G W` returns `none`, then `G` must contain a negative cycle. -/
theorem checkedScale_none_hasNegCycle {rs : Graph → ℕ → (ℕ → ℕ)} (hrs : IsRestrictedSolver rs)
    {G : Graph} (hG : G.IsValid) {W : ℕ} (hW : 0 < W)
    (hw : ∀ e ∈ G.edges, -(3 * (W : ℤ)) < e.2.2)
    (hres : checkedScale rs G W = none) : HasNegCycle G := by
  by_contra hno
  unfold checkedScale at hres
  dsimp only at hres
  set H_full := buildScaleGraph G W
  set H_trim := trimHeavyEdges H_full
  set par := rs H_trim G.n
  set d := treeDist H_trim G.n par
  have hfull_val : H_full.IsValid := buildScaleGraph_isValid hG W
  have htrim_val : H_trim.IsValid := filterEdgesLe_isValid hfull_val _
  have hs_lt : G.n < H_full.n := by
    simp [H_full, buildScaleGraph, addSource, scaleEdgeWeights]
  have hfull_ge : ∀ e ∈ H_full.edges, (-1 : ℤ) ≤ e.2.2 := buildScaleGraph_edges_ge hW hw
  have hfull_cyc : ∀ c, H_full.IsCycle c → (c.length : ℤ) ≤ H_full.cycleWeight c := by
    intro c hc
    have hc_sw : (scaleEdgeWeights G W).IsCycle c :=
      (addSource_isCycle_iff (scaleEdgeWeights_isValid hG W)).mp hc
    have hc_G : G.IsCycle c := (scaleEdgeWeights_isCycle_iff G W c).mp hc_sw
    have hG_ge : 0 ≤ G.cycleWeight c := by
      by_contra hlt; exact hno ⟨c, hc_G, by omega⟩
    have hcw_eq : H_full.cycleWeight c = (scaleEdgeWeights G W).cycleWeight c :=
      cycleWeight_addSource (scaleEdgeWeights_isValid hG W) hc_sw
    have hge := cycleWeight_scaleEdgeWeights_ge hG hW hc_G
    rw [hcw_eq]
    nlinarith
  have hfull_src : ∀ v < H_full.n, v ≠ G.n → (G.n, v, 0) ∈ H_full.edges := by
    intro v hv hne
    have hv' : v < G.n := by
      simp [H_full, buildScaleGraph, addSource, scaleEdgeWeights] at hv; omega
    exact addSource_source_edge (scaleEdgeWeights G W) hv'
  have hrest : H_trim.IsRestricted G.n :=
    trimHeavyEdges_isRestricted hfull_val hfull_ge hfull_cyc hs_lt hfull_src
  have hspt_trim : H_trim.IsSPT G.n par := by
    unfold IsRestrictedSolver at hrs
    exact hrs H_trim G.n htrim_val hrest
  -- Every vertex `< H_full.n` is reached in `H_trim`, and `d v = H_full.dist G.n v`
  have hd_eq : ∀ v < H_full.n, ∃ dv, d v = some dv ∧ H_full.dist G.n v = ((dv : ℝ) : EReal) := by
    intro v hv
    have hr_trim : H_trim.Reaches G.n v := by
      by_cases hvs : v = G.n
      · subst hvs; exact Graph.reaches_refl hs_lt
      · exact htrim_val.reaches_of_adj ⟨0, hrest.2.2.2 v hv hvs⟩
    obtain ⟨dv, hdv, hdist_trim⟩ := treeDist_isSome_of_isSPT_reaches hspt_trim hv hr_trim
    refine ⟨dv, hdv, ?_⟩
    rw [← trimHeavyEdges_dist_eq hfull_val hfull_ge hfull_cyc hs_lt hfull_src hv]
    exact hdist_trim
  have hchk : checkPotential H_full d = true := by
    rw [checkPotential_eq_true_iff]
    refine ⟨fun v hv => by obtain ⟨dv, hdv, _⟩ := hd_eq v hv; simp [hdv], fun e he => ?_⟩
    have hu_lt := (hfull_val.1 e he).1
    have hv_lt := (hfull_val.1 e he).2
    obtain ⟨du, hdu, hdist_u⟩ := hd_eq e.1 hu_lt
    obtain ⟨dv, hdv, hdist_v⟩ := hd_eq e.2.1 hv_lt
    have hadj : H_full.Adj e.1 e.2.1 := ⟨e.2.2, he⟩
    have htri := dist_triangle_int hfull_val hdist_u hdist_v hadj
    rw [hfull_val.wt_eq_of_mem he] at htri
    exact ⟨du, dv, hdu, hdv, htri⟩
  simp [hchk] at hres

end NegSSSP.Reduction
