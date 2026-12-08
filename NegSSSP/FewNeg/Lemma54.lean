module

public import NegSSSP.Graph.Defs
public import NegSSSP.Graph.SCC
import NegSSSP.Graph.Potential
import Mathlib.Tactic.Linarith

/-!
# Lemma 5.4: SSSP when edges inside SCCs have nonnegative weight

This file formalizes the model and proof of Lemma 5.4 (Section 5.1, proved in Appendix A) of
B. Haeupler, Y. Jiang and T. Saranurak, *Deterministic Negative-Weight Shortest Paths in Nearly
Linear Time via Path Covers* (arXiv:2511.08551v1):

> **Lemma 5.4.** Given a directed graph `G = (V, E, w)` where `w(u, v) ≥ 0` for every edge `(u, v)`
> with `u, v` in the same SCC of `G`, there is a deterministic `O(m log n)`-time algorithm for SSSP
> on `G`.

The proof in Appendix A takes the SCCs `V_1, …, V_z` of `G` in a topological order of the
condensation DAG, defines the potential `φ(v) = -W · i` for `v ∈ V_i`, observes that every edge of
`G_φ` has nonnegative weight (splitting into the intra-SCC case `u, v ∈ V_i` and the cross-SCC case
`u ∈ V_i, v ∈ V_j` with `i < j`), runs Dijkstra's algorithm on `G_φ`, and recovers `dist_G(s, ·)`
and a shortest-path tree of `G` via Johnson's Lemma 3.1 (`Graph.lemma_3_1`).

Here `W` is taken to be `G.maxWeight`, the largest absolute value of any edge weight of `G`
(matching Section 3, "edge weights are integers within the range `[-W, W]`"). The nonnegativity
lemma `sccPotential_adjust_isNonneg` is also proved for any `W : ℕ` satisfying `-W ≤ w(e)` for
every edge `e` (so taking `W` to be the largest absolute value of a negative weight suffices as
well).

The SCC topological numbering (`IsTopoSCC`) and Dijkstra's output on `G_φ` are parameters of the
model, used only through their specifications. Non-vacuity (existence of `comp` and of a
shortest-path tree on any valid nonnegative graph) is proved in `NegSSSP/FewNeg/ToolExistence.lean`.
We also prove the potential and adjusted-weight bounds needed by the Word-RAM programs
(`|φ(v)| ≤ W · n` and adjusted weights at most `W · (n + 1)`).
-/

namespace NegSSSP.FewNeg

open NegSSSP

/-! ## Public definitions for the Lemma 5.4 model -/

@[expose] public section

/-- The SCC potential `φ(v) = -W · comp(v)` of Appendix A (Proof of Lemma 5.4). -/
def sccPotential (W : ℕ) (comp : ℕ → ℕ) (v : ℕ) : ℤ :=
  -(W : ℤ) * (comp v : ℤ)

/-- The potential of Lemma 5.4 with `W = G.maxWeight` (the largest absolute value of any edge
weight of `G`, Section 3). -/
def lemma54Potential (G : Graph) (comp : ℕ → ℕ) (v : ℕ) : ℤ :=
  sccPotential G.maxWeight comp v

/-- The distance function returned by the model of Lemma 5.4 from Dijkstra's distances `dφ` on
`G_φ`, inverting Lemma 3.1: `d_G(s, u) = d_{G_φ}(s, u) + φ(u) - φ(s)`. -/
noncomputable def lemma54Dist (φ : ℕ → ℤ) (s : ℕ) (dφ : ℕ → EReal) (u : ℕ) : EReal :=
  dφ u + (((φ u - φ s : ℤ) : ℝ) : EReal)

end

/-! ## Public theorems: Lemma 5.4 and size/potential bounds -/

public section

/-- `G_φ` has the same number of vertices as `G`. -/
theorem lemma54_adjust_n (G : Graph) (φ : ℕ → ℤ) : (G.adjust φ).n = G.n := rfl

/-- `G_φ` has the same number of edges as `G`. -/
theorem lemma54_adjust_m (G : Graph) (φ : ℕ → ℤ) : (G.adjust φ).m = G.m := by
  simp [Graph.m, Graph.adjust]

/-- Adjusting weights preserves graph validity. -/
theorem lemma54_adjust_isValid {G : Graph} (hG : G.IsValid) (φ : ℕ → ℤ) :
    (G.adjust φ).IsValid :=
  hG.adjust φ

/-- **Lemma 5.4, nonnegativity of `G_φ`** (Appendix A, general `W`): if every intra-SCC edge has
nonnegative weight, every edge weight is at least `-W`, and `comp` is a topological SCC numbering
of `G`, then every edge of `G_φ` with `φ(v) = -W · comp(v)` has nonnegative weight.

Follows the paper's two cases:
1. `u` and `v` lie in the same SCC (`comp u = comp v`): `w_φ(u, v) = w(u, v) ≥ 0`.
2. `u` and `v` lie in different SCCs (`comp u < comp v`):
   `w_φ(u, v) = w(u, v) + W · (comp v - comp u) ≥ w(u, v) + W ≥ 0`. -/
theorem sccPotential_adjust_isNonneg {G : Graph} (hG : G.IsValid)
    (hscc : ∀ e ∈ G.edges, e.2.1 ∈ G.scc e.1 → 0 ≤ e.2.2)
    {W : ℕ} (hW : ∀ e ∈ G.edges, -(W : ℤ) ≤ e.2.2)
    {comp : ℕ → ℕ} (htopo : G.IsTopoSCC comp) :
    (G.adjust (sccPotential W comp)).IsNonneg := by
  intro e' he'
  rcases List.mem_map.1 he' with ⟨e, he, rfl⟩
  dsimp only [sccPotential]
  have hlt := hG.1 e he
  by_cases hsame : e.2.1 ∈ G.scc e.1
  · -- Case 1: `u, v` in the same SCC (`comp u = comp v`).
    have hcomp : comp e.1 = comp e.2.1 := (htopo.1 e.1 hlt.1 e.2.1 hlt.2).2 hsame
    have hw : 0 ≤ e.2.2 := hscc e he hsame
    rw [hcomp]
    linarith
  · -- Case 2: `u, v` in different SCCs (`comp u < comp v`).
    have hcomp : comp e.1 < comp e.2.1 := htopo.2 e.1 hlt.1 e.2.1 hlt.2 ⟨e.2.2, he⟩ hsame
    have hw : -(W : ℤ) ≤ e.2.2 := hW e he
    have hdiff : (1 : ℤ) ≤ (comp e.2.1 : ℤ) - (comp e.1 : ℤ) := by omega
    have hmul : (W : ℤ) ≤ (W : ℤ) * ((comp e.2.1 : ℤ) - (comp e.1 : ℤ)) :=
      le_mul_of_one_le_right (Int.natCast_nonneg W) hdiff
    linarith

/-- Specialization of `sccPotential_adjust_isNonneg` to `W = G.maxWeight`. -/
theorem lemma54Potential_adjust_isNonneg {G : Graph} (hG : G.IsValid)
    (hscc : ∀ e ∈ G.edges, e.2.1 ∈ G.scc e.1 → 0 ≤ e.2.2)
    {comp : ℕ → ℕ} (htopo : G.IsTopoSCC comp) :
    (G.adjust (lemma54Potential G comp)).IsNonneg := by
  refine sccPotential_adjust_isNonneg hG hscc ?_ htopo
  intro e he
  have hwt : G.wt e.1 e.2.1 = e.2.2 := hG.wt_eq_of_mem he
  have habs := Graph.natAbs_wt_le_maxWeight G e.1 e.2.1
  rw [hwt] at habs
  omega

/-- Under the premise of Lemma 5.4, every (possibly non-simple) cycle of `G` has nonnegative
weight, because `G_φ` is nonnegative and potential adjustment preserves cycle weights. -/
theorem lemma54_cycleWeight_nonneg {G : Graph} (hG : G.IsValid)
    (hscc : ∀ e ∈ G.edges, e.2.1 ∈ G.scc e.1 → 0 ≤ e.2.2)
    {comp : ℕ → ℕ} (htopo : G.IsTopoSCC comp) :
    ∀ c, G.IsCycle c → 0 ≤ G.cycleWeight c := by
  intro c hc
  set φ := lemma54Potential G comp
  have hnn : (G.adjust φ).IsNonneg := lemma54Potential_adjust_isNonneg hG hscc htopo
  rw [← Graph.cycleWeight_adjust φ hc]
  exact Graph.weight_nonneg_of_isNonneg hnn (c ++ c.take 1)

/-- Under the premise of Lemma 5.4, `G` has no negative cycle. -/
theorem lemma54_no_negCycle {G : Graph} (hG : G.IsValid)
    (hscc : ∀ e ∈ G.edges, e.2.1 ∈ G.scc e.1 → 0 ≤ e.2.2)
    {comp : ℕ → ℕ} (htopo : G.IsTopoSCC comp) :
    ∀ c, ¬ G.IsNegCycle c :=
  Graph.no_negCycle_of_adjust_isNonneg (lemma54Potential_adjust_isNonneg hG hscc htopo)

/-- Distances-only form of `lemma_5_4`, used when only distances (and not a shortest-path tree) are
needed, such as inside Lemma 5.5 on the layered graph `G'`. -/
theorem lemma_5_4_dist {G : Graph} (hG : G.IsValid)
    (hscc : ∀ e ∈ G.edges, e.2.1 ∈ G.scc e.1 → 0 ≤ e.2.2)
    {comp : ℕ → ℕ} (htopo : G.IsTopoSCC comp)
    (s : ℕ) {dφ : ℕ → EReal}
    (hdφ : ∀ u < G.n, dφ u = (G.adjust (lemma54Potential G comp)).dist s u) :
    (G.adjust (lemma54Potential G comp)).IsNonneg ∧
      (∀ c, ¬ G.IsNegCycle c) ∧
      (∀ u < G.n, lemma54Dist (lemma54Potential G comp) s dφ u = G.dist s u) := by
  set φ := lemma54Potential G comp
  refine ⟨lemma54Potential_adjust_isNonneg hG hscc htopo,
    lemma54_no_negCycle hG hscc htopo, ?_⟩
  intro u hu
  unfold lemma54Dist
  rw [hdφ u hu, (Graph.lemma_3_1 G φ s).1 u]
  cases G.dist s u with
  | bot => simp [EReal.bot_add, EReal.bot_sub]
  | top => rw [EReal.top_add_coe, EReal.top_sub_coe, EReal.top_add_coe]
  | coe a =>
    rw [← EReal.coe_add, ← EReal.coe_sub, ← EReal.coe_add]
    congr 1
    push_cast
    ring

/-- **Lemma 5.4** (Section 5.1, Appendix A): model correctness.

Given a valid graph `G` in which every edge `(u, v)` with `u, v` in the same SCC has `w(u, v) ≥ 0`,
a topological SCC numbering `comp` of `G`, and the output `(dφ, par)` of Dijkstra's algorithm from
`s` on the adjusted graph `G_φ` (with `φ(v) = -W · comp(v)` and `W = G.maxWeight`), we have:
1. Every edge of `G_φ` has nonnegative weight (so Dijkstra's precondition holds).
2. `G` has no negative cycle.
3. For every vertex `u < G.n`, `lemma54Dist φ s dφ u = G.dist s u`.
4. `par` is a shortest-path tree of `G` from `s`. -/
theorem lemma_5_4 {G : Graph} (hG : G.IsValid)
    (hscc : ∀ e ∈ G.edges, e.2.1 ∈ G.scc e.1 → 0 ≤ e.2.2)
    {comp : ℕ → ℕ} (htopo : G.IsTopoSCC comp)
    (s : ℕ) {dφ : ℕ → EReal} {par : ℕ → ℕ}
    (hdφ : ∀ u < G.n, dφ u = (G.adjust (lemma54Potential G comp)).dist s u)
    (hpar : (G.adjust (lemma54Potential G comp)).IsSPT s par) :
    (G.adjust (lemma54Potential G comp)).IsNonneg ∧
      (∀ c, ¬ G.IsNegCycle c) ∧
      (∀ u < G.n, lemma54Dist (lemma54Potential G comp) s dφ u = G.dist s u) ∧
      G.IsSPT s par := by
  obtain ⟨hnn, hno, hdist⟩ := lemma_5_4_dist hG hscc htopo s hdφ
  exact ⟨hnn, hno, hdist, ((Graph.lemma_3_1 G (lemma54Potential G comp) s).2 hno par).1 hpar⟩

/-! ## Bounds on potential values and adjusted weights (for Word-RAM programs) -/

/-- When `comp v ≤ G.n`, the potential `sccPotential W comp v` has absolute value at most `W · n`. -/
theorem sccPotential_abs_le {G : Graph} {W : ℕ} {comp : ℕ → ℕ} {v : ℕ}
    (hcomp : comp v ≤ G.n) :
    |sccPotential W comp v| ≤ (W : ℤ) * (G.n : ℤ) := by
  unfold sccPotential
  rw [abs_mul, abs_neg, abs_of_nonneg (Int.natCast_nonneg W),
    abs_of_nonneg (Int.natCast_nonneg (comp v))]
  exact mul_le_mul_of_nonneg_left (Int.ofNat_le.2 hcomp) (Int.natCast_nonneg W)

/-- Natural-number version of `sccPotential_abs_le`: `(sccPotential W comp v).natAbs ≤ W * G.n`. -/
theorem sccPotential_natAbs_le {G : Graph} {W : ℕ} {comp : ℕ → ℕ} {v : ℕ}
    (hcomp : comp v ≤ G.n) :
    (sccPotential W comp v).natAbs ≤ W * G.n := by
  unfold sccPotential
  simp only [Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_natCast]
  exact Nat.mul_le_mul_left W hcomp

/-- When `comp v ≤ G.n`, `|lemma54Potential G comp v| ≤ G.maxWeight · G.n`. -/
theorem lemma54Potential_abs_le {G : Graph} {comp : ℕ → ℕ} {v : ℕ}
    (hcomp : comp v ≤ G.n) :
    |lemma54Potential G comp v| ≤ (G.maxWeight : ℤ) * (G.n : ℤ) :=
  sccPotential_abs_le hcomp

/-- Natural-number version: `(lemma54Potential G comp v).natAbs ≤ G.maxWeight * G.n`. -/
theorem lemma54Potential_natAbs_le {G : Graph} {comp : ℕ → ℕ} {v : ℕ}
    (hcomp : comp v ≤ G.n) :
    (lemma54Potential G comp v).natAbs ≤ G.maxWeight * G.n :=
  sccPotential_natAbs_le hcomp

/-- Every edge weight of `G_φ` in Lemma 5.4 lies in `[0, W · (n + 1)]` when `comp v ≤ G.n`. -/
theorem lemma54_adjust_weight_bounds {G : Graph} (hG : G.IsValid)
    (hscc : ∀ e ∈ G.edges, e.2.1 ∈ G.scc e.1 → 0 ≤ e.2.2)
    {comp : ℕ → ℕ} (htopo : G.IsTopoSCC comp) (hbound : ∀ v < G.n, comp v ≤ G.n) :
    ∀ e' ∈ (G.adjust (lemma54Potential G comp)).edges,
      0 ≤ e'.2.2 ∧ e'.2.2 ≤ (G.maxWeight : ℤ) * ((G.n : ℤ) + 1) := by
  intro e' he'
  refine ⟨lemma54Potential_adjust_isNonneg hG hscc htopo e' he', ?_⟩
  rcases List.mem_map.1 he' with ⟨e, he, rfl⟩
  dsimp only [lemma54Potential, sccPotential]
  have hlt := hG.1 e he
  have hw : e.2.2 ≤ (G.maxWeight : ℤ) := by
    have h1 : G.wt e.1 e.2.1 = e.2.2 := hG.wt_eq_of_mem he
    have h2 := Graph.natAbs_wt_le_maxWeight G e.1 e.2.1
    rw [h1] at h2
    omega
  have hcv : (comp e.2.1 : ℤ) ≤ (G.n : ℤ) := Int.ofNat_le.2 (hbound e.2.1 hlt.2)
  have hcu : (0 : ℤ) ≤ (comp e.1 : ℤ) := Int.natCast_nonneg _
  have hmul : (G.maxWeight : ℤ) * ((comp e.2.1 : ℤ) - (comp e.1 : ℤ)) ≤
      (G.maxWeight : ℤ) * (G.n : ℤ) :=
    mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg G.maxWeight)
  linarith

/-- The maximum edge weight of `G_φ` in Lemma 5.4 is at most `G.maxWeight * (G.n + 1)`. -/
theorem lemma54_adjust_maxWeight_le {G : Graph} (hG : G.IsValid)
    (hscc : ∀ e ∈ G.edges, e.2.1 ∈ G.scc e.1 → 0 ≤ e.2.2)
    {comp : ℕ → ℕ} (htopo : G.IsTopoSCC comp) (hbound : ∀ v < G.n, comp v ≤ G.n) :
    (G.adjust (lemma54Potential G comp)).maxWeight ≤ G.maxWeight * (G.n + 1) := by
  refine Graph.maxWeight_le fun e' he' => ?_
  have ⟨h0, hle⟩ := lemma54_adjust_weight_bounds hG hscc htopo hbound e' he'
  have hnat : (e'.2.2.natAbs : ℤ) ≤ ((G.maxWeight * (G.n + 1) : ℕ) : ℤ) := by
    rw [Int.natAbs_of_nonneg h0]
    push_cast
    exact hle
  exact Int.ofNat_le.1 hnat

end

end NegSSSP.FewNeg
