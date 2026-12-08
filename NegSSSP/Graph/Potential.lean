module

public import NegSSSP.Graph.NegCycle
public import Mathlib.Data.EReal.Operations

/-!
# Potentials and Lemma 3.1 (Johnson)

This file proves the properties of potential adjustment `G.adjust φ` (Section 3 of the paper) and
Johnson's Lemma 3.1:

* Telescoping of path weights under `G.adjust φ`: `w_φ(p) = w(p) + φ(s) - φ(t)`.
* Invariance of cycle weights and negative cycles under `G.adjust φ`.
* **Lemma 3.1** (`lemma_3_1`): for every potential `φ : ℕ → ℤ`,
  `dist_{G_φ}(s, u) = dist_G(s, u) + φ(s) - φ(u)` in `EReal`, and if `G` has no negative cycle,
  `par` is a shortest-path tree of `G_φ` from `s` if and only if it is one of `G`.
* Existence of a feasible potential implies no negative cycle, and finite distances from a source
  give a feasible potential.
-/

namespace NegSSSP.Graph

public section

/-! ## Algebraic properties of `adjust` -/

/-- Adjusting by the zero potential leaves `G` unchanged. -/
theorem adjust_zero (G : Graph) : G.adjust (fun _ => 0) = G := by
  cases G with
  | mk n edges =>
    simp [Graph.adjust]

/-- Composing two potential adjustments adds the potentials. -/
theorem adjust_adjust (G : Graph) (φ ψ : ℕ → ℤ) :
    (G.adjust φ).adjust ψ = G.adjust (fun v => φ v + ψ v) := by
  cases G with
  | mk n edges =>
    simp only [Graph.adjust, List.map_map, Graph.mk.injEq, true_and]
    congr 1
    funext e
    simp only [Function.comp_apply, Prod.mk.injEq, true_and]
    omega

/-! ## Weights of paths and cycles under `adjust` -/

/-- The weight of a path `p` from `s` to `t` in `G.adjust φ` is `G.weight p + φ s - φ t`. -/
theorem weight_adjust {G : Graph} (φ : ℕ → ℤ) {s t : ℕ} {p : List ℕ}
    (hp : G.IsPathFromTo s t p) :
    (G.adjust φ).weight p = G.weight p + φ s - φ t := by
  induction p generalizing s with
  | nil => exact absurd rfl hp.1.1
  | cons a rest ih =>
    have ha : a = s := Option.some.inj hp.2.1
    subst ha
    cases rest with
    | nil =>
      have ht : a = t := Option.some.inj hp.2.2
      subst ht
      simp
    | cons b rest =>
      have ⟨_, hadj, hrest⟩ := isPath_cons_cons.1 hp.1
      have hrest_ft : G.IsPathFromTo b t (b :: rest) :=
        ⟨hrest, rfl, by simpa using hp.2.2⟩
      rw [weight_cons_cons, weight_cons_cons, wt_adjust_of_adj φ hadj, ih hrest_ft]
      omega

/-- Cycles of `G.adjust φ` are the cycles of `G`. -/
theorem isCycle_adjust {G : Graph} (φ : ℕ → ℤ) {c : List ℕ} :
    (G.adjust φ).IsCycle c ↔ G.IsCycle c := by
  simp only [Graph.IsCycle, isPath_adjust]

/-- Every cycle keeps its weight under potential adjustment. -/
theorem cycleWeight_adjust {G : Graph} (φ : ℕ → ℤ) {c : List ℕ} (hc : G.IsCycle c) :
    (G.adjust φ).cycleWeight c = G.cycleWeight c := by
  obtain ⟨v, hv, hp⟩ := isCycle_iff.1 hc
  have hpft : G.IsPathFromTo v v (c ++ [v]) :=
    ⟨hp, by rw [List.head?_append_of_ne_nil _ hc.1]; exact hv, by simp⟩
  rw [cycleWeight_eq hv, cycleWeight_eq hv, weight_adjust φ hpft]
  omega

/-- Potential adjustment preserves simple negative cycles. -/
theorem isNegCycle_adjust {G : Graph} (φ : ℕ → ℤ) {c : List ℕ} :
    (G.adjust φ).IsNegCycle c ↔ G.IsNegCycle c := by
  simp only [isNegCycle_iff, isCycle_adjust]
  constructor
  · rintro ⟨hc, hnd, hw⟩
    rw [cycleWeight_adjust φ hc] at hw
    exact ⟨hc, hnd, hw⟩
  · rintro ⟨hc, hnd, hw⟩
    refine ⟨hc, hnd, ?_⟩
    rwa [cycleWeight_adjust φ hc]

/-! ## Distances, shortest paths and Lemma 3.1 -/

private lemma ereal_add_coe_sub_coe (x : EReal) (a b : ℝ) :
    x + (a : EReal) - (b : EReal) = x + ((a - b : ℝ) : EReal) := by
  induction x with
  | bot => simp [EReal.bot_add, EReal.bot_sub]
  | top => rw [EReal.top_add_coe, EReal.top_sub_coe, EReal.top_add_coe]
  | coe r =>
    simp only [← EReal.coe_add, ← EReal.coe_sub]
    congr 1
    ring

private lemma ereal_le_add_coe_iff {x y : EReal} {c : ℝ} :
    x ≤ y + (c : EReal) ↔ x - (c : EReal) ≤ y := by
  induction x with
  | bot => simp [EReal.bot_sub]
  | top =>
    rw [EReal.top_sub_coe]
    induction y with
    | bot => simp [EReal.bot_add]
    | top => simp
    | coe r => simp [← EReal.coe_add]
  | coe a =>
    induction y with
    | bot => simp [← EReal.coe_sub, EReal.bot_add]
    | top => simp
    | coe b =>
      simp only [← EReal.coe_sub, ← EReal.coe_add, EReal.coe_le_coe_iff]
      exact sub_le_iff_le_add.symm

private lemma ereal_add_coe_inj {x y : EReal} {c : ℝ} :
    x + (c : EReal) = y + (c : EReal) ↔ x = y := by
  constructor
  · intro h
    have h1 := congrArg (· - (c : EReal)) h
    simpa only [EReal.add_sub_cancel_right] using h1
  · intro h
    rw [h]

/-- Distance formula under potential adjustment (integer shift form):
`dist_{G_φ}(s, u) = dist_G(s, u) + (φ(s) - φ(u))`. -/
theorem dist_adjust_add (G : Graph) (φ : ℕ → ℤ) (s u : ℕ) :
    (G.adjust φ).dist s u = G.dist s u + (((φ s - φ u : ℤ) : ℝ) : EReal) := by
  set c : ℝ := ((φ s - φ u : ℤ) : ℝ)
  apply le_antisymm
  · rw [ereal_le_add_coe_iff, le_dist_iff]
    intro p hp
    rw [← ereal_le_add_coe_iff]
    have hle := dist_le_weight ((isPathFromTo_adjust φ).2 hp)
    rw [weight_adjust φ hp] at hle
    refine le_trans hle (le_of_eq ?_)
    simp only [c, ← EReal.coe_add]
    congr 1
    push_cast
    ring
  · rw [le_dist_iff]
    intro p hp
    have hp' := (isPathFromTo_adjust φ).1 hp
    rw [weight_adjust φ hp']
    refine le_trans (add_le_add_left (dist_le_weight hp') _) (le_of_eq ?_)
    simp only [c, ← EReal.coe_add]
    congr 1
    push_cast
    ring

/-- Distance formula under potential adjustment:
`dist_{G_φ}(s, u) = dist_G(s, u) + φ(s) - φ(u)` in `EReal`. -/
theorem dist_adjust (G : Graph) (φ : ℕ → ℤ) (s u : ℕ) :
    (G.adjust φ).dist s u = G.dist s u + ((φ s : ℝ) : EReal) - ((φ u : ℝ) : EReal) := by
  rw [dist_adjust_add, ereal_add_coe_sub_coe]
  push_cast
  rfl

/-- Distance formula in induced subgraphs under potential adjustment. -/
theorem distIn_adjust (G : Graph) (φ : ℕ → ℤ) (A : Set ℕ) (s u : ℕ) :
    (G.adjust φ).distIn A s u = G.distIn A s u + ((φ s : ℝ) : EReal) - ((φ u : ℝ) : EReal) := by
  rw [ereal_add_coe_sub_coe]
  set c : ℝ := (φ s : ℝ) - (φ u : ℝ)
  apply le_antisymm
  · rw [ereal_le_add_coe_iff, le_distIn_iff]
    intro p hp hA
    rw [← ereal_le_add_coe_iff]
    have hle := distIn_le_weight ((isPathFromTo_adjust φ).2 hp) hA
    rw [weight_adjust φ hp] at hle
    refine le_trans hle (le_of_eq ?_)
    simp only [c, ← EReal.coe_add]
    congr 1
    push_cast
    ring
  · rw [le_distIn_iff]
    intro p hp hA
    have hp' := (isPathFromTo_adjust φ).1 hp
    rw [weight_adjust φ hp']
    refine le_trans (add_le_add_left (distIn_le_weight hp' hA) _) (le_of_eq ?_)
    simp only [c, ← EReal.coe_add]
    congr 1
    push_cast
    ring

/-- Potential adjustment preserves shortest paths. -/
theorem isShortestPath_adjust {G : Graph} (φ : ℕ → ℤ) {s t : ℕ} {p : List ℕ} :
    (G.adjust φ).IsShortestPath s t p ↔ G.IsShortestPath s t p := by
  simp only [Graph.IsShortestPath, isPathFromTo_adjust, dist_adjust_add]
  constructor
  · rintro ⟨hp, hw⟩
    refine ⟨hp, ?_⟩
    rw [weight_adjust φ hp] at hw
    have heq : (((G.weight p + φ s - φ t : ℤ) : ℝ) : EReal) =
        ((G.weight p : ℝ) : EReal) + (((φ s - φ t : ℤ) : ℝ) : EReal) := by
      rw [← EReal.coe_add]
      congr 1
      push_cast
      ring
    rw [heq] at hw
    exact ereal_add_coe_inj.1 hw
  · rintro ⟨hp, hw⟩
    refine ⟨hp, ?_⟩
    rw [weight_adjust φ hp]
    have heq : (((G.weight p + φ s - φ t : ℤ) : ℝ) : EReal) =
        ((G.weight p : ℝ) : EReal) + (((φ s - φ t : ℤ) : ℝ) : EReal) := by
      rw [← EReal.coe_add]
      congr 1
      push_cast
      ring
    rw [heq, hw]

/-- Potential adjustment preserves shortest-path trees. -/
theorem isSPT_adjust (G : Graph) (φ : ℕ → ℤ) (s : ℕ) (par : ℕ → ℕ) :
    (G.adjust φ).IsSPT s par ↔ G.IsSPT s par := by
  simp only [Graph.IsSPT, reaches_adjust]
  refine forall₂_congr fun v _ => exists_congr fun p => ?_
  have hsp : (G.adjust φ).IsPathFromTo s v p ∧ (((G.adjust φ).weight p : ℝ) : EReal) =
      (G.adjust φ).dist s v ↔
      G.IsPathFromTo s v p ∧ ((G.weight p : ℝ) : EReal) = G.dist s v :=
    isShortestPath_adjust φ
  tauto

/-- **Lemma 3.1** (Johnson, Section 3):
> Let `G` be a graph and `φ : V → ℤ` be a potential function. If `G` has no negative cycle, a
> subgraph is a shortest-path tree of `G` iff it is a shortest-path tree of `G_φ`. More precisely,
> let `d^s_G(u)` be the distance in `G` from `s` to `u`, then
> `d^s_{G_φ}(u) = d^s_G(u) + φ(s) - φ(u)`.

States the distance formula and the shortest-path tree equivalence as its two parts. -/
theorem lemma_3_1 (G : Graph) (φ : ℕ → ℤ) (s : ℕ) :
    (∀ u, (G.adjust φ).dist s u = G.dist s u + ((φ s : ℝ) : EReal) - ((φ u : ℝ) : EReal)) ∧
      ((∀ c, ¬ G.IsNegCycle c) → ∀ par, (G.adjust φ).IsSPT s par ↔ G.IsSPT s par) :=
  ⟨fun u => dist_adjust G φ s u, fun _ par => isSPT_adjust G φ s par⟩

/-! ## Feasible potentials -/

/-- If a potential `φ` makes all adjusted edge weights nonnegative, then `G` has no negative
cycle. -/
theorem no_negCycle_of_adjust_isNonneg {G : Graph} {φ : ℕ → ℤ} (h : (G.adjust φ).IsNonneg) :
    ∀ c, ¬ G.IsNegCycle c := by
  intro c hc
  exact no_negCycle_of_isNonneg h c ((isNegCycle_adjust φ).2 hc)

/-- In a valid graph, if `d v` equals the distance from `s` to `v` for every vertex `v < G.n`,
then adjusting by `d` gives nonnegative edge weights. -/
theorem IsValid.isNonneg_adjust_of_dist {G : Graph} (hG : G.IsValid) {s : ℕ} {d : ℕ → ℤ}
    (hd : ∀ v < G.n, G.dist s v = ((d v : ℝ) : EReal)) : (G.adjust d).IsNonneg := by
  intro e he
  simp only [Graph.adjust, List.mem_map] at he
  obtain ⟨⟨u, v, c⟩, hmem, rfl⟩ := he
  have hu : u < G.n := hG.fst_lt hmem
  have hv : v < G.n := hG.snd_lt hmem
  have hwt : G.wt u v = c := hG.wt_eq_of_mem hmem
  have htri := hG.dist_le_dist_add_wt (s := s) ⟨c, hmem⟩
  rw [hd u hu, hd v hv, hwt, ← EReal.coe_add, EReal.coe_le_coe_iff] at htri
  have hle : d v ≤ d u + c := by exact_mod_cast htri
  simp only
  omega

end

end NegSSSP.Graph
