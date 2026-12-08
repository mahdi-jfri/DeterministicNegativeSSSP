module

public import NegSSSP.Reduction.GraphOps

import NegSSSP.Graph.Path
import NegSSSP.Graph.Dist
import NegSSSP.Graph.NegCycle
import NegSSSP.Graph.Potential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reduction-specific graph transformations

This file proves validity, adjacency, path, cycle, weight, and `maxWeight` lemmas for the
reduction-specific graph transformations:

* `scaleWeights` (multiplying weights by `k : ℕ`),
* `shiftWeights` (adding `M : ℤ` to every weight, i.e., `G^{+M}`),
* `addSource` (adding a vertex `G.n` with weight-`0` edges to `0, …, G.n - 1`),
* `filterEdgesLe` (keeping only edges of weight at most `B`),

together with reduction-specific weight bounds for `Graph.adjust` and `Graph.posPart`
(the general lemmas for `Graph.adjust` and `Graph.posPart`, including Johnson's Lemma 3.1,
are imported from `NegSSSP/Graph/`).
-/

public section

namespace NegSSSP.Reduction

open NegSSSP
open NegSSSP.Graph

/-! ## Reduction-specific lemmas for `adjust` and `posPart` -/

theorem adjust_m (G : Graph) (φ : ℕ → ℤ) : (G.adjust φ).m = G.m := by
  simp [Graph.m, Graph.adjust]

theorem hasNegCycle_adjust_iff (G : Graph) (φ : ℕ → ℤ) :
    HasNegCycle (G.adjust φ) ↔ HasNegCycle G := by
  rw [hasNegCycle_iff_exists_isNegCycle, hasNegCycle_iff_exists_isNegCycle]
  simp only [Graph.isNegCycle_adjust]

theorem adjust_maxWeight_le_of_nonpos {G : Graph} (hG : G.IsValid) {φ : ℕ → ℤ} {B : ℕ}
    (hφ : ∀ v < G.n, -(B : ℤ) ≤ φ v ∧ φ v ≤ 0) :
    (G.adjust φ).maxWeight ≤ G.maxWeight + B := by
  refine maxWeight_le fun e he => ?_
  rcases List.mem_map.mp he with ⟨e', he', rfl⟩
  dsimp only
  have hw := abs_le_maxWeight he'
  have hu := hφ e'.1 (hG.1 e' he').1
  have hv := hφ e'.2.1 (hG.1 e' he').2
  omega

theorem posPart_m (G : Graph) : G.posPart.m = G.m := by
  simp [Graph.m, Graph.posPart]

theorem posPart_weight_le {G : Graph} {B : ℤ} (hB0 : 0 ≤ B)
    (hB : ∀ e ∈ G.edges, -B ≤ e.2.2) {p : List ℕ} (hp : G.IsPath p) :
    G.posPart.weight p ≤ G.weight p + ((p.length - 1 : ℕ) : ℤ) * B := by
  rcases p with _ | ⟨a, rest⟩
  · exact absurd rfl hp.1
  · induction rest generalizing a with
    | nil => simp [Graph.weight_singleton]
    | cons b r ih =>
      have hch := List.isChain_cons_cons.mp hp.2.2
      have hsub : G.IsPath (b :: r) :=
        ⟨by simp, fun x hx => hp.2.1 x (List.mem_cons_of_mem a hx), hch.2⟩
      have hwt : -B ≤ G.wt a b := hB _ (Graph.mem_edges_wt_of_adj hch.1)
      rw [Graph.weight_cons_cons, Graph.weight_cons_cons, Graph.wt_posPart]
      have hih := ih b hsub
      simp only [List.length_cons, Nat.add_sub_cancel] at hih ⊢
      push_cast
      have hmax : max 0 (G.wt a b) ≤ G.wt a b + B := max_le (by omega) (by omega)
      linarith

/-! ## `scaleWeights` -/

theorem scaleWeights_isValid {G : Graph} (hG : G.IsValid) (k : ℕ) :
    (scaleWeights G k).IsValid := by
  refine ⟨?_, ?_⟩
  · intro e he
    rcases List.mem_map.mp he with ⟨e', he', rfl⟩
    exact hG.1 e' he'
  · have hmap : ((scaleWeights G k).edges.map fun e => (e.1, e.2.1)) =
        (G.edges.map fun e => (e.1, e.2.1)) := by
      simp [scaleWeights, List.map_map, Function.comp_def]
    rw [hmap]
    exact hG.2

theorem scaleWeights_m (G : Graph) (k : ℕ) : (scaleWeights G k).m = G.m := by
  simp [Graph.m, scaleWeights]

theorem scaleWeights_adj_iff (G : Graph) (k : ℕ) (u v : ℕ) :
    (scaleWeights G k).Adj u v ↔ G.Adj u v := by
  simp only [Graph.Adj, scaleWeights, List.mem_map]
  constructor
  · rintro ⟨c, ⟨a, b, w⟩, hm, heq⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl, _⟩
    exact ⟨w, hm⟩
  · rintro ⟨w, hm⟩
    exact ⟨(k : ℤ) * w, (u, v, w), hm, rfl⟩

theorem scaleWeights_isPath_iff (G : Graph) (k : ℕ) (p : List ℕ) :
    (scaleWeights G k).IsPath p ↔ G.IsPath p := by
  have hch : p.IsChain (scaleWeights G k).Adj ↔ p.IsChain G.Adj := by
    induction p with
    | nil => simp
    | cons a r ih =>
      cases r with
      | nil => simp
      | cons b r' => simp only [List.isChain_cons_cons, scaleWeights_adj_iff, ih]
  unfold Graph.IsPath
  rw [hch]
  rfl

theorem scaleWeights_isPathFromTo_iff (G : Graph) (k : ℕ) (s t : ℕ) (p : List ℕ) :
    (scaleWeights G k).IsPathFromTo s t p ↔ G.IsPathFromTo s t p := by
  simp [Graph.IsPathFromTo, scaleWeights_isPath_iff]

theorem scaleWeights_isCycle_iff (G : Graph) (k : ℕ) (c : List ℕ) :
    (scaleWeights G k).IsCycle c ↔ G.IsCycle c := by
  simp [Graph.IsCycle, scaleWeights_isPath_iff]

theorem scaleWeights_wt {G : Graph} (hG : G.IsValid) (k : ℕ) {u v : ℕ} (h : G.Adj u v) :
    (scaleWeights G k).wt u v = (k : ℤ) * G.wt u v := by
  have hm := Graph.mem_edges_wt_of_adj h
  exact (scaleWeights_isValid hG k).wt_eq_of_mem
    (List.mem_map.mpr ⟨(u, v, G.wt u v), hm, rfl⟩)

theorem weight_scaleWeights {G : Graph} (hG : G.IsValid) (k : ℕ) {p : List ℕ} (hp : G.IsPath p) :
    (scaleWeights G k).weight p = (k : ℤ) * G.weight p := by
  rcases p with _ | ⟨a, rest⟩
  · exact absurd rfl hp.1
  · induction rest generalizing a with
    | nil => simp [Graph.weight_singleton]
    | cons b r ih =>
      have hch := List.isChain_cons_cons.mp hp.2.2
      have hsub : G.IsPath (b :: r) :=
        ⟨by simp, fun x hx => hp.2.1 x (List.mem_cons_of_mem a hx), hch.2⟩
      rw [Graph.weight_cons_cons, Graph.weight_cons_cons, scaleWeights_wt hG k hch.1, ih b hsub]
      ring

theorem cycleWeight_scaleWeights {G : Graph} (hG : G.IsValid) (k : ℕ) {c : List ℕ}
    (hc : G.IsCycle c) : (scaleWeights G k).cycleWeight c = (k : ℤ) * G.cycleWeight c := by
  obtain ⟨v, hv, hp⟩ := Graph.isCycle_iff.mp hc
  rw [Graph.cycleWeight_eq hv, Graph.cycleWeight_eq hv]
  exact weight_scaleWeights hG k hp

theorem hasNegCycle_scaleWeights_iff {G : Graph} (hG : G.IsValid) {k : ℕ} (hk : 0 < k) :
    HasNegCycle (scaleWeights G k) ↔ HasNegCycle G := by
  constructor <;> rintro ⟨c, hc, hw⟩
  · rw [scaleWeights_isCycle_iff] at hc
    rw [cycleWeight_scaleWeights hG k hc] at hw
    exact ⟨c, hc, by nlinarith⟩
  · refine ⟨c, (scaleWeights_isCycle_iff G k c).mpr hc, ?_⟩
    rw [cycleWeight_scaleWeights hG k hc]
    nlinarith

theorem scaleWeights_maxWeight_le (G : Graph) (k : ℕ) :
    (scaleWeights G k).maxWeight ≤ k * G.maxWeight := by
  refine maxWeight_le fun e he => ?_
  rcases List.mem_map.mp he with ⟨e', he', rfl⟩
  simp only [Int.natAbs_mul, Int.natAbs_natCast]
  exact Nat.mul_le_mul_left k (natAbs_le_maxWeight he')

theorem scaleWeights_minNegWeight_le (G : Graph) (k : ℕ) :
    minNegWeight (scaleWeights G k) ≤ k * minNegWeight G := by
  refine minNegWeight_le fun e he => ?_
  rcases List.mem_map.mp he with ⟨e', he', rfl⟩
  have := neg_minNegWeight_le he'
  dsimp only
  push_cast
  nlinarith

/-! ## `shiftWeights` -/

theorem shiftWeights_isValid {G : Graph} (hG : G.IsValid) (M : ℤ) :
    (shiftWeights G M).IsValid := by
  refine ⟨?_, ?_⟩
  · intro e he
    rcases List.mem_map.mp he with ⟨e', he', rfl⟩
    exact hG.1 e' he'
  · have hmap : ((shiftWeights G M).edges.map fun e => (e.1, e.2.1)) =
        (G.edges.map fun e => (e.1, e.2.1)) := by
      simp [shiftWeights, List.map_map, Function.comp_def]
    rw [hmap]
    exact hG.2

theorem shiftWeights_m (G : Graph) (M : ℤ) : (shiftWeights G M).m = G.m := by
  simp [Graph.m, shiftWeights]

theorem shiftWeights_adj_iff (G : Graph) (M : ℤ) (u v : ℕ) :
    (shiftWeights G M).Adj u v ↔ G.Adj u v := by
  simp only [Graph.Adj, shiftWeights, List.mem_map]
  constructor
  · rintro ⟨c, ⟨a, b, w⟩, hm, heq⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl, _⟩
    exact ⟨w, hm⟩
  · rintro ⟨w, hm⟩
    exact ⟨w + M, (u, v, w), hm, rfl⟩

theorem shiftWeights_isPath_iff (G : Graph) (M : ℤ) (p : List ℕ) :
    (shiftWeights G M).IsPath p ↔ G.IsPath p := by
  have hch : p.IsChain (shiftWeights G M).Adj ↔ p.IsChain G.Adj := by
    induction p with
    | nil => simp
    | cons a r ih =>
      cases r with
      | nil => simp
      | cons b r' => simp only [List.isChain_cons_cons, shiftWeights_adj_iff, ih]
  unfold Graph.IsPath
  rw [hch]
  rfl

theorem shiftWeights_isCycle_iff (G : Graph) (M : ℤ) (c : List ℕ) :
    (shiftWeights G M).IsCycle c ↔ G.IsCycle c := by
  simp [Graph.IsCycle, shiftWeights_isPath_iff]

theorem shiftWeights_wt {G : Graph} (hG : G.IsValid) (M : ℤ) {u v : ℕ} (h : G.Adj u v) :
    (shiftWeights G M).wt u v = G.wt u v + M := by
  have hm := Graph.mem_edges_wt_of_adj h
  exact (shiftWeights_isValid hG M).wt_eq_of_mem
    (List.mem_map.mpr ⟨(u, v, G.wt u v), hm, rfl⟩)

theorem weight_shiftWeights {G : Graph} (hG : G.IsValid) (M : ℤ) {p : List ℕ} (hp : G.IsPath p) :
    (shiftWeights G M).weight p = G.weight p + ((p.length - 1 : ℕ) : ℤ) * M := by
  rcases p with _ | ⟨a, rest⟩
  · exact absurd rfl hp.1
  · induction rest generalizing a with
    | nil => simp [Graph.weight_singleton]
    | cons b r ih =>
      have hch := List.isChain_cons_cons.mp hp.2.2
      have hsub : G.IsPath (b :: r) :=
        ⟨by simp, fun x hx => hp.2.1 x (List.mem_cons_of_mem a hx), hch.2⟩
      rw [Graph.weight_cons_cons, Graph.weight_cons_cons, shiftWeights_wt hG M hch.1, ih b hsub]
      simp only [List.length_cons, Nat.add_sub_cancel]
      push_cast
      ring

theorem cycleWeight_shiftWeights {G : Graph} (hG : G.IsValid) (M : ℤ) {c : List ℕ}
    (hc : G.IsCycle c) :
    (shiftWeights G M).cycleWeight c = G.cycleWeight c + (c.length : ℤ) * M := by
  obtain ⟨v, hv, hp⟩ := Graph.isCycle_iff.mp hc
  rw [Graph.cycleWeight_eq hv, Graph.cycleWeight_eq hv]
  have h := weight_shiftWeights hG M hp
  simpa using h

theorem shiftWeights_adjust (G : Graph) (M : ℤ) (φ : ℕ → ℤ) :
    (shiftWeights G M).adjust φ = shiftWeights (G.adjust φ) M := by
  simp only [shiftWeights, Graph.adjust, List.map_map]
  congr 1
  apply List.map_congr_left
  intro ⟨u, v, w⟩ _
  simp only [Function.comp_apply, Prod.mk.injEq, true_and]
  ring

theorem shiftWeights_shiftWeights (G : Graph) (M₁ M₂ : ℤ) :
    shiftWeights (shiftWeights G M₁) M₂ = shiftWeights G (M₁ + M₂) := by
  simp only [shiftWeights, List.map_map]
  congr 1
  apply List.map_congr_left
  intro ⟨u, v, w⟩ _
  simp only [Function.comp_apply, Prod.mk.injEq, true_and]
  ring

theorem shiftWeights_zero (G : Graph) : shiftWeights G 0 = G := by
  cases G with
  | mk n edges =>
    simp only [shiftWeights, add_zero]
    congr 1
    exact List.map_id' edges

theorem shiftWeights_maxWeight_le (G : Graph) (M : ℤ) :
    (shiftWeights G M).maxWeight ≤ G.maxWeight + M.natAbs := by
  refine maxWeight_le fun e he => ?_
  rcases List.mem_map.mp he with ⟨e', he', rfl⟩
  dsimp only
  have h := natAbs_le_maxWeight he'
  omega

/-! ## `addSource` -/

theorem addSource_isValid {G : Graph} (hG : G.IsValid) : (addSource G).IsValid := by
  refine ⟨?_, ?_⟩
  · intro e he
    simp only [addSource]
    rcases List.mem_append.mp he with h1 | h2
    · have := hG.1 e h1; omega
    · rcases List.mem_map.mp h2 with ⟨v, hv, rfl⟩
      rw [List.mem_range] at hv
      dsimp only; omega
  · simp only [addSource, List.map_append, List.map_map, Function.comp_def]
    rw [List.nodup_append]
    refine ⟨hG.2, ?_, ?_⟩
    · refine List.Nodup.map (fun a b h => by simpa using h) List.nodup_range
    · intro x hx y hy hxy
      rcases List.mem_map.mp hx with ⟨e, he, rfl⟩
      rcases List.mem_map.mp hy with ⟨v, _, rfl⟩
      have := (hG.1 e he).1
      simp only [Prod.mk.injEq] at hxy
      omega

theorem addSource_m (G : Graph) : (addSource G).m = G.m + G.n := by
  simp [Graph.m, addSource]

theorem addSource_no_incoming_source {G : Graph} (hG : G.IsValid) {u : ℕ} :
    ¬ (addSource G).Adj u G.n := by
  rintro ⟨c, hm⟩
  rcases List.mem_append.mp hm with h1 | h2
  · have := (hG.1 _ h1).2; dsimp only at this; omega
  · rcases List.mem_map.mp h2 with ⟨v, hv, heq⟩
    rw [List.mem_range] at hv
    simp only [Prod.mk.injEq] at heq
    omega

theorem addSource_source_edge (G : Graph) {v : ℕ} (hv : v < G.n) :
    (G.n, v, (0 : ℤ)) ∈ (addSource G).edges :=
  List.mem_append_right _ (List.mem_map.mpr ⟨v, List.mem_range.mpr hv, rfl⟩)

theorem addSource_reaches_all {G : Graph} (hG : G.IsValid) {v : ℕ} (hv : v < (addSource G).n) :
    (addSource G).Reaches G.n v := by
  by_cases hvs : v = G.n
  · subst hvs; exact Graph.reaches_refl hv
  · have hv' : v < G.n := by simp [addSource] at hv; omega
    exact (addSource_isValid hG).reaches_of_adj ⟨0, addSource_source_edge G hv'⟩

theorem addSource_adj_lt_iff {G : Graph} {u v : ℕ} (hu : u < G.n) :
    (addSource G).Adj u v ↔ G.Adj u v := by
  constructor
  · rintro ⟨c, hm⟩
    rcases List.mem_append.mp hm with h1 | h2
    · exact ⟨c, h1⟩
    · rcases List.mem_map.mp h2 with ⟨x, _, heq⟩
      simp only [Prod.mk.injEq] at heq
      omega
  · rintro ⟨c, hm⟩
    exact ⟨c, List.mem_append_left _ hm⟩

theorem addSource_wt_of_adj {G : Graph} (hG : G.IsValid) {u v : ℕ} (h : G.Adj u v) :
    (addSource G).wt u v = G.wt u v := by
  have hm := Graph.mem_edges_wt_of_adj h
  exact (addSource_isValid hG).wt_eq_of_mem (List.mem_append_left _ hm)

theorem addSource_isCycle_iff {G : Graph} (hG : G.IsValid) {c : List ℕ} :
    (addSource G).IsCycle c ↔ G.IsCycle c := by
  constructor
  · intro hc
    obtain ⟨v, hv, hp⟩ := Graph.isCycle_iff.mp hc
    have hno_src : ∀ x ∈ c, x ≠ G.n := by
      intro x hx hxe
      subst hxe
      cases c with
      | nil => exact absurd rfl hc.1
      | cons a rest =>
        have hhead : a = v := Option.some.inj hv
        subst hhead
        rcases List.mem_cons.mp hx with rfl | hmem
        · have hne : (G.n :: rest) ≠ [] := by simp
          let u := (G.n :: rest).getLast hne
          have hu : (G.n :: rest).getLast? = some u := List.getLast?_eq_some_getLast hne
          have hpair : (addSource G).IsPath [u, G.n] := by
            have hgl : (G.n :: rest).getLast hne = u := rfl
            have hsp : G.n :: rest = (G.n :: rest).dropLast ++ [u] := by
              rw [← hgl]; exact (List.dropLast_append_getLast hne).symm
            exact hp.of_infix ⟨(G.n :: rest).dropLast, [], by
              conv_rhs => rw [hsp]
              simp [List.append_assoc]⟩ (by simp)
          exact addSource_no_incoming_source hG (Graph.isPath_cons_cons.mp hpair).2.1
        · rcases List.append_of_mem hmem with ⟨pre, post, rfl⟩
          have hne : (a :: pre) ≠ [] := by simp
          let u := (a :: pre).getLast hne
          have hsp : a :: pre = (a :: pre).dropLast ++ [u] :=
            (List.dropLast_append_getLast hne).symm
          have hpair : (addSource G).IsPath [u, G.n] :=
            hp.of_infix ⟨(a :: pre).dropLast, post ++ [a], by
              have h1 : a :: (pre ++ G.n :: post) ++ [a] =
                  (a :: pre) ++ G.n :: (post ++ [a]) := by simp [List.append_assoc]
              rw [h1, hsp]; simp [List.append_assoc]⟩ (by simp)
          exact addSource_no_incoming_source hG (Graph.isPath_cons_cons.mp hpair).2.1
    have hlt : ∀ x ∈ c ++ [v], x < G.n := by
      intro x hx
      have hxlt : x < G.n + 1 := hp.2.1 x hx
      rcases List.mem_append.mp hx with h1 | h2
      · have := hno_src x h1; omega
      · simp only [List.mem_singleton] at h2; subst h2
        have hx_mem : x ∈ c := List.mem_of_head? hv
        have := hno_src x hx_mem; omega
    refine Graph.isCycle_iff.mpr ⟨v, hv, ⟨hp.1, hlt, ?_⟩⟩
    have hch_lift : ∀ l : List ℕ, (∀ x ∈ l, x < G.n) →
        l.IsChain (addSource G).Adj → l.IsChain G.Adj := by
      intro l
      induction l with
      | nil => intros; exact List.isChain_nil
      | cons a r ih =>
        cases r with
        | nil => intros; exact List.isChain_singleton _
        | cons b r' =>
          intro hltl hch
          have h1 := List.isChain_cons_cons.mp hch
          refine List.isChain_cons_cons.mpr ⟨?_, ih (fun x hx => hltl x (by simp [hx])) h1.2⟩
          exact (addSource_adj_lt_iff (hltl a (by simp))).mp h1.1
    exact hch_lift (c ++ [v]) hlt hp.2.2
  · intro hc
    obtain ⟨v, hv, hp⟩ := Graph.isCycle_iff.mp hc
    refine Graph.isCycle_iff.mpr
      ⟨v, hv, ⟨hp.1, fun x hx => by have := hp.2.1 x hx; simp [addSource]; omega, ?_⟩⟩
    have hch_lift : ∀ l : List ℕ, (∀ x ∈ l, x < G.n) →
        l.IsChain G.Adj → l.IsChain (addSource G).Adj := by
      intro l
      induction l with
      | nil => intros; exact List.isChain_nil
      | cons a r ih =>
        cases r with
        | nil => intros; exact List.isChain_singleton _
        | cons b r' =>
          intro hltl hch
          have h1 := List.isChain_cons_cons.mp hch
          refine List.isChain_cons_cons.mpr ⟨?_, ih (fun x hx => hltl x (by simp [hx])) h1.2⟩
          exact (addSource_adj_lt_iff (hltl a (by simp))).mpr h1.1
    exact hch_lift (c ++ [v]) hp.2.1 hp.2.2

theorem cycleWeight_addSource {G : Graph} (hG : G.IsValid) {c : List ℕ} (hc : G.IsCycle c) :
    (addSource G).cycleWeight c = G.cycleWeight c := by
  obtain ⟨v, hv, hp⟩ := Graph.isCycle_iff.mp hc
  rw [Graph.cycleWeight_eq hv, Graph.cycleWeight_eq hv]
  suffices ∀ p, G.IsPath p → (addSource G).weight p = G.weight p from this (c ++ [v]) hp
  intro p hp
  rcases p with _ | ⟨a, rest⟩
  · exact absurd rfl hp.1
  · induction rest generalizing a with
    | nil => simp [Graph.weight_singleton]
    | cons b r ih =>
      have hch := List.isChain_cons_cons.mp hp.2.2
      have hsub : G.IsPath (b :: r) :=
        ⟨by simp, fun x hx => hp.2.1 x (List.mem_cons_of_mem a hx), hch.2⟩
      rw [Graph.weight_cons_cons, Graph.weight_cons_cons, addSource_wt_of_adj hG hch.1, ih b hsub]

theorem hasNegCycle_addSource_iff {G : Graph} (hG : G.IsValid) :
    HasNegCycle (addSource G) ↔ HasNegCycle G := by
  constructor <;> rintro ⟨c, hc, hw⟩
  · rw [addSource_isCycle_iff hG] at hc
    rw [cycleWeight_addSource hG hc] at hw
    exact ⟨c, hc, hw⟩
  · refine ⟨c, (addSource_isCycle_iff hG).mpr hc, ?_⟩
    rwa [cycleWeight_addSource hG hc]

theorem addSource_maxWeight (G : Graph) : (addSource G).maxWeight = G.maxWeight := by
  apply le_antisymm
  · refine maxWeight_le fun e he => ?_
    rcases List.mem_append.mp he with h1 | h2
    · exact natAbs_le_maxWeight h1
    · rcases List.mem_map.mp h2 with ⟨v, _, rfl⟩
      simp
  · refine maxWeight_le fun e he => ?_
    exact natAbs_le_maxWeight (G := addSource G) (List.mem_append_left _ he)

theorem addSource_minNegWeight (G : Graph) : minNegWeight (addSource G) = minNegWeight G := by
  apply le_antisymm
  · refine minNegWeight_le fun e he => ?_
    rcases List.mem_append.mp he with h1 | h2
    · exact neg_minNegWeight_le h1
    · rcases List.mem_map.mp h2 with ⟨v, _, rfl⟩
      simp
  · refine minNegWeight_le fun e he => ?_
    exact neg_minNegWeight_le (G := addSource G) (List.mem_append_left _ he)

/-! ## `filterEdgesLe` -/

theorem filterEdgesLe_isValid {G : Graph} (hG : G.IsValid) (B : ℤ) :
    (filterEdgesLe G B).IsValid := by
  refine ⟨fun e he => hG.1 e (List.mem_of_mem_filter he), ?_⟩
  have hsub : ((filterEdgesLe G B).edges.map fun e => (e.1, e.2.1)).Sublist
      (G.edges.map fun e => (e.1, e.2.1)) :=
    (List.filter_sublist).map _
  exact hG.2.sublist hsub

theorem filterEdgesLe_m_le (G : Graph) (B : ℤ) : (filterEdgesLe G B).m ≤ G.m :=
  List.length_filter_le _ _

theorem filterEdgesLe_adj_imp {G : Graph} {B : ℤ} {u v : ℕ}
    (h : (filterEdgesLe G B).Adj u v) : G.Adj u v := by
  rcases h with ⟨c, hm⟩
  exact ⟨c, List.mem_of_mem_filter hm⟩

theorem filterEdgesLe_wt {G : Graph} (hG : G.IsValid) {B : ℤ} {u v : ℕ}
    (h : (filterEdgesLe G B).Adj u v) : (filterEdgesLe G B).wt u v = G.wt u v := by
  rcases h with ⟨c, hm⟩
  rw [(filterEdgesLe_isValid hG B).wt_eq_of_mem hm, hG.wt_eq_of_mem (List.mem_of_mem_filter hm)]

theorem filterEdgesLe_isPath_imp {G : Graph} {B : ℤ} {p : List ℕ}
    (hp : (filterEdgesLe G B).IsPath p) : G.IsPath p := by
  refine ⟨hp.1, hp.2.1, ?_⟩
  induction p with
  | nil => exact List.isChain_nil
  | cons a r ih =>
    cases r with
    | nil => exact List.isChain_singleton _
    | cons b r' =>
      have h1 := List.isChain_cons_cons.mp hp.2.2
      exact List.isChain_cons_cons.mpr ⟨filterEdgesLe_adj_imp h1.1,
        ih ⟨by simp, fun x hx => hp.2.1 x (List.mem_cons_of_mem a hx), h1.2⟩⟩

theorem filterEdgesLe_isPathFromTo_imp {G : Graph} {B : ℤ} {s t : ℕ} {p : List ℕ}
    (hp : (filterEdgesLe G B).IsPathFromTo s t p) : G.IsPathFromTo s t p :=
  ⟨filterEdgesLe_isPath_imp hp.1, hp.2⟩

theorem filterEdgesLe_isCycle_imp {G : Graph} {B : ℤ} {c : List ℕ}
    (hc : (filterEdgesLe G B).IsCycle c) : G.IsCycle c :=
  ⟨hc.1, filterEdgesLe_isPath_imp hc.2⟩

theorem weight_filterEdgesLe {G : Graph} (hG : G.IsValid) {B : ℤ} {p : List ℕ}
    (hp : (filterEdgesLe G B).IsPath p) : (filterEdgesLe G B).weight p = G.weight p := by
  rcases p with _ | ⟨a, rest⟩
  · exact absurd rfl hp.1
  · induction rest generalizing a with
    | nil => simp [Graph.weight_singleton]
    | cons b r ih =>
      have hch := List.isChain_cons_cons.mp hp.2.2
      have hsub : (filterEdgesLe G B).IsPath (b :: r) :=
        ⟨by simp, fun x hx => hp.2.1 x (List.mem_cons_of_mem a hx), hch.2⟩
      rw [Graph.weight_cons_cons, Graph.weight_cons_cons, filterEdgesLe_wt hG hch.1, ih b hsub]

theorem cycleWeight_filterEdgesLe {G : Graph} (hG : G.IsValid) {B : ℤ} {c : List ℕ}
    (hc : (filterEdgesLe G B).IsCycle c) :
    (filterEdgesLe G B).cycleWeight c = G.cycleWeight c := by
  obtain ⟨v, hv, hp⟩ := Graph.isCycle_iff.mp hc
  rw [Graph.cycleWeight_eq hv, Graph.cycleWeight_eq hv]
  exact weight_filterEdgesLe hG hp

theorem filterEdgesLe_isPath_of_le {G : Graph} {B : ℤ} {p : List ℕ}
    (hp : G.IsPath p) (hle : ∀ e ∈ p.zip p.tail, G.wt e.1 e.2 ≤ B) :
    (filterEdgesLe G B).IsPath p := by
  refine ⟨hp.1, hp.2.1, ?_⟩
  rcases p with _ | ⟨a, rest⟩
  · exact absurd rfl hp.1
  · induction rest generalizing a with
    | nil => exact List.isChain_singleton _
    | cons b r ih =>
      have hch := List.isChain_cons_cons.mp hp.2.2
      have hsub : G.IsPath (b :: r) :=
        ⟨by simp, fun x hx => hp.2.1 x (List.mem_cons_of_mem a hx), hch.2⟩
      have hab_le : G.wt a b ≤ B := hle (a, b) (by simp)
      have hadj : (filterEdgesLe G B).Adj a b :=
        ⟨G.wt a b, List.mem_filter.mpr ⟨Graph.mem_edges_wt_of_adj hch.1, by simpa using hab_le⟩⟩
      exact List.isChain_cons_cons.mpr ⟨hadj, ih b hsub fun e he => hle e (by
        simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons]
        exact Or.inr he)⟩

end NegSSSP.Reduction
