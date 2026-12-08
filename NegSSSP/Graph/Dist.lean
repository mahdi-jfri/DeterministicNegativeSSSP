module

public import NegSSSP.Graph.Path
import Mathlib.Data.EReal.Operations

/-!
# Reachability, distances and balls

This file proves the basic properties of `Graph.Reaches`, `Graph.dist`, `Graph.distIn`,
`Graph.ballOut` and `Graph.ballIn`:

* Reflexivity, transitivity and transformation lemmas for `Reaches`.
* Upper bounds `dist s t ≤ w(p)` and the characterization `dist s t = ⊤ ↔ ¬ Reaches s t`.
* Triangle inequalities `dist s v ≤ dist s u + dist u v` (when the sum is not `⊤ + ⊥` or `⊥ + ⊤`,
  which in `EReal` equals `⊥`) and `dist s v ≤ dist s u + w(u, v)` along an edge.
* `dist s s ≤ 0`, `G.reverse.dist s t = G.dist t s` (for valid graphs), and
  `(G.induce A).dist s t = G.distIn A s t` for `s ∈ A`.
* Membership characterizations of `ballOut` and `ballIn`.
-/

namespace NegSSSP.Graph

public section

/-! ## Reachability -/

/-- Every vertex `< G.n` reaches itself. -/
theorem reaches_refl {G : Graph} {u : ℕ} (hu : u < G.n) : G.Reaches u u :=
  ⟨[u], isPathFromTo_singleton hu⟩

/-- An edge `(u, v)` with `u, v < G.n` gives `G.Reaches u v`. -/
theorem reaches_of_adj {G : Graph} {u v : ℕ} (hu : u < G.n) (hv : v < G.n) (h : G.Adj u v) :
    G.Reaches u v :=
  ⟨[u, v], isPathFromTo_pair hu hv h⟩

/-- In a valid graph, an edge `(u, v)` gives `G.Reaches u v`. -/
theorem IsValid.reaches_of_adj {G : Graph} (hG : G.IsValid) {u v : ℕ} (h : G.Adj u v) :
    G.Reaches u v :=
  ⟨[u, v], hG.isPathFromTo_pair h⟩

/-- Reachability is transitive. -/
theorem Reaches.trans {G : Graph} {u v w : ℕ} (h₁ : G.Reaches u v) (h₂ : G.Reaches v w) :
    G.Reaches u w := by
  obtain ⟨p₁, hp₁⟩ := h₁
  obtain ⟨p₂, hp₂⟩ := h₂
  exact ⟨p₁ ++ p₂.tail, isPathFromTo_join hp₁ hp₂⟩

/-- If `u` reaches `v`, then `u < G.n`. -/
theorem Reaches.left_lt {G : Graph} {u v : ℕ} (h : G.Reaches u v) : u < G.n := by
  obtain ⟨p, hp⟩ := h
  exact hp.head_lt

/-- If `u` reaches `v`, then `v < G.n`. -/
theorem Reaches.right_lt {G : Graph} {u v : ℕ} (h : G.Reaches u v) : v < G.n := by
  obtain ⟨p, hp⟩ := h
  exact hp.last_lt

/-- Reachability in `G.reverse` is reversed reachability in `G`. -/
theorem reaches_reverse {G : Graph} {s t : ℕ} : G.reverse.Reaches s t ↔ G.Reaches t s := by
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨p.reverse, isPathFromTo_reverse.1 hp⟩
  · rintro ⟨p, hp⟩
    exact ⟨p.reverse, isPathFromTo_reverse.2 (by simpa using hp)⟩

/-- Reachability in `G.adjust φ` is reachability in `G`. -/
theorem reaches_adjust {G : Graph} (φ : ℕ → ℤ) {s t : ℕ} :
    (G.adjust φ).Reaches s t ↔ G.Reaches s t := by
  simp only [Graph.Reaches, isPathFromTo_adjust]

/-- Reachability in `G.posPart` is reachability in `G`. -/
theorem reaches_posPart {G : Graph} {s t : ℕ} : G.posPart.Reaches s t ↔ G.Reaches s t := by
  simp only [Graph.Reaches, isPathFromTo_posPart]

/-! ## Distances -/

/-- `dist s t ≤ w(p)` for every path `p` from `s` to `t`. -/
theorem dist_le_weight {G : Graph} {s t : ℕ} {p : List ℕ} (hp : G.IsPathFromTo s t p) :
    G.dist s t ≤ ((G.weight p : ℝ) : EReal) :=
  iInf₂_le p hp

/-- Lower bound characterization of `dist s t`. -/
theorem le_dist_iff {G : Graph} {s t : ℕ} {x : EReal} :
    x ≤ G.dist s t ↔ ∀ p, G.IsPathFromTo s t p → x ≤ ((G.weight p : ℝ) : EReal) := by
  simp only [Graph.dist, le_iInf_iff]

/-- `dist s t = ⊤` if and only if `s` does not reach `t`. -/
theorem dist_eq_top_iff {G : Graph} {s t : ℕ} : G.dist s t = ⊤ ↔ ¬ G.Reaches s t := by
  constructor
  · intro h ⟨p, hp⟩
    have hle := dist_le_weight hp
    rw [h] at hle
    exact absurd (top_le_iff.1 hle) (EReal.coe_ne_top _)
  · intro h
    refine le_antisymm le_top (le_dist_iff.2 fun p hp => ?_)
    exact absurd ⟨p, hp⟩ h

/-- `dist s t ≠ ⊤` if and only if `s` reaches `t`. -/
theorem dist_ne_top_iff {G : Graph} {s t : ℕ} : G.dist s t ≠ ⊤ ↔ G.Reaches s t := by
  rw [ne_eq, dist_eq_top_iff, not_not]

/-- `dist s t < ⊤` if and only if `s` reaches `t`. -/
theorem dist_lt_top_iff {G : Graph} {s t : ℕ} : G.dist s t < ⊤ ↔ G.Reaches s t := by
  rw [lt_top_iff_ne_top, dist_ne_top_iff]

/-- For every vertex `s < G.n`, `dist s s ≤ 0`. -/
theorem dist_self_le_zero {G : Graph} {s : ℕ} (hs : s < G.n) : G.dist s s ≤ 0 := by
  simpa using dist_le_weight (isPathFromTo_singleton hs)

/-- If `dist s u = ⊥` and `u` reaches `v`, then `dist s v = ⊥`. -/
theorem dist_eq_bot_of_left {G : Graph} {s u v : ℕ}
    (hsu : G.dist s u = ⊥) (huv : G.Reaches u v) : G.dist s v = ⊥ := by
  obtain ⟨p₂, hp₂⟩ := huv
  refine (EReal.eq_bot_iff_forall_lt _).2 fun y => ?_
  have hlt : G.dist s u < ((y - G.weight p₂ : ℝ) : EReal) := by
    rw [hsu]
    exact EReal.bot_lt_coe _
  have hnot : ¬ (((y - G.weight p₂ : ℝ) : EReal) ≤ G.dist s u) := not_le.2 hlt
  rw [le_dist_iff] at hnot
  push Not at hnot
  obtain ⟨p₁, hp₁, hlt₁⟩ := hnot
  refine lt_of_le_of_lt (dist_le_weight (isPathFromTo_join hp₁ hp₂)) ?_
  rw [weight_join hp₁.2.2 hp₂.2.1, EReal.coe_lt_coe_iff]
  rw [EReal.coe_lt_coe_iff] at hlt₁
  push_cast
  linarith

/-- If `s` reaches `u` and `dist u v = ⊥`, then `dist s v = ⊥`. -/
theorem dist_eq_bot_of_right {G : Graph} {s u v : ℕ}
    (hsu : G.Reaches s u) (huv : G.dist u v = ⊥) : G.dist s v = ⊥ := by
  obtain ⟨p₁, hp₁⟩ := hsu
  refine (EReal.eq_bot_iff_forall_lt _).2 fun y => ?_
  have hlt : G.dist u v < ((y - G.weight p₁ : ℝ) : EReal) := by
    rw [huv]
    exact EReal.bot_lt_coe _
  have hnot : ¬ (((y - G.weight p₁ : ℝ) : EReal) ≤ G.dist u v) := not_le.2 hlt
  rw [le_dist_iff] at hnot
  push Not at hnot
  obtain ⟨p₂, hp₂, hlt₂⟩ := hnot
  refine lt_of_le_of_lt (dist_le_weight (isPathFromTo_join hp₁ hp₂)) ?_
  rw [weight_join hp₁.2.2 hp₂.2.1, EReal.coe_lt_coe_iff]
  rw [EReal.coe_lt_coe_iff] at hlt₂
  push_cast
  linarith

private lemma ereal_sub_coe_le_iff {x y : EReal} {c : ℝ} :
    x - (c : EReal) ≤ y ↔ x ≤ y + (c : EReal) := by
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
      exact sub_le_iff_le_add

/-- Triangle inequality when both intermediate distances are reachable (`Reaches s u` and
`Reaches u v`). -/
theorem dist_triangle_of_reaches {G : Graph} {s u v : ℕ}
    (hsu : G.Reaches s u) (huv : G.Reaches u v) :
    G.dist s v ≤ G.dist s u + G.dist u v := by
  by_cases hbot₁ : G.dist s u = ⊥
  · rw [dist_eq_bot_of_left hbot₁ huv]
    exact bot_le
  by_cases hbot₂ : G.dist u v = ⊥
  · rw [dist_eq_bot_of_right hsu hbot₂]
    exact bot_le
  have htop₁ : G.dist s u ≠ ⊤ := dist_ne_top_iff.2 hsu
  have htop₂ : G.dist u v ≠ ⊤ := dist_ne_top_iff.2 huv
  obtain ⟨a, ha⟩ : ∃ a : ℝ, G.dist s u = (a : EReal) := by
    cases h : G.dist s u with
    | bot => exact absurd h hbot₁
    | top => exact absurd h htop₁
    | coe a => exact ⟨a, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, G.dist u v = (b : EReal) := by
    cases h : G.dist u v with
    | bot => exact absurd h hbot₂
    | top => exact absurd h htop₂
    | coe b => exact ⟨b, rfl⟩
  rw [ha, hb]
  rw [← ereal_sub_coe_le_iff]
  rw [← ha, le_dist_iff]
  intro p₁ hp₁
  rw [ereal_sub_coe_le_iff, add_comm ((G.weight p₁ : ℝ) : EReal), ← ereal_sub_coe_le_iff,
    ← hb, le_dist_iff]
  intro p₂ hp₂
  rw [ereal_sub_coe_le_iff, add_comm]
  have hjoin := dist_le_weight (isPathFromTo_join hp₁ hp₂)
  rw [weight_join hp₁.2.2 hp₂.2.1] at hjoin
  simpa only [Int.cast_add, EReal.coe_add] using hjoin

/-- General triangle inequality in `EReal`: holds whenever the right-hand side is not `⊤ + ⊥` or
`⊥ + ⊤`. -/
theorem dist_triangle {G : Graph} {s u v : ℕ}
    (h₁ : G.dist s u = ⊤ → G.dist u v ≠ ⊥) (h₂ : G.dist u v = ⊤ → G.dist s u ≠ ⊥) :
    G.dist s v ≤ G.dist s u + G.dist u v := by
  by_cases htop₁ : G.dist s u = ⊤
  · rw [htop₁, EReal.top_add_of_ne_bot (h₁ htop₁)]
    exact le_top
  by_cases htop₂ : G.dist u v = ⊤
  · rw [htop₂, EReal.add_top_of_ne_bot (h₂ htop₂)]
    exact le_top
  exact dist_triangle_of_reaches (dist_ne_top_iff.1 htop₁) (dist_ne_top_iff.1 htop₂)

/-- Triangle inequality when neither intermediate distance is `⊥`. -/
theorem dist_triangle_of_ne_bot {G : Graph} {s u v : ℕ}
    (h₁ : G.dist s u ≠ ⊥) (h₂ : G.dist u v ≠ ⊥) :
    G.dist s v ≤ G.dist s u + G.dist u v :=
  dist_triangle (fun _ => h₂) (fun _ => h₁)

/-- Edge relaxation inequality: for an edge `(u, v)` with `v < G.n`,
`dist s v ≤ dist s u + w(u, v)`. -/
theorem dist_le_dist_add_wt {G : Graph} {s u v : ℕ} (hv : v < G.n) (hadj : G.Adj u v) :
    G.dist s v ≤ G.dist s u + ((G.wt u v : ℝ) : EReal) := by
  by_cases hsu : G.Reaches s u
  · have huv : G.Reaches u v := reaches_of_adj hsu.right_lt hv hadj
    have htri := dist_triangle_of_reaches hsu huv
    have hpair : G.dist u v ≤ ((G.wt u v : ℝ) : EReal) := by
      simpa [weight_pair] using dist_le_weight (isPathFromTo_pair hsu.right_lt hv hadj)
    exact le_trans htri (add_le_add_right hpair _)
  · rw [dist_eq_top_iff.2 hsu, EReal.top_add_coe]
    exact le_top

/-- In a valid graph, for every edge `(u, v)`, `dist s v ≤ dist s u + w(u, v)`. -/
theorem IsValid.dist_le_dist_add_wt {G : Graph} (hG : G.IsValid) {s u v : ℕ} (hadj : G.Adj u v) :
    G.dist s v ≤ G.dist s u + ((G.wt u v : ℝ) : EReal) :=
  Graph.dist_le_dist_add_wt (hG.adj_lt hadj).2 hadj

/-- In a graph with nonnegative edge weights, every distance is nonnegative. -/
theorem dist_nonneg_of_isNonneg {G : Graph} (hG : G.IsNonneg) (s t : ℕ) :
    (0 : EReal) ≤ G.dist s t := by
  refine le_dist_iff.2 fun p _ => ?_
  have hw := weight_nonneg_of_isNonneg hG p
  exact_mod_cast hw

/-- In a graph with nonnegative edge weights, no distance is `⊥`. -/
theorem dist_ne_bot_of_isNonneg {G : Graph} (hG : G.IsNonneg) (s t : ℕ) :
    G.dist s t ≠ ⊥ := by
  intro h
  have hle := dist_nonneg_of_isNonneg hG s t
  rw [h] at hle
  exact absurd (le_bot_iff.1 hle) (EReal.coe_ne_bot 0)

/-- In a graph with nonnegative edge weights, the triangle inequality holds unconditionally. -/
theorem dist_triangle_of_isNonneg {G : Graph} (hG : G.IsNonneg) (s u v : ℕ) :
    G.dist s v ≤ G.dist s u + G.dist u v :=
  dist_triangle_of_ne_bot (dist_ne_bot_of_isNonneg hG s u) (dist_ne_bot_of_isNonneg hG u v)

/-- Truncating negative weights at `0` cannot decrease distances. -/
theorem dist_le_dist_posPart (G : Graph) (s t : ℕ) :
    G.dist s t ≤ G.posPart.dist s t := by
  refine le_dist_iff.2 fun p hp => ?_
  have hp' := isPathFromTo_posPart.1 hp
  refine le_trans (dist_le_weight hp') ?_
  exact_mod_cast weight_le_posPart G p

/-! ## Distances in `G.reverse` and `G.induce A` -/

/-- In a valid graph, distances in `G.reverse` are the reversed distances of `G`. -/
theorem IsValid.dist_reverse {G : Graph} (hG : G.IsValid) (s t : ℕ) :
    G.reverse.dist s t = G.dist t s := by
  apply le_antisymm
  · refine le_dist_iff.2 fun p hp => ?_
    have hp' : G.reverse.IsPathFromTo s t p.reverse :=
      isPathFromTo_reverse.2 (by simpa using hp)
    have hle := dist_le_weight hp'
    rwa [hG.weight_reverse_reverse] at hle
  · refine le_dist_iff.2 fun p hp => ?_
    have hp' : G.IsPathFromTo t s p.reverse := isPathFromTo_reverse.1 hp
    have hle := dist_le_weight hp'
    rwa [← hG.weight_reverse] at hle

/-- Upper bound for `distIn` by any path inside `A`. -/
theorem distIn_le_weight {G : Graph} {A : Set ℕ} {s t : ℕ} {p : List ℕ}
    (hp : G.IsPathFromTo s t p) (hA : ∀ v ∈ p, v ∈ A) :
    G.distIn A s t ≤ ((G.weight p : ℝ) : EReal) :=
  iInf₂_le p ⟨hp, hA⟩

/-- Lower bound characterization of `distIn`. -/
theorem le_distIn_iff {G : Graph} {A : Set ℕ} {s t : ℕ} {x : EReal} :
    x ≤ G.distIn A s t ↔
      ∀ p, G.IsPathFromTo s t p → (∀ v ∈ p, v ∈ A) → x ≤ ((G.weight p : ℝ) : EReal) := by
  simp only [Graph.distIn, le_iInf_iff, and_imp]

/-- Restricting paths to a subset `A` can only increase distances. -/
theorem dist_le_distIn (G : Graph) (A : Set ℕ) (s t : ℕ) :
    G.dist s t ≤ G.distIn A s t :=
  le_distIn_iff.2 fun _ hp _ => dist_le_weight hp

/-- `distIn` is antitone in the vertex set `A`. -/
theorem distIn_anti {G : Graph} {A B : Set ℕ} (hAB : A ⊆ B) (s t : ℕ) :
    G.distIn B s t ≤ G.distIn A s t :=
  le_distIn_iff.2 fun _ hp hA => distIn_le_weight hp fun v hv => hAB (hA v hv)

/-- For `s < G.n` with `s ∈ A`, `G.distIn A s s ≤ 0`. -/
theorem distIn_self_le_zero {G : Graph} {A : Set ℕ} {s : ℕ} (hs : s < G.n) (hsA : s ∈ A) :
    G.distIn A s s ≤ 0 := by
  simpa using distIn_le_weight (isPathFromTo_singleton hs) (by simpa using hsA)

/-- For `s ∈ A`, the distance in `G.induce A` equals `G.distIn A s t`. -/
theorem dist_induce {G : Graph} {A : Finset ℕ} {s t : ℕ} (hs : s ∈ A) :
    (G.induce A).dist s t = G.distIn (A : Set ℕ) s t := by
  apply le_antisymm
  · refine le_distIn_iff.2 fun p hp hA => ?_
    have hp' : (G.induce A).IsPathFromTo s t p := (isPathFromTo_induce_iff hs).2 ⟨hp, hA⟩
    have hle := dist_le_weight hp'
    rwa [weight_induce hA] at hle
  · refine le_dist_iff.2 fun p hp => ?_
    have ⟨hp', hA⟩ := (isPathFromTo_induce_iff hs).1 hp
    have hle := distIn_le_weight (A := (A : Set ℕ)) hp' hA
    rwa [weight_induce hA]

/-! ## Balls -/

/-- Membership characterization of `ballOut`. -/
theorem mem_ballOut_iff {G : Graph} {s v : ℕ} {r : ℝ} :
    v ∈ G.ballOut s r ↔ v < G.n ∧ G.dist s v ≤ (r : EReal) := by
  simp [Graph.ballOut]

/-- Membership characterization of `ballIn`. -/
theorem mem_ballIn_iff {G : Graph} {s v : ℕ} {r : ℝ} :
    v ∈ G.ballIn s r ↔ v < G.n ∧ G.dist v s ≤ (r : EReal) := by
  simp [Graph.ballIn]

/-- In a valid graph, the in-ball equals the out-ball in `G.reverse`. -/
theorem IsValid.ballIn_eq_ballOut_reverse {G : Graph} (hG : G.IsValid) (s : ℕ) (r : ℝ) :
    G.ballIn s r = G.reverse.ballOut s r := by
  ext v
  simp only [mem_ballIn_iff, mem_ballOut_iff, hG.dist_reverse]
  rfl

end

end NegSSSP.Graph
