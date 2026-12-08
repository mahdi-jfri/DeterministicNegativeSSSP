module

public import NegSSSP.Graph.NegCycle
import Mathlib.Data.EReal.Operations

/-!
# Shortest-path trees

This file proves the mathematical facts relating shortest-path trees (`Graph.IsSPT`) and distances
("It is folklore that we can get a shortest-path tree from a distance function, and vice versa",
Section 3):

* `parentPath par v k` is the `k`-edge chain `[par^[k] v, …, par v, v]` ending at `v`.
* **From `IsSPT` to distances:** for every reached vertex `v`, the parent chain reaches `s`, the
  minimal chain is the unique simple tree path from `s` to `v`, its weight equals `dist s v`, and
  for `v ≠ s` we have `G.Adj (par v) v`, `G.Reaches s (par v)`, and
  `dist s v = dist s (par v) + w(par v, v)`.
* **From distances to `IsSPT`:** if `G` has no negative cycle (or none reachable from `s`) and a
  parent function gives, for every reached `v ≠ s`, an edge `(par v, v)` with
  `dist s v = dist s (par v) + w(par v, v)`, and the parent chain from every reached `v` reaches
  `s`, then `G.IsSPT s par`.
* **Existence:** every graph without negative cycles has a shortest-path tree from any vertex `s`.
-/

namespace NegSSSP.Graph

public section

/-! ## Parent chains -/

/-- The `k`-edge path `[par^[k] v, …, par v, v]` obtained by following `par` backwards `k` times
from `v`. -/
@[expose] def parentPath (par : ℕ → ℕ) (v : ℕ) : ℕ → List ℕ
  | 0 => [v]
  | k + 1 => parentPath par (par v) k ++ [v]

/-- `parentPath par v k` has length `k + 1`. -/
@[simp]
theorem parentPath_length (par : ℕ → ℕ) (v : ℕ) (k : ℕ) :
    (parentPath par v k).length = k + 1 := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih => simp [parentPath, ih]

/-- `parentPath par v k` is nonempty. -/
theorem parentPath_ne_nil (par : ℕ → ℕ) (v : ℕ) (k : ℕ) : parentPath par v k ≠ [] := by
  cases k <;> simp [parentPath]

/-- The first vertex of `parentPath par v k` is `par^[k] v`. -/
@[simp]
theorem parentPath_head? (par : ℕ → ℕ) (v : ℕ) (k : ℕ) :
    (parentPath par v k).head? = some (par^[k] v) := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    simp only [parentPath]
    rw [List.head?_append_of_ne_nil _ (parentPath_ne_nil par (par v) k), ih, Function.iterate_succ_apply]

/-- The last vertex of `parentPath par v k` is `v`. -/
@[simp]
theorem parentPath_getLast? (par : ℕ → ℕ) (v : ℕ) (k : ℕ) :
    (parentPath par v k).getLast? = some v := by
  cases k <;> simp [parentPath]

/-- The `i`-th vertex of `parentPath par v k` is `par^[k - i] v`. -/
theorem parentPath_getElem (par : ℕ → ℕ) (v : ℕ) (k i : ℕ) (hi : i < (parentPath par v k).length) :
    (parentPath par v k)[i] = par^[k - i] v := by
  induction k generalizing v i with
  | zero =>
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    rfl
  | succ k ih =>
    simp only [parentPath]
    by_cases hlt : i < (parentPath par (par v) k).length
    · rw [List.getElem_append_left hlt, ih (par v) i hlt]
      have hik : i ≤ k := by rw [parentPath_length] at hlt; omega
      have hsub : k + 1 - i = (k - i) + 1 := by omega
      rw [hsub, Function.iterate_succ_apply]
    · have hlen : (parentPath par (par v) k).length = k + 1 := parentPath_length par (par v) k
      have hi_eq : i = k + 1 := by simp only [parentPath_length] at hi; omega
      subst hi_eq
      rw [List.getElem_append_right (by omega)]
      simp [hlen]

/-- Along `parentPath par v k`, each vertex after the first has the previous vertex as its
parent. -/
theorem parentPath_step (par : ℕ → ℕ) (v : ℕ) (k i : ℕ)
    (hi : i + 1 < (parentPath par v k).length) :
    par (parentPath par v k)[i + 1] = (parentPath par v k)[i] := by
  rw [parentPath_getElem par v k (i + 1) hi,
    parentPath_getElem par v k i (Nat.lt_of_succ_lt hi)]
  have hik : i + 1 ≤ k := by rw [parentPath_length] at hi; omega
  have hsub : k - i = (k - (i + 1)) + 1 := by omega
  rw [hsub, Function.iterate_succ_apply']

/-- Any nonempty list ending at `v` whose consecutive entries satisfy `par p[i+1] = p[i]` is
`parentPath par v (p.length - 1)`. -/
theorem eq_parentPath_of_step {par : ℕ → ℕ} {p : List ℕ} {v : ℕ}
    (hlast : p.getLast? = some v)
    (hstep : ∀ (i : ℕ) (h : i + 1 < p.length), par p[i + 1] = p[i]) :
    p = parentPath par v (p.length - 1) := by
  have hne : p ≠ [] := by intro h; simp [h] at hlast
  have hpos : 0 < p.length := List.length_pos_of_ne_nil hne
  apply List.ext_getElem
  · rw [parentPath_length]
    omega
  · intro i hi₁ hi₂
    rw [parentPath_getElem par v (p.length - 1) i hi₂]
    -- Show by induction on `d = p.length - 1 - i` that `p[i] = par^[d] v`.
    suffices ∀ d, ∀ j (hj : j < p.length), p.length - 1 - j = d → p[j] = par^[d] v from
      this (p.length - 1 - i) i hi₁ rfl
    intro d
    induction d with
    | zero =>
      intro j hj hdj
      have hj_eq : j = p.length - 1 := by omega
      subst hj_eq
      have := hlast
      rw [List.getLast?_eq_getElem?] at this
      simpa [List.getElem?_eq_getElem hj] using this
    | succ d ih =>
      intro j hj hdj
      have hj1 : j + 1 < p.length := by omega
      have h1 := ih (j + 1) hj1 (by omega)
      rw [← hstep j hj1, h1, Function.iterate_succ_apply']

/-- If `k` is the smallest index with `par^[k] v = s`, then `parentPath par v k` has no repeated
vertices. -/
theorem parentPath_nodup_of_minimal {par : ℕ → ℕ} {v s : ℕ} {k : ℕ}
    (hk : par^[k] v = s) (hmin : ∀ j < k, par^[j] v ≠ s) :
    (parentPath par v k).Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro ⟨i, hi⟩ ⟨j, hj⟩ heq
  apply Fin.ext
  dsimp only
  simp only [parentPath_getElem] at heq
  rw [parentPath_length] at hi hj
  by_contra hne
  wlog hlt : i < j generalizing i j
  · exact this j hj i hi heq.symm (Ne.symm hne) (by omega)
  -- `k - j < k - i ≤ k` and `par^[k - i] v = par^[k - j] v`
  let a := k - j
  let b := k - i
  have hab : a < b := by omega
  have hbk : b ≤ k := by omega
  have heq' : par^[b] v = par^[a] v := heq
  have hperiod : ∀ r, par^[b + r] v = par^[a + r] v := by
    intro r
    induction r with
    | zero => simpa using heq'
    | succ r ih =>
      rw [← Nat.add_assoc, Function.iterate_succ_apply', ih,
        ← Nat.add_assoc, Function.iterate_succ_apply']
  have hdrop : par^[k - (b - a)] v = s := by
    have hk_eq : k = b + (k - b) := by omega
    have hka : k - (b - a) = a + (k - b) := by omega
    rw [hka, ← hperiod (k - b), ← hk_eq, hk]
  exact hmin (k - (b - a)) (by omega) hdrop

/-! ## From `IsSPT` to tree paths and distances -/

private lemma ereal_add_coe_inj {x y : EReal} {c : ℝ} :
    x + (c : EReal) = y + (c : EReal) ↔ x = y := by
  constructor
  · intro h
    have h1 := congrArg (· - (c : EReal)) h
    simpa only [EReal.add_sub_cancel_right] using h1
  · intro h
    rw [h]

/-- From `IsSPT G s par`, every reached vertex `v` has a minimal `k` with `par^[k] v = s`, and
`parentPath par v k` is a simple shortest path from `s` to `v`. -/
theorem IsSPT.exists_parentPath {G : Graph} {s : ℕ} {par : ℕ → ℕ}
    (hspt : G.IsSPT s par) {v : ℕ} (hreach : G.Reaches s v) :
    ∃ k, par^[k] v = s ∧ (∀ j < k, par^[j] v ≠ s) ∧
      G.IsPathFromTo s v (parentPath par v k) ∧ (parentPath par v k).Nodup ∧
      ((G.weight (parentPath par v k) : ℝ) : EReal) = G.dist s v := by
  obtain ⟨p, hp, hnd, hdist, hstep⟩ := hspt v hreach
  have heq : p = parentPath par v (p.length - 1) := eq_parentPath_of_step hp.2.2 hstep
  let k := p.length - 1
  have hp' : G.IsPathFromTo s v (parentPath par v k) := heq ▸ hp
  have hnd' : (parentPath par v k).Nodup := heq ▸ hnd
  have hdist' : ((G.weight (parentPath par v k) : ℝ) : EReal) = G.dist s v := heq ▸ hdist
  have hk : par^[k] v = s := by
    have h1 := hp'.2.1
    rw [parentPath_head?] at h1
    exact Option.some.inj h1
  have hmin : ∀ j < k, par^[j] v ≠ s := by
    intro j hjk heq_j
    have hj_lt : k - j < (parentPath par v k).length := by rw [parentPath_length]; omega
    have h0_lt : 0 < (parentPath par v k).length := by rw [parentPath_length]; omega
    have hget_j : (parentPath par v k)[k - j] = s := by
      rw [parentPath_getElem]
      have : k - (k - j) = j := by omega
      rw [this, heq_j]
    have hget_0 : (parentPath par v k)[0] = s := by
      rw [parentPath_getElem]
      simpa using hk
    have hinj := (List.nodup_iff_injective_getElem.1 hnd') (a₁ := ⟨k - j, hj_lt⟩) (a₂ := ⟨0, h0_lt⟩)
      (by simp [hget_j, hget_0])
    have : k - j = 0 := congrArg Fin.val hinj
    omega
  exact ⟨k, hk, hmin, hp', hnd', hdist'⟩

/-- From `IsSPT G s par`, the parent chain from every reached vertex reaches `s`. -/
theorem IsSPT.reaches_root {G : Graph} {s : ℕ} {par : ℕ → ℕ}
    (hspt : G.IsSPT s par) {v : ℕ} (hreach : G.Reaches s v) :
    ∃ k, par^[k] v = s := by
  obtain ⟨k, hk, -⟩ := hspt.exists_parentPath hreach
  exact ⟨k, hk⟩

/-- From `IsSPT G s par`, the distance of a reached vertex `v` is the weight of its tree path
`parentPath par v k` (where `k` is minimal with `par^[k] v = s`). -/
theorem IsSPT.dist_eq_weight_parentPath {G : Graph} {s : ℕ} {par : ℕ → ℕ}
    (hspt : G.IsSPT s par) {v k : ℕ} (hreach : G.Reaches s v)
    (hk : par^[k] v = s) (hmin : ∀ j < k, par^[j] v ≠ s) :
    G.dist s v = ((G.weight (parentPath par v k) : ℝ) : EReal) := by
  obtain ⟨k', hk', hmin', -, -, hdist'⟩ := hspt.exists_parentPath hreach
  have hkk' : k = k' := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact hmin' k hlt hk
    · exact hmin k' hgt hk'
  subst hkk'
  exact hdist'.symm

/-- From `IsSPT G s par`, any simple path from `s` to `v` that follows `par` has weight equal to
`dist s v`. -/
theorem IsSPT.dist_eq_weight_of_path {G : Graph} {s : ℕ} {par : ℕ → ℕ}
    (hspt : G.IsSPT s par) {v : ℕ} {p : List ℕ}
    (hp : G.IsPathFromTo s v p) (hnd : p.Nodup)
    (hstep : ∀ (i : ℕ) (h : i + 1 < p.length), par p[i + 1] = p[i]) :
    G.dist s v = ((G.weight p : ℝ) : EReal) := by
  have heq : p = parentPath par v (p.length - 1) := eq_parentPath_of_step hp.2.2 hstep
  let k := p.length - 1
  have hp' : G.IsPathFromTo s v (parentPath par v k) := heq ▸ hp
  have hnd' : (parentPath par v k).Nodup := heq ▸ hnd
  have hk : par^[k] v = s := by
    have h1 := hp'.2.1
    rw [parentPath_head?] at h1
    exact Option.some.inj h1
  have hmin : ∀ j < k, par^[j] v ≠ s := by
    intro j hjk heq_j
    have hj_lt : k - j < (parentPath par v k).length := by rw [parentPath_length]; omega
    have h0_lt : 0 < (parentPath par v k).length := by rw [parentPath_length]; omega
    have hget_j : (parentPath par v k)[k - j] = s := by
      rw [parentPath_getElem]
      have : k - (k - j) = j := by omega
      rw [this, heq_j]
    have hget_0 : (parentPath par v k)[0] = s := by
      rw [parentPath_getElem]
      simpa using hk
    have hinj := (List.nodup_iff_injective_getElem.1 hnd') (a₁ := ⟨k - j, hj_lt⟩) (a₂ := ⟨0, h0_lt⟩)
      (by simp [hget_j, hget_0])
    have : k - j = 0 := congrArg Fin.val hinj
    omega
  rw [heq]
  exact hspt.dist_eq_weight_parentPath ⟨p, hp⟩ hk hmin

/-- From `IsSPT G s par`, for every reached `v ≠ s`, `par v` is reached from `s`, `(par v, v)` is
an edge, and `dist s v = dist s (par v) + w(par v, v)`. -/
theorem IsSPT.parent_edge_and_dist {G : Graph} {s : ℕ} {par : ℕ → ℕ}
    (hspt : G.IsSPT s par) {v : ℕ} (hreach : G.Reaches s v) (hne : v ≠ s) :
    G.Reaches s (par v) ∧ G.Adj (par v) v ∧
      G.dist s v = G.dist s (par v) + ((G.wt (par v) v : ℝ) : EReal) := by
  obtain ⟨k, hk, -, hp, -, hdist⟩ := hspt.exists_parentPath hreach
  cases k with
  | zero =>
    simp only [Function.iterate_zero_apply] at hk
    exact absurd hk hne
  | succ k =>
    simp only [parentPath] at hp hdist
    have hpre_ne : parentPath par (par v) k ≠ [] := parentPath_ne_nil par (par v) k
    have ⟨hpre_path, _, hadj_raw⟩ := isPath_of_append hp.1 hpre_ne (List.cons_ne_nil _ _)
    have hlast_eq : (parentPath par (par v) k).getLast hpre_ne = par v := by
      have h1 := parentPath_getLast? par (par v) k
      rw [List.getLast?_eq_some_getLast hpre_ne] at h1
      exact Option.some.inj h1
    have hadj : G.Adj (par v) v := by
      simpa [hlast_eq] using hadj_raw
    have hpre_ft : G.IsPathFromTo s (par v) (parentPath par (par v) k) := by
      refine ⟨hpre_path, ?_, parentPath_getLast? par (par v) k⟩
      have h1 := hp.2.1
      rw [List.head?_append_of_ne_nil _ hpre_ne] at h1
      exact h1
    have hreach_par : G.Reaches s (par v) := ⟨_, hpre_ft⟩
    have hwt : G.weight (parentPath par (par v) k ++ [v]) =
        G.weight (parentPath par (par v) k) + G.wt (par v) v :=
      weight_append_singleton (parentPath_getLast? par (par v) k)
    have hle1 : G.dist s v ≤ G.dist s (par v) + ((G.wt (par v) v : ℝ) : EReal) :=
      dist_le_dist_add_wt hreach.right_lt hadj
    have hle2 : G.dist s (par v) + ((G.wt (par v) v : ℝ) : EReal) ≤ G.dist s v := by
      rw [← hdist, hwt]
      have h1 := dist_le_weight hpre_ft
      have h2 := add_le_add_left h1 ((G.wt (par v) v : ℝ) : EReal)
      simpa only [Int.cast_add, EReal.coe_add, add_comm] using h2
    exact ⟨hreach_par, hadj, le_antisymm hle1 hle2⟩

/-- From `IsSPT G s par`, the distance to every reached vertex is an integer. -/
theorem IsSPT.exists_int_dist {G : Graph} {s : ℕ} {par : ℕ → ℕ}
    (hspt : G.IsSPT s par) {v : ℕ} (hreach : G.Reaches s v) :
    ∃ z : ℤ, G.dist s v = ((z : ℝ) : EReal) := by
  obtain ⟨p, -, -, hdist, -⟩ := hspt v hreach
  exact ⟨G.weight p, hdist.symm⟩

/-! ## From distances and parent pointers to `IsSPT` -/

/-- Converse direction (with no negative cycle reachable from `s`): if for every reached `v ≠ s`,
`(par v, v)` is an edge with `dist s v = dist s (par v) + w(par v, v)`, and the parent chain from
every reached `v` reaches `s`, then `par` is a shortest-path tree of `G` from `s`. -/
theorem isSPT_of_dist_eq_of_no_reachable_negCycle {G : Graph} {s : ℕ} {par : ℕ → ℕ}
    (hno : ∀ c, G.IsNegCycle c → ∀ v ∈ c, ¬ G.Reaches s v)
    (hadj : ∀ v, G.Reaches s v → v ≠ s → G.Adj (par v) v)
    (hdist : ∀ v, G.Reaches s v → v ≠ s →
      G.dist s v = G.dist s (par v) + ((G.wt (par v) v : ℝ) : EReal))
    (hchain : ∀ v, G.Reaches s v → ∃ k, par^[k] v = s) :
    G.IsSPT s par := by
  -- Helper: by induction on `k`, if `par^[k] v = s` minimally and `G.Reaches s v`, then
  -- `parentPath par v k` is a path from `s` to `v` of weight `G.dist s v`.
  have hbuild : ∀ k v, G.Reaches s v → par^[k] v = s → (∀ j < k, par^[j] v ≠ s) →
      G.IsPathFromTo s v (parentPath par v k) ∧
        ((G.weight (parentPath par v k) : ℝ) : EReal) = G.dist s v := by
    intro k
    induction k with
    | zero =>
      intro v hreach hk _
      simp only [Function.iterate_zero_apply] at hk
      subst hk
      have hss : G.dist v v = 0 :=
        dist_self_eq_zero_of_no_negCycle_between hreach.left_lt
          (fun c hc u hu ⟨hsu, _⟩ => hno c hc u hu hsu)
      refine ⟨isPathFromTo_singleton hreach.left_lt, ?_⟩
      simp [parentPath, hss]
    | succ k ih =>
      intro v hreach hk hmin
      have hne : v ≠ s := hmin 0 (Nat.zero_lt_succ k)
      have hv_adj : G.Adj (par v) v := hadj v hreach hne
      have hv_dist : G.dist s v = G.dist s (par v) + ((G.wt (par v) v : ℝ) : EReal) :=
        hdist v hreach hne
      have hreach_par : G.Reaches s (par v) := by
        rw [← dist_ne_top_iff]
        intro htop
        rw [htop, EReal.top_add_coe] at hv_dist
        exact dist_ne_top_iff.2 hreach hv_dist
      have hk_par : par^[k] (par v) = s := by
        rwa [← Function.iterate_succ_apply]
      have hmin_par : ∀ j < k, par^[j] (par v) ≠ s := by
        intro j hj
        rw [← Function.iterate_succ_apply]
        exact hmin (j + 1) (Nat.succ_lt_succ hj)
      obtain ⟨hp_par, hw_par⟩ := ih (par v) hreach_par hk_par hmin_par
      have hp_v : G.IsPathFromTo s v (parentPath par v (k + 1)) := by
        simp only [parentPath]
        refine ⟨isPath_append_singleton hp_par.1 (parentPath_getLast? par (par v) k)
          hreach.right_lt hv_adj, ?_, by simp⟩
        rw [List.head?_append_of_ne_nil _ (parentPath_ne_nil par (par v) k)]
        exact hp_par.2.1
      have hw_v : ((G.weight (parentPath par v (k + 1)) : ℝ) : EReal) = G.dist s v := by
        simp only [parentPath]
        rw [weight_append_singleton (parentPath_getLast? par (par v) k),
          Int.cast_add, EReal.coe_add, hw_par, hv_dist]
      exact ⟨hp_v, hw_v⟩
  intro v hreach
  classical
  let k := Nat.find (hchain v hreach)
  have hk : par^[k] v = s := Nat.find_spec (hchain v hreach)
  have hmin : ∀ j < k, par^[j] v ≠ s := fun j hj => Nat.find_min (hchain v hreach) hj
  obtain ⟨hp, hw⟩ := hbuild k v hreach hk hmin
  exact ⟨parentPath par v k, hp, parentPath_nodup_of_minimal hk hmin, hw,
    fun i hi => parentPath_step par v k i hi⟩

/-- Converse direction: if `G` has no negative cycle and a parent function gives, for every reached
`v ≠ s`, an edge `(par v, v)` with `dist s v = dist s (par v) + w(par v, v)`, and the chain from
every reached `v` reaches `s`, then `G.IsSPT s par`. -/
theorem isSPT_of_dist_eq {G : Graph} {s : ℕ} {par : ℕ → ℕ}
    (hno : ∀ c, ¬ G.IsNegCycle c)
    (hadj : ∀ v, G.Reaches s v → v ≠ s → G.Adj (par v) v)
    (hdist : ∀ v, G.Reaches s v → v ≠ s →
      G.dist s v = G.dist s (par v) + ((G.wt (par v) v : ℝ) : EReal))
    (hchain : ∀ v, G.Reaches s v → ∃ k, par^[k] v = s) :
    G.IsSPT s par :=
  isSPT_of_dist_eq_of_no_reachable_negCycle (fun c hc _ _ _ => hno c hc) hadj hdist hchain

/-! ## Existence of a shortest-path tree -/

/-- Every graph without negative cycles admits a shortest-path tree from any vertex `s`. -/
theorem exists_isSPT_of_no_negCycle {G : Graph} (hno : ∀ c, ¬ G.IsNegCycle c) (s : ℕ) :
    ∃ par, G.IsSPT s par := by
  classical
  have hex : ∀ v, G.Reaches s v → ∃ k, ∃ p, G.IsShortestPath s v p ∧ p.length = k := by
    intro v hreach
    obtain ⟨p, hp, -, hdist⟩ := exists_simple_shortest_of_no_negCycle hno hreach
    exact ⟨p.length, p, ⟨hp, hdist⟩, rfl⟩
  let hop (v : ℕ) : ℕ := if h : G.Reaches s v then Nat.find (hex v h) else 0
  let par (v : ℕ) : ℕ :=
    if h : G.Reaches s v ∧ v ≠ s then
      let p := (Nat.find_spec (hex v h.1)).choose
      p[p.length - 2]?.getD s
    else s
  have hstep_prop : ∀ v, (hr : G.Reaches s v) → v ≠ s →
      G.Reaches s (par v) ∧ G.Adj (par v) v ∧
        G.dist s v = G.dist s (par v) + ((G.wt (par v) v : ℝ) : EReal) ∧
        hop (par v) < hop v := by
    intro v hr hne
    have hcond : G.Reaches s v ∧ v ≠ s := ⟨hr, hne⟩
    have hpar_eq : par v = ((Nat.find_spec (hex v hr)).choose)[((Nat.find_spec (hex v hr)).choose).length - 2]?.getD s :=
      dite_eq_left_of_eq_true (eq_true hcond)
    set p := (Nat.find_spec (hex v hr)).choose
    have hp_spec : G.IsShortestPath s v p ∧ p.length = Nat.find (hex v hr) :=
      (Nat.find_spec (hex v hr)).choose_spec
    have hp_sp : G.IsShortestPath s v p := hp_spec.1
    have hp_len : p.length = hop v := by
      simp only [hop, hr, ↓reduceDIte]
      exact hp_spec.2
    have hlen_ge : 2 ≤ p.length := by
      rcases hp_eq : p with _ | ⟨a, _ | ⟨b, rest⟩⟩
      · exact absurd hp_eq hp_sp.1.1.1
      · have h1 := hp_sp.1.2.1
        have h2 := hp_sp.1.2.2
        rw [hp_eq] at h1 h2
        have ha : a = s := Option.some.inj h1
        have hv : a = v := Option.some.inj h2
        exact absurd (hv.symm.trans ha) hne
      · simp
    -- Split `p = q ++ [v]` where `q = p.dropLast`
    have hp_ne : p ≠ [] := hp_sp.1.1.1
    have hlast_eq : p.getLast hp_ne = v := by
      have h1 := hp_sp.1.2.2
      rw [List.getLast?_eq_some_getLast hp_ne] at h1
      exact Option.some.inj h1
    have hsplit : p.dropLast ++ [v] = p := by
      rw [← hlast_eq]
      exact List.dropLast_append_getLast hp_ne
    have hq_ne : p.dropLast ≠ [] := by
      intro hnil
      have := congrArg List.length hsplit
      rw [hnil] at this
      simp at this
      omega
    have hq_len : p.dropLast.length = p.length - 1 := List.length_dropLast
    -- `par v = p.dropLast.getLast hq_ne`
    have hu_eq : par v = p.dropLast.getLast hq_ne := by
      rw [hpar_eq]
      have hi : p.length - 2 < p.length := by omega
      rw [List.getElem?_eq_getElem hi, Option.getD_some, List.getLast_eq_getElem]
      have hi' : p.dropLast.length - 1 < p.dropLast.length := by omega
      rw [List.getElem_dropLast hi']
      congr 1
      omega
    have hpar_last : p.dropLast.getLast? = some (par v) := by
      rw [List.getLast?_eq_some_getLast hq_ne, hu_eq]
    have hp_app : G.IsPath (p.dropLast ++ [v]) := hsplit.symm ▸ hp_sp.1.1
    have ⟨hq_path, _, hadj_raw⟩ := isPath_of_append hp_app hq_ne (List.cons_ne_nil _ _)
    have hadj : G.Adj (par v) v := by
      rw [hu_eq]
      simpa using hadj_raw
    have hq_ft : G.IsPathFromTo s (par v) p.dropLast := by
      refine ⟨hq_path, ?_, hpar_last⟩
      have h1 := hp_sp.1.2.1
      rw [← hsplit, List.head?_append_of_ne_nil _ hq_ne] at h1
      exact h1
    have hreach_par : G.Reaches s (par v) := ⟨p.dropLast, hq_ft⟩
    have hwt : G.weight p = G.weight p.dropLast + G.wt (par v) v := by
      conv_lhs => rw [← hsplit]
      exact weight_append_singleton hpar_last
    have hle1 : G.dist s v ≤ G.dist s (par v) + ((G.wt (par v) v : ℝ) : EReal) :=
      dist_le_dist_add_wt hr.right_lt hadj
    have hle2 : G.dist s (par v) + ((G.wt (par v) v : ℝ) : EReal) ≤ G.dist s v := by
      rw [← hp_sp.2, hwt]
      have h1 := dist_le_weight hq_ft
      have h2 := add_le_add_left h1 ((G.wt (par v) v : ℝ) : EReal)
      simpa only [Int.cast_add, EReal.coe_add, add_comm] using h2
    have hdist_eq : G.dist s v = G.dist s (par v) + ((G.wt (par v) v : ℝ) : EReal) :=
      le_antisymm hle1 hle2
    have hq_dist : ((G.weight p.dropLast : ℝ) : EReal) = G.dist s (par v) := by
      have hadd : G.dist s (par v) + ((G.wt (par v) v : ℝ) : EReal) =
          ((G.weight p.dropLast : ℝ) : EReal) + ((G.wt (par v) v : ℝ) : EReal) := by
        rw [← hdist_eq, ← hp_sp.2, hwt, Int.cast_add, EReal.coe_add]
      exact (ereal_add_coe_inj.1 hadd).symm
    have hq_sp : G.IsShortestPath s (par v) p.dropLast := ⟨hq_ft, hq_dist⟩
    have hhop_le : hop (par v) ≤ p.dropLast.length := by
      simp only [hop, hreach_par, ↓reduceDIte]
      exact Nat.find_min' (hex (par v) hreach_par) ⟨p.dropLast, hq_sp, rfl⟩
    exact ⟨hreach_par, hadj, hdist_eq, by omega⟩
  have hchain : ∀ v, G.Reaches s v → ∃ k, par^[k] v = s := by
    suffices ∀ m v, hop v ≤ m → G.Reaches s v → ∃ k, par^[k] v = s from
      fun v hr => this (hop v) v le_rfl hr
    intro m
    induction m with
    | zero =>
      intro v hm hr
      by_cases hvs : v = s
      · exact ⟨0, hvs⟩
      · have hlt := (hstep_prop v hr hvs).2.2.2
        omega
    | succ m ih =>
      intro v hm hr
      by_cases hvs : v = s
      · exact ⟨0, hvs⟩
      · have ⟨hr_par, _, _, hlt⟩ := hstep_prop v hr hvs
        obtain ⟨k, hk⟩ := ih (par v) (by omega) hr_par
        exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩
  exact ⟨par, isSPT_of_dist_eq hno (fun v hr hne => (hstep_prop v hr hne).2.1)
    (fun v hr hne => (hstep_prop v hr hne).2.2.1) hchain⟩

end

end NegSSSP.Graph
