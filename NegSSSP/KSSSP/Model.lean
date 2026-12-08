module

public import NegSSSP.KSSSP.Helpers
public import NegSSSP.PathCover.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

/-!
# Model of `kSSSP` (Section 5.1) and tool interfaces

This file defines the mathematical model of the recursive algorithm `kSSSP(H, s, k)` of
Section 5.1 of B. Haeupler, Y. Jiang and T. Saranurak, *Deterministic Negative-Weight Shortest
Paths in Nearly Linear Time via Path Covers* (arXiv:2511.08551v1), together with the interfaces
for the tools it invokes:

* `PathCoverTool`: the path cover algorithm of Theorem 4.5, parameterized by its slack and size
  constants (`c_lam`, `c_pc`).
* `SCCTool`: strongly connected components in topological order (proved non-vacuous in
  `sccTool_exists`).
* Lemmas 5.4 and 5.5 are represented in the model by `Graph.dist` on the graphs they are called on.

## Documented readings (rounding, `N`, base case, vertex numbering)

* **Fixed top-level vertex count `N`.** The paper writes `λ = 10000 log⁶ n`, `x = 2λ` and base case
  `k = O(log⁶ n)` with a single `n` across the recursion while the vertex count of `G'` may exceed
  `n`. The top-level call `kSSSPTop` fixes `N = H.n`, computes `L = Nat.clog 2 (N + 2) ≥ 1` and
  `λ = pc.lamOf N = pc.lamConst * L ^ 6`, and passes `λ` unchanged to all recursive calls.
* **Integer rounding.** All four parameters are natural numbers:
  - `λ = pc.lamOf N ≥ 10000` (positive integer),
  - base case threshold: `k < 2 * λ` (an explicit `O(log⁶ N)` bound),
  - in the recursive step (`k ≥ 2 * λ`):
    - `d_cov = k / (2 * λ)` (natural floor division; satisfies `1 ≤ d_cov` and `λ * d_cov ≤ k / 2`
      for Lemma 5.8, and `k < (2 * λ) * (d_cov + 1)` so greedy path partitioning in Lemma 5.11
      yields at most `x = 2 * λ` pieces),
    - `k_next = k / 2` (natural floor division; satisfies `k_next < k` for termination),
    - `x = 2 * λ` (exact integer).
* **Vertex numbering.**
  - In `G^C = sccGraph G' comp`: vertices `0, …, G'.n - 1` are the vertices of `G'`, and the
    super-source is `s' = G'.n`, so `G^C.n = G'.n + 1`.
  - In `G'' = layeredGraph H G' π rep s x`: the copy of `u' < G'.n` in layer `i < x` (0-indexed)
    is `i * G'.n + u'`, and the super-source is `s'' = x * G'.n`, so `G''.n = x * G'.n + 1`.
-/

@[expose] public section

namespace NegSSSP.KSSSP

open Graph

/-! ## Tool interfaces -/

/-- Output of a path cover call: the projection graph `G'`, the projection map `π`, and the
representative map `rep`. -/
structure PathCoverOut where
  /-- The covering projection graph `G'`. -/
  G' : Graph
  /-- The projection map `π : V(G') → V(H)`. -/
  π : ℕ → ℕ
  /-- The representative map `rep : V(H) → V(G')`. -/
  rep : ℕ → ℕ

/-- Specification of the path cover algorithm of Theorem 4.5 as used by Section 5.1, parameterized
by its slack constant `c_lam` and size constant `c_pc`.

For any graph `H` with `HasReps`, `∑_{v ∈ V(G')} deg_H(π(v)) ≥ 2 |E(H)|`, so the `moreover` bound
of Theorem 4.5 has factor `2 * H.m` (see `corrections/paper.md`, entry 2). -/
structure PathCoverTool where
  /-- The path cover algorithm taking `(H, d_cov, lam)`. -/
  run : Graph → ℕ → ℕ → PathCoverOut
  /-- Constant in the slack lower bound `lam ≥ c_lam · log⁴(|V(H)| + 2)` (`10000` in Thm. 4.5). -/
  c_lam : ℝ
  hc_lam : 0 ≤ c_lam
  /-- Constant in the size blowup `1 + c_pc · log²(|V(H)| + 2) / √lam` (`100` in Thm. 4.5). -/
  c_pc : ℝ
  hc_pc : 0 ≤ c_pc
  valid : ∀ (H : Graph) (d lam : ℕ), H.IsValid → H.IsNonneg → 1 ≤ d →
    c_lam * (Real.logb 2 ((H.n : ℝ) + 2)) ^ 4 ≤ (lam : ℝ) →
    (run H d lam).G'.IsValid
  cover : ∀ (H : Graph) (d lam : ℕ), H.IsValid → H.IsNonneg → 1 ≤ d →
    c_lam * (Real.logb 2 ((H.n : ℝ) + 2)) ^ 4 ≤ (lam : ℝ) →
    H.IsRepPathCover (run H d lam).G' (run H d lam).π (run H d lam).rep (d : ℝ) (lam : ℝ)
  edge_bound : ∀ (H : Graph) (d lam : ℕ), H.IsValid → H.IsNonneg → 1 ≤ d →
    c_lam * (Real.logb 2 ((H.n : ℝ) + 2)) ^ 4 ≤ (lam : ℝ) →
    ((run H d lam).G'.m : ℝ) ≤
      (1 + c_pc * (Real.logb 2 ((H.n : ℝ) + 2)) ^ 2 / Real.sqrt (lam : ℝ)) * (H.m : ℝ)
  deg_bound : ∀ (H : Graph) (d lam : ℕ), H.IsValid → H.IsNonneg → 1 ≤ d →
    c_lam * (Real.logb 2 ((H.n : ℝ) + 2)) ^ 4 ≤ (lam : ℝ) →
    ((∑ v ∈ Finset.range (run H d lam).G'.n, H.deg ((run H d lam).π v) : ℕ) : ℝ) ≤
      (1 + c_pc * (Real.logb 2 ((H.n : ℝ) + 2)) ^ 2 / Real.sqrt (lam : ℝ)) * (2 * (H.m : ℝ))

/-- Leading constant for `λ = lamConst * ⌈log₂(N + 2)⌉⁶`, chosen so that across all recursion
levels (where `log₂(|V(H_t)| + 2) ≤ 10 · ⌈log₂(N + 2)⌉`) both the slack precondition and the
`1 / ⌈log₂(N + 2)⌉` blowup bound hold. -/
noncomputable def PathCoverTool.lamConst (pc : PathCoverTool) : ℕ :=
  max 10000 (max ⌈pc.c_lam * 10 ^ 4⌉₊ ⌈(pc.c_pc * 10 ^ 2) ^ 2⌉₊)

/-- The integer diameter slack parameter `λ(N) = lamConst · ⌈log₂(N + 2)⌉⁶` fixed for all
levels of `kSSSP` on a top-level graph of `N` vertices (fixing `N` at the top level keeps `λ`
unchanged even when recursive instances grow beyond `N` vertices). -/
noncomputable def PathCoverTool.lamOf (pc : PathCoverTool) (N : ℕ) : ℕ :=
  pc.lamConst * (Nat.clog 2 (N + 2)) ^ 6

theorem PathCoverTool.lamConst_ge (pc : PathCoverTool) : 10000 ≤ pc.lamConst :=
  le_max_left _ _

theorem clog2_add_two_pos (N : ℕ) : 1 ≤ Nat.clog 2 (N + 2) := by
  have h1 : 1 < N + 2 := by omega
  have h2 : 0 < Nat.clog 2 (N + 2) := Nat.clog_pos (by omega) h1
  omega

theorem PathCoverTool.lamOf_pos (pc : PathCoverTool) (N : ℕ) : 1 ≤ pc.lamOf N := by
  unfold PathCoverTool.lamOf
  have h1 := pc.lamConst_ge
  have h2 : 1 ≤ (Nat.clog 2 (N + 2)) ^ 6 := Nat.one_le_pow 6 _ (clog2_add_two_pos N)
  nlinarith

/-- Non-vacuity check: on the 2-vertex DAG `0 → 1` of weight `0`, the identity projection
simultaneously satisfies all four conclusions of `PathCoverTool` for any `c_pc ≥ 0`, `d ≥ 1`,
`lam ≥ 1`. -/
theorem pathCover_conditions_satisfiable (c_pc : ℝ) (hc_pc : 0 ≤ c_pc) (d lam : ℕ)
    (hd : 1 ≤ d) (hlam : 1 ≤ lam) :
    let H : Graph := ⟨2, [(0, 1, 0)]⟩
    H.IsValid ∧ H.IsNonneg ∧
    H.IsRepPathCover H id id (d : ℝ) (lam : ℝ) ∧
    (H.m : ℝ) ≤ (1 + c_pc * (Real.logb 2 (H.n + 2)) ^ 2 / Real.sqrt (lam : ℝ)) * (H.m : ℝ) ∧
    ((∑ v ∈ Finset.range H.n, H.deg (id v) : ℕ) : ℝ) ≤
      (1 + c_pc * (Real.logb 2 (H.n + 2)) ^ 2 / Real.sqrt (lam : ℝ)) * (2 * (H.m : ℝ)) := by
  intro H
  have hval : H.IsValid := by unfold Graph.IsValid H; decide
  have hnn : H.IsNonneg := by intro e he; simp [H] at he; subst he; simp
  have hadj : ∀ u v, H.Adj u v ↔ u = 0 ∧ v = 1 := by
    intro u v; simp [Graph.Adj, H]
  have hpaths : ∀ p, H.IsPath p → p = [0] ∨ p = [1] ∨ p = [0, 1] := by
    intro p hp
    rcases p with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
    · exact absurd rfl hp.1
    · have : a < 2 := hp.2.1 a (by simp)
      have ha : a = 0 ∨ a = 1 := by omega
      rcases ha with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · obtain ⟨_, hab, _⟩ := isPath_cons_cons.1 hp
      obtain ⟨rfl, rfl⟩ := (hadj a b).1 hab
      exact Or.inr (Or.inr rfl)
    · obtain ⟨_, hab, hbc⟩ := isPath_cons_cons.1 hp
      obtain ⟨_, hbc', _⟩ := isPath_cons_cons.1 hbc
      obtain ⟨rfl, rfl⟩ := (hadj a b).1 hab
      obtain ⟨h0, _⟩ := (hadj 1 c).1 hbc'
      omega
  have hscc : ∀ u v, v ∈ H.scc u → v = u := by
    intro u v ⟨⟨p₁, hp₁⟩, ⟨p₂, hp₂⟩⟩
    rcases hpaths p₁ hp₁.1 with rfl | rfl | rfl <;>
    rcases hpaths p₂ hp₂.1 with rfl | rfl | rfl <;>
    simp [Graph.IsPathFromTo] at hp₁ hp₂ <;> omega
  have hrep : H.IsRepPathCover H id id (d : ℝ) (lam : ℝ) := by
    refine ⟨⟨⟨fun _ hx => hx, fun e he => ⟨⟨_, he⟩, (hval.wt_eq_of_mem he).symm⟩⟩,
      fun p hp _ => ⟨p, hp.1, List.map_id p⟩, ?_⟩,
      fun v hv => ⟨hv, rfl⟩,
      fun p hp _ => ⟨p, hp.1, List.map_id p, by simp⟩⟩
    intro u s hs t ht
    have hsu : s = u := hscc u s hs
    have htu : t = u := hscc u t ht
    rw [hsu, htu]
    have hu : u < H.n := by
      obtain ⟨p, hp⟩ := hs.1
      rw [hsu] at hp
      exact hp.1.2.1 u (List.mem_of_head? hp.2.1)
    have hle : H.distIn (H.scc u) u u ≤ ((H.weight [u] : ℝ) : EReal) :=
      iInf₂_le [u] ⟨isPathFromTo_singleton hu, by rw [hsu] at hs; simpa using hs⟩
    refine le_trans hle ?_
    rw [weight_singleton]
    have hmul : (0 : ℝ) ≤ (lam : ℝ) * (d : ℝ) := by positivity
    exact_mod_cast hmul
  have hlog_nn : 0 ≤ c_pc * (Real.logb 2 (H.n + 2)) ^ 2 / Real.sqrt (lam : ℝ) := by
    positivity
  have hsum : ∑ v ∈ Finset.range H.n, H.deg (id v) = 2 * H.m := hval.sum_deg_eq_two_mul_m
  refine ⟨hval, hnn, hrep, ?_, ?_⟩
  · nlinarith [Nat.cast_nonneg (α := ℝ) H.m]
  · rw [hsum]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) H.m]

/-- Specification of the strongly connected components algorithm in topological order:
two vertices share a component number iff they lie in the same SCC, and edges between distinct
SCCs go to strictly larger component numbers. -/
structure SCCTool where
  /-- Component numbering `comp G : ℕ → ℕ`. -/
  comp : Graph → ℕ → ℕ
  /-- Vertices share a component number iff they lie in the same SCC. -/
  same_scc : ∀ G, G.IsValid → ∀ u < G.n, ∀ v < G.n, comp G u = comp G v ↔ v ∈ G.scc u
  /-- Every edge between distinct SCCs goes to a strictly larger component number. -/
  topo : ∀ G, G.IsValid → ∀ e ∈ G.edges,
    comp G e.1 ≠ comp G e.2.1 → comp G e.1 < comp G e.2.1

/-- Non-vacuity of `SCCTool`: every valid graph admits a topological SCC numbering. -/
theorem sccTool_exists : Nonempty SCCTool := by
  classical
  let f (G : Graph) : ℕ → ℕ := (Graph.exists_isTopoSCC G).choose
  have hf : ∀ G : Graph, G.IsTopoSCC (f G) := fun G => (Graph.exists_isTopoSCC G).choose_spec.1
  refine ⟨⟨f, fun G _ => (hf G).1, fun G hG e he hne => ?_⟩⟩
  have hu := (hG.1 e he).1
  have hv := (hG.1 e he).2
  exact (hf G).2 e.1 hu e.2.1 hv ⟨e.2.2, he⟩ fun hs => hne (((hf G).1 e.1 hu e.2.1 hv).2 hs)

/-! ## Graph constructions of Section 5.1 -/

/-- Restoring the original weights of `H` on the path cover `G'₀` of `H_{≥0}` to obtain `G'`
(Section 5.1: "for every `(u', v') ∈ E(G'_{\ge 0})` with `w(π(u'), π(v')) < 0`, set
`w_{G'}(u', v') := w(π(u'), π(v'))`"). -/
def restoreWeights (H G'₀ : Graph) (π : ℕ → ℕ) : Graph :=
  ⟨G'₀.n, G'₀.edges.map fun e => (e.1, e.2.1, H.wt (π e.1) (π e.2.1))⟩

/-- The graph `G^C` of Section 5.1: keep only edges of `G'` whose endpoints lie in the same SCC
(according to `comp`), add a super-source `s' = G'.n`, and add `0`-weight edges `(s', v', 0)` for
every `v' < G'.n`. -/
def sccGraph (G' : Graph) (comp : ℕ → ℕ) : Graph :=
  let intra := G'.edges.filter fun e => comp e.1 == comp e.2.1
  let srcEdges := (List.range G'.n).map fun v' => (G'.n, v', (0 : ℤ))
  ⟨G'.n + 1, intra ++ srcEdges⟩

/-- Copy `i` (`0 ≤ i < x`) of vertex `u' < G'.n` in `G''`. -/
def layeredVertex (G' : Graph) (i u' : ℕ) : ℕ :=
  i * G'.n + u'

/-- The super-source `s'' = x * G'.n` of `G''`. -/
def layeredSource (G' : Graph) (x : ℕ) : ℕ :=
  x * G'.n

/-- The layered graph `G''` of Section 5.1:
1. `x` copies `G'_0, …, G'_{x-1}` of `G'` (vertex `u'` in copy `i` is `i * G'.n + u'`),
2. for each `0 ≤ i < x - 1`, `u' < G'.n`, and `(π(u'), v) ∈ E(H)`, the edge
   `(u'_i, (rep v)_{i+1})` with weight `w_H(π(u'), v)`,
3. super-source `s'' = x * G'.n` with `0`-weight edges `(s'', u'_i)` for every `i < x` and
   `u' < G'.n` with `π(u') = s`. -/
def layeredGraph (H G' : Graph) (π rep : ℕ → ℕ) (s x : ℕ) : Graph :=
  let n' := G'.n
  let intra := (List.range x).flatMap fun i =>
    G'.edges.map fun e => (i * n' + e.1, i * n' + e.2.1, e.2.2)
  let inter := (List.range (x - 1)).flatMap fun i =>
    (List.range n').flatMap fun u' =>
      (H.edges.filter fun e => e.1 == π u').map fun e =>
        (i * n' + u', (i + 1) * n' + rep e.2.1, e.2.2)
  let srcEdges := (List.range x).flatMap fun i =>
    ((List.range n').filter fun u' => π u' == s).map fun u' =>
      (x * n', i * n' + u', (0 : ℤ))
  ⟨x * n' + 1, intra ++ inter ++ srcEdges⟩

/-- The potential `φ` on `G''` (Section 5.1): `φ(u'_i) = d_{s'}(u')` for `u'_i ≠ s''`, and
`φ(s'') = 0`. -/
noncomputable def layeredPotential (G' : Graph) (x : ℕ) (d : ℕ → EReal) (v : ℕ) : ℤ :=
  if v < x * G'.n then erealToInt (d (v % G'.n)) else 0

/-- Combining distances over copies of `G'` in `G''` (Section 5.1):
`d_s(u) = min { d_{s''}(u'_i) + φ(u'_i) | u'_i ∈ V(G''), π(u') = u }`. -/
noncomputable def combineDists (G' : Graph) (π : ℕ → ℕ) (x : ℕ)
    (d'' : ℕ → EReal) (φ : ℕ → ℤ) (u : ℕ) : EReal :=
  ⨅ (i : ℕ) (_ : i < x) (u' : ℕ) (_ : u' < G'.n) (_ : π u' = u),
    d'' (i * G'.n + u') + ((φ (i * G'.n + u') : ℝ) : EReal)

/-! ## The recursive algorithm `kSSSP` (Section 5.1) -/

/-- Mathematical model of `kSSSP(H, s, k)` (Section 5.1) with fixed diameter slack parameter `lam`.
Base case `k < 2 * lam` invokes Lemma 5.5 (`H.dist s`). The recursive step computes the
`d_cov`-path cover of `H_{≥0}` with `d_cov = k / (2 * lam)`, restores weights to form `G'`,
builds `G^C` and recurses with `k / 2`, builds `G''` with `x = 2 * lam` copies, applies
Lemma 5.4 to `G''_φ`, and outputs `d_s`. -/
noncomputable def kSSSP (pc : Graph → ℕ → ℕ → PathCoverOut) (lam : ℕ) (scc : SCCTool)
    (H : Graph) (s k : ℕ) : ℕ → EReal :=
  if hk : k < 2 * lam ∨ lam = 0 then
    fun u => H.dist s u
  else
    let d_cov := k / (2 * lam)
    let out := pc H.posPart d_cov lam
    let G' := restoreWeights H out.G' out.π
    let GC := sccGraph G' (scc.comp G')
    let s' := G'.n
    let d_s' := kSSSP pc lam scc GC s' (k / 2)
    let x := 2 * lam
    let G'' := layeredGraph H G' out.π out.rep s x
    let s'' := layeredSource G' x
    let φ := layeredPotential G' x d_s'
    let d_s'' := fun v => (G''.adjust φ).dist s'' v
    combineDists G' out.π x d_s'' φ
termination_by k
decreasing_by
  have _ : ¬ (k < 2 * lam) := fun h => hk (Or.inl h)
  have _ : lam ≠ 0 := fun h => hk (Or.inr h)
  omega

/-- Top-level call `kSSSP(H, s, H.n)` with `λ = pc.lamOf H.n` (fixing the top-level vertex count
`H.n` across all recursive calls). -/
noncomputable def kSSSPTop (pc : PathCoverTool) (scc : SCCTool) (H : Graph) (s : ℕ) : ℕ → EReal :=
  kSSSP pc.run (pc.lamOf H.n) scc H s H.n

/-- Restricted SSSP solver (Lemma 5.3, mathematical model): computes distances with `kSSSPTop` and
converts them to a shortest-path tree by the folklore construction `sptParent`. -/
noncomputable def restrictedSSSP (pc : PathCoverTool) (scc : SCCTool) (H : Graph) (s : ℕ) :
    ℕ → ℕ :=
  sptParent H s (fun v => erealToInt (kSSSPTop pc scc H s v))

/-! ## Properties of `restoreWeights` (`G'`) -/

theorem restoreWeights_n (H G'₀ : Graph) (π : ℕ → ℕ) : (restoreWeights H G'₀ π).n = G'₀.n := rfl

theorem restoreWeights_m (H G'₀ : Graph) (π : ℕ → ℕ) : (restoreWeights H G'₀ π).m = G'₀.m := by
  simp [restoreWeights, Graph.m]

theorem restoreWeights_isValid {H G'₀ : Graph} {π : ℕ → ℕ} (hG' : G'₀.IsValid) :
    (restoreWeights H G'₀ π).IsValid := by
  refine ⟨?_, ?_⟩
  · intro e he
    simp only [restoreWeights, List.mem_map] at he
    obtain ⟨e', he', rfl⟩ := he
    exact hG'.1 e' he'
  · have heq : ((restoreWeights H G'₀ π).edges.map fun e => (e.1, e.2.1)) =
        G'₀.edges.map fun e => (e.1, e.2.1) := by
      simp [restoreWeights, List.map_map, Function.comp_def]
    rw [heq]
    exact hG'.2

theorem restoreWeights_adj_iff (H G'₀ : Graph) (π : ℕ → ℕ) (u v : ℕ) :
    (restoreWeights H G'₀ π).Adj u v ↔ G'₀.Adj u v := by
  constructor
  · rintro ⟨c, hc⟩
    simp only [restoreWeights, List.mem_map] at hc
    obtain ⟨⟨a, b, w⟩, hm, heq⟩ := hc
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl, _⟩
    exact ⟨w, hm⟩
  · rintro ⟨w, hm⟩
    exact ⟨H.wt (π u) (π v), by
      simp only [restoreWeights, List.mem_map]
      exact ⟨(u, v, w), hm, rfl⟩⟩

theorem restoreWeights_wt {H G'₀ : Graph} {π : ℕ → ℕ} (hG' : G'₀.IsValid)
    {u v : ℕ} (h : G'₀.Adj u v) :
    (restoreWeights H G'₀ π).wt u v = H.wt (π u) (π v) := by
  obtain ⟨w, hm⟩ := h
  have hm' : (u, v, H.wt (π u) (π v)) ∈ (restoreWeights H G'₀ π).edges := by
    simp only [restoreWeights, List.mem_map]
    exact ⟨(u, v, w), hm, rfl⟩
  exact (restoreWeights_isValid hG').wt_eq_of_mem hm'

theorem restoreWeights_isPath_iff (H G'₀ : Graph) (π : ℕ → ℕ) (p : List ℕ) :
    (restoreWeights H G'₀ π).IsPath p ↔ G'₀.IsPath p := by
  unfold Graph.IsPath
  simp only [List.isChain_iff_getElem, restoreWeights_adj_iff]
  rfl

theorem restoreWeights_reaches_iff (H G'₀ : Graph) (π : ℕ → ℕ) (u v : ℕ) :
    (restoreWeights H G'₀ π).Reaches u v ↔ G'₀.Reaches u v := by
  simp only [Graph.Reaches, Graph.IsPathFromTo, restoreWeights_isPath_iff]

theorem restoreWeights_scc_eq (H G'₀ : Graph) (π : ℕ → ℕ) (u : ℕ) :
    (restoreWeights H G'₀ π).scc u = G'₀.scc u := by
  ext v; simp only [Graph.scc, Set.mem_ofPred_eq, restoreWeights_reaches_iff]

/-- If `(G'₀, π)` is a projection onto `H_{≥0}`, then `(G', π)` with restored weights is a
projection onto `H`. -/
theorem restoreWeights_isProjection {H G'₀ : Graph} {π : ℕ → ℕ}
    (hproj : H.posPart.IsProjection G'₀ π) :
    H.IsProjection (restoreWeights H G'₀ π) π := by
  refine ⟨hproj.1, ?_⟩
  intro e he
  simp only [restoreWeights, List.mem_map] at he
  obtain ⟨e', he', rfl⟩ := he
  exact ⟨adj_posPart.1 (hproj.2 e' he').1, rfl⟩

/-- Every path in a projection `(G', π)` onto `H` projects to a path in `H` of the same weight. -/
theorem isProjection_map_path {H G' : Graph} {π : ℕ → ℕ} (hH : H.IsValid) (hG' : G'.IsValid)
    (hproj : H.IsProjection G' π) {p' : List ℕ} (hp' : G'.IsPath p') :
    H.IsPath (p'.map π) ∧ H.weight (p'.map π) = G'.weight p' := by
  match p' with
  | [] => exact absurd rfl hp'.1
  | [a] =>
    exact ⟨isPath_singleton (hproj.1 a (hp'.2.1 a (by simp))), rfl⟩
  | a :: b :: rest =>
    obtain ⟨ha, hab, hrest⟩ := isPath_cons_cons.1 hp'
    obtain ⟨hpath_r, hwt_r⟩ := isProjection_map_path hH hG' hproj hrest
    have hm := hG'.mem_edges_of_adj hab
    have hpr := hproj.2 (a, b, G'.wt a b) hm
    dsimp only at hpr
    simp only [List.map_cons] at hwt_r ⊢
    rw [weight_cons_cons, weight_cons_cons]
    exact ⟨isPath_cons_cons.2 ⟨hproj.1 a ha, hpr.1, hpath_r⟩, by omega⟩

/-! ## Properties of `sccGraph` (`G^C`) -/

theorem sccGraph_n (G' : Graph) (comp : ℕ → ℕ) : (sccGraph G' comp).n = G'.n + 1 := rfl

theorem sccGraph_mem_edges_iff (G' : Graph) (comp : ℕ → ℕ) (e : ℕ × ℕ × ℤ) :
    e ∈ (sccGraph G' comp).edges ↔
      (e ∈ G'.edges ∧ comp e.1 = comp e.2.1) ∨ (e.1 = G'.n ∧ e.2.1 < G'.n ∧ e.2.2 = 0) := by
  simp only [sccGraph, List.mem_append, List.mem_filter, beq_iff_eq, List.mem_map, List.mem_range]
  constructor
  · rintro (h | ⟨v', hv', heq⟩)
    · exact Or.inl h
    · exact Or.inr (by rcases e with ⟨a, b, c⟩; simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl⟩; exact ⟨rfl, hv', rfl⟩)
  · rintro (h | ⟨h1, h2, h3⟩)
    · exact Or.inl h
    · exact Or.inr ⟨e.2.1, h2, by rcases e with ⟨a, b, c⟩; simp only at h1 h3; subst h1; subst h3; rfl⟩

theorem sccGraph_isValid {G' : Graph} (hG' : G'.IsValid) (comp : ℕ → ℕ) :
    (sccGraph G' comp).IsValid := by
  refine ⟨?_, ?_⟩
  · intro e he
    rcases (sccGraph_mem_edges_iff G' comp e).1 he with ⟨hm, _⟩ | ⟨h1, h2, _⟩
    · have := hG'.1 e hm; simp [sccGraph_n]; omega
    · simp [sccGraph_n]; omega
  · simp only [sccGraph, List.map_append, List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · exact hG'.2.sublist ((List.filter_sublist).map _)
    · rw [List.map_map]
      exact List.nodup_range.map (fun a b h => by simpa using h)
    · intro p hp1 q hp2 hpq
      subst hpq
      simp only [List.mem_map, List.mem_filter] at hp1
      simp only [List.mem_map, List.mem_range] at hp2
      obtain ⟨e, ⟨he, _⟩, rfl⟩ := hp1
      obtain ⟨_, ⟨v', _, rfl⟩, heq⟩ := hp2
      have h1 : e.1 < G'.n := (hG'.1 e he).1
      have h2 : e.1 = G'.n := (Prod.mk.inj heq).1.symm
      omega

theorem sccGraph_no_inEdge_src {G' : Graph} (hG' : G'.IsValid) (comp : ℕ → ℕ)
    {e : ℕ × ℕ × ℤ} (he : e ∈ (sccGraph G' comp).edges) : e.2.1 ≠ G'.n := by
  rcases (sccGraph_mem_edges_iff G' comp e).1 he with ⟨hm, _⟩ | ⟨_, h2, _⟩
  · have := (hG'.1 e hm).2; omega
  · omega

theorem sccGraph_inDeg_src {G' : Graph} (hG' : G'.IsValid) (comp : ℕ → ℕ) :
    (sccGraph G' comp).inDeg G'.n = 0 := by
  unfold Graph.inDeg
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro e he
  rw [decide_eq_true_eq]
  exact sccGraph_no_inEdge_src hG' comp he

theorem sccGraph_wt_intra {G' : Graph} (hG' : G'.IsValid) (comp : ℕ → ℕ)
    {u v : ℕ} (huv : G'.Adj u v) (hcomp : comp u = comp v) :
    (sccGraph G' comp).wt u v = G'.wt u v := by
  have hm : (u, v, G'.wt u v) ∈ (sccGraph G' comp).edges :=
    (sccGraph_mem_edges_iff G' comp _).2 (Or.inl ⟨hG'.mem_edges_of_adj huv, hcomp⟩)
  exact (sccGraph_isValid hG' comp).wt_eq_of_mem hm

theorem sccGraph_wt_src {G' : Graph} (hG' : G'.IsValid) (comp : ℕ → ℕ)
    {v : ℕ} (hv : v < G'.n) : (sccGraph G' comp).wt G'.n v = 0 := by
  have hm : (G'.n, v, 0) ∈ (sccGraph G' comp).edges :=
    (sccGraph_mem_edges_iff G' comp _).2 (Or.inr ⟨rfl, hv, rfl⟩)
  exact (sccGraph_isValid hG' comp).wt_eq_of_mem hm

/-! ## Properties of `layeredGraph` (`G''`) -/

theorem layeredGraph_n (H G' : Graph) (π rep : ℕ → ℕ) (s x : ℕ) :
    (layeredGraph H G' π rep s x).n = x * G'.n + 1 := rfl

theorem layeredGraph_mem_edges_iff (H G' : Graph) (π rep : ℕ → ℕ) (s x : ℕ) (e : ℕ × ℕ × ℤ) :
    e ∈ (layeredGraph H G' π rep s x).edges ↔
      (∃ i < x, ∃ e' ∈ G'.edges, e = (i * G'.n + e'.1, i * G'.n + e'.2.1, e'.2.2)) ∨
      (∃ i < x - 1, ∃ u' < G'.n, ∃ eh ∈ H.edges, eh.1 = π u' ∧
        e = (i * G'.n + u', (i + 1) * G'.n + rep eh.2.1, eh.2.2)) ∨
      (∃ i < x, ∃ u' < G'.n, π u' = s ∧ e = (x * G'.n, i * G'.n + u', 0)) := by
  simp only [layeredGraph, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range,
    List.mem_filter, beq_iff_eq]
  constructor
  · rintro ((⟨i, hi, e', he', rfl⟩ | ⟨i, hi, u', hu', eh, ⟨heh, he1⟩, rfl⟩) | ⟨i, hi, u', ⟨hu', hπ⟩, rfl⟩)
    · exact Or.inl ⟨i, hi, e', he', rfl⟩
    · exact Or.inr (Or.inl ⟨i, hi, u', hu', eh, heh, he1, rfl⟩)
    · exact Or.inr (Or.inr ⟨i, hi, u', hu', hπ, rfl⟩)
  · rintro (⟨i, hi, e', he', rfl⟩ | ⟨i, hi, u', hu', eh, heh, he1, rfl⟩ | ⟨i, hi, u', hu', hπ, rfl⟩)
    · exact Or.inl (Or.inl ⟨i, hi, e', he', rfl⟩)
    · exact Or.inl (Or.inr ⟨i, hi, u', hu', eh, ⟨heh, he1⟩, rfl⟩)
    · exact Or.inr ⟨i, hi, u', ⟨hu', hπ⟩, rfl⟩

/-- Key arithmetic lemma: `i₁ * n + u₁ = i₂ * n + u₂` with `u₁, u₂ < n` implies `i₁ = i₂ ∧ u₁ = u₂`. -/
theorem div_mod_unique {n i₁ i₂ u₁ u₂ : ℕ} (hu₁ : u₁ < n) (hu₂ : u₂ < n)
    (heq : i₁ * n + u₁ = i₂ * n + u₂) : i₁ = i₂ ∧ u₁ = u₂ := by
  have hn : 0 < n := by omega
  have h1 : (i₁ * n + u₁) / n = i₁ := by
    rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt hu₁, add_zero]
  have h2 : (i₂ * n + u₂) / n = i₂ := by
    rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt hu₂, add_zero]
  have hi : i₁ = i₂ := by rw [← h1, heq, h2]
  subst hi
  exact ⟨rfl, by omega⟩

theorem layeredVertex_lt {G' : Graph} {x i u' : ℕ} (hi : i < x) (hu' : u' < G'.n) :
    i * G'.n + u' < x * G'.n := by
  have : (i + 1) * G'.n ≤ x * G'.n := Nat.mul_le_mul_right G'.n hi
  nlinarith

theorem layeredGraph_isValid {H G' : Graph} {π rep : ℕ → ℕ} {s x : ℕ}
    (hH : H.IsValid) (hG' : G'.IsValid) (hreps : HasReps G' π rep {v | v < H.n}) :
    (layeredGraph H G' π rep s x).IsValid := by
  refine ⟨?_, ?_⟩
  · intro e he
    rcases (layeredGraph_mem_edges_iff H G' π rep s x e).1 he with
      ⟨i, hi, e', he', rfl⟩ | ⟨i, hi, u', hu', eh, heh, _, rfl⟩ | ⟨i, hi, u', hu', _, rfl⟩
    · have h1 := layeredVertex_lt hi (hG'.1 e' he').1
      have h2 := layeredVertex_lt hi (hG'.1 e' he').2
      simp [layeredGraph_n]; omega
    · have hv : eh.2.1 < H.n := (hH.1 eh heh).2
      have hrv : rep eh.2.1 < G'.n := (hreps eh.2.1 hv).1
      have h1 := layeredVertex_lt (by omega : i < x) hu'
      have h2 := layeredVertex_lt (by omega : i + 1 < x) hrv
      simp [layeredGraph_n]; omega
    · have h2 := layeredVertex_lt hi hu'
      simp [layeredGraph_n]; omega
  · -- Prove Nodup of `(tail, head)` across `intra ++ inter ++ srcEdges`.
    let n' := G'.n
    let intra := (List.range x).flatMap fun i =>
      G'.edges.map fun e => (i * n' + e.1, i * n' + e.2.1, e.2.2)
    let inter := (List.range (x - 1)).flatMap fun i =>
      (List.range n').flatMap fun u' =>
        (H.edges.filter fun e => e.1 == π u').map fun e =>
          (i * n' + u', (i + 1) * n' + rep e.2.1, e.2.2)
    let srcEdges := (List.range x).flatMap fun i =>
      ((List.range n').filter fun u' => π u' == s).map fun u' =>
        (x * n', i * n' + u', (0 : ℤ))
    change ((intra ++ inter ++ srcEdges).map fun e => (e.1, e.2.1)).Nodup
    have h_intra_nd : (intra.map fun e => (e.1, e.2.1)).Nodup := by
      dsimp only [intra]
      rw [List.map_flatMap, List.nodup_flatMap]
      refine ⟨fun i _ => ?_, ?_⟩
      · have hmap : ((G'.edges.map fun e => (i * n' + e.1, i * n' + e.2.1, e.2.2)).map
              fun e => (e.1, e.2.1)) =
            (G'.edges.map fun e => (e.1, e.2.1)).map fun p => (i * n' + p.1, i * n' + p.2) := by
          simp [List.map_map, Function.comp_def]
        rw [hmap]
        exact hG'.2.map (fun p q h => by
          simp only [Prod.mk.injEq] at h
          exact Prod.ext (by omega) (by omega))
      · refine List.nodup_range.pairwise_of_forall_ne fun i hi j hj hij => ?_
        intro p hp1 hp2
        simp only [List.mem_map] at hp1 hp2
        obtain ⟨_, ⟨e₁, he₁, rfl⟩, rfl⟩ := hp1
        obtain ⟨_, ⟨e₂, he₂, rfl⟩, heq⟩ := hp2
        have htail : j * n' + e₂.1 = i * n' + e₁.1 := (Prod.mk.inj heq).1
        exact hij (div_mod_unique (hG'.1 e₂ he₂).1 (hG'.1 e₁ he₁).1 htail).1.symm
    have h_inter_nd : (inter.map fun e => (e.1, e.2.1)).Nodup := by
      dsimp only [inter]
      rw [List.map_flatMap, List.nodup_flatMap]
      refine ⟨fun i _ => ?_, ?_⟩
      · rw [List.map_flatMap, List.nodup_flatMap]
        refine ⟨fun u' _ => ?_, ?_⟩
        · rw [List.map_map]
          have hsub : ((H.edges.filter fun e => e.1 == π u').map fun e => (e.1, e.2.1)).Nodup :=
            hH.2.sublist ((List.filter_sublist).map _)
          have hinj : ∀ a ∈ H.edges.filter fun e => e.1 == π u',
              ∀ b ∈ H.edges.filter fun e => e.1 == π u',
              (i * n' + u', (i + 1) * n' + rep a.2.1) = (i * n' + u', (i + 1) * n' + rep b.2.1) →
              (a.1, a.2.1) = (b.1, b.2.1) := by
            intro a ha b hb heq
            simp only [List.mem_filter, beq_iff_eq] at ha hb
            simp only [Prod.mk.injEq] at heq
            have hrep_eq : rep a.2.1 = rep b.2.1 := by omega
            have hv_eq : a.2.1 = b.2.1 := by
              have h1 := (hreps a.2.1 (hH.1 a ha.1).2).2
              have h2 := (hreps b.2.1 (hH.1 b hb.1).2).2
              rw [← h1, hrep_eq, h2]
            exact Prod.ext (ha.2.trans hb.2.symm) hv_eq
          suffices ∀ l : List (ℕ × ℕ × ℤ),
              (l.map fun e => (e.1, e.2.1)).Nodup →
              (∀ a ∈ l, ∀ b ∈ l,
                (i * n' + u', (i + 1) * n' + rep a.2.1) = (i * n' + u', (i + 1) * n' + rep b.2.1) →
                (a.1, a.2.1) = (b.1, b.2.1)) →
              (l.map ((fun e : ℕ × ℕ × ℤ => (e.1, e.2.1)) ∘
                fun e => (i * n' + u', (i + 1) * n' + rep e.2.1, e.2.2))).Nodup from
            this _ hsub hinj
          intro l hnd hi'
          induction l with
          | nil => simp
          | cons a rest ih =>
            simp only [List.map_cons, List.nodup_cons] at hnd ⊢
            refine ⟨?_, ih hnd.2 (fun x hx y hy => hi' x (by simp [hx]) y (by simp [hy]))⟩
            intro hmem
            simp only [List.mem_map, Function.comp_def] at hmem
            obtain ⟨b, hb, heq⟩ := hmem
            have hp := hi' b (by simp [hb]) a (by simp) heq
            exact hnd.1 (List.mem_map.2 ⟨b, hb, hp⟩)
        · refine List.nodup_range.pairwise_of_forall_ne fun u₁ hu₁ u₂ hu₂ hne => ?_
          intro p hp1 hp2
          simp only [List.mem_map] at hp1 hp2
          obtain ⟨_, ⟨e₁, _, rfl⟩, rfl⟩ := hp1
          obtain ⟨_, ⟨e₂, _, rfl⟩, heq⟩ := hp2
          have htail : i * n' + u₂ = i * n' + u₁ := (Prod.mk.inj heq).1
          exact hne (by omega)
      · refine List.nodup_range.pairwise_of_forall_ne fun i hi j hj hij => ?_
        intro p hp1 hp2
        simp only [List.mem_map, List.mem_flatMap, List.mem_range] at hp1 hp2
        obtain ⟨_, ⟨u₁, hu₁, e₁, _, rfl⟩, rfl⟩ := hp1
        obtain ⟨_, ⟨u₂, hu₂, e₂, _, rfl⟩, heq⟩ := hp2
        have htail : j * n' + u₂ = i * n' + u₁ := (Prod.mk.inj heq).1
        exact hij (div_mod_unique hu₂ hu₁ htail).1.symm
    have h_src_nd : (srcEdges.map fun e => (e.1, e.2.1)).Nodup := by
      dsimp only [srcEdges]
      rw [List.map_flatMap, List.nodup_flatMap]
      refine ⟨fun i _ => ?_, ?_⟩
      · rw [List.map_map]
        exact (List.nodup_range.sublist List.filter_sublist).map
          (fun u₁ u₂ h => by simp only [Function.comp_def, Prod.mk.injEq] at h; omega)
      · refine List.nodup_range.pairwise_of_forall_ne fun i hi j hj hij => ?_
        intro p hp1 hp2
        simp only [List.mem_map, List.mem_filter, List.mem_range] at hp1 hp2
        obtain ⟨_, ⟨u₁, ⟨hu₁, _⟩, rfl⟩, rfl⟩ := hp1
        obtain ⟨_, ⟨u₂, ⟨hu₂, _⟩, rfl⟩, heq⟩ := hp2
        have hhead : j * n' + u₂ = i * n' + u₁ := (Prod.mk.inj heq).2
        exact hij (div_mod_unique hu₂ hu₁ hhead).1.symm
    rw [List.map_append, List.map_append, List.nodup_append, List.nodup_append]
    refine ⟨⟨h_intra_nd, h_inter_nd, ?_⟩, h_src_nd, ?_⟩
    · intro p hp1 q hp2 hpq
      subst hpq
      dsimp only [intra, inter] at hp1 hp2
      simp only [List.mem_map, List.mem_flatMap, List.mem_range, List.mem_filter,
        beq_iff_eq] at hp1 hp2
      obtain ⟨_, ⟨i₁, _, e₁, he₁, rfl⟩, rfl⟩ := hp1
      obtain ⟨_, ⟨i₂, _, u₂, hu₂, e₂, ⟨he₂, _⟩, rfl⟩, heq⟩ := hp2
      have htail : i₂ * n' + u₂ = i₁ * n' + e₁.1 := (Prod.mk.inj heq).1
      have hhead : (i₂ + 1) * n' + rep e₂.2.1 = i₁ * n' + e₁.2.1 := (Prod.mk.inj heq).2
      have hi1 := (div_mod_unique hu₂ (hG'.1 e₁ he₁).1 htail).1
      have hi2 := (div_mod_unique (hreps e₂.2.1 (hH.1 e₂ he₂).2).1 (hG'.1 e₁ he₁).2 hhead).1
      omega
    · intro p hp1 q hp2 hpq
      subst hpq
      dsimp only [intra, inter, srcEdges] at hp1 hp2
      simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range,
        List.mem_filter, beq_iff_eq] at hp1 hp2
      obtain ⟨_, ⟨i₃, _, u₃, _, rfl⟩, heq⟩ := hp2
      rcases hp1 with ⟨_, ⟨i₁, hi₁, e₁, he₁, rfl⟩, rfl⟩ | ⟨_, ⟨i₂, hi₂, u₂, hu₂, _, _, rfl⟩, rfl⟩
      · have hlt := layeredVertex_lt hi₁ (hG'.1 e₁ he₁).1
        have htail : x * G'.n = i₁ * G'.n + e₁.1 := (Prod.mk.inj heq).1
        omega
      · have hlt := layeredVertex_lt (by omega : i₂ < x) hu₂
        have htail : x * G'.n = i₂ * G'.n + u₂ := (Prod.mk.inj heq).1
        omega

theorem layeredGraph_no_inEdge_src {H G' : Graph} {π rep : ℕ → ℕ} {s x : ℕ}
    (hH : H.IsValid) (hG' : G'.IsValid) (hreps : HasReps G' π rep {v | v < H.n})
    {e : ℕ × ℕ × ℤ} (he : e ∈ (layeredGraph H G' π rep s x).edges) : e.2.1 ≠ x * G'.n := by
  rcases (layeredGraph_mem_edges_iff H G' π rep s x e).1 he with
    ⟨i, hi, e', he', rfl⟩ | ⟨i, hi, u', _, eh, heh, _, rfl⟩ | ⟨i, hi, u', hu', _, rfl⟩
  · have := layeredVertex_lt hi (hG'.1 e' he').2; dsimp only; omega
  · have := layeredVertex_lt (by omega : i + 1 < x) (hreps eh.2.1 (hH.1 eh heh).2).1; dsimp only; omega
  · have := layeredVertex_lt hi hu'; dsimp only; omega

/-- Every non-source edge of `G''` does not decrease the layer index `v / G'.n`. -/
theorem layeredGraph_layer_mono {H G' : Graph} {π rep : ℕ → ℕ} {s x : ℕ}
    (hH : H.IsValid) (hG' : G'.IsValid) (hreps : HasReps G' π rep {v | v < H.n})
    {e : ℕ × ℕ × ℤ} (he : e ∈ (layeredGraph H G' π rep s x).edges)
    (hne : e.1 ≠ x * G'.n) :
    e.1 / G'.n ≤ e.2.1 / G'.n ∧ e.1 < x * G'.n ∧ e.2.1 < x * G'.n := by
  rcases (layeredGraph_mem_edges_iff H G' π rep s x e).1 he with
    ⟨i, hi, e', he', rfl⟩ | ⟨i, hi, u', hu', eh, heh, _, rfl⟩ | ⟨i, _, _, _, _, rfl⟩
  · have h1 := (hG'.1 e' he').1
    have h2 := (hG'.1 e' he').2
    have hn : 0 < G'.n := by omega
    have hd1 : (i * G'.n + e'.1) / G'.n = i := by
      rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt h1, add_zero]
    have hd2 : (i * G'.n + e'.2.1) / G'.n = i := by
      rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt h2, add_zero]
    exact ⟨by dsimp only; rw [hd1, hd2], layeredVertex_lt hi h1, layeredVertex_lt hi h2⟩
  · have h2 := (hreps eh.2.1 (hH.1 eh heh).2).1
    have hn : 0 < G'.n := by omega
    have hd1 : (i * G'.n + u') / G'.n = i := by
      rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt hu', add_zero]
    have hd2 : ((i + 1) * G'.n + rep eh.2.1) / G'.n = i + 1 := by
      rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt h2, add_zero]
    exact ⟨by dsimp only; rw [hd1, hd2]; omega,
      layeredVertex_lt (by omega) hu', layeredVertex_lt (by omega) h2⟩
  · exact absurd rfl hne

/-- Every non-source edge of `G''` projects via `v ↦ π (v % G'.n)` to an edge of `H` with the
same weight. -/
theorem layeredGraph_proj_edge {H G' : Graph} {π rep : ℕ → ℕ} {s x : ℕ}
    (hH : H.IsValid) (hG' : G'.IsValid) (hproj : H.IsProjection G' π)
    (hreps : HasReps G' π rep {v | v < H.n})
    {e : ℕ × ℕ × ℤ} (he : e ∈ (layeredGraph H G' π rep s x).edges)
    (hne : e.1 ≠ x * G'.n) :
    H.Adj (π (e.1 % G'.n)) (π (e.2.1 % G'.n)) ∧
      e.2.2 = H.wt (π (e.1 % G'.n)) (π (e.2.1 % G'.n)) := by
  rcases (layeredGraph_mem_edges_iff H G' π rep s x e).1 he with
    ⟨i, _, e', he', rfl⟩ | ⟨i, _, u', hu', eh, heh, he1, rfl⟩ | ⟨_, _, _, _, _, rfl⟩
  · have h1 := (hG'.1 e' he').1
    have h2 := (hG'.1 e' he').2
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h1,
      Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h2]
    exact hproj.2 e' he'
  · have h2 := (hreps eh.2.1 (hH.1 eh heh).2).1
    have hπ2 := (hreps eh.2.1 (hH.1 eh heh).2).2
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hu',
      Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h2, hπ2, ← he1]
    exact ⟨⟨_, heh⟩, (hH.wt_eq_of_mem heh).symm⟩
  · exact absurd rfl hne

end NegSSSP.KSSSP
