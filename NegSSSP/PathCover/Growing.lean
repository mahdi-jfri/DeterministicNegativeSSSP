module

public import NegSSSP.Graph.Degree
public import NegSSSP.Graph.Dist
public import NegSSSP.Graph.NegCycle
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Log
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Prod

/-!
# Forward and backward ball growing and Lemma 4.8

This file defines the parameters `ε = 1 / √λ` and `ε' = 9 ⌈log₂ n⌉ / λ`, the forward and backward
balls `B^out_{G[A]}(u, i·d)` and `B^in_{G[A]}(u, i·d)`, and the stopping indices `i^out` and `i^in`
of Section 4.2 of arXiv:2511.08551v1, and proves Lemma 4.8 (`i^out, i^in ≤ λ / 4`).

Documented reading of `ε'`: Section 4.2 writes `ε' = 9 log n / λ`, and ball growing stops at the
first `i` with `deg_G(B_i) ≤ (1 + ε') · deg_G(B_{i-1})`. We read `log n` in `ε'` as the integer
ceiling `⌈log₂ n⌉ = Nat.clog 2 n` so that a word-RAM program can decide the stopping test exactly
in `O(1)` integer word operations via `λ · x ≤ (λ + 9 · ⌈log₂ n⌉) · y` without evaluating real
logarithms. For `n ≥ 2`, `log₂ n ≤ ⌈log₂ n⌉ < log₂ n + 1 ≤ 2 log₂ n`, so Lemma 4.8 holds verbatim
(a larger `ε'` only stops earlier) and the Section 4.4 size and work bounds stay valid.

Main results:
* `outBall_subset_of_mem`, `inBall_subset_of_mem`, `outBall_step_of_path`, `inBall_step_of_path`:
  basic containment and `d`-path step properties of balls in `G[A]`.
* `dist_induce_outBall_eq`, `dist_induce_inBall_eq`: distances from/to `u` inside a ball agree with
  distances in `G[A]` when edge weights are nonnegative.
* `exists_iOut`, `exists_iIn`, `one_le_iOut`, `iOut_spec`, `lt_iOut_gt`, `one_le_iIn`, `iIn_spec`,
  `lt_iIn_gt`: existence and minimality of `i^out` and `i^in`.
* `m_le_n_sq`: every valid graph satisfies `m ≤ n²`.
* `lemma_4_8` (Lemma 4.8, Section 4.3): `i^out ≤ λ / 4` and `i^in ≤ λ / 4` whenever `2 ≤ G.n`,
  `0 ≤ d`, and `10000 * (log₂ G.n) ^ 4 ≤ λ`. (The paper's proof omits `m ≤ n²`, writes `m` for
  `deg_G(V) = 2m`, and drops the `+ 1` from `i^out - 1`; all three are absorbed cleanly by
  `2m ≤ 2n² ≤ n³` and `λ ≥ 10000`, so the stated bound `λ / 4` holds as written.)
-/

namespace NegSSSP.PathCover

open NegSSSP.Graph

/-! ## Parameters and balls -/

@[expose] public section

/-- The parameter `ε = 1 / √λ` of Section 4.2. -/
noncomputable def eps (lam : ℝ) : ℝ :=
  1 / Real.sqrt lam

/-- The parameter `ε' = 9 ⌈log₂ n⌉ / λ` of Section 4.2 (`n` is the vertex count of the top-level
graph `G`). We read `log n` here as the integer ceiling `Nat.clog 2 n` so that a word-RAM program
can decide the ball-growing stopping test `deg_G(B_i) ≤ (1 + ε') · deg_G(B_{i-1})` exactly via
integer arithmetic `λ · x ≤ (λ + 9 ⌈log₂ n⌉) · y`. -/
noncomputable def eps' (n : ℕ) (lam : ℝ) : ℝ :=
  9 * (Nat.clog 2 n : ℝ) / lam

/-- The out-ball `B^out_{G[A]}(u, i · d)`. -/
noncomputable def outBall (G : Graph) (A : Finset ℕ) (u : ℕ) (d : ℝ) (i : ℕ) : Finset ℕ :=
  (G.induce A).ballOut u ((i : ℝ) * d)

/-- The in-ball `B^in_{G[A]}(u, i · d)`. -/
noncomputable def inBall (G : Graph) (A : Finset ℕ) (u : ℕ) (d : ℝ) (i : ℕ) : Finset ℕ :=
  (G.induce A).ballIn u ((i : ℝ) * d)

/-- The stopping index `i^out` of forward growing (Section 4.2): the smallest `i ≥ 1` such that
`deg_G(B^out_{G[A]}(u, i · d)) ≤ (1 + ε') · deg_G(B^out_{G[A]}(u, (i - 1) · d))`. -/
noncomputable def iOut (G : Graph) (A : Finset ℕ) (u : ℕ) (d lam : ℝ) : ℕ :=
  open Classical in
  if h : ∃ i, 1 ≤ i ∧
      (G.degSum (outBall G A u d i) : ℝ) ≤
        (1 + eps' G.n lam) * (G.degSum (outBall G A u d (i - 1)) : ℝ) then
    Nat.find h
  else 1

/-- The stopping index `i^in` of backward growing (Section 4.2): the smallest `i ≥ 1` such that
`deg_G(B^in_{G[A]}(u, i · d)) ≤ (1 + ε') · deg_G(B^in_{G[A]}(u, (i - 1) · d))`. -/
noncomputable def iIn (G : Graph) (A : Finset ℕ) (u : ℕ) (d lam : ℝ) : ℕ :=
  open Classical in
  if h : ∃ i, 1 ≤ i ∧
      (G.degSum (inBall G A u d i) : ℝ) ≤
        (1 + eps' G.n lam) * (G.degSum (inBall G A u d (i - 1)) : ℝ) then
    Nat.find h
  else 1

end

/-! ## Properties of `induce` with `IsNonneg` and balls -/

public section

/-- For `u ∈ A`, every vertex in `outBall G A u d i` belongs to `A`. -/
theorem outBall_subset_of_mem {G : Graph} {A : Finset ℕ} {u : ℕ} {d : ℝ} {i : ℕ} (hu : u ∈ A) :
    outBall G A u d i ⊆ A := by
  intro v hv
  rw [outBall, mem_ballOut_iff] at hv
  have hreach : (G.induce A).Reaches u v :=
    dist_lt_top_iff.1 (lt_of_le_of_lt hv.2 (EReal.coe_lt_top _))
  obtain ⟨p, hp⟩ := hreach
  exact ((isPathFromTo_induce_iff hu).1 hp).2 v hp.last_mem

/-- For `u ∈ A`, every vertex in `inBall G A u d i` belongs to `A`. -/
theorem inBall_subset_of_mem {G : Graph} {A : Finset ℕ} {u : ℕ} {d : ℝ} {i : ℕ} (hu : u ∈ A) :
    inBall G A u d i ⊆ A := by
  intro v hv
  rw [inBall, mem_ballIn_iff] at hv
  have hreach : (G.induce A).Reaches v u :=
    dist_lt_top_iff.1 (lt_of_le_of_lt hv.2 (EReal.coe_lt_top _))
  obtain ⟨p, hp⟩ := hreach
  cases p with
  | nil => exact absurd rfl hp.1.1
  | cons a rest =>
    have ha : a = v := Option.some.inj hp.2.1
    rcases ha with rfl
    cases rest with
    | nil =>
      have huv : a = u := Option.some.inj hp.2.2
      exact huv ▸ hu
    | cons b rest =>
      exact mem_of_isPath_induce hp.1 (by simp) a (by simp)

/-- `u ∈ outBall G A u d i` whenever `u < G.n` and `0 ≤ d`. -/
theorem mem_outBall_self {G : Graph} {A : Finset ℕ} {u : ℕ} {d : ℝ} {i : ℕ}
    (hu : u < G.n) (hd : 0 ≤ d) : u ∈ outBall G A u d i := by
  rw [outBall, mem_ballOut_iff]
  refine ⟨hu, le_trans (dist_self_le_zero hu) ?_⟩
  exact EReal.coe_le_coe_iff.2 (mul_nonneg (Nat.cast_nonneg i) hd)

/-- `u ∈ inBall G A u d i` whenever `u < G.n` and `0 ≤ d`. -/
theorem mem_inBall_self {G : Graph} {A : Finset ℕ} {u : ℕ} {d : ℝ} {i : ℕ}
    (hu : u < G.n) (hd : 0 ≤ d) : u ∈ inBall G A u d i := by
  rw [inBall, mem_ballIn_iff]
  refine ⟨hu, le_trans (dist_self_le_zero hu) ?_⟩
  exact EReal.coe_le_coe_iff.2 (mul_nonneg (Nat.cast_nonneg i) hd)

/-- `outBall` is monotone in the step count `i`. -/
theorem outBall_mono {G : Graph} {A : Finset ℕ} {u : ℕ} {d : ℝ} {i j : ℕ}
    (hd : 0 ≤ d) (hij : i ≤ j) : outBall G A u d i ⊆ outBall G A u d j := by
  intro v hv
  rw [outBall, mem_ballOut_iff] at hv ⊢
  refine ⟨hv.1, le_trans hv.2 (EReal.coe_le_coe_iff.2 ?_)⟩
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hij) hd

/-- `inBall` is monotone in the step count `i`. -/
theorem inBall_mono {G : Graph} {A : Finset ℕ} {u : ℕ} {d : ℝ} {i j : ℕ}
    (hd : 0 ≤ d) (hij : i ≤ j) : inBall G A u d i ⊆ inBall G A u d j := by
  intro v hv
  rw [inBall, mem_ballIn_iff] at hv ⊢
  refine ⟨hv.1, le_trans hv.2 (EReal.coe_le_coe_iff.2 ?_)⟩
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hij) hd

/-- Any path of length at most `d` in `G[A]` starting in `outBall G A u d i` stays inside
`outBall G A u d (i + 1)`. -/
theorem outBall_step_of_path {G : Graph} (hnn : G.IsNonneg) {A : Finset ℕ} {u a : ℕ} {d : ℝ}
    {i : ℕ} {p : List ℕ} (ha : a ∈ outBall G A u d i)
    (hp : (G.induce A).IsPath p) (hhead : p.head? = some a)
    (hwt : ((G.induce A).weight p : ℝ) ≤ d) :
    ∀ v ∈ p, v ∈ outBall G A u d (i + 1) := by
  have hnnA : (G.induce A).IsNonneg := isNonneg_induce hnn A
  rw [outBall, mem_ballOut_iff] at ha
  intro v hv
  rw [outBall, mem_ballOut_iff]
  refine ⟨hp.lt_n hv, ?_⟩
  obtain ⟨p₁, p₂, heq⟩ := List.append_of_mem hv
  have heq' : p = p₁ ++ [v] ++ p₂ := by simpa using heq
  have hp_eq : (G.induce A).IsPath (p₁ ++ [v] ++ p₂) := heq' ▸ hp
  have ⟨h1, h2⟩ := isPath_split_at hp_eq
  have h1_head : (p₁ ++ [v]).head? = some a := by
    have := hhead
    rw [heq', List.head?_append_of_ne_nil _ (by simp)] at this
    exact this
  have h1_ft : (G.induce A).IsPathFromTo a v (p₁ ++ [v]) := ⟨h1, h1_head, by simp⟩
  have hwt_split : (G.induce A).weight p =
      (G.induce A).weight (p₁ ++ [v]) + (G.induce A).weight (v :: p₂) := by
    rw [heq', weight_split_at]
  have hwt_p1 : ((G.induce A).weight (p₁ ++ [v]) : ℝ) ≤ d := by
    have h2nn : 0 ≤ (G.induce A).weight (v :: p₂) := weight_nonneg_of_isNonneg hnnA _
    have hle : (G.induce A).weight (p₁ ++ [v]) ≤ (G.induce A).weight p := by omega
    exact le_trans (Int.cast_le.2 hle) hwt
  have htri := dist_triangle_of_isNonneg hnnA u a v
  have hda : (G.induce A).dist a v ≤ (d : EReal) :=
    le_trans (dist_le_weight h1_ft) (EReal.coe_le_coe_iff.2 hwt_p1)
  calc (G.induce A).dist u v
      ≤ (G.induce A).dist u a + (G.induce A).dist a v := htri
    _ ≤ (((i : ℝ) * d : ℝ) : EReal) + (d : EReal) := add_le_add ha.2 hda
    _ = ((((i + 1 : ℕ) : ℝ) * d : ℝ) : EReal) := by
        rw [← EReal.coe_add]; congr 1; push_cast; ring

/-- Any path of length at most `d` in `G[A]` (with all vertices in `A`) starting in
`A \ inBall G A u d (i + 1)` stays inside `A \ inBall G A u d i`. -/
theorem inBall_step_of_path {G : Graph} (hnn : G.IsNonneg) {A : Finset ℕ} {u a : ℕ} {d : ℝ}
    {i : ℕ} {p : List ℕ} (ha : a ∈ A \ inBall G A u d (i + 1))
    (hp : (G.induce A).IsPath p) (hA : ∀ v ∈ p, v ∈ A) (hhead : p.head? = some a)
    (hwt : ((G.induce A).weight p : ℝ) ≤ d) :
    ∀ v ∈ p, v ∈ A \ inBall G A u d i := by
  have hnnA : (G.induce A).IsNonneg := isNonneg_induce hnn A
  rw [Finset.mem_sdiff] at ha
  intro v hv
  rw [Finset.mem_sdiff]
  refine ⟨hA v hv, ?_⟩
  intro hvin
  apply ha.2
  rw [inBall, mem_ballIn_iff] at hvin ⊢
  refine ⟨hp.lt_n (List.mem_of_head? hhead), ?_⟩
  obtain ⟨p₁, p₂, heq⟩ := List.append_of_mem hv
  have heq' : p = p₁ ++ [v] ++ p₂ := by simpa using heq
  have hp_eq : (G.induce A).IsPath (p₁ ++ [v] ++ p₂) := heq' ▸ hp
  have ⟨h1, h2⟩ := isPath_split_at hp_eq
  have h1_head : (p₁ ++ [v]).head? = some a := by
    have := hhead
    rw [heq', List.head?_append_of_ne_nil _ (by simp)] at this
    exact this
  have h1_ft : (G.induce A).IsPathFromTo a v (p₁ ++ [v]) := ⟨h1, h1_head, by simp⟩
  have hwt_split : (G.induce A).weight p =
      (G.induce A).weight (p₁ ++ [v]) + (G.induce A).weight (v :: p₂) := by
    rw [heq', weight_split_at]
  have hwt_p1 : ((G.induce A).weight (p₁ ++ [v]) : ℝ) ≤ d := by
    have h2nn : 0 ≤ (G.induce A).weight (v :: p₂) := weight_nonneg_of_isNonneg hnnA _
    have hle : (G.induce A).weight (p₁ ++ [v]) ≤ (G.induce A).weight p := by omega
    exact le_trans (Int.cast_le.2 hle) hwt
  have htri := dist_triangle_of_isNonneg hnnA a v u
  have hda : (G.induce A).dist a v ≤ (d : EReal) :=
    le_trans (dist_le_weight h1_ft) (EReal.coe_le_coe_iff.2 hwt_p1)
  calc (G.induce A).dist a u
      ≤ (G.induce A).dist a v + (G.induce A).dist v u := htri
    _ ≤ (d : EReal) + (((i : ℝ) * d : ℝ) : EReal) := add_le_add hda hvin.2
    _ = ((((i + 1 : ℕ) : ℝ) * d : ℝ) : EReal) := by
        rw [← EReal.coe_add]; congr 1; push_cast; ring

/-- In a nonnegative-weight graph, distances from `u` inside `G[B^out]` equal distances in `G[A]`
for every `v ∈ B^out`. -/
theorem dist_induce_outBall_eq {G : Graph} (hnn : G.IsNonneg) {A : Finset ℕ} {u v : ℕ} {d : ℝ}
    {i : ℕ} (hu : u ∈ A) (hv : v ∈ outBall G A u d i) :
    (G.induce (outBall G A u d i)).dist u v = (G.induce A).dist u v := by
  have hnnA : (G.induce A).IsNonneg := isNonneg_induce hnn A
  have hsub : outBall G A u d i ⊆ A := outBall_subset_of_mem hu
  have hv_mem := hv
  rw [outBall, mem_ballOut_iff] at hv_mem
  have hreach : (G.induce A).Reaches u v :=
    dist_lt_top_iff.1 (lt_of_le_of_lt hv_mem.2 (EReal.coe_lt_top _))
  have hno : ∀ c, ¬ (G.induce A).IsNegCycle c := no_negCycle_of_isNonneg hnnA
  obtain ⟨p, hp, -, hdist⟩ := exists_simple_shortest_of_no_negCycle hno hreach
  have hmemA : ∀ w ∈ p, w ∈ A := ((isPathFromTo_induce_iff hu).1 hp).2
  have hpG : G.IsPathFromTo u v p := ((isPathFromTo_induce_iff hu).1 hp).1
  have hmemB : ∀ w ∈ p, w ∈ outBall G A u d i := by
    intro w hw
    rw [outBall, mem_ballOut_iff]
    refine ⟨hp.1.lt_n hw, ?_⟩
    obtain ⟨p₁, p₂, heq⟩ := List.append_of_mem hw
    have heq' : p = p₁ ++ [w] ++ p₂ := by simpa using heq
    have hp_eq : (G.induce A).IsPathFromTo u v (p₁ ++ [w] ++ p₂) := heq' ▸ hp
    have ⟨h1, h2⟩ := isPathFromTo_split_at hp_eq
    have hwt_split : (G.induce A).weight p =
        (G.induce A).weight (p₁ ++ [w]) + (G.induce A).weight (w :: p₂) := by
      rw [heq', weight_split_at]
    have h2nn : 0 ≤ (G.induce A).weight (w :: p₂) := weight_nonneg_of_isNonneg hnnA _
    have hle : (G.induce A).weight (p₁ ++ [w]) ≤ (G.induce A).weight p := by omega
    calc (G.induce A).dist u w
        ≤ (((G.induce A).weight (p₁ ++ [w]) : ℝ) : EReal) := dist_le_weight h1
      _ ≤ (((G.induce A).weight p : ℝ) : EReal) := EReal.coe_le_coe_iff.2 (Int.cast_le.2 hle)
      _ = (G.induce A).dist u v := hdist
      _ ≤ ((i : ℝ) * d : EReal) := hv_mem.2
  have huB : u ∈ outBall G A u d i := hmemB u hp.head_mem
  apply le_antisymm
  · have hpB : (G.induce (outBall G A u d i)).IsPathFromTo u v p :=
      (isPathFromTo_induce_iff huB).2 ⟨hpG, hmemB⟩
    calc (G.induce (outBall G A u d i)).dist u v
        ≤ (((G.induce (outBall G A u d i)).weight p : ℝ) : EReal) := dist_le_weight hpB
      _ = (((G.induce A).weight p : ℝ) : EReal) := by
          rw [weight_induce hmemB, weight_induce hmemA]
      _ = (G.induce A).dist u v := hdist
  · rw [dist_induce huB, dist_induce hu]
    exact distIn_anti (Finset.coe_subset.2 hsub) u v

/-- In a nonnegative-weight graph, distances to `u` inside `G[B^in]` equal distances in `G[A]`
for every `v ∈ B^in`. -/
theorem dist_induce_inBall_eq {G : Graph} (hnn : G.IsNonneg) {A : Finset ℕ} {u v : ℕ} {d : ℝ}
    {i : ℕ} (hu : u ∈ A) (hv : v ∈ inBall G A u d i) :
    (G.induce (inBall G A u d i)).dist v u = (G.induce A).dist v u := by
  have hnnA : (G.induce A).IsNonneg := isNonneg_induce hnn A
  have hsub : inBall G A u d i ⊆ A := inBall_subset_of_mem hu
  have hv_mem := hv
  rw [inBall, mem_ballIn_iff] at hv_mem
  have hreach : (G.induce A).Reaches v u :=
    dist_lt_top_iff.1 (lt_of_le_of_lt hv_mem.2 (EReal.coe_lt_top _))
  have hno : ∀ c, ¬ (G.induce A).IsNegCycle c := no_negCycle_of_isNonneg hnnA
  obtain ⟨p, hp, -, hdist⟩ := exists_simple_shortest_of_no_negCycle hno hreach
  have hvA : v ∈ A := hsub hv
  have hmemA : ∀ w ∈ p, w ∈ A := ((isPathFromTo_induce_iff hvA).1 hp).2
  have hpG : G.IsPathFromTo v u p := ((isPathFromTo_induce_iff hvA).1 hp).1
  have hmemB : ∀ w ∈ p, w ∈ inBall G A u d i := by
    intro w hw
    rw [inBall, mem_ballIn_iff]
    refine ⟨hp.1.lt_n hw, ?_⟩
    obtain ⟨p₁, p₂, heq⟩ := List.append_of_mem hw
    have heq' : p = p₁ ++ [w] ++ p₂ := by simpa using heq
    have hp_eq : (G.induce A).IsPathFromTo v u (p₁ ++ [w] ++ p₂) := heq' ▸ hp
    have ⟨h1, h2⟩ := isPathFromTo_split_at hp_eq
    have hwt_split : (G.induce A).weight p =
        (G.induce A).weight (p₁ ++ [w]) + (G.induce A).weight (w :: p₂) := by
      rw [heq', weight_split_at]
    have h1nn : 0 ≤ (G.induce A).weight (p₁ ++ [w]) := weight_nonneg_of_isNonneg hnnA _
    have hle : (G.induce A).weight (w :: p₂) ≤ (G.induce A).weight p := by omega
    calc (G.induce A).dist w u
        ≤ (((G.induce A).weight (w :: p₂) : ℝ) : EReal) := dist_le_weight h2
      _ ≤ (((G.induce A).weight p : ℝ) : EReal) := EReal.coe_le_coe_iff.2 (Int.cast_le.2 hle)
      _ = (G.induce A).dist v u := hdist
      _ ≤ ((i : ℝ) * d : EReal) := hv_mem.2
  apply le_antisymm
  · have hpB : (G.induce (inBall G A u d i)).IsPathFromTo v u p :=
      (isPathFromTo_induce_iff hv).2 ⟨hpG, hmemB⟩
    calc (G.induce (inBall G A u d i)).dist v u
        ≤ (((G.induce (inBall G A u d i)).weight p : ℝ) : EReal) := dist_le_weight hpB
      _ = (((G.induce A).weight p : ℝ) : EReal) := by
          rw [weight_induce hmemB, weight_induce hmemA]
      _ = (G.induce A).dist v u := hdist
  · rw [dist_induce hv, dist_induce hvA]
    exact distIn_anti (Finset.coe_subset.2 hsub) v u

/-! ## Existence and specification of `iOut` and `iIn` -/

private theorem exists_ball_stabilizes {H : Graph} (hnn : H.IsNonneg) (u : ℕ) {d : ℝ} (hd : 0 ≤ d) :
    ∃ M : ℕ, 1 ≤ M ∧ H.ballOut u ((M : ℝ) * d) = H.ballOut u (((M - 1 : ℕ) : ℝ) * d) := by
  by_cases hd0 : d = 0
  · refine ⟨1, le_rfl, ?_⟩
    simp [hd0]
  · have hdpos : 0 < d := lt_of_le_of_ne hd (Ne.symm hd0)
    obtain ⟨K, hK⟩ := exists_nat_gt ((H.n * H.maxWeight : ℝ) / d)
    refine ⟨K + 1, by omega, ?_⟩
    have hKd : (((H.n : ℤ) * (H.maxWeight : ℤ) : ℤ) : ℝ) ≤ (K : ℝ) * d := by
      have := (div_lt_iff₀ hdpos).1 hK
      push_cast
      linarith
    ext v
    simp only [mem_ballOut_iff, Nat.add_sub_cancel]
    refine ⟨fun ⟨hv, hle⟩ => ⟨hv, ?_⟩, fun ⟨hv, hle⟩ => ⟨hv, le_trans hle (EReal.coe_le_coe_iff.2
      (mul_le_mul_of_nonneg_right (by push_cast; linarith) hd))⟩⟩
    have hreach : H.Reaches u v := dist_lt_top_iff.1 (lt_of_le_of_lt hle (EReal.coe_lt_top _))
    obtain ⟨p, hp, hnd, hdist⟩ := exists_simple_shortest_of_no_negCycle (no_negCycle_of_isNonneg hnn) hreach
    have hlen : p.length ≤ H.n := hp.1.length_le_of_nodup hnd
    have hwt : H.weight p ≤ (H.n : ℤ) * (H.maxWeight : ℤ) :=
      le_trans (weight_le_length_mul_maxWeight H p)
        (mul_le_mul_of_nonneg_right (Int.ofNat_le.2 hlen) (Int.natCast_nonneg _))
    rw [← hdist]
    exact EReal.coe_le_coe_iff.2 (le_trans (Int.cast_le.2 hwt) hKd)

/-- Forward growing always terminates when `0 ≤ d` and `0 ≤ eps' G.n lam`. -/
theorem exists_iOut {G : Graph} (hnn : G.IsNonneg) (A : Finset ℕ) (u : ℕ) {d lam : ℝ}
    (hd : 0 ≤ d) (heps : 0 ≤ eps' G.n lam) :
    ∃ i, 1 ≤ i ∧ (G.degSum (outBall G A u d i) : ℝ) ≤
      (1 + eps' G.n lam) * (G.degSum (outBall G A u d (i - 1)) : ℝ) := by
  obtain ⟨M, hM, heq⟩ := exists_ball_stabilizes (isNonneg_induce hnn A) u hd
  refine ⟨M, hM, ?_⟩
  change (G.degSum ((G.induce A).ballOut u ((M : ℝ) * d)) : ℝ) ≤
    (1 + eps' G.n lam) * (G.degSum ((G.induce A).ballOut u (((M - 1 : ℕ) : ℝ) * d)) : ℝ)
  rw [heq]
  nlinarith [Nat.cast_nonneg (α := ℝ) (G.degSum ((G.induce A).ballOut u (((M - 1 : ℕ) : ℝ) * d)))]

/-- Backward growing always terminates when `G` is valid, `0 ≤ d`, and `0 ≤ eps' G.n lam`. -/
theorem exists_iIn {G : Graph} (hG : G.IsValid) (hnn : G.IsNonneg) (A : Finset ℕ) (u : ℕ)
    {d lam : ℝ} (hd : 0 ≤ d) (heps : 0 ≤ eps' G.n lam) :
    ∃ i, 1 ≤ i ∧ (G.degSum (inBall G A u d i) : ℝ) ≤
      (1 + eps' G.n lam) * (G.degSum (inBall G A u d (i - 1)) : ℝ) := by
  have hrev := isNonneg_reverse (isNonneg_induce hnn A)
  obtain ⟨M, hM, heq⟩ := exists_ball_stabilizes hrev u hd
  refine ⟨M, hM, ?_⟩
  have hbi : ∀ k, inBall G A u d k = (G.induce A).reverse.ballOut u ((k : ℝ) * d) :=
    fun k => (hG.induce A).ballIn_eq_ballOut_reverse u _
  rw [hbi M, hbi (M - 1), heq]
  nlinarith [Nat.cast_nonneg (α := ℝ) (G.degSum ((G.induce A).reverse.ballOut u (((M - 1 : ℕ) : ℝ) * d)))]

/-- `1 ≤ iOut G A u d lam`. -/
theorem one_le_iOut (G : Graph) (A : Finset ℕ) (u : ℕ) (d lam : ℝ) :
    1 ≤ iOut G A u d lam := by
  unfold iOut
  split_ifs with h
  · exact (Nat.find_spec h).1
  · exact le_rfl

/-- `1 ≤ iIn G A u d lam`. -/
theorem one_le_iIn (G : Graph) (A : Finset ℕ) (u : ℕ) (d lam : ℝ) :
    1 ≤ iIn G A u d lam := by
  unfold iIn
  split_ifs with h
  · exact (Nat.find_spec h).1
  · exact le_rfl

/-- Stopping inequality for `iOut`. -/
theorem iOut_spec {G : Graph} (hnn : G.IsNonneg) (A : Finset ℕ) (u : ℕ) {d lam : ℝ}
    (hd : 0 ≤ d) (heps : 0 ≤ eps' G.n lam) :
    (G.degSum (outBall G A u d (iOut G A u d lam)) : ℝ) ≤
      (1 + eps' G.n lam) * (G.degSum (outBall G A u d (iOut G A u d lam - 1)) : ℝ) := by
  have hex := exists_iOut hnn A u hd heps
  unfold iOut
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  exact (Nat.find_spec hex).2

/-- Strict growth for every `1 ≤ i < iOut`. -/
theorem lt_iOut_gt {G : Graph} (hnn : G.IsNonneg) (A : Finset ℕ) (u : ℕ) {d lam : ℝ}
    (hd : 0 ≤ d) (heps : 0 ≤ eps' G.n lam) {i : ℕ} (hi1 : 1 ≤ i) (hi : i < iOut G A u d lam) :
    (1 + eps' G.n lam) * (G.degSum (outBall G A u d (i - 1)) : ℝ) <
      (G.degSum (outBall G A u d i) : ℝ) := by
  have hex := exists_iOut hnn A u hd heps
  unfold iOut at hi
  rw [dite_eq_left_of_eq_true (eq_true hex)] at hi
  have hmin := Nat.find_min hex hi
  push Not at hmin
  exact hmin hi1

/-- Stopping inequality for `iIn`. -/
theorem iIn_spec {G : Graph} (hG : G.IsValid) (hnn : G.IsNonneg) (A : Finset ℕ) (u : ℕ)
    {d lam : ℝ} (hd : 0 ≤ d) (heps : 0 ≤ eps' G.n lam) :
    (G.degSum (inBall G A u d (iIn G A u d lam)) : ℝ) ≤
      (1 + eps' G.n lam) * (G.degSum (inBall G A u d (iIn G A u d lam - 1)) : ℝ) := by
  have hex := exists_iIn hG hnn A u hd heps
  unfold iIn
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  exact (Nat.find_spec hex).2

/-- Strict growth for every `1 ≤ i < iIn`. -/
theorem lt_iIn_gt {G : Graph} (hG : G.IsValid) (hnn : G.IsNonneg) (A : Finset ℕ) (u : ℕ)
    {d lam : ℝ} (hd : 0 ≤ d) (heps : 0 ≤ eps' G.n lam) {i : ℕ} (hi1 : 1 ≤ i)
    (hi : i < iIn G A u d lam) :
    (1 + eps' G.n lam) * (G.degSum (inBall G A u d (i - 1)) : ℝ) <
      (G.degSum (inBall G A u d i) : ℝ) := by
  have hex := exists_iIn hG hnn A u hd heps
  unfold iIn at hi
  rw [dite_eq_left_of_eq_true (eq_true hex)] at hi
  have hmin := Nat.find_min hex hi
  push Not at hmin
  exact hmin hi1

/-! ## Edge count bound `m ≤ n²` and Lemma 4.8 -/

/-- Every valid graph has at most `n²` edges (since `(tail, head)` pairs are distinct in
`{0, …, n - 1}²`). -/
theorem m_le_n_sq {G : Graph} (hG : G.IsValid) : G.m ≤ G.n ^ 2 := by
  let pairs := G.edges.map fun e => (e.1, e.2.1)
  have hsub : pairs.toFinset ⊆ Finset.range G.n ×ˢ Finset.range G.n := by
    intro p hp
    rw [List.mem_toFinset, List.mem_map] at hp
    obtain ⟨e, he, rfl⟩ := hp
    exact Finset.mem_product.2 ⟨Finset.mem_range.2 (hG.fst_lt he), Finset.mem_range.2 (hG.snd_lt he)⟩
  calc G.m = pairs.length := by simp [Graph.m, pairs]
    _ = pairs.toFinset.card := (List.toFinset_card_of_nodup hG.2).symm
    _ ≤ (Finset.range G.n ×ˢ Finset.range G.n).card := Finset.card_le_card hsub
    _ = G.n ^ 2 := by simp [sq]

/-- For `1 ≤ n`, `log₂ n ≤ ⌈log₂ n⌉`. -/
theorem logb_le_clog {n : ℕ} (hn : 1 ≤ n) : Real.logb 2 (n : ℝ) ≤ (Nat.clog 2 n : ℝ) := by
  have hle : (n : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 n) := by
    exact_mod_cast Nat.le_pow_clog (by omega : 1 < 2) n
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hn_pos hle
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at h
  exact h

/-- For `2 ≤ n`, `⌈log₂ n⌉ ≤ log₂ n + 1`. -/
theorem clog_le_logb_add_one {n : ℕ} (hn : 2 ≤ n) :
    (Nat.clog 2 n : ℝ) ≤ Real.logb 2 (n : ℝ) + 1 := by
  have hpos : 1 ≤ Nat.clog 2 n := Nat.clog_pos (by omega : 1 < 2) (by omega : 1 < n)
  have hlt : 2 ^ (Nat.clog 2 n - 1) < n :=
    (Nat.lt_clog_iff_pow_lt (by omega : 1 < 2)).1 (by omega)
  have hle : (2 : ℝ) ^ (Nat.clog 2 n - 1) ≤ (n : ℝ) := by exact_mod_cast le_of_lt hlt
  have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hle
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at h
  have hsub : ((Nat.clog 2 n - 1 : ℕ) : ℝ) = (Nat.clog 2 n : ℝ) - 1 := by
    rw [Nat.cast_sub hpos, Nat.cast_one]
  linarith

/-- Core real-analytic step of Lemma 4.8: if `(1 + 9 ⌈log₂ n⌉ / λ)^k ≤ 2 n²` with `n ≥ 2` and
`λ ≥ 10000 (log₂ n)^4`, then `k + 1 ≤ λ / 4`. -/
private theorem lemma_4_8_arith {n k : ℕ} {lam : ℝ} (hn : 2 ≤ n)
    (hlam : 10000 * (Real.logb 2 n) ^ 4 ≤ lam)
    (hpow : (1 + eps' n lam) ^ k ≤ 2 * (n : ℝ) ^ 2) :
    ((k + 1 : ℕ) : ℝ) ≤ lam / 4 := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_ge_one : (1 : ℝ) ≤ Real.logb 2 n := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hn2
  have hlog_pos : 0 < Real.logb 2 n := by linarith
  have hclog_ge : Real.logb 2 (n : ℝ) ≤ (Nat.clog 2 n : ℝ) := logb_le_clog (by omega)
  have hclog_le : (Nat.clog 2 n : ℝ) ≤ 2 * Real.logb 2 (n : ℝ) := by
    have := clog_le_logb_add_one hn; linarith
  have hlam_ge : (10000 : ℝ) ≤ lam := by
    have h1 : (1 : ℝ) ≤ (Real.logb 2 n) ^ 4 := one_le_pow₀ hlog_ge_one
    linarith
  have hlam_pos : 0 < lam := by linarith
  have heps_pos : 0 < eps' n lam := by
    unfold eps'
    have hclog_pos : (0 : ℝ) < (Nat.clog 2 n : ℝ) := lt_of_lt_of_le hlog_pos hclog_ge
    positivity
  have heps_le : eps' n lam ≤ 1 / 100 := by
    unfold eps'
    rw [div_le_iff₀ hlam_pos]
    have hcube : Real.logb 2 n ≤ (Real.logb 2 n) ^ 4 := by
      have : (1 : ℝ) ≤ (Real.logb 2 n) ^ 3 := one_le_pow₀ hlog_ge_one
      nlinarith
    linarith
  have h1eps_pos : 0 < 1 + eps' n lam := by linarith
  -- Lower bound `Real.log (1 + eps') ≥ (100 / 101) * eps'` via `1 - x⁻¹ ≤ log x`.
  have hlog_eps : (100 / 101 : ℝ) * eps' n lam ≤ Real.log (1 + eps' n lam) := by
    have h1 := Real.one_sub_inv_le_log_of_pos h1eps_pos
    have h2 : (100 / 101 : ℝ) * eps' n lam ≤ 1 - (1 + eps' n lam)⁻¹ := by
      have hne : (1 + eps' n lam) ≠ 0 := ne_of_gt h1eps_pos
      have hrew : 1 - (1 + eps' n lam)⁻¹ = eps' n lam / (1 + eps' n lam) := by
        field_simp [hne]; ring
      rw [hrew, le_div_iff₀ h1eps_pos]
      nlinarith
    linarith
  -- Upper bound `Real.log (2 * n^2) ≤ 3 * Real.log 2 * Real.logb 2 n`.
  have h2n2_le : 2 * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by nlinarith
  have hlog_rhs : (k : ℝ) * Real.log (1 + eps' n lam) ≤ 3 * Real.log 2 * Real.logb 2 n := by
    have hpow_pos : 0 < (1 + eps' n lam) ^ k := pow_pos h1eps_pos k
    have hle1 : Real.log ((1 + eps' n lam) ^ k) ≤ Real.log ((n : ℝ) ^ 3) :=
      Real.log_le_log hpow_pos (le_trans hpow h2n2_le)
    rw [Real.log_pow, Real.log_pow] at hle1
    have hlogn : Real.log (n : ℝ) = Real.log 2 * Real.logb 2 n := by
      rw [Real.logb, mul_div_cancel₀ _ (ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2)))]
    rw [hlogn] at hle1
    push_cast at hle1 ⊢
    linarith
  have hlog2_lt : Real.log 2 < 7 / 10 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hstep1 : (k : ℝ) * ((100 / 101 : ℝ) * (9 * Real.logb 2 n / lam)) ≤
      3 * (7 / 10 : ℝ) * Real.logb 2 n := by
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have heps_ge : 9 * Real.logb 2 n / lam ≤ eps' n lam := by
      unfold eps'
      exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hlam_pos)
    have hmul0 : (k : ℝ) * ((100 / 101 : ℝ) * (9 * Real.logb 2 n / lam)) ≤
        (k : ℝ) * ((100 / 101 : ℝ) * eps' n lam) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left heps_ge (by norm_num)) hk_nn
    have hmul : (k : ℝ) * ((100 / 101 : ℝ) * eps' n lam) ≤ (k : ℝ) * Real.log (1 + eps' n lam) :=
      mul_le_mul_of_nonneg_left hlog_eps hk_nn
    have h3 : 3 * Real.log 2 * Real.logb 2 n ≤ 3 * (7 / 10 : ℝ) * Real.logb 2 n := by nlinarith
    exact le_trans hmul0 (le_trans hmul (le_trans hlog_rhs h3))
  have hk_le : (k : ℝ) ≤ (707 / 3000 : ℝ) * lam := by
    have hrew : (k : ℝ) * ((100 / 101 : ℝ) * (9 * Real.logb 2 n / lam)) =
        ((k : ℝ) * (900 / 101 : ℝ) / lam) * Real.logb 2 n := by ring
    rw [hrew] at hstep1
    have hdiv : (k : ℝ) * (900 / 101 : ℝ) / lam ≤ 21 / 10 := by
      have : ((k : ℝ) * (900 / 101 : ℝ) / lam) * Real.logb 2 n ≤ (21 / 10 : ℝ) * Real.logb 2 n := by
        linarith
      exact le_of_mul_le_mul_right this hlog_pos
    have hmul := (div_le_iff₀ hlam_pos).1 hdiv
    linarith
  push_cast
  linarith

/-- Helper: if `deg_G(u) = 0`, then `outBall G A u d 1 = {u}` (when `u < G.n`, `0 ≤ d`). -/
private theorem outBall_eq_singleton_of_deg_zero {G : Graph} {A : Finset ℕ} {u : ℕ} {d : ℝ} {i : ℕ}
    (hu : u < G.n) (hd : 0 ≤ d) (hdeg : G.deg u = 0) :
    outBall G A u d i = {u} := by
  ext v
  simp only [Finset.mem_singleton]
  constructor
  · intro hv
    rw [outBall, mem_ballOut_iff] at hv
    have hreach : (G.induce A).Reaches u v :=
      dist_lt_top_iff.1 (lt_of_le_of_lt hv.2 (EReal.coe_lt_top _))
    obtain ⟨p, hp⟩ := hreach
    cases p with
    | nil => exact absurd rfl hp.1.1
    | cons a rest =>
      have ha : a = u := Option.some.inj hp.2.1
      rcases ha with rfl
      cases rest with
      | nil => exact (Option.some.inj hp.2.2).symm
      | cons b rest =>
        have hadj := (adj_induce.1 (isPath_cons_cons.1 hp.1).2.1).1
        obtain ⟨c, hc⟩ := hadj
        have hout_pos : 0 < G.outDeg a := by
          unfold Graph.outDeg
          exact List.length_pos_of_mem (List.mem_filter.2 ⟨hc, by simp⟩)
        unfold Graph.deg at hdeg
        omega
  · rintro rfl
    exact mem_outBall_self hu hd

/-- Helper: if `deg_G(u) = 0`, then `inBall G A u d 1 = {u}` (when `u < G.n`, `0 ≤ d`). -/
private theorem inBall_eq_singleton_of_deg_zero {G : Graph} {A : Finset ℕ} {u : ℕ} {d : ℝ} {i : ℕ}
    (hu : u < G.n) (hd : 0 ≤ d) (hdeg : G.deg u = 0) :
    inBall G A u d i = {u} := by
  ext v
  simp only [Finset.mem_singleton]
  constructor
  · intro hv
    rw [inBall, mem_ballIn_iff] at hv
    have hreach : (G.induce A).Reaches v u :=
      dist_lt_top_iff.1 (lt_of_le_of_lt hv.2 (EReal.coe_lt_top _))
    obtain ⟨p, hp⟩ := hreach
    have hlen_one : p.length = 1 := by
      by_contra hne
      have hge2 : 2 ≤ p.length := by
        have := List.length_pos_of_ne_nil hp.1.1; omega
      have hidx : (p.length - 2) + 1 < p.length := by omega
      have hadj := (adj_induce.1 (hp.1.adj_getElem hidx)).1
      have hlast : p[(p.length - 2) + 1] = u := by
        have h1 := hp.2.2
        rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h1
        have hget : p[(p.length - 2) + 1] = p[p.length - 1] := by
          congr 1; omega
        rw [hget]
        exact Option.some.inj h1
      rw [hlast] at hadj
      obtain ⟨c, hc⟩ := hadj
      have hin_pos : 0 < G.inDeg u := by
        unfold Graph.inDeg
        exact List.length_pos_of_mem (List.mem_filter.2 ⟨hc, by simp⟩)
      unfold Graph.deg at hdeg
      omega
    cases p with
    | nil => simp at hlen_one
    | cons a rest =>
      cases rest with
      | nil =>
        have h1 : a = v := Option.some.inj hp.2.1
        have h2 : a = u := Option.some.inj hp.2.2
        omega
      | cons _ _ => simp at hlen_one
  · rintro rfl
    exact mem_inBall_self hu hd

/-- **Lemma 4.8 (forward bound).** `i^out ≤ λ / 4` when `G` is valid and nonnegative, `2 ≤ G.n`,
`0 ≤ d`, `λ ≥ 10000 log₂⁴ n`, `u ∈ A`, and `A ⊆ {0, …, n - 1}`. -/
theorem lemma_4_8_out {G : Graph} (hG : G.IsValid) (hnn : G.IsNonneg) (hn : 2 ≤ G.n)
    {A : Finset ℕ} {u : ℕ} {d lam : ℝ} (hd : 0 ≤ d)
    (hlam : 10000 * (Real.logb 2 G.n) ^ 4 ≤ lam) (hu : u ∈ A) (hA : A ⊆ Finset.range G.n) :
    (iOut G A u d lam : ℝ) ≤ lam / 4 := by
  have hu_lt : u < G.n := Finset.mem_range.1 (hA hu)
  have hlog_ge_one : (1 : ℝ) ≤ Real.logb 2 G.n := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hn)
  have hlam_ge : (10000 : ℝ) ≤ lam := by
    have h1 : (1 : ℝ) ≤ (Real.logb 2 G.n) ^ 4 := one_le_pow₀ hlog_ge_one
    linarith
  have heps_nn : 0 ≤ eps' G.n lam := by
    unfold eps'; positivity
  by_cases hdeg0 : G.deg u = 0
  · -- Isolated vertex `u`: `outBall 0 = outBall 1 = {u}`, so `iOut = 1 ≤ λ / 4`.
    have hi1 : iOut G A u d lam = 1 := by
      have hex := exists_iOut hnn A u hd heps_nn
      unfold iOut
      rw [dite_eq_left_of_eq_true (eq_true hex)]
      apply le_antisymm
      · refine Nat.find_min' hex ⟨le_rfl, ?_⟩
        rw [outBall_eq_singleton_of_deg_zero hu_lt hd hdeg0,
          outBall_eq_singleton_of_deg_zero hu_lt hd hdeg0]
        simp [hdeg0]
      · exact (Nat.find_spec hex).1
    rw [hi1]; push_cast; linarith
  · have hdeg_pos : 1 ≤ G.deg u := by omega
    have hf0 : (1 : ℝ) ≤ (G.degSum (outBall G A u d 0) : ℝ) := by
      have h1 : G.deg u ≤ G.degSum (outBall G A u d 0) := by
        simpa using degSum_mono G (Finset.singleton_subset_iff.2 (mem_outBall_self hu_lt hd))
      exact_mod_cast le_trans hdeg_pos h1
    have hgrow : ∀ k, k < iOut G A u d lam →
        (1 + eps' G.n lam) ^ k ≤ (G.degSum (outBall G A u d k) : ℝ) := by
      intro k
      induction k with
      | zero => intro _; simpa using hf0
      | succ k ih =>
        intro hk
        have hlt := lt_iOut_gt hnn A u hd heps_nn (by omega) hk
        have hih := ih (by omega)
        have h1pos : 0 ≤ 1 + eps' G.n lam := by linarith
        have hmul : (1 + eps' G.n lam) * (1 + eps' G.n lam) ^ k ≤
            (1 + eps' G.n lam) * (G.degSum (outBall G A u d k) : ℝ) :=
          mul_le_mul_of_nonneg_left hih h1pos
        rw [pow_succ']
        exact le_trans hmul (le_of_lt (by simpa using hlt))
    have hi_pos := one_le_iOut G A u d lam
    have hpow : (1 + eps' G.n lam) ^ (iOut G A u d lam - 1) ≤ 2 * (G.n : ℝ) ^ 2 := by
      have h1 := hgrow (iOut G A u d lam - 1) (by omega)
      have h2 : G.degSum (outBall G A u d (iOut G A u d lam - 1)) ≤ 2 * G.m :=
        hG.degSum_le_two_mul_m (Finset.Subset.trans (outBall_subset_of_mem hu) hA)
      have h3 : 2 * G.m ≤ 2 * G.n ^ 2 := Nat.mul_le_mul_left 2 (m_le_n_sq hG)
      have h4 : (G.degSum (outBall G A u d (iOut G A u d lam - 1)) : ℝ) ≤ 2 * (G.n : ℝ) ^ 2 := by
        exact_mod_cast le_trans h2 h3
      exact le_trans h1 h4
    have hres := lemma_4_8_arith hn hlam hpow
    have hEq : iOut G A u d lam - 1 + 1 = iOut G A u d lam := by omega
    rwa [hEq] at hres

/-- **Lemma 4.8 (backward bound).** `i^in ≤ λ / 4` when `G` is valid and nonnegative, `2 ≤ G.n`,
`0 ≤ d`, `λ ≥ 10000 log₂⁴ n`, `u ∈ A`, and `A ⊆ {0, …, n - 1}`. -/
theorem lemma_4_8_in {G : Graph} (hG : G.IsValid) (hnn : G.IsNonneg) (hn : 2 ≤ G.n)
    {A : Finset ℕ} {u : ℕ} {d lam : ℝ} (hd : 0 ≤ d)
    (hlam : 10000 * (Real.logb 2 G.n) ^ 4 ≤ lam) (hu : u ∈ A) (hA : A ⊆ Finset.range G.n) :
    (iIn G A u d lam : ℝ) ≤ lam / 4 := by
  have hu_lt : u < G.n := Finset.mem_range.1 (hA hu)
  have hlog_ge_one : (1 : ℝ) ≤ Real.logb 2 G.n := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hn)
  have hlam_ge : (10000 : ℝ) ≤ lam := by
    have h1 : (1 : ℝ) ≤ (Real.logb 2 G.n) ^ 4 := one_le_pow₀ hlog_ge_one
    linarith
  have heps_nn : 0 ≤ eps' G.n lam := by
    unfold eps'; positivity
  by_cases hdeg0 : G.deg u = 0
  · have hi1 : iIn G A u d lam = 1 := by
      have hex := exists_iIn hG hnn A u hd heps_nn
      unfold iIn
      rw [dite_eq_left_of_eq_true (eq_true hex)]
      apply le_antisymm
      · refine Nat.find_min' hex ⟨le_rfl, ?_⟩
        rw [inBall_eq_singleton_of_deg_zero hu_lt hd hdeg0,
          inBall_eq_singleton_of_deg_zero hu_lt hd hdeg0]
        simp [hdeg0]
      · exact (Nat.find_spec hex).1
    rw [hi1]; push_cast; linarith
  · have hdeg_pos : 1 ≤ G.deg u := by omega
    have hf0 : (1 : ℝ) ≤ (G.degSum (inBall G A u d 0) : ℝ) := by
      have h1 : G.deg u ≤ G.degSum (inBall G A u d 0) := by
        simpa using degSum_mono G (Finset.singleton_subset_iff.2 (mem_inBall_self hu_lt hd))
      exact_mod_cast le_trans hdeg_pos h1
    have hgrow : ∀ k, k < iIn G A u d lam →
        (1 + eps' G.n lam) ^ k ≤ (G.degSum (inBall G A u d k) : ℝ) := by
      intro k
      induction k with
      | zero => intro _; simpa using hf0
      | succ k ih =>
        intro hk
        have hlt := lt_iIn_gt hG hnn A u hd heps_nn (by omega) hk
        have hih := ih (by omega)
        have h1pos : 0 ≤ 1 + eps' G.n lam := by linarith
        have hmul : (1 + eps' G.n lam) * (1 + eps' G.n lam) ^ k ≤
            (1 + eps' G.n lam) * (G.degSum (inBall G A u d k) : ℝ) :=
          mul_le_mul_of_nonneg_left hih h1pos
        rw [pow_succ']
        exact le_trans hmul (le_of_lt (by simpa using hlt))
    have hi_pos := one_le_iIn G A u d lam
    have hpow : (1 + eps' G.n lam) ^ (iIn G A u d lam - 1) ≤ 2 * (G.n : ℝ) ^ 2 := by
      have h1 := hgrow (iIn G A u d lam - 1) (by omega)
      have h2 : G.degSum (inBall G A u d (iIn G A u d lam - 1)) ≤ 2 * G.m :=
        hG.degSum_le_two_mul_m (Finset.Subset.trans (inBall_subset_of_mem hu) hA)
      have h3 : 2 * G.m ≤ 2 * G.n ^ 2 := Nat.mul_le_mul_left 2 (m_le_n_sq hG)
      have h4 : (G.degSum (inBall G A u d (iIn G A u d lam - 1)) : ℝ) ≤ 2 * (G.n : ℝ) ^ 2 := by
        exact_mod_cast le_trans h2 h3
      exact le_trans h1 h4
    have hres := lemma_4_8_arith hn hlam hpow
    have hEq : iIn G A u d lam - 1 + 1 = iIn G A u d lam := by omega
    rwa [hEq] at hres

/-- **Lemma 4.8** (Section 4.3). Both `i^out` and `i^in` are at most `λ / 4`. -/
theorem lemma_4_8 {G : Graph} (hG : G.IsValid) (hnn : G.IsNonneg) (hn : 2 ≤ G.n)
    {A : Finset ℕ} {u : ℕ} {d lam : ℝ} (hd : 0 ≤ d)
    (hlam : 10000 * (Real.logb 2 G.n) ^ 4 ≤ lam) (hu : u ∈ A) (hA : A ⊆ Finset.range G.n) :
    (iOut G A u d lam : ℝ) ≤ lam / 4 ∧ (iIn G A u d lam : ℝ) ≤ lam / 4 :=
  ⟨lemma_4_8_out hG hnn hn hd hlam hu hA, lemma_4_8_in hG hnn hn hd hlam hu hA⟩

end

end NegSSSP.PathCover
