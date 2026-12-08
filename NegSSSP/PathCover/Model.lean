module

public import NegSSSP.PathCover.Layer
public import NegSSSP.PathCover.Growing
public import NegSSSP.Graph.SPT
import Mathlib.Tactic.Ring

/-!
# The algorithm `PathCover` (Section 4.2) and the diameter of `H^mid`

This file defines the recursive model `pathCover` of the algorithm `PathCover(A)` from Section 4.2
of arXiv:2511.08551v1, proves that its choice parameters exist (`exists_pathCoverChoices`), proves
the exact case-unfolding equations (with all recursive calls on strictly smaller vertex sets), and
proves the diameter bound of the middle graph `H^mid` (Section 4.3, "Bounding diameter").

Choices and conventions:
* The arbitrary pivot `u ∈ A` and shortest-path trees `T^out` (in `G[B^out]`) and `T^in` (in
  `(G[B^in]).reverse`) are parameters in `PathCoverChoices G d lam`. In the generalized model
  `pathCoverAt G d lam chs pos A`, each call at recursion position `pos : List ℕ` (the list of
  child indices `0` or `1` from the root) uses `chs pos`, so distinct calls on the same subset `A`
  may make different choices. `pathCover G d lam ch A` is the constant-choice special case
  `pathCoverAt G d lam (fun _ => ch) [] A`.
* Forward growing performs `deg_G(B^out)` memory accesses and backward growing performs
  `deg_G(B^in)` accesses; forward growing stops first when `G.degSum Bout ≤ G.degSum Bin`.
* `n = G.n` is the vertex count of the top-level graph, fixed throughout the recursion, and
  logarithms are to base `2`.
* For `A = ∅` (which can arise in Case 2 recursive calls when a ball covers all of `A`),
  `pathCover` returns the empty projection `compactInduce G ∅ ∅`.

Departure from the paper:
1. In Case 2, `H^mid` (`midGraph`) restricts its representatives to `M = B^out ∩ B^in` rather than
   all of `V(H^mid) = V(T̃^out) ∪ V(T̃^in)` (see `corrections/paper.md`, entry 3).
2. In the symmetric Case 2 (when backward growing stops first), the layers are nested as
   `Layer(H̄^out, Layer(H^mid, H̃^in))` rather than flat `Layer(H̄^out, H^mid, H̃^in)` (see
   `corrections/paper.md`, entry 4).
-/

namespace NegSSSP.PathCover

open NegSSSP.Graph

/-! ## Choices and subtrees `T̃^out`, `T̃^in`, `H^mid` -/

@[expose] public section

/-- The arbitrary choices made by `PathCover` on each nonempty subset `A ⊆ {0, …, n - 1}`:
a pivot vertex `pivot A ∈ A`, a shortest-path tree `parOut A` of `G[B^out]` rooted at `pivot A`,
and a reversed shortest-path tree `parIn A` of `G[B^in]` rooted at `pivot A`. -/
structure PathCoverChoices (G : Graph) (d lam : ℝ) where
  /-- Pivot vertex `u ∈ A`. -/
  pivot : Finset ℕ → ℕ
  /-- `pivot A ∈ A` whenever `A` is nonempty. -/
  pivot_mem : ∀ A : Finset ℕ, A.Nonempty → pivot A ∈ A
  /-- Parent pointers of the shortest-path tree `T^out` in `G[B^out]`. -/
  parOut : Finset ℕ → ℕ → ℕ
  /-- `parOut A` is an SPT of `G[B^out]` from `pivot A`. -/
  parOut_spt : ∀ A : Finset ℕ, A.Nonempty → A ⊆ Finset.range G.n →
    (G.induce (outBall G A (pivot A) d (iOut G A (pivot A) d lam))).IsSPT (pivot A) (parOut A)
  /-- Parent pointers of the reversed shortest-path tree `T^in` in `(G[B^in]).reverse`. -/
  parIn : Finset ℕ → ℕ → ℕ
  /-- `parIn A` is an SPT of `(G[B^in]).reverse` from `pivot A`. -/
  parIn_spt : ∀ A : Finset ℕ, A.Nonempty → A ⊆ Finset.range G.n →
    ((G.induce (inBall G A (pivot A) d (iIn G A (pivot A) d lam))).reverse).IsSPT
      (pivot A) (parIn A)

/-- The parent chain `[v, par v, par (par v), …, u]` up to `fuel` steps, stopping at `u`. -/
def ancestorChain (par : ℕ → ℕ) (u : ℕ) : ℕ → ℕ → List ℕ
  | 0, v => [v]
  | fuel + 1, v => if v = u then [u] else v :: ancestorChain par u fuel (par v)

/-- Vertices of `T̃^out`: all nodes in `V(T^out)` that can reach `M = B^out ∩ B^in` in `T^out`. -/
def tildeOutVerts (parOut : ℕ → ℕ) (u : ℕ) (Bout Bin : Finset ℕ) : Finset ℕ :=
  (Bout ∩ Bin).biUnion fun m => (ancestorChain parOut u Bout.card m).toFinset

/-- Vertices of `T̃^in`: all nodes in `V(T^in)` that can be reached from `M = B^out ∩ B^in`
in `T^in`. -/
def tildeInVerts (parIn : ℕ → ℕ) (u : ℕ) (Bout Bin : Finset ℕ) : Finset ℕ :=
  (Bout ∩ Bin).biUnion fun m => (ancestorChain parIn u Bin.card m).toFinset

/-- Vertex set `V(T̃^out) ∪ V(T̃^in)` of `H^mid` in Case 2 (Section 4.2). -/
def midVertices (parOut parIn : ℕ → ℕ) (u : ℕ) (Bout Bin : Finset ℕ) : Finset ℕ :=
  tildeOutVerts parOut u Bout Bin ∪ tildeInVerts parIn u Bout Bin

/-- The middle graph `H^mid = G[V(T̃^out) ∪ V(T̃^in)]` of Case 2, with representatives restricted to
`M = B^out ∩ B^in`. -/
def midGraph (G : Graph) (parOut parIn : ℕ → ℕ) (u : ℕ) (Bout Bin : Finset ℕ) : RepProj :=
  compactInduce G (midVertices parOut parIn u Bout Bin) (Bout ∩ Bin)

/-! ## The recursive model `PathCover` (Section 4.2) -/

/-- The recursive algorithm `PathCover(A)` of Section 4.2 with per-call choices indexed by
recursion position `pos : List ℕ` (the path of child indices `0` or `1` from the root).
The call at `pos` uses `chs pos`, and its left and right recursive children run at `pos ++ [0]`
and `pos ++ [1]`.

Each recursive call is guarded by `S.card < A.card` for unconditional termination; under the valid
hypotheses (`G.IsValid`, `G.IsNonneg`, `0 ≤ d`, `0 < lam`, `A ⊆ Finset.range G.n`), every guard
holds and the exact case-unfolding equations (`pathCoverAt_case1_fwd`, `pathCoverAt_case2_fwd`,
`pathCoverAt_case1_bwd`, `pathCoverAt_case2_bwd`) remove all guards. -/
noncomputable def pathCoverAt (G : Graph) (d lam : ℝ)
    (chs : List ℕ → PathCoverChoices G d lam) (pos : List ℕ) (A : Finset ℕ) : RepProj :=
  open Classical in
  if A.card = 0 then
    compactInduce G ∅ ∅
  else if A.card = 1 then
    compactInduce G A A
  else
    let ch := chs pos
    let u := ch.pivot A
    let io := iOut G A u d lam
    let ii := iIn G A u d lam
    let Bout := outBall G A u d io
    let BoutBar := A \ outBall G A u d (io - 1)
    let Bin := inBall G A u d ii
    let BinBar := A \ inBall G A u d (ii - 1)
    if G.degSum Bout ≤ G.degSum Bin then
      if (G.degSum Bout : ℝ) < (1 - eps lam) * (G.degSum A : ℝ) then
        let HoutBar := if _h : BoutBar.card < A.card then
            pathCoverAt G d lam chs (pos ++ [0]) BoutBar
          else compactInduce G ∅ ∅
        let Hout := if _h : Bout.card < A.card then
            pathCoverAt G d lam chs (pos ++ [1]) Bout
          else compactInduce G ∅ ∅
        layeredProj (G.induce A) [HoutBar, Hout]
      else
        let Hmid := midGraph G (ch.parOut A) (ch.parIn A) u Bout Bin
        let HoutTilde := if _h : (BoutBar ∩ Bin).card < A.card then
            pathCoverAt G d lam chs (pos ++ [0]) (BoutBar ∩ Bin)
          else compactInduce G ∅ ∅
        let HinBar := if _h : BinBar.card < A.card then
            pathCoverAt G d lam chs (pos ++ [1]) BinBar
          else compactInduce G ∅ ∅
        layeredProj (G.induce A) [HoutTilde, Hmid, HinBar]
    else
      if (G.degSum Bin : ℝ) < (1 - eps lam) * (G.degSum A : ℝ) then
        let Hin := if _h : Bin.card < A.card then
            pathCoverAt G d lam chs (pos ++ [0]) Bin
          else compactInduce G ∅ ∅
        let HinBar := if _h : BinBar.card < A.card then
            pathCoverAt G d lam chs (pos ++ [1]) BinBar
          else compactInduce G ∅ ∅
        layeredProj (G.induce A) [Hin, HinBar]
      else
        let Hmid := midGraph G (ch.parOut A) (ch.parIn A) u Bout Bin
        let HoutBar := if _h : BoutBar.card < A.card then
            pathCoverAt G d lam chs (pos ++ [0]) BoutBar
          else compactInduce G ∅ ∅
        let HinTilde := if _h : (Bout ∩ BinBar).card < A.card then
            pathCoverAt G d lam chs (pos ++ [1]) (Bout ∩ BinBar)
          else compactInduce G ∅ ∅
        let Hout := layeredProj (G.induce A) [Hmid, HinTilde]
        layeredProj (G.induce A) [HoutBar, Hout]
termination_by A.card

/-- The recursive algorithm `PathCover(A)` of Section 4.2 with a fixed choice `ch` across all calls:
the constant-family special case `pathCoverAt G d lam (fun _ => ch) [] A`. -/
noncomputable def pathCover (G : Graph) (d lam : ℝ) (ch : PathCoverChoices G d lam)
    (A : Finset ℕ) : RepProj :=
  pathCoverAt G d lam (fun _ => ch) [] A

/-- Combine a root choice `ch` with choice families `chs₀` (for child `0`) and `chs₁` (for child `1`)
at the root position `[]`. -/
def combineChoices {G : Graph} {d lam : ℝ} (ch : PathCoverChoices G d lam)
    (chs₀ chs₁ : List ℕ → PathCoverChoices G d lam) : List ℕ → PathCoverChoices G d lam
  | [] => ch
  | 0 :: q => chs₀ q
  | _ :: q => chs₁ q

/-- Combine a choice `ch` at position `pos` with choice families `chs₀` (on extensions of
`pos ++ [0]`) and `chs₁` (on extensions of `pos ++ [1]`). -/
noncomputable def combineChoicesAt {G : Graph} {d lam : ℝ} (pos : List ℕ)
    (ch : PathCoverChoices G d lam) (chs₀ chs₁ : List ℕ → PathCoverChoices G d lam) :
    List ℕ → PathCoverChoices G d lam :=
  open Classical in fun p =>
    if p = pos then ch
    else if pos ++ [0] <+: p then chs₀ p
    else chs₁ p

end

/-! ## Non-vacuity: existence of `PathCoverChoices` -/

public section

/-- For every graph with nonnegative weights and any `d, lam : ℝ`, a valid `PathCoverChoices`
exists (showing that the choice parameter hypothesis is non-vacuous). -/
theorem exists_pathCoverChoices {G : Graph} (hnn : G.IsNonneg) (d lam : ℝ) :
    Nonempty (PathCoverChoices G d lam) := by
  classical
  let piv : Finset ℕ → ℕ := fun A => if h : A.Nonempty then A.min' h else 0
  have hpiv : ∀ A : Finset ℕ, A.Nonempty → piv A ∈ A := by
    intro A hA
    simp only [piv, hA, ↓reduceDIte]
    exact Finset.min'_mem A hA
  have hexOut : ∀ A : Finset ℕ, ∃ par,
      (G.induce (outBall G A (piv A) d (iOut G A (piv A) d lam))).IsSPT (piv A) par :=
    fun A => exists_isSPT_of_no_negCycle
      (no_negCycle_of_isNonneg (isNonneg_induce hnn _)) (piv A)
  have hexIn : ∀ A : Finset ℕ, ∃ par,
      ((G.induce (inBall G A (piv A) d (iIn G A (piv A) d lam))).reverse).IsSPT (piv A) par :=
    fun A => exists_isSPT_of_no_negCycle
      (no_negCycle_of_isNonneg (isNonneg_reverse (isNonneg_induce hnn _))) (piv A)
  exact ⟨{
    pivot := piv
    pivot_mem := hpiv
    parOut := fun A => (hexOut A).choose
    parOut_spt := fun A _ _ => (hexOut A).choose_spec
    parIn := fun A => (hexIn A).choose
    parIn_spt := fun A _ _ => (hexIn A).choose_spec
  }⟩

/-! ## Strict-subset lemmas (termination of recursive calls) -/

/-- In Case 1 (forward), `B^out` is strictly smaller than `A`. -/
theorem card_outBall_lt_of_case1 {G : Graph} {A : Finset ℕ} {u : ℕ} {d lam : ℝ} {i : ℕ}
    (hlam : 0 < lam) (hu : u ∈ A)
    (hcase1 : (G.degSum (outBall G A u d i) : ℝ) < (1 - eps lam) * (G.degSum A : ℝ)) :
    (outBall G A u d i).card < A.card := by
  have hsub : outBall G A u d i ⊆ A := outBall_subset_of_mem hu
  have heps : 0 < eps lam := by unfold eps; positivity
  have hne : outBall G A u d i ≠ A := by
    intro heq
    rw [heq] at hcase1
    have hnn : (0 : ℝ) ≤ (G.degSum A : ℝ) := Nat.cast_nonneg _
    nlinarith
  exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hsub, hne⟩)

/-- In Case 1 (backward), `B^in` is strictly smaller than `A`. -/
theorem card_inBall_lt_of_case1 {G : Graph} {A : Finset ℕ} {u : ℕ} {d lam : ℝ} {i : ℕ}
    (hlam : 0 < lam) (hu : u ∈ A)
    (hcase1 : (G.degSum (inBall G A u d i) : ℝ) < (1 - eps lam) * (G.degSum A : ℝ)) :
    (inBall G A u d i).card < A.card := by
  have hsub : inBall G A u d i ⊆ A := inBall_subset_of_mem hu
  have heps : 0 < eps lam := by unfold eps; positivity
  have hne : inBall G A u d i ≠ A := by
    intro heq
    rw [heq] at hcase1
    have hnn : (0 : ℝ) ≤ (G.degSum A : ℝ) := Nat.cast_nonneg _
    nlinarith
  exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hsub, hne⟩)

/-- `A \ outBall G A u d i` is strictly smaller than `A` whenever `u ∈ A` and `u < G.n`, `0 ≤ d`. -/
theorem card_sdiff_outBall_lt {G : Graph} {A : Finset ℕ} {u : ℕ} {d : ℝ} {i : ℕ}
    (hu : u ∈ A) (hu_lt : u < G.n) (hd : 0 ≤ d) :
    (A \ outBall G A u d i).card < A.card := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨Finset.sdiff_subset, ?_⟩)
  intro heq
  have hu_mem : u ∈ A \ outBall G A u d i := heq.symm ▸ hu
  exact (Finset.mem_sdiff.1 hu_mem).2 (mem_outBall_self hu_lt hd)

/-- `A \ inBall G A u d i` is strictly smaller than `A` whenever `u ∈ A` and `u < G.n`, `0 ≤ d`. -/
theorem card_sdiff_inBall_lt {G : Graph} {A : Finset ℕ} {u : ℕ} {d : ℝ} {i : ℕ}
    (hu : u ∈ A) (hu_lt : u < G.n) (hd : 0 ≤ d) :
    (A \ inBall G A u d i).card < A.card := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨Finset.sdiff_subset, ?_⟩)
  intro heq
  have hu_mem : u ∈ A \ inBall G A u d i := heq.symm ▸ hu
  exact (Finset.mem_sdiff.1 hu_mem).2 (mem_inBall_self hu_lt hd)

/-- `(A \ outBall G A u d i) ∩ B` is strictly smaller than `A`. -/
theorem card_sdiff_outBall_inter_lt {G : Graph} {A B : Finset ℕ} {u : ℕ} {d : ℝ} {i : ℕ}
    (hu : u ∈ A) (hu_lt : u < G.n) (hd : 0 ≤ d) :
    ((A \ outBall G A u d i) ∩ B).card < A.card :=
  lt_of_le_of_lt (Finset.card_le_card Finset.inter_subset_left)
    (card_sdiff_outBall_lt hu hu_lt hd)

/-- `B ∩ (A \ inBall G A u d i)` is strictly smaller than `A`. -/
theorem card_inter_sdiff_inBall_lt {G : Graph} {A B : Finset ℕ} {u : ℕ} {d : ℝ} {i : ℕ}
    (hu : u ∈ A) (hu_lt : u < G.n) (hd : 0 ≤ d) :
    (B ∩ (A \ inBall G A u d i)).card < A.card :=
  lt_of_le_of_lt (Finset.card_le_card Finset.inter_subset_right)
    (card_sdiff_inBall_lt hu hu_lt hd)

/-! ## Unfolding equations, shifting, and locality for `pathCoverAt` -/

/-- Shifting the position in `pathCoverAt`: running at `pos` with `chs` equals running at `[]`
with `fun q => chs (pos ++ q)`. -/
theorem pathCoverAt_shift (G : Graph) (d lam : ℝ)
    (chs : List ℕ → PathCoverChoices G d lam) (pos : List ℕ) (A : Finset ℕ) :
    pathCoverAt G d lam chs pos A = pathCoverAt G d lam (fun q => chs (pos ++ q)) [] A := by
  induction hcard : A.card using Nat.strong_induction_on generalizing A pos chs with
  | ind m ih =>
    conv_lhs => rw [pathCoverAt]
    conv_rhs => rw [pathCoverAt]
    have hself : chs (pos ++ []) = chs pos := by simp
    by_cases h0 : A.card = 0
    · simp [h0]
    · by_cases h1 : A.card = 1
      · simp [h1]
      · simp only [h0, h1, ↓reduceIte, hself]
        have hc : ∀ (j : ℕ) (B : Finset ℕ), B.card < A.card →
            pathCoverAt G d lam chs (pos ++ [j]) B =
              pathCoverAt G d lam (fun q => chs (pos ++ q)) [j] B := by
          intro j B hlt
          rw [ih B.card (hcard ▸ hlt) chs (pos ++ [j]) B rfl,
            ih B.card (hcard ▸ hlt) (fun q => chs (pos ++ q)) [j] B rfl]
          simp [List.append_assoc]
        simp only [List.nil_append]
        split_ifs
        all_goals
          first
          | rfl
          | rw [hc _ _ (by assumption), hc _ _ (by assumption)]
          | rw [hc _ _ (by assumption)]

/-- **Locality of `pathCoverAt`**: `pathCoverAt G d lam chs pos A` depends only on `chs` at
extensions `pos ++ q` of `pos`. -/
theorem pathCoverAt_congr {G : Graph} {d lam : ℝ}
    {chs₁ chs₂ : List ℕ → PathCoverChoices G d lam} {pos : List ℕ} {A : Finset ℕ}
    (h : ∀ q, chs₁ (pos ++ q) = chs₂ (pos ++ q)) :
    pathCoverAt G d lam chs₁ pos A = pathCoverAt G d lam chs₂ pos A := by
  rw [pathCoverAt_shift G d lam chs₁ pos A, pathCoverAt_shift G d lam chs₂ pos A,
    show (fun q => chs₁ (pos ++ q)) = (fun q => chs₂ (pos ++ q)) from funext h]

/-- For a constant choice family, `pathCoverAt` at any position equals `pathCover`. -/
theorem pathCoverAt_const (G : Graph) (d lam : ℝ) (ch : PathCoverChoices G d lam)
    (pos : List ℕ) (A : Finset ℕ) :
    pathCoverAt G d lam (fun _ => ch) pos A = pathCover G d lam ch A :=
  pathCoverAt_shift G d lam (fun _ => ch) pos A

@[simp]
theorem combineChoices_nil {G : Graph} {d lam : ℝ} (ch : PathCoverChoices G d lam)
    (chs₀ chs₁ : List ℕ → PathCoverChoices G d lam) :
    combineChoices ch chs₀ chs₁ [] = ch := rfl

@[simp]
theorem combineChoices_zero {G : Graph} {d lam : ℝ} (ch : PathCoverChoices G d lam)
    (chs₀ chs₁ : List ℕ → PathCoverChoices G d lam) (q : List ℕ) :
    combineChoices ch chs₀ chs₁ (0 :: q) = chs₀ q := rfl

@[simp]
theorem combineChoices_one {G : Graph} {d lam : ℝ} (ch : PathCoverChoices G d lam)
    (chs₀ chs₁ : List ℕ → PathCoverChoices G d lam) (q : List ℕ) :
    combineChoices ch chs₀ chs₁ (1 :: q) = chs₁ q := rfl

@[simp]
theorem combineChoicesAt_self {G : Graph} {d lam : ℝ} (pos : List ℕ)
    (ch : PathCoverChoices G d lam) (chs₀ chs₁ : List ℕ → PathCoverChoices G d lam) :
    combineChoicesAt pos ch chs₀ chs₁ pos = ch := by
  simp [combineChoicesAt]

theorem combineChoicesAt_child0 {G : Graph} {d lam : ℝ} (pos : List ℕ)
    (ch : PathCoverChoices G d lam) (chs₀ chs₁ : List ℕ → PathCoverChoices G d lam) (q : List ℕ) :
    combineChoicesAt pos ch chs₀ chs₁ ((pos ++ [0]) ++ q) = chs₀ ((pos ++ [0]) ++ q) := by
  simp [combineChoicesAt]

theorem combineChoicesAt_child1 {G : Graph} {d lam : ℝ} (pos : List ℕ)
    (ch : PathCoverChoices G d lam) (chs₀ chs₁ : List ℕ → PathCoverChoices G d lam) (q : List ℕ) :
    combineChoicesAt pos ch chs₀ chs₁ ((pos ++ [1]) ++ q) = chs₁ ((pos ++ [1]) ++ q) := by
  simp [combineChoicesAt]

/-- Construct a `PathCoverChoices` taking a prescribed pivot `u ∈ A` and prescribed SPTs `parOut`,
`parIn` at the set `A` (and arbitrary valid choices elsewhere). -/
noncomputable def PathCoverChoices.atCall {G : Graph} (hnn : G.IsNonneg) (d lam : ℝ)
    (A : Finset ℕ) (u : ℕ) (hu : u ∈ A) (parOut parIn : ℕ → ℕ)
    (hOut : (G.induce (outBall G A u d (iOut G A u d lam))).IsSPT u parOut)
    (hIn : ((G.induce (inBall G A u d (iIn G A u d lam))).reverse).IsSPT u parIn) :
    PathCoverChoices G d lam :=
  open Classical in
  let base := (exists_pathCoverChoices hnn d lam).some
  { pivot := fun B => if B = A then u else base.pivot B
    pivot_mem := fun B hB => by split_ifs with h <;> [exact h ▸ hu; exact base.pivot_mem B hB]
    parOut := fun B => if B = A then parOut else base.parOut B
    parOut_spt := fun B hB hBn => by
      split_ifs with h
      · subst h; exact hOut
      · exact base.parOut_spt B hB hBn
    parIn := fun B => if B = A then parIn else base.parIn B
    parIn_spt := fun B hB hBn => by
      split_ifs with h
      · subst h; exact hIn
      · exact base.parIn_spt B hB hBn }

@[simp]
theorem PathCoverChoices.atCall_pivot {G : Graph} (hnn : G.IsNonneg) (d lam : ℝ)
    (A : Finset ℕ) (u : ℕ) (hu : u ∈ A) (parOut parIn : ℕ → ℕ)
    (hOut : (G.induce (outBall G A u d (iOut G A u d lam))).IsSPT u parOut)
    (hIn : ((G.induce (inBall G A u d (iIn G A u d lam))).reverse).IsSPT u parIn) :
    (PathCoverChoices.atCall hnn d lam A u hu parOut parIn hOut hIn).pivot A = u := by
  simp [PathCoverChoices.atCall]

@[simp]
theorem PathCoverChoices.atCall_parOut {G : Graph} (hnn : G.IsNonneg) (d lam : ℝ)
    (A : Finset ℕ) (u : ℕ) (hu : u ∈ A) (parOut parIn : ℕ → ℕ)
    (hOut : (G.induce (outBall G A u d (iOut G A u d lam))).IsSPT u parOut)
    (hIn : ((G.induce (inBall G A u d (iIn G A u d lam))).reverse).IsSPT u parIn) :
    (PathCoverChoices.atCall hnn d lam A u hu parOut parIn hOut hIn).parOut A = parOut := by
  simp [PathCoverChoices.atCall]

@[simp]
theorem PathCoverChoices.atCall_parIn {G : Graph} (hnn : G.IsNonneg) (d lam : ℝ)
    (A : Finset ℕ) (u : ℕ) (hu : u ∈ A) (parOut parIn : ℕ → ℕ)
    (hOut : (G.induce (outBall G A u d (iOut G A u d lam))).IsSPT u parOut)
    (hIn : ((G.induce (inBall G A u d (iIn G A u d lam))).reverse).IsSPT u parIn) :
    (PathCoverChoices.atCall hnn d lam A u hu parOut parIn hOut hIn).parIn A = parIn := by
  simp [PathCoverChoices.atCall]

/-- Construct a `PathCoverChoices` taking a prescribed pivot `u ∈ A` at `A` (with arbitrary valid
SPTs, for Case 1 calls). -/
noncomputable def PathCoverChoices.atPivot {G : Graph} (hnn : G.IsNonneg) (d lam : ℝ)
    (A : Finset ℕ) (u : ℕ) (hu : u ∈ A) : PathCoverChoices G d lam :=
  open Classical in
  let hOut := exists_isSPT_of_no_negCycle
    (no_negCycle_of_isNonneg (isNonneg_induce hnn (outBall G A u d (iOut G A u d lam)))) u
  let hIn := exists_isSPT_of_no_negCycle
    (no_negCycle_of_isNonneg (isNonneg_reverse (isNonneg_induce hnn
      (inBall G A u d (iIn G A u d lam))))) u
  PathCoverChoices.atCall hnn d lam A u hu hOut.choose hIn.choose hOut.choose_spec hIn.choose_spec

@[simp]
theorem PathCoverChoices.atPivot_pivot {G : Graph} (hnn : G.IsNonneg) (d lam : ℝ)
    (A : Finset ℕ) (u : ℕ) (hu : u ∈ A) :
    (PathCoverChoices.atPivot hnn d lam A u hu).pivot A = u := by
  simp [PathCoverChoices.atPivot]

/-- Base case `A = ∅` of `pathCoverAt`. -/
theorem pathCoverAt_empty (G : Graph) (d lam : ℝ) (chs : List ℕ → PathCoverChoices G d lam)
    (pos : List ℕ) :
    pathCoverAt G d lam chs pos ∅ = compactInduce G ∅ ∅ := by
  rw [pathCoverAt]; simp

/-- Base case `A.card = 1` of `pathCoverAt`. -/
theorem pathCoverAt_card_one (G : Graph) (d lam : ℝ) (chs : List ℕ → PathCoverChoices G d lam)
    (pos : List ℕ) {A : Finset ℕ} (h1 : A.card = 1) :
    pathCoverAt G d lam chs pos A = compactInduce G A A := by
  rw [pathCoverAt]; simp [h1]

/-- Case 1 (forward growing stops first) unfolding of `pathCoverAt`. -/
theorem pathCoverAt_case1_fwd {G : Graph} {d lam : ℝ} (chs : List ℕ → PathCoverChoices G d lam)
    (pos : List ℕ) {A : Finset ℕ} (hd : 0 ≤ d) (hlam : 0 < lam) (hA : A ⊆ Finset.range G.n)
    (hcard : 2 ≤ A.card)
    (hfwd : G.degSum (outBall G A ((chs pos).pivot A) d (iOut G A ((chs pos).pivot A) d lam)) ≤
      G.degSum (inBall G A ((chs pos).pivot A) d (iIn G A ((chs pos).pivot A) d lam)))
    (hcase1 : (G.degSum (outBall G A ((chs pos).pivot A) d
        (iOut G A ((chs pos).pivot A) d lam)) : ℝ) < (1 - eps lam) * (G.degSum A : ℝ)) :
    let u := (chs pos).pivot A
    let io := iOut G A u d lam
    let Bout := outBall G A u d io
    let BoutBar := A \ outBall G A u d (io - 1)
    pathCoverAt G d lam chs pos A =
      layeredProj (G.induce A)
        [pathCoverAt G d lam chs (pos ++ [0]) BoutBar,
         pathCoverAt G d lam chs (pos ++ [1]) Bout] := by
  have hu : (chs pos).pivot A ∈ A := (chs pos).pivot_mem A (Finset.card_pos.1 (by omega))
  have hu_lt : (chs pos).pivot A < G.n := Finset.mem_range.1 (hA hu)
  have h0 : A.card ≠ 0 := by omega
  have h1 : A.card ≠ 1 := by omega
  have hlt1 := card_outBall_lt_of_case1 hlam hu hcase1
  have hlt2 := card_sdiff_outBall_lt (i := iOut G A ((chs pos).pivot A) d lam - 1) hu hu_lt hd
  dsimp only
  conv_lhs => rw [pathCoverAt]
  simp only [h0, h1, hfwd, hcase1, hlt1, hlt2, ↓reduceIte, ↓reduceDIte]

/-- Case 2 (forward growing stops first) unfolding of `pathCoverAt`. -/
theorem pathCoverAt_case2_fwd {G : Graph} {d lam : ℝ} (chs : List ℕ → PathCoverChoices G d lam)
    (pos : List ℕ) {A : Finset ℕ} (hd : 0 ≤ d) (hA : A ⊆ Finset.range G.n) (hcard : 2 ≤ A.card)
    (hfwd : G.degSum (outBall G A ((chs pos).pivot A) d (iOut G A ((chs pos).pivot A) d lam)) ≤
      G.degSum (inBall G A ((chs pos).pivot A) d (iIn G A ((chs pos).pivot A) d lam)))
    (hcase2 : ¬ ((G.degSum (outBall G A ((chs pos).pivot A) d
        (iOut G A ((chs pos).pivot A) d lam)) : ℝ) < (1 - eps lam) * (G.degSum A : ℝ))) :
    let u := (chs pos).pivot A
    let io := iOut G A u d lam
    let ii := iIn G A u d lam
    let Bout := outBall G A u d io
    let BoutBar := A \ outBall G A u d (io - 1)
    let Bin := inBall G A u d ii
    let BinBar := A \ inBall G A u d (ii - 1)
    pathCoverAt G d lam chs pos A =
      layeredProj (G.induce A)
        [pathCoverAt G d lam chs (pos ++ [0]) (BoutBar ∩ Bin),
         midGraph G ((chs pos).parOut A) ((chs pos).parIn A) u Bout Bin,
         pathCoverAt G d lam chs (pos ++ [1]) BinBar] := by
  have hu : (chs pos).pivot A ∈ A := (chs pos).pivot_mem A (Finset.card_pos.1 (by omega))
  have hu_lt : (chs pos).pivot A < G.n := Finset.mem_range.1 (hA hu)
  have h0 : A.card ≠ 0 := by omega
  have h1 : A.card ≠ 1 := by omega
  have hlt1 := card_sdiff_outBall_inter_lt (i := iOut G A ((chs pos).pivot A) d lam - 1)
    (B := inBall G A ((chs pos).pivot A) d (iIn G A ((chs pos).pivot A) d lam)) hu hu_lt hd
  have hlt2 := card_sdiff_inBall_lt (i := iIn G A ((chs pos).pivot A) d lam - 1) hu hu_lt hd
  dsimp only
  conv_lhs => rw [pathCoverAt]
  simp only [h0, h1, hfwd, hcase2, hlt1, hlt2, ↓reduceIte, ↓reduceDIte]

/-- Case 1 (backward growing stops first) unfolding of `pathCoverAt`. -/
theorem pathCoverAt_case1_bwd {G : Graph} {d lam : ℝ} (chs : List ℕ → PathCoverChoices G d lam)
    (pos : List ℕ) {A : Finset ℕ} (hd : 0 ≤ d) (hlam : 0 < lam) (hA : A ⊆ Finset.range G.n)
    (hcard : 2 ≤ A.card)
    (hbwd : ¬ (G.degSum (outBall G A ((chs pos).pivot A) d (iOut G A ((chs pos).pivot A) d lam)) ≤
      G.degSum (inBall G A ((chs pos).pivot A) d (iIn G A ((chs pos).pivot A) d lam))))
    (hcase1 : (G.degSum (inBall G A ((chs pos).pivot A) d
        (iIn G A ((chs pos).pivot A) d lam)) : ℝ) < (1 - eps lam) * (G.degSum A : ℝ)) :
    let u := (chs pos).pivot A
    let ii := iIn G A u d lam
    let Bin := inBall G A u d ii
    let BinBar := A \ inBall G A u d (ii - 1)
    pathCoverAt G d lam chs pos A =
      layeredProj (G.induce A)
        [pathCoverAt G d lam chs (pos ++ [0]) Bin,
         pathCoverAt G d lam chs (pos ++ [1]) BinBar] := by
  have hu : (chs pos).pivot A ∈ A := (chs pos).pivot_mem A (Finset.card_pos.1 (by omega))
  have hu_lt : (chs pos).pivot A < G.n := Finset.mem_range.1 (hA hu)
  have h0 : A.card ≠ 0 := by omega
  have h1 : A.card ≠ 1 := by omega
  have hlt1 := card_inBall_lt_of_case1 hlam hu hcase1
  have hlt2 := card_sdiff_inBall_lt (i := iIn G A ((chs pos).pivot A) d lam - 1) hu hu_lt hd
  dsimp only
  conv_lhs => rw [pathCoverAt]
  simp only [h0, h1, hbwd, hcase1, hlt1, hlt2, ↓reduceIte, ↓reduceDIte]

/-- Case 2 (backward growing stops first) unfolding of `pathCoverAt`. -/
theorem pathCoverAt_case2_bwd {G : Graph} {d lam : ℝ} (chs : List ℕ → PathCoverChoices G d lam)
    (pos : List ℕ) {A : Finset ℕ} (hd : 0 ≤ d) (hA : A ⊆ Finset.range G.n) (hcard : 2 ≤ A.card)
    (hbwd : ¬ (G.degSum (outBall G A ((chs pos).pivot A) d (iOut G A ((chs pos).pivot A) d lam)) ≤
      G.degSum (inBall G A ((chs pos).pivot A) d (iIn G A ((chs pos).pivot A) d lam))))
    (hcase2 : ¬ ((G.degSum (inBall G A ((chs pos).pivot A) d
        (iIn G A ((chs pos).pivot A) d lam)) : ℝ) < (1 - eps lam) * (G.degSum A : ℝ))) :
    let u := (chs pos).pivot A
    let io := iOut G A u d lam
    let ii := iIn G A u d lam
    let Bout := outBall G A u d io
    let BoutBar := A \ outBall G A u d (io - 1)
    let Bin := inBall G A u d ii
    let BinBar := A \ inBall G A u d (ii - 1)
    pathCoverAt G d lam chs pos A =
      layeredProj (G.induce A)
        [pathCoverAt G d lam chs (pos ++ [0]) BoutBar,
         layeredProj (G.induce A)
           [midGraph G ((chs pos).parOut A) ((chs pos).parIn A) u Bout Bin,
            pathCoverAt G d lam chs (pos ++ [1]) (Bout ∩ BinBar)]] := by
  have hu : (chs pos).pivot A ∈ A := (chs pos).pivot_mem A (Finset.card_pos.1 (by omega))
  have hu_lt : (chs pos).pivot A < G.n := Finset.mem_range.1 (hA hu)
  have h0 : A.card ≠ 0 := by omega
  have h1 : A.card ≠ 1 := by omega
  have hlt1 := card_sdiff_outBall_lt (i := iOut G A ((chs pos).pivot A) d lam - 1) hu hu_lt hd
  have hlt2 := card_inter_sdiff_inBall_lt (i := iIn G A ((chs pos).pivot A) d lam - 1)
    (B := outBall G A ((chs pos).pivot A) d (iOut G A ((chs pos).pivot A) d lam)) hu hu_lt hd
  dsimp only
  conv_lhs => rw [pathCoverAt]
  simp only [h0, h1, hbwd, hcase2, hlt1, hlt2, ↓reduceIte, ↓reduceDIte]

/-- Base case `A = ∅` of `pathCover`. -/
theorem pathCover_empty (G : Graph) (d lam : ℝ) (ch : PathCoverChoices G d lam) :
    pathCover G d lam ch ∅ = compactInduce G ∅ ∅ :=
  pathCoverAt_empty G d lam (fun _ => ch) []

/-- Base case `A.card = 1` of `pathCover`. -/
theorem pathCover_card_one (G : Graph) (d lam : ℝ) (ch : PathCoverChoices G d lam)
    {A : Finset ℕ} (h1 : A.card = 1) :
    pathCover G d lam ch A = compactInduce G A A :=
  pathCoverAt_card_one G d lam (fun _ => ch) [] h1

/-- Case 1 (forward growing stops first) unfolding of `pathCover`. -/
theorem pathCover_case1_fwd {G : Graph} {d lam : ℝ} (ch : PathCoverChoices G d lam)
    {A : Finset ℕ} (hd : 0 ≤ d) (hlam : 0 < lam) (hA : A ⊆ Finset.range G.n) (hcard : 2 ≤ A.card)
    (hfwd : G.degSum (outBall G A (ch.pivot A) d (iOut G A (ch.pivot A) d lam)) ≤
      G.degSum (inBall G A (ch.pivot A) d (iIn G A (ch.pivot A) d lam)))
    (hcase1 : (G.degSum (outBall G A (ch.pivot A) d (iOut G A (ch.pivot A) d lam)) : ℝ) <
      (1 - eps lam) * (G.degSum A : ℝ)) :
    let u := ch.pivot A
    let io := iOut G A u d lam
    let Bout := outBall G A u d io
    let BoutBar := A \ outBall G A u d (io - 1)
    pathCover G d lam ch A =
      layeredProj (G.induce A) [pathCover G d lam ch BoutBar, pathCover G d lam ch Bout] := by
  have h := pathCoverAt_case1_fwd (fun _ => ch) [] hd hlam hA hcard hfwd hcase1
  simpa only [pathCoverAt_const] using h

/-- Case 2 (forward growing stops first) unfolding of `pathCover`. -/
theorem pathCover_case2_fwd {G : Graph} {d lam : ℝ} (ch : PathCoverChoices G d lam)
    {A : Finset ℕ} (hd : 0 ≤ d) (hA : A ⊆ Finset.range G.n) (hcard : 2 ≤ A.card)
    (hfwd : G.degSum (outBall G A (ch.pivot A) d (iOut G A (ch.pivot A) d lam)) ≤
      G.degSum (inBall G A (ch.pivot A) d (iIn G A (ch.pivot A) d lam)))
    (hcase2 : ¬ ((G.degSum (outBall G A (ch.pivot A) d (iOut G A (ch.pivot A) d lam)) : ℝ) <
      (1 - eps lam) * (G.degSum A : ℝ))) :
    let u := ch.pivot A
    let io := iOut G A u d lam
    let ii := iIn G A u d lam
    let Bout := outBall G A u d io
    let BoutBar := A \ outBall G A u d (io - 1)
    let Bin := inBall G A u d ii
    let BinBar := A \ inBall G A u d (ii - 1)
    pathCover G d lam ch A =
      layeredProj (G.induce A)
        [pathCover G d lam ch (BoutBar ∩ Bin),
         midGraph G (ch.parOut A) (ch.parIn A) u Bout Bin,
         pathCover G d lam ch BinBar] := by
  have h := pathCoverAt_case2_fwd (fun _ => ch) [] hd hA hcard hfwd hcase2
  simpa only [pathCoverAt_const] using h

/-- Case 1 (backward growing stops first) unfolding of `pathCover`. -/
theorem pathCover_case1_bwd {G : Graph} {d lam : ℝ} (ch : PathCoverChoices G d lam)
    {A : Finset ℕ} (hd : 0 ≤ d) (hlam : 0 < lam) (hA : A ⊆ Finset.range G.n) (hcard : 2 ≤ A.card)
    (hbwd : ¬ (G.degSum (outBall G A (ch.pivot A) d (iOut G A (ch.pivot A) d lam)) ≤
      G.degSum (inBall G A (ch.pivot A) d (iIn G A (ch.pivot A) d lam))))
    (hcase1 : (G.degSum (inBall G A (ch.pivot A) d (iIn G A (ch.pivot A) d lam)) : ℝ) <
      (1 - eps lam) * (G.degSum A : ℝ)) :
    let u := ch.pivot A
    let ii := iIn G A u d lam
    let Bin := inBall G A u d ii
    let BinBar := A \ inBall G A u d (ii - 1)
    pathCover G d lam ch A =
      layeredProj (G.induce A) [pathCover G d lam ch Bin, pathCover G d lam ch BinBar] := by
  have h := pathCoverAt_case1_bwd (fun _ => ch) [] hd hlam hA hcard hbwd hcase1
  simpa only [pathCoverAt_const] using h

/-- Case 2 (backward growing stops first) unfolding of `pathCover`. -/
theorem pathCover_case2_bwd {G : Graph} {d lam : ℝ} (ch : PathCoverChoices G d lam)
    {A : Finset ℕ} (hd : 0 ≤ d) (hA : A ⊆ Finset.range G.n) (hcard : 2 ≤ A.card)
    (hbwd : ¬ (G.degSum (outBall G A (ch.pivot A) d (iOut G A (ch.pivot A) d lam)) ≤
      G.degSum (inBall G A (ch.pivot A) d (iIn G A (ch.pivot A) d lam))))
    (hcase2 : ¬ ((G.degSum (inBall G A (ch.pivot A) d (iIn G A (ch.pivot A) d lam)) : ℝ) <
      (1 - eps lam) * (G.degSum A : ℝ))) :
    let u := ch.pivot A
    let io := iOut G A u d lam
    let ii := iIn G A u d lam
    let Bout := outBall G A u d io
    let BoutBar := A \ outBall G A u d (io - 1)
    let Bin := inBall G A u d ii
    let BinBar := A \ inBall G A u d (ii - 1)
    pathCover G d lam ch A =
      layeredProj (G.induce A)
        [pathCover G d lam ch BoutBar,
         layeredProj (G.induce A)
           [midGraph G (ch.parOut A) (ch.parIn A) u Bout Bin,
            pathCover G d lam ch (Bout ∩ BinBar)]] := by
  have h := pathCoverAt_case2_bwd (fun _ => ch) [] hd hA hcard hbwd hcase2
  simpa only [pathCoverAt_const] using h

/-! ## Subtrees `T̃^out`, `T̃^in` and the diameter of `H^mid` -/

/-- `v` is always the first element of `ancestorChain par u fuel v`. -/
theorem mem_ancestorChain_self (par : ℕ → ℕ) (u fuel v : ℕ) :
    v ∈ ancestorChain par u fuel v := by
  cases fuel with
  | zero => simp [ancestorChain]
  | succ f =>
    simp only [ancestorChain]
    split_ifs with h
    · subst h; simp
    · simp

/-- If `k` is the smallest step count with `par^[k] v = u` and `k ≤ fuel`, then
`ancestorChain par u fuel v = (parentPath par v k).reverse`. -/
theorem ancestorChain_eq_parentPath_reverse {par : ℕ → ℕ} {u v k fuel : ℕ}
    (hk : par^[k] v = u) (hmin : ∀ j < k, par^[j] v ≠ u) (hfuel : k ≤ fuel) :
    ancestorChain par u fuel v = (parentPath par v k).reverse := by
  induction k generalizing v fuel with
  | zero =>
    simp only [Function.iterate_zero_apply] at hk
    subst hk
    cases fuel <;> simp [ancestorChain, parentPath]
  | succ k ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have hne : v ≠ u := hmin 0 (Nat.zero_lt_succ k)
      have hk' : par^[k] (par v) = u := by rwa [← Function.iterate_succ_apply]
      have hmin' : ∀ j < k, par^[j] (par v) ≠ u := by
        intro j hj
        rw [← Function.iterate_succ_apply]
        exact hmin (j + 1) (Nat.succ_lt_succ hj)
      simp only [ancestorChain, hne, ↓reduceIte, parentPath, List.reverse_append,
        List.reverse_singleton, List.singleton_append]
      rw [ih hk' hmin' (by omega)]

/-- `M = B^out ∩ B^in ⊆ V(T̃^out)`. -/
theorem inter_subset_tildeOutVerts (parOut : ℕ → ℕ) (u : ℕ) (Bout Bin : Finset ℕ) :
    Bout ∩ Bin ⊆ tildeOutVerts parOut u Bout Bin := by
  intro m hm
  exact Finset.mem_biUnion.2 ⟨m, hm, List.mem_toFinset.2 (mem_ancestorChain_self ..)⟩

/-- `M = B^out ∩ B^in ⊆ V(T̃^in)`. -/
theorem inter_subset_tildeInVerts (parIn : ℕ → ℕ) (u : ℕ) (Bout Bin : Finset ℕ) :
    Bout ∩ Bin ⊆ tildeInVerts parIn u Bout Bin := by
  intro m hm
  exact Finset.mem_biUnion.2 ⟨m, hm, List.mem_toFinset.2 (mem_ancestorChain_self ..)⟩

/-- `M = B^out ∩ B^in ⊆ V(H^mid)`. -/
theorem inter_subset_midVertices (parOut parIn : ℕ → ℕ) (u : ℕ) (Bout Bin : Finset ℕ) :
    Bout ∩ Bin ⊆ midVertices parOut parIn u Bout Bin :=
  Finset.Subset.trans (inter_subset_tildeOutVerts parOut u Bout Bin) Finset.subset_union_left

private theorem spt_outBall_path {G : Graph} (hnn : G.IsNonneg) {A : Finset ℕ} {u m : ℕ}
    {d : ℝ} {io : ℕ} {parOut : ℕ → ℕ}
    (hu : u ∈ A) (hu_lt : u < G.n) (hd : 0 ≤ d)
    (hspt : (G.induce (outBall G A u d io)).IsSPT u parOut)
    (hm : m ∈ outBall G A u d io) :
    ∃ k, ancestorChain parOut u (outBall G A u d io).card m = (parentPath parOut m k).reverse ∧
      G.IsPathFromTo u m (parentPath parOut m k) ∧
      (∀ v ∈ parentPath parOut m k, v ∈ outBall G A u d io) ∧
      (G.weight (parentPath parOut m k) : ℝ) ≤ (io : ℝ) * d := by
  set Bout := outBall G A u d io
  have huB : u ∈ Bout := mem_outBall_self hu_lt hd
  have hm_dist : (G.induce Bout).dist u m ≤ (((io : ℝ) * d : ℝ) : EReal) := by
    rw [dist_induce_outBall_eq hnn hu hm]
    exact (mem_ballOut_iff.1 hm).2
  have hreach : (G.induce Bout).Reaches u m :=
    dist_lt_top_iff.1 (lt_of_le_of_lt hm_dist (EReal.coe_lt_top _))
  obtain ⟨k, hk, hmin, hp, hnd, hdist⟩ := hspt.exists_parentPath hreach
  have ⟨hpG, hmemB⟩ := (isPathFromTo_induce_iff huB).1 hp
  have hlen_le : (parentPath parOut m k).length ≤ Bout.card := by
    have hsub : (parentPath parOut m k).toFinset ⊆ Bout := by
      intro v hv
      exact hmemB v (List.mem_toFinset.1 hv)
    calc (parentPath parOut m k).length
        = (parentPath parOut m k).toFinset.card := (List.toFinset_card_of_nodup hnd).symm
      _ ≤ Bout.card := Finset.card_le_card hsub
  have hk_le : k ≤ Bout.card := by rw [parentPath_length] at hlen_le; omega
  have hwt : (G.weight (parentPath parOut m k) : ℝ) ≤ (io : ℝ) * d := by
    rw [← weight_induce hmemB]
    exact EReal.coe_le_coe_iff.1 (hdist.le.trans hm_dist)
  exact ⟨k, ancestorChain_eq_parentPath_reverse hk hmin hk_le, hpG, hmemB, hwt⟩

private theorem spt_inBall_path {G : Graph} (hG : G.IsValid) (hnn : G.IsNonneg) {A : Finset ℕ}
    {u m : ℕ} {d : ℝ} {ii : ℕ} {parIn : ℕ → ℕ}
    (hu : u ∈ A)
    (hspt : ((G.induce (inBall G A u d ii)).reverse).IsSPT u parIn)
    (hm : m ∈ inBall G A u d ii) :
    ∃ k, ancestorChain parIn u (inBall G A u d ii).card m = (parentPath parIn m k).reverse ∧
      G.IsPathFromTo m u (parentPath parIn m k).reverse ∧
      (∀ v ∈ (parentPath parIn m k).reverse, v ∈ inBall G A u d ii) ∧
      (G.weight (parentPath parIn m k).reverse : ℝ) ≤ (ii : ℝ) * d := by
  set Bin := inBall G A u d ii
  have hBv : (G.induce Bin).IsValid := hG.induce Bin
  have hm_dist : ((G.induce Bin).reverse).dist u m ≤ (((ii : ℝ) * d : ℝ) : EReal) := by
    rw [hBv.dist_reverse, dist_induce_inBall_eq hnn hu hm]
    exact (mem_ballIn_iff.1 hm).2
  have hreach : ((G.induce Bin).reverse).Reaches u m :=
    dist_lt_top_iff.1 (lt_of_le_of_lt hm_dist (EReal.coe_lt_top _))
  obtain ⟨k, hk, hmin, hp, hnd, hdist⟩ := hspt.exists_parentPath hreach
  have hp_orig : (G.induce Bin).IsPathFromTo m u (parentPath parIn m k).reverse :=
    isPathFromTo_reverse.1 hp
  have ⟨hpG, hmemB⟩ := (isPathFromTo_induce_iff hm).1 hp_orig
  have hlen_le : (parentPath parIn m k).length ≤ Bin.card := by
    have hsub : (parentPath parIn m k).toFinset ⊆ Bin := by
      intro v hv
      exact hmemB v (List.mem_reverse.2 (List.mem_toFinset.1 hv))
    calc (parentPath parIn m k).length
        = (parentPath parIn m k).toFinset.card := (List.toFinset_card_of_nodup hnd).symm
      _ ≤ Bin.card := Finset.card_le_card hsub
  have hk_le : k ≤ Bin.card := by rw [parentPath_length] at hlen_le; omega
  have hwt : (G.weight (parentPath parIn m k).reverse : ℝ) ≤ (ii : ℝ) * d := by
    rw [← weight_induce hmemB, ← hBv.weight_reverse]
    exact EReal.coe_le_coe_iff.1 (hdist.le.trans hm_dist)
  exact ⟨k, ancestorChain_eq_parentPath_reverse hk hmin hk_le, hpG, hmemB, hwt⟩

/-- `V(T̃^out) ⊆ B^out`. -/
theorem tildeOutVerts_subset {G : Graph} (hnn : G.IsNonneg) {A : Finset ℕ} {u : ℕ}
    {d : ℝ} {io ii : ℕ} {parOut : ℕ → ℕ}
    (hu : u ∈ A) (hu_lt : u < G.n) (hd : 0 ≤ d)
    (hspt : (G.induce (outBall G A u d io)).IsSPT u parOut) :
    tildeOutVerts parOut u (outBall G A u d io) (inBall G A u d ii) ⊆ outBall G A u d io := by
  intro v hv
  obtain ⟨m, hm, hv_ch⟩ := Finset.mem_biUnion.1 hv
  have hm_out : m ∈ outBall G A u d io := (Finset.mem_inter.1 hm).1
  obtain ⟨k, hch, -, hmemB, -⟩ := spt_outBall_path hnn hu hu_lt hd hspt hm_out
  rw [List.mem_toFinset, hch, List.mem_reverse] at hv_ch
  exact hmemB v hv_ch

/-- `V(T̃^in) ⊆ B^in`. -/
theorem tildeInVerts_subset {G : Graph} (hG : G.IsValid) (hnn : G.IsNonneg) {A : Finset ℕ} {u : ℕ}
    {d : ℝ} {io ii : ℕ} {parIn : ℕ → ℕ}
    (hu : u ∈ A)
    (hspt : ((G.induce (inBall G A u d ii)).reverse).IsSPT u parIn) :
    tildeInVerts parIn u (outBall G A u d io) (inBall G A u d ii) ⊆ inBall G A u d ii := by
  intro v hv
  obtain ⟨m, hm, hv_ch⟩ := Finset.mem_biUnion.1 hv
  have hm_in : m ∈ inBall G A u d ii := (Finset.mem_inter.1 hm).2
  obtain ⟨k, hch, -, hmemB, -⟩ := spt_inBall_path hG hnn hu hspt hm_in
  rw [List.mem_toFinset, hch] at hv_ch
  exact hmemB v hv_ch

/-- `V(H^mid) ⊆ A`. -/
theorem midVertices_subset {G : Graph} (hG : G.IsValid) (hnn : G.IsNonneg) {A : Finset ℕ} {u : ℕ}
    {d : ℝ} {io ii : ℕ} {parOut parIn : ℕ → ℕ}
    (hu : u ∈ A) (hu_lt : u < G.n) (hd : 0 ≤ d)
    (hsptOut : (G.induce (outBall G A u d io)).IsSPT u parOut)
    (hsptIn : ((G.induce (inBall G A u d ii)).reverse).IsSPT u parIn) :
    midVertices parOut parIn u (outBall G A u d io) (inBall G A u d ii) ⊆ A :=
  Finset.union_subset
    (Finset.Subset.trans (tildeOutVerts_subset hnn hu hu_lt hd hsptOut) (outBall_subset_of_mem hu))
    (Finset.Subset.trans (tildeInVerts_subset hG hnn hu hsptIn) (inBall_subset_of_mem hu))

/-- **Section 4.3 ("Bounding diameter" of `H^mid`).** When `i^out, i^in ≤ λ / 4`, `H^mid` is
`λ · d`-clustered: every two vertices `s, t ∈ V(H^mid)` are joined through `u` by a path inside
`H^mid` of weight at most `2 (i^out + i^in) d ≤ λ · d`. -/
theorem midGraph_isClustered {G : Graph} (hG : G.IsValid) (hnn : G.IsNonneg) {A : Finset ℕ}
    {u : ℕ} {d lam : ℝ} {io ii : ℕ} {parOut parIn : ℕ → ℕ}
    (hu : u ∈ A) (hu_lt : u < G.n) (hd : 0 ≤ d)
    (hsptOut : (G.induce (outBall G A u d io)).IsSPT u parOut)
    (hsptIn : ((G.induce (inBall G A u d ii)).reverse).IsSPT u parIn)
    (hio : (io : ℝ) ≤ lam / 4) (hii : (ii : ℝ) ≤ lam / 4) :
    (midGraph G parOut parIn u (outBall G A u d io) (inBall G A u d ii)).graph.IsClustered
      (lam * d) := by
  set Bout := outBall G A u d io
  set Bin := inBall G A u d ii
  set Vmid := midVertices parOut parIn u Bout Bin
  -- Step 1: every `s ∈ Vmid` reaches `u` inside `Vmid` with weight `≤ (io + ii) * d`.
  have hto_u : ∀ s ∈ Vmid, ∃ p, G.IsPathFromTo s u p ∧ (∀ v ∈ p, v ∈ Vmid) ∧
      (G.weight p : ℝ) ≤ ((io : ℝ) + (ii : ℝ)) * d := by
    intro s hs
    rcases Finset.mem_union.1 hs with hs_out | hs_in
    · -- `s ∈ V(T̃^out)`: go `s → m` along `T̃^out`, then `m → u` along `T̃^in`.
      obtain ⟨m, hm, hs_ch⟩ := Finset.mem_biUnion.1 hs_out
      have hm_out : m ∈ Bout := (Finset.mem_inter.1 hm).1
      have hm_in : m ∈ Bin := (Finset.mem_inter.1 hm).2
      obtain ⟨k₁, hch₁, hp₁, -, hwt₁⟩ := spt_outBall_path hnn hu hu_lt hd hsptOut hm_out
      obtain ⟨k₂, hch₂, hp₂, -, hwt₂⟩ := spt_inBall_path hG hnn hu hsptIn hm_in
      have hmem₁ : ∀ v ∈ parentPath parOut m k₁, v ∈ Vmid := by
        intro v hv
        exact Finset.mem_union_left _ (Finset.mem_biUnion.2
          ⟨m, hm, List.mem_toFinset.2 (by rw [hch₁, List.mem_reverse]; exact hv)⟩)
      have hmem₂ : ∀ v ∈ (parentPath parIn m k₂).reverse, v ∈ Vmid := by
        intro v hv
        exact Finset.mem_union_right _ (Finset.mem_biUnion.2
          ⟨m, hm, List.mem_toFinset.2 (by rw [hch₂]; exact hv)⟩)
      have hs_p₁ : s ∈ parentPath parOut m k₁ := by
        rw [List.mem_toFinset, hch₁, List.mem_reverse] at hs_ch; exact hs_ch
      obtain ⟨q₁, q₂, heq⟩ := List.append_of_mem hs_p₁
      have heq' : parentPath parOut m k₁ = q₁ ++ [s] ++ q₂ := by simpa using heq
      have ⟨_, h_sm⟩ := isPathFromTo_split_at (heq' ▸ hp₁)
      have hwt_sm : G.weight (s :: q₂) ≤ G.weight (parentPath parOut m k₁) := by
        have hsp : G.weight (parentPath parOut m k₁) = G.weight (q₁ ++ [s]) + G.weight (s :: q₂) := by
          rw [heq', weight_split_at]
        have hq₁_nn := weight_nonneg_of_isNonneg hnn (q₁ ++ [s])
        omega
      refine ⟨(s :: q₂) ++ (parentPath parIn m k₂).reverse.tail,
        isPathFromTo_join h_sm hp₂, ?_, ?_⟩
      · intro v hv
        rcases (mem_join_iff h_sm.2.2 hp₂.2.1).1 hv with hv₁ | hv₂
        · exact hmem₁ v (by rw [heq]; exact List.mem_append_right _ hv₁)
        · exact hmem₂ v hv₂
      · rw [weight_join h_sm.2.2 hp₂.2.1, Int.cast_add]
        have h1 : (G.weight (s :: q₂) : ℝ) ≤ (io : ℝ) * d :=
          le_trans (Int.cast_le.2 hwt_sm) hwt₁
        linarith
    · -- `s ∈ V(T̃^in)`: go `s → u` directly along `T̃^in`.
      obtain ⟨m, hm, hs_ch⟩ := Finset.mem_biUnion.1 hs_in
      have hm_in : m ∈ Bin := (Finset.mem_inter.1 hm).2
      obtain ⟨k₂, hch₂, hp₂, -, hwt₂⟩ := spt_inBall_path hG hnn hu hsptIn hm_in
      have hmem₂ : ∀ v ∈ (parentPath parIn m k₂).reverse, v ∈ Vmid := by
        intro v hv
        exact Finset.mem_union_right _ (Finset.mem_biUnion.2
          ⟨m, hm, List.mem_toFinset.2 (by rw [hch₂]; exact hv)⟩)
      have hs_p₂ : s ∈ (parentPath parIn m k₂).reverse := by
        rw [List.mem_toFinset, hch₂] at hs_ch; exact hs_ch
      obtain ⟨q₁, q₂, heq⟩ := List.append_of_mem hs_p₂
      have heq' : (parentPath parIn m k₂).reverse = q₁ ++ [s] ++ q₂ := by simpa using heq
      have ⟨_, h_su⟩ := isPathFromTo_split_at (heq' ▸ hp₂)
      have hwt_su : G.weight (s :: q₂) ≤ G.weight (parentPath parIn m k₂).reverse := by
        have hsp : G.weight (parentPath parIn m k₂).reverse =
            G.weight (q₁ ++ [s]) + G.weight (s :: q₂) := by
          rw [heq', weight_split_at]
        have hq₁_nn := weight_nonneg_of_isNonneg hnn (q₁ ++ [s])
        omega
      refine ⟨s :: q₂, h_su, fun v hv => hmem₂ v (by rw [heq]; exact List.mem_append_right _ hv), ?_⟩
      have h1 : (G.weight (s :: q₂) : ℝ) ≤ (ii : ℝ) * d :=
        le_trans (Int.cast_le.2 hwt_su) hwt₂
      have hio_d : 0 ≤ (io : ℝ) * d := mul_nonneg (Nat.cast_nonneg _) hd
      linarith
  -- Step 2: `u` reaches every `t ∈ Vmid` inside `Vmid` with weight `≤ (io + ii) * d`.
  have hfrom_u : ∀ t ∈ Vmid, ∃ p, G.IsPathFromTo u t p ∧ (∀ v ∈ p, v ∈ Vmid) ∧
      (G.weight p : ℝ) ≤ ((io : ℝ) + (ii : ℝ)) * d := by
    intro t ht
    rcases Finset.mem_union.1 ht with ht_out | ht_in
    · -- `t ∈ V(T̃^out)`: go `u → t` directly along `T̃^out`.
      obtain ⟨m, hm, ht_ch⟩ := Finset.mem_biUnion.1 ht_out
      have hm_out : m ∈ Bout := (Finset.mem_inter.1 hm).1
      obtain ⟨k₁, hch₁, hp₁, -, hwt₁⟩ := spt_outBall_path hnn hu hu_lt hd hsptOut hm_out
      have hmem₁ : ∀ v ∈ parentPath parOut m k₁, v ∈ Vmid := by
        intro v hv
        exact Finset.mem_union_left _ (Finset.mem_biUnion.2
          ⟨m, hm, List.mem_toFinset.2 (by rw [hch₁, List.mem_reverse]; exact hv)⟩)
      have ht_p₁ : t ∈ parentPath parOut m k₁ := by
        rw [List.mem_toFinset, hch₁, List.mem_reverse] at ht_ch; exact ht_ch
      obtain ⟨q₁, q₂, heq⟩ := List.append_of_mem ht_p₁
      have heq' : parentPath parOut m k₁ = q₁ ++ [t] ++ q₂ := by simpa using heq
      have ⟨h_ut, _⟩ := isPathFromTo_split_at (heq' ▸ hp₁)
      have hwt_ut : G.weight (q₁ ++ [t]) ≤ G.weight (parentPath parOut m k₁) := by
        have hsp : G.weight (parentPath parOut m k₁) = G.weight (q₁ ++ [t]) + G.weight (t :: q₂) := by
          rw [heq', weight_split_at]
        have hq₂_nn := weight_nonneg_of_isNonneg hnn (t :: q₂)
        omega
      refine ⟨q₁ ++ [t], h_ut, fun v hv => hmem₁ v (by rw [heq']; exact List.mem_append_left _ hv), ?_⟩
      have h1 : (G.weight (q₁ ++ [t]) : ℝ) ≤ (io : ℝ) * d :=
        le_trans (Int.cast_le.2 hwt_ut) hwt₁
      have hii_d : 0 ≤ (ii : ℝ) * d := mul_nonneg (Nat.cast_nonneg _) hd
      linarith
    · -- `t ∈ V(T̃^in)`: go `u → m` along `T̃^out`, then `m → t` along `T̃^in`.
      obtain ⟨m, hm, ht_ch⟩ := Finset.mem_biUnion.1 ht_in
      have hm_out : m ∈ Bout := (Finset.mem_inter.1 hm).1
      have hm_in : m ∈ Bin := (Finset.mem_inter.1 hm).2
      obtain ⟨k₁, hch₁, hp₁, -, hwt₁⟩ := spt_outBall_path hnn hu hu_lt hd hsptOut hm_out
      obtain ⟨k₂, hch₂, hp₂, -, hwt₂⟩ := spt_inBall_path hG hnn hu hsptIn hm_in
      have hmem₁ : ∀ v ∈ parentPath parOut m k₁, v ∈ Vmid := by
        intro v hv
        exact Finset.mem_union_left _ (Finset.mem_biUnion.2
          ⟨m, hm, List.mem_toFinset.2 (by rw [hch₁, List.mem_reverse]; exact hv)⟩)
      have hmem₂ : ∀ v ∈ (parentPath parIn m k₂).reverse, v ∈ Vmid := by
        intro v hv
        exact Finset.mem_union_right _ (Finset.mem_biUnion.2
          ⟨m, hm, List.mem_toFinset.2 (by rw [hch₂]; exact hv)⟩)
      have ht_p₂ : t ∈ (parentPath parIn m k₂).reverse := by
        rw [List.mem_toFinset, hch₂] at ht_ch; exact ht_ch
      obtain ⟨q₁, q₂, heq⟩ := List.append_of_mem ht_p₂
      have heq' : (parentPath parIn m k₂).reverse = q₁ ++ [t] ++ q₂ := by simpa using heq
      have ⟨h_mt, _⟩ := isPathFromTo_split_at (heq' ▸ hp₂)
      have hwt_mt : G.weight (q₁ ++ [t]) ≤ G.weight (parentPath parIn m k₂).reverse := by
        have hsp : G.weight (parentPath parIn m k₂).reverse =
            G.weight (q₁ ++ [t]) + G.weight (t :: q₂) := by
          rw [heq', weight_split_at]
        have hq₂_nn := weight_nonneg_of_isNonneg hnn (t :: q₂)
        omega
      refine ⟨parentPath parOut m k₁ ++ (q₁ ++ [t]).tail,
        isPathFromTo_join hp₁ h_mt, ?_, ?_⟩
      · intro v hv
        rcases (mem_join_iff hp₁.2.2 h_mt.2.1).1 hv with hv₁ | hv₂
        · exact hmem₁ v hv₁
        · exact hmem₂ v (by rw [heq']; exact List.mem_append_left _ hv₂)
      · rw [weight_join hp₁.2.2 h_mt.2.1, Int.cast_add]
        have h2 : (G.weight (q₁ ++ [t]) : ℝ) ≤ (ii : ℝ) * d :=
          le_trans (Int.cast_le.2 hwt_mt) hwt₂
        linarith
  -- Step 3: join `s → u` and `u → t` inside `Vmid` to get diameter `≤ 2 (io + ii) d ≤ λ · d`.
  refine compactInduce_isClustered_of_dist hG fun s hs t ht => ?_
  obtain ⟨p₁, hp₁, hmem₁, hwt₁⟩ := hto_u s hs
  obtain ⟨p₂, hp₂, hmem₂, hwt₂⟩ := hfrom_u t ht
  refine ⟨p₁ ++ p₂.tail, isPathFromTo_join hp₁ hp₂, ?_, ?_⟩
  · intro v hv
    rcases (mem_join_iff hp₁.2.2 hp₂.2.1).1 hv with hv₁ | hv₂
    · exact hmem₁ v hv₁
    · exact hmem₂ v hv₂
  · rw [weight_join hp₁.2.2 hp₂.2.1, Int.cast_add]
    have hsum : 2 * ((io : ℝ) + (ii : ℝ)) ≤ lam := by linarith
    have hbd : 2 * ((io : ℝ) + (ii : ℝ)) * d ≤ lam * d :=
      mul_le_mul_of_nonneg_right hsum hd
    linarith

end

end NegSSSP.PathCover
