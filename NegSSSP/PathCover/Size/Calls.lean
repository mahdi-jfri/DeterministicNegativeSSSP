module

public import NegSSSP.PathCover.Size.Work
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Call count and work/call locality for `PathCover`

This file provides two tools for the word-RAM program of `PathCover`:

1. **Shift and locality lemmas** for `pathCoverScanWorkAt`, `pathCoverInterWorkAt`,
   `pathCoverWorkAt`, and `pathCoverCallsAt`: each depends only on `chs` at extensions `pos ++ q`
   of `pos`, and shifting `pos` to `[]` shifts `chs` to `fun q => chs (pos ++ q)`.
2. **Number of recursive calls** `pathCoverCallsAt` (and its constant-choice special case
   `pathCoverCalls`) together with the linear bound
   `pathCoverCallsAt G d lam chs pos A ≤ 16 * (A.card + G.degSum A + 1)`:
   - Every Case 1 call has two nonempty children, while every Case 2 call adds at least one
     vertex of its own (`u ∈ M ⊆ V(H^mid)`), giving `calls + 1 ≤ 4 * P.graph.n` for nonempty `A`
     (`pathCoverCallsAt_add_one_le_four_mul_n`).
   - Every degree-`0` vertex of `A` lies in no ball except as the pivot, so it appears exactly
     once in `P` (`pathCoverAt_zeroDeg_count`), while vertices of degree `≥ 1` are bounded by
     `∑ deg_G(π(v)) ≤ 4 * deg_G(A)` (`lemma_4_10_le_four_at`), giving
     `P.graph.n ≤ A.card + 4 * G.degSum A` (`pathCoverAt_n_le`).
-/

namespace NegSSSP.PathCover

open NegSSSP.Graph

/-! ## Number of recursive calls -/

@[expose] public section

/-- Number of recursive calls made by `pathCoverAt G d lam chs pos A` (counting base cases as `1`
and each recursive call as `1` plus its two children). -/
noncomputable def pathCoverCallsAt (G : Graph) (d lam : ℝ)
    (chs : List ℕ → PathCoverChoices G d lam) (pos : List ℕ) (A : Finset ℕ) : ℕ :=
  open Classical in
  if A.card = 0 then
    1
  else if A.card = 1 then
    1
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
        let cBar := if _h : BoutBar.card < A.card then
            pathCoverCallsAt G d lam chs (pos ++ [0]) BoutBar else 0
        let cOut := if _h : Bout.card < A.card then
            pathCoverCallsAt G d lam chs (pos ++ [1]) Bout else 0
        1 + cBar + cOut
      else
        let cTilde := if _h : (BoutBar ∩ Bin).card < A.card then
            pathCoverCallsAt G d lam chs (pos ++ [0]) (BoutBar ∩ Bin) else 0
        let cBar := if _h : BinBar.card < A.card then
            pathCoverCallsAt G d lam chs (pos ++ [1]) BinBar else 0
        1 + cTilde + cBar
    else
      if (G.degSum Bin : ℝ) < (1 - eps lam) * (G.degSum A : ℝ) then
        let cIn := if _h : Bin.card < A.card then
            pathCoverCallsAt G d lam chs (pos ++ [0]) Bin else 0
        let cBar := if _h : BinBar.card < A.card then
            pathCoverCallsAt G d lam chs (pos ++ [1]) BinBar else 0
        1 + cIn + cBar
      else
        let cBar := if _h : BoutBar.card < A.card then
            pathCoverCallsAt G d lam chs (pos ++ [0]) BoutBar else 0
        let cTilde := if _h : (Bout ∩ BinBar).card < A.card then
            pathCoverCallsAt G d lam chs (pos ++ [1]) (Bout ∩ BinBar) else 0
        1 + cBar + cTilde
termination_by A.card

/-- Number of recursive calls of `pathCover G d lam ch A` (constant-choice special case). -/
noncomputable def pathCoverCalls (G : Graph) (d lam : ℝ) (ch : PathCoverChoices G d lam)
    (A : Finset ℕ) : ℕ :=
  pathCoverCallsAt G d lam (fun _ => ch) [] A

end

/-! ## Shift and locality lemmas for work and call counts -/

public section

/-- Shifting the position in `pathCoverScanWorkAt`. -/
theorem pathCoverScanWorkAt_shift (G : Graph) (d lam : ℝ)
    (chs : List ℕ → PathCoverChoices G d lam) (pos : List ℕ) (A : Finset ℕ) :
    pathCoverScanWorkAt G d lam chs pos A =
      pathCoverScanWorkAt G d lam (fun q => chs (pos ++ q)) [] A := by
  induction hcard : A.card using Nat.strong_induction_on generalizing chs pos A with
  | ind m ih =>
    conv_lhs => rw [pathCoverScanWorkAt]
    conv_rhs => rw [pathCoverScanWorkAt]
    have hself : chs (pos ++ []) = chs pos := by simp
    by_cases h0 : A.card = 0
    · simp [h0]
    · by_cases h1 : A.card = 1
      · simp [h1]
      · simp only [h0, h1, ↓reduceIte, hself]
        have hc : ∀ (j : ℕ) (B : Finset ℕ), B.card < A.card →
            pathCoverScanWorkAt G d lam chs (pos ++ [j]) B =
              pathCoverScanWorkAt G d lam (fun q => chs (pos ++ q)) [j] B := by
          intro j B hlt
          rw [ih B.card (hcard ▸ hlt) chs (pos ++ [j]) B rfl,
            ih B.card (hcard ▸ hlt) (fun q => chs (pos ++ q)) [j] B rfl]
          simp [List.append_assoc]
        have hpc : ∀ (j : ℕ) (B : Finset ℕ),
            pathCoverAt G d lam chs (pos ++ [j]) B =
              pathCoverAt G d lam (fun q => chs (pos ++ q)) [j] B := by
          intro j B
          rw [pathCoverAt_shift G d lam chs (pos ++ [j]) B,
            pathCoverAt_shift G d lam (fun q => chs (pos ++ q)) [j] B]
          simp [List.append_assoc]
        simp only [List.nil_append]
        split_ifs
        all_goals
          first
          | rfl
          | rw [hpc, hc _ _ (by assumption), hc _ _ (by assumption)]
          | rw [hpc, hc _ _ (by assumption)]
          | rw [hc _ _ (by assumption), hc _ _ (by assumption)]
          | rw [hc _ _ (by assumption)]

/-- **Locality of `pathCoverScanWorkAt`**: depends only on `chs` at extensions `pos ++ q`. -/
theorem pathCoverScanWorkAt_congr {G : Graph} {d lam : ℝ}
    {chs₁ chs₂ : List ℕ → PathCoverChoices G d lam} {pos : List ℕ} {A : Finset ℕ}
    (h : ∀ q, chs₁ (pos ++ q) = chs₂ (pos ++ q)) :
    pathCoverScanWorkAt G d lam chs₁ pos A = pathCoverScanWorkAt G d lam chs₂ pos A := by
  rw [pathCoverScanWorkAt_shift G d lam chs₁ pos A, pathCoverScanWorkAt_shift G d lam chs₂ pos A,
    show (fun q => chs₁ (pos ++ q)) = (fun q => chs₂ (pos ++ q)) from funext h]

theorem pathCoverScanWorkAt_const (G : Graph) (d lam : ℝ) (ch : PathCoverChoices G d lam)
    (pos : List ℕ) (A : Finset ℕ) :
    pathCoverScanWorkAt G d lam (fun _ => ch) pos A = pathCoverScanWork G d lam ch A :=
  pathCoverScanWorkAt_shift G d lam (fun _ => ch) pos A

/-- Shifting the position in `pathCoverInterWorkAt`. -/
theorem pathCoverInterWorkAt_shift (G : Graph) (d lam : ℝ)
    (chs : List ℕ → PathCoverChoices G d lam) (pos : List ℕ) (A : Finset ℕ) :
    pathCoverInterWorkAt G d lam chs pos A =
      pathCoverInterWorkAt G d lam (fun q => chs (pos ++ q)) [] A := by
  induction hcard : A.card using Nat.strong_induction_on generalizing chs pos A with
  | ind m ih =>
    conv_lhs => rw [pathCoverInterWorkAt]
    conv_rhs => rw [pathCoverInterWorkAt]
    have hself : chs (pos ++ []) = chs pos := by simp
    by_cases h0 : A.card = 0
    · simp [h0]
    · by_cases h1 : A.card = 1
      · simp [h1]
      · simp only [h0, h1, ↓reduceIte, hself]
        have hc : ∀ (j : ℕ) (B : Finset ℕ), B.card < A.card →
            pathCoverInterWorkAt G d lam chs (pos ++ [j]) B =
              pathCoverInterWorkAt G d lam (fun q => chs (pos ++ q)) [j] B := by
          intro j B hlt
          rw [ih B.card (hcard ▸ hlt) chs (pos ++ [j]) B rfl,
            ih B.card (hcard ▸ hlt) (fun q => chs (pos ++ q)) [j] B rfl]
          simp [List.append_assoc]
        have hpc : ∀ (j : ℕ) (B : Finset ℕ),
            pathCoverAt G d lam chs (pos ++ [j]) B =
              pathCoverAt G d lam (fun q => chs (pos ++ q)) [j] B := by
          intro j B
          rw [pathCoverAt_shift G d lam chs (pos ++ [j]) B,
            pathCoverAt_shift G d lam (fun q => chs (pos ++ q)) [j] B]
          simp [List.append_assoc]
        simp only [List.nil_append]
        split_ifs
        all_goals
          first
          | rfl
          | rw [hpc, hpc, hc _ _ (by assumption), hc _ _ (by assumption)]
          | rw [hpc, hc _ _ (by assumption)]

/-- **Locality of `pathCoverInterWorkAt`**: depends only on `chs` at extensions `pos ++ q`. -/
theorem pathCoverInterWorkAt_congr {G : Graph} {d lam : ℝ}
    {chs₁ chs₂ : List ℕ → PathCoverChoices G d lam} {pos : List ℕ} {A : Finset ℕ}
    (h : ∀ q, chs₁ (pos ++ q) = chs₂ (pos ++ q)) :
    pathCoverInterWorkAt G d lam chs₁ pos A = pathCoverInterWorkAt G d lam chs₂ pos A := by
  rw [pathCoverInterWorkAt_shift G d lam chs₁ pos A, pathCoverInterWorkAt_shift G d lam chs₂ pos A,
    show (fun q => chs₁ (pos ++ q)) = (fun q => chs₂ (pos ++ q)) from funext h]

theorem pathCoverInterWorkAt_const (G : Graph) (d lam : ℝ) (ch : PathCoverChoices G d lam)
    (pos : List ℕ) (A : Finset ℕ) :
    pathCoverInterWorkAt G d lam (fun _ => ch) pos A = pathCoverInterWork G d lam ch A :=
  pathCoverInterWorkAt_shift G d lam (fun _ => ch) pos A

/-- Shifting the position in `pathCoverWorkAt`. -/
theorem pathCoverWorkAt_shift (G : Graph) (d lam : ℝ)
    (chs : List ℕ → PathCoverChoices G d lam) (pos : List ℕ) (A : Finset ℕ) :
    pathCoverWorkAt G d lam chs pos A =
      pathCoverWorkAt G d lam (fun q => chs (pos ++ q)) [] A := by
  unfold pathCoverWorkAt
  rw [pathCoverScanWorkAt_shift, pathCoverInterWorkAt_shift]

/-- **Locality of `pathCoverWorkAt`**: `pathCoverWorkAt G d lam chs pos A` depends only on `chs`
at extensions `pos ++ q` of `pos`. -/
theorem pathCoverWorkAt_congr {G : Graph} {d lam : ℝ}
    {chs₁ chs₂ : List ℕ → PathCoverChoices G d lam} {pos : List ℕ} {A : Finset ℕ}
    (h : ∀ q, chs₁ (pos ++ q) = chs₂ (pos ++ q)) :
    pathCoverWorkAt G d lam chs₁ pos A = pathCoverWorkAt G d lam chs₂ pos A := by
  unfold pathCoverWorkAt
  rw [pathCoverScanWorkAt_congr h, pathCoverInterWorkAt_congr h]

theorem pathCoverWorkAt_const (G : Graph) (d lam : ℝ) (ch : PathCoverChoices G d lam)
    (pos : List ℕ) (A : Finset ℕ) :
    pathCoverWorkAt G d lam (fun _ => ch) pos A = pathCoverWork G d lam ch A :=
  pathCoverWorkAt_shift G d lam (fun _ => ch) pos A

/-- Shifting the position in `pathCoverCallsAt`. -/
theorem pathCoverCallsAt_shift (G : Graph) (d lam : ℝ)
    (chs : List ℕ → PathCoverChoices G d lam) (pos : List ℕ) (A : Finset ℕ) :
    pathCoverCallsAt G d lam chs pos A =
      pathCoverCallsAt G d lam (fun q => chs (pos ++ q)) [] A := by
  induction hcard : A.card using Nat.strong_induction_on generalizing chs pos A with
  | ind m ih =>
    conv_lhs => rw [pathCoverCallsAt]
    conv_rhs => rw [pathCoverCallsAt]
    have hself : chs (pos ++ []) = chs pos := by simp
    by_cases h0 : A.card = 0
    · simp [h0]
    · by_cases h1 : A.card = 1
      · simp [h1]
      · simp only [h0, h1, ↓reduceIte, hself]
        have hc : ∀ (j : ℕ) (B : Finset ℕ), B.card < A.card →
            pathCoverCallsAt G d lam chs (pos ++ [j]) B =
              pathCoverCallsAt G d lam (fun q => chs (pos ++ q)) [j] B := by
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

/-- **Locality of `pathCoverCallsAt`**: `pathCoverCallsAt G d lam chs pos A` depends only on `chs`
at extensions `pos ++ q` of `pos`. -/
theorem pathCoverCallsAt_congr {G : Graph} {d lam : ℝ}
    {chs₁ chs₂ : List ℕ → PathCoverChoices G d lam} {pos : List ℕ} {A : Finset ℕ}
    (h : ∀ q, chs₁ (pos ++ q) = chs₂ (pos ++ q)) :
    pathCoverCallsAt G d lam chs₁ pos A = pathCoverCallsAt G d lam chs₂ pos A := by
  rw [pathCoverCallsAt_shift G d lam chs₁ pos A, pathCoverCallsAt_shift G d lam chs₂ pos A,
    show (fun q => chs₁ (pos ++ q)) = (fun q => chs₂ (pos ++ q)) from funext h]

theorem pathCoverCallsAt_const (G : Graph) (d lam : ℝ) (ch : PathCoverChoices G d lam)
    (pos : List ℕ) (A : Finset ℕ) :
    pathCoverCallsAt G d lam (fun _ => ch) pos A = pathCoverCalls G d lam ch A :=
  pathCoverCallsAt_shift G d lam (fun _ => ch) pos A

/-! ## Unfolding equations for `pathCoverCallsAt` and `pathCoverInterWorkAt` -/

theorem pathCoverCallsAt_empty (G : Graph) (d lam : ℝ)
    (chs : List ℕ → PathCoverChoices G d lam) (pos : List ℕ) :
    pathCoverCallsAt G d lam chs pos ∅ = 1 := by
  rw [pathCoverCallsAt]; simp

theorem pathCoverCallsAt_card_one (G : Graph) (d lam : ℝ)
    (chs : List ℕ → PathCoverChoices G d lam) (pos : List ℕ) {A : Finset ℕ} (h1 : A.card = 1) :
    pathCoverCallsAt G d lam chs pos A = 1 := by
  rw [pathCoverCallsAt]; simp [h1]

theorem pathCoverCallsAt_case1_fwd {G : Graph} {d lam : ℝ}
    (chs : List ℕ → PathCoverChoices G d lam) (pos : List ℕ) {A : Finset ℕ} (hd : 0 ≤ d)
    (hlam : 0 < lam) (hA : A ⊆ Finset.range G.n) (hcard : 2 ≤ A.card)
    (hfwd : G.degSum (outBall G A ((chs pos).pivot A) d (iOut G A ((chs pos).pivot A) d lam)) ≤
      G.degSum (inBall G A ((chs pos).pivot A) d (iIn G A ((chs pos).pivot A) d lam)))
    (hcase1 : (G.degSum (outBall G A ((chs pos).pivot A) d
        (iOut G A ((chs pos).pivot A) d lam)) : ℝ) < (1 - eps lam) * (G.degSum A : ℝ)) :
    let u := (chs pos).pivot A
    let io := iOut G A u d lam
    let Bout := outBall G A u d io
    let BoutBar := A \ outBall G A u d (io - 1)
    pathCoverCallsAt G d lam chs pos A =
      1 + pathCoverCallsAt G d lam chs (pos ++ [0]) BoutBar +
        pathCoverCallsAt G d lam chs (pos ++ [1]) Bout := by
  have hu : (chs pos).pivot A ∈ A := (chs pos).pivot_mem A (Finset.card_pos.1 (by omega))
  have hu_lt : (chs pos).pivot A < G.n := Finset.mem_range.1 (hA hu)
  have h0 : A.card ≠ 0 := by omega
  have h1 : A.card ≠ 1 := by omega
  have hlt1 := card_outBall_lt_of_case1 hlam hu hcase1
  have hlt2 := card_sdiff_outBall_lt (i := iOut G A ((chs pos).pivot A) d lam - 1) hu hu_lt hd
  dsimp only
  conv_lhs => rw [pathCoverCallsAt]
  simp only [h0, h1, hfwd, hcase1, hlt1, hlt2, ↓reduceIte, ↓reduceDIte]

theorem pathCoverCallsAt_case2_fwd {G : Graph} {d lam : ℝ}
    (chs : List ℕ → PathCoverChoices G d lam) (pos : List ℕ) {A : Finset ℕ} (hd : 0 ≤ d)
    (hA : A ⊆ Finset.range G.n) (hcard : 2 ≤ A.card)
    (hfwd : G.degSum (outBall G A ((chs pos).pivot A) d (iOut G A ((chs pos).pivot A) d lam)) ≤
      G.degSum (inBall G A ((chs pos).pivot A) d (iIn G A ((chs pos).pivot A) d lam)))
    (hcase2 : ¬ ((G.degSum (outBall G A ((chs pos).pivot A) d
        (iOut G A ((chs pos).pivot A) d lam)) : ℝ) < (1 - eps lam) * (G.degSum A : ℝ))) :
    let u := (chs pos).pivot A
    let io := iOut G A u d lam
    let ii := iIn G A u d lam
    let BoutBar := A \ outBall G A u d (io - 1)
    let Bin := inBall G A u d ii
    let BinBar := A \ inBall G A u d (ii - 1)
    pathCoverCallsAt G d lam chs pos A =
      1 + pathCoverCallsAt G d lam chs (pos ++ [0]) (BoutBar ∩ Bin) +
        pathCoverCallsAt G d lam chs (pos ++ [1]) BinBar := by
  have hu : (chs pos).pivot A ∈ A := (chs pos).pivot_mem A (Finset.card_pos.1 (by omega))
  have hu_lt : (chs pos).pivot A < G.n := Finset.mem_range.1 (hA hu)
  have h0 : A.card ≠ 0 := by omega
  have h1 : A.card ≠ 1 := by omega
  have hlt1 := card_sdiff_outBall_inter_lt (i := iOut G A ((chs pos).pivot A) d lam - 1)
    (B := inBall G A ((chs pos).pivot A) d (iIn G A ((chs pos).pivot A) d lam)) hu hu_lt hd
  have hlt2 := card_sdiff_inBall_lt (i := iIn G A ((chs pos).pivot A) d lam - 1) hu hu_lt hd
  dsimp only
  conv_lhs => rw [pathCoverCallsAt]
  simp only [h0, h1, hfwd, hcase2, hlt1, hlt2, ↓reduceIte, ↓reduceDIte]

theorem pathCoverCallsAt_case1_bwd {G : Graph} {d lam : ℝ}
    (chs : List ℕ → PathCoverChoices G d lam) (pos : List ℕ) {A : Finset ℕ} (hd : 0 ≤ d)
    (hlam : 0 < lam) (hA : A ⊆ Finset.range G.n) (hcard : 2 ≤ A.card)
    (hbwd : ¬ (G.degSum (outBall G A ((chs pos).pivot A) d (iOut G A ((chs pos).pivot A) d lam)) ≤
      G.degSum (inBall G A ((chs pos).pivot A) d (iIn G A ((chs pos).pivot A) d lam))))
    (hcase1 : (G.degSum (inBall G A ((chs pos).pivot A) d
        (iIn G A ((chs pos).pivot A) d lam)) : ℝ) < (1 - eps lam) * (G.degSum A : ℝ)) :
    let u := (chs pos).pivot A
    let ii := iIn G A u d lam
    let Bin := inBall G A u d ii
    let BinBar := A \ inBall G A u d (ii - 1)
    pathCoverCallsAt G d lam chs pos A =
      1 + pathCoverCallsAt G d lam chs (pos ++ [0]) Bin +
        pathCoverCallsAt G d lam chs (pos ++ [1]) BinBar := by
  have hu : (chs pos).pivot A ∈ A := (chs pos).pivot_mem A (Finset.card_pos.1 (by omega))
  have hu_lt : (chs pos).pivot A < G.n := Finset.mem_range.1 (hA hu)
  have h0 : A.card ≠ 0 := by omega
  have h1 : A.card ≠ 1 := by omega
  have hlt1 := card_inBall_lt_of_case1 hlam hu hcase1
  have hlt2 := card_sdiff_inBall_lt (i := iIn G A ((chs pos).pivot A) d lam - 1) hu hu_lt hd
  dsimp only
  conv_lhs => rw [pathCoverCallsAt]
  simp only [h0, h1, hbwd, hcase1, hlt1, hlt2, ↓reduceIte, ↓reduceDIte]

theorem pathCoverCallsAt_case2_bwd {G : Graph} {d lam : ℝ}
    (chs : List ℕ → PathCoverChoices G d lam) (pos : List ℕ) {A : Finset ℕ} (hd : 0 ≤ d)
    (hA : A ⊆ Finset.range G.n) (hcard : 2 ≤ A.card)
    (hbwd : ¬ (G.degSum (outBall G A ((chs pos).pivot A) d (iOut G A ((chs pos).pivot A) d lam)) ≤
      G.degSum (inBall G A ((chs pos).pivot A) d (iIn G A ((chs pos).pivot A) d lam))))
    (hcase2 : ¬ ((G.degSum (inBall G A ((chs pos).pivot A) d
        (iIn G A ((chs pos).pivot A) d lam)) : ℝ) < (1 - eps lam) * (G.degSum A : ℝ))) :
    let u := (chs pos).pivot A
    let io := iOut G A u d lam
    let ii := iIn G A u d lam
    let Bout := outBall G A u d io
    let BoutBar := A \ outBall G A u d (io - 1)
    let BinBar := A \ inBall G A u d (ii - 1)
    pathCoverCallsAt G d lam chs pos A =
      1 + pathCoverCallsAt G d lam chs (pos ++ [0]) BoutBar +
        pathCoverCallsAt G d lam chs (pos ++ [1]) (Bout ∩ BinBar) := by
  have hu : (chs pos).pivot A ∈ A := (chs pos).pivot_mem A (Finset.card_pos.1 (by omega))
  have hu_lt : (chs pos).pivot A < G.n := Finset.mem_range.1 (hA hu)
  have h0 : A.card ≠ 0 := by omega
  have h1 : A.card ≠ 1 := by omega
  have hlt1 := card_sdiff_outBall_lt (i := iOut G A ((chs pos).pivot A) d lam - 1) hu hu_lt hd
  have hlt2 := card_inter_sdiff_inBall_lt (i := iIn G A ((chs pos).pivot A) d lam - 1)
    (B := outBall G A ((chs pos).pivot A) d (iOut G A ((chs pos).pivot A) d lam)) hu hu_lt hd
  dsimp only
  conv_lhs => rw [pathCoverCallsAt]
  simp only [h0, h1, hbwd, hcase2, hlt1, hlt2, ↓reduceIte, ↓reduceDIte]

/-! ## Bounding `pathCoverCallsAt` by the output vertex count -/

/-- For every nonempty `A ⊆ Finset.range G.n`, `pathCoverCallsAt G d lam chs pos A + 1 ≤ 4 * P.n`.
In Case 1 both children are nonempty; in Case 2 `H^mid` contributes at least `1` vertex (`u ∈ M`). -/
theorem pathCoverCallsAt_add_one_le_four_mul_n {G : Graph} {d lam : ℝ}
    (hd : 0 ≤ d) (hlam : 0 < lam) (chs : List ℕ → PathCoverChoices G d lam) :
    ∀ (pos : List ℕ) (A : Finset ℕ), A ⊆ Finset.range G.n → A.Nonempty →
      pathCoverCallsAt G d lam chs pos A + 1 ≤ 4 * (pathCoverAt G d lam chs pos A).graph.n := by
  intro pos A
  induction hcard : A.card using Nat.strong_induction_on generalizing pos A with
  | ind m ih =>
    intro hA hAne
    have hcard_pos : 0 < A.card := Finset.card_pos.2 hAne
    by_cases h1 : A.card = 1
    · rw [pathCoverCallsAt_card_one G d lam chs pos h1, pathCoverAt_card_one G d lam chs pos h1,
        compactInduce_n, h1]
      omega
    · have hge2 : 2 ≤ A.card := by omega
      set ch := chs pos
      set u := ch.pivot A
      have hu : u ∈ A := ch.pivot_mem A hAne
      have hu_lt : u < G.n := Finset.mem_range.1 (hA hu)
      set io := iOut G A u d lam
      set ii := iIn G A u d lam
      set Bout := outBall G A u d io
      set BoutBar := A \ outBall G A u d (io - 1)
      set Bin := inBall G A u d ii
      set BinBar := A \ inBall G A u d (ii - 1)
      have hBoutA : Bout ⊆ A := outBall_subset_of_mem hu
      have hBoutBarA : BoutBar ⊆ A := Finset.sdiff_subset
      have hBinA : Bin ⊆ A := inBall_subset_of_mem hu
      have hBinBarA : BinBar ⊆ A := Finset.sdiff_subset
      have hBout_ne : Bout.Nonempty := ⟨u, mem_outBall_self hu_lt hd⟩
      have hBin_ne : Bin.Nonempty := ⟨u, mem_inBall_self hu_lt hd⟩
      have hMid_pos : 1 ≤ (midGraph G (ch.parOut A) (ch.parIn A) u Bout Bin).graph.n := by
        rw [midGraph, compactInduce_n]
        exact Finset.card_pos.2 ⟨u, inter_subset_midVertices _ _ _ _ _
          (Finset.mem_inter.2 ⟨mem_outBall_self hu_lt hd, mem_inBall_self hu_lt hd⟩)⟩
      have hchild_le : ∀ (q : List ℕ) (B : Finset ℕ), B.card < m → B ⊆ Finset.range G.n →
          pathCoverCallsAt G d lam chs q B ≤ 4 * (pathCoverAt G d lam chs q B).graph.n + 1 := by
        intro q B hlt hB
        by_cases hBe : B = ∅
        · subst hBe; rw [pathCoverCallsAt_empty, pathCoverAt_empty, compactInduce_n]; simp
        · have := ih B.card hlt q B rfl hB (Finset.nonempty_iff_ne_empty.2 hBe)
          omega
      by_cases hfwd : G.degSum Bout ≤ G.degSum Bin
      · by_cases hcase1 : (G.degSum Bout : ℝ) < (1 - eps lam) * (G.degSum A : ℝ)
        · have hBout_lt : Bout.card < A.card := card_outBall_lt_of_case1 hlam hu hcase1
          have hBoutBar_ne : BoutBar.Nonempty := by
            have hsub : outBall G A u d (io - 1) ⊆ Bout := outBall_mono hd (Nat.sub_le io 1)
            have hlt : (outBall G A u d (io - 1)).card < A.card :=
              lt_of_le_of_lt (Finset.card_le_card hsub) hBout_lt
            have hsubA : outBall G A u d (io - 1) ⊆ A := Finset.Subset.trans hsub hBoutA
            rw [← Finset.card_pos, Finset.card_sdiff_of_subset hsubA]
            omega
          have ih_bar := ih BoutBar.card (hcard ▸ card_sdiff_outBall_lt hu hu_lt hd)
            (pos ++ [0]) BoutBar rfl (Finset.Subset.trans hBoutBarA hA) hBoutBar_ne
          have ih_out := ih Bout.card (hcard ▸ hBout_lt)
            (pos ++ [1]) Bout rfl (Finset.Subset.trans hBoutA hA) hBout_ne
          rw [pathCoverCallsAt_case1_fwd chs pos hd hlam hA hge2 hfwd hcase1,
            pathCoverAt_case1_fwd chs pos hd hlam hA hge2 hfwd hcase1]
          change _ ≤ 4 * layeredN _
          simp only [layeredN, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          dsimp only [Bout, BoutBar, io, u, ch] at ih_bar ih_out
          omega
        · have hTildeA : BoutBar ∩ Bin ⊆ A := Finset.Subset.trans Finset.inter_subset_left hBoutBarA
          have ih_tilde := hchild_le (pos ++ [0]) (BoutBar ∩ Bin)
            (hcard ▸ card_sdiff_outBall_inter_lt hu hu_lt hd) (Finset.Subset.trans hTildeA hA)
          have ih_bar := hchild_le (pos ++ [1]) BinBar
            (hcard ▸ card_sdiff_inBall_lt hu hu_lt hd) (Finset.Subset.trans hBinBarA hA)
          rw [pathCoverCallsAt_case2_fwd chs pos hd hA hge2 hfwd hcase1,
            pathCoverAt_case2_fwd chs pos hd hA hge2 hfwd hcase1]
          change _ ≤ 4 * layeredN _
          simp only [layeredN, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          dsimp only [Bout, BoutBar, Bin, BinBar, io, ii, u, ch] at ih_tilde ih_bar hMid_pos
          omega
      · by_cases hcase1 : (G.degSum Bin : ℝ) < (1 - eps lam) * (G.degSum A : ℝ)
        · have hBin_lt : Bin.card < A.card := card_inBall_lt_of_case1 hlam hu hcase1
          have hBinBar_ne : BinBar.Nonempty := by
            have hsub : inBall G A u d (ii - 1) ⊆ Bin := inBall_mono hd (Nat.sub_le ii 1)
            have hlt : (inBall G A u d (ii - 1)).card < A.card :=
              lt_of_le_of_lt (Finset.card_le_card hsub) hBin_lt
            have hsubA : inBall G A u d (ii - 1) ⊆ A := Finset.Subset.trans hsub hBinA
            rw [← Finset.card_pos, Finset.card_sdiff_of_subset hsubA]
            omega
          have ih_in := ih Bin.card (hcard ▸ hBin_lt)
            (pos ++ [0]) Bin rfl (Finset.Subset.trans hBinA hA) hBin_ne
          have ih_bar := ih BinBar.card (hcard ▸ card_sdiff_inBall_lt hu hu_lt hd)
            (pos ++ [1]) BinBar rfl (Finset.Subset.trans hBinBarA hA) hBinBar_ne
          rw [pathCoverCallsAt_case1_bwd chs pos hd hlam hA hge2 hfwd hcase1,
            pathCoverAt_case1_bwd chs pos hd hlam hA hge2 hfwd hcase1]
          change _ ≤ 4 * layeredN _
          simp only [layeredN, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          dsimp only [Bin, BinBar, ii, u, ch] at ih_in ih_bar
          omega
        · have hTildeA : Bout ∩ BinBar ⊆ A := Finset.Subset.trans Finset.inter_subset_left hBoutA
          have ih_bar := hchild_le (pos ++ [0]) BoutBar
            (hcard ▸ card_sdiff_outBall_lt hu hu_lt hd) (Finset.Subset.trans hBoutBarA hA)
          have ih_tilde := hchild_le (pos ++ [1]) (Bout ∩ BinBar)
            (hcard ▸ card_inter_sdiff_inBall_lt hu hu_lt hd) (Finset.Subset.trans hTildeA hA)
          rw [pathCoverCallsAt_case2_bwd chs pos hd hA hge2 hfwd hcase1,
            pathCoverAt_case2_bwd chs pos hd hA hge2 hfwd hcase1]
          change _ ≤ 4 * layeredN _
          simp only [layeredN, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          change _ ≤ 4 * (_ + layeredN _)
          simp only [layeredN, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          dsimp only [Bout, BoutBar, Bin, BinBar, io, ii, u, ch] at ih_bar ih_tilde hMid_pos
          omega

/-- Unconditional output-vertex bound on calls (empty or nonempty `A`):
`pathCoverCallsAt G d lam chs pos A ≤ 4 * (pathCoverAt G d lam chs pos A).graph.n + 1`. -/
theorem pathCoverCallsAt_le_four_mul_n_add_one {G : Graph} {d lam : ℝ}
    (hd : 0 ≤ d) (hlam : 0 < lam) (chs : List ℕ → PathCoverChoices G d lam) (pos : List ℕ)
    {A : Finset ℕ} (hA : A ⊆ Finset.range G.n) :
    pathCoverCallsAt G d lam chs pos A ≤ 4 * (pathCoverAt G d lam chs pos A).graph.n + 1 := by
  by_cases hAe : A = ∅
  · subst hAe; rw [pathCoverCallsAt_empty, pathCoverAt_empty, compactInduce_n]; simp
  · have := pathCoverCallsAt_add_one_le_four_mul_n hd hlam chs pos A hA
      (Finset.nonempty_iff_ne_empty.2 hAe)
    omega

/-! ## Degree-`0` vertices appear once, bounding `P.graph.n` and `pathCoverCallsAt` -/

private theorem exists_adj_last_of_isPath {G : Graph} {a b w : ℕ} {rest : List ℕ}
    (hp : G.IsPath (a :: b :: rest)) (hlast : (a :: b :: rest).getLast? = some w) :
    ∃ x, G.Adj x w := by
  induction rest generalizing a b with
  | nil =>
    have hbw : b = w := by simpa using hlast
    exact ⟨a, hbw ▸ (isPath_cons_cons.1 hp).2.1⟩
  | cons c rest' ih =>
    exact ih (isPath_cons_cons.1 hp).2.2 (by simpa using hlast)

private theorem eq_of_mem_outBall_of_deg_zero {G : Graph} {A : Finset ℕ} {u w : ℕ} {d : ℝ} {i : ℕ}
    (hw : w ∈ outBall G A u d i) (hdeg : G.deg w = 0) : w = u := by
  rw [outBall, mem_ballOut_iff] at hw
  obtain ⟨p, hp⟩ := dist_lt_top_iff.1 (lt_of_le_of_lt hw.2 (EReal.coe_lt_top _))
  cases p with
  | nil => exact absurd rfl hp.1.1
  | cons a rest =>
    cases rest with
    | nil =>
      have h1 : a = u := Option.some.inj hp.2.1
      have h2 : a = w := Option.some.inj hp.2.2
      omega
    | cons b rest' =>
      obtain ⟨x, hx⟩ := exists_adj_last_of_isPath hp.1 hp.2.2
      obtain ⟨c, hc⟩ := (adj_induce.1 hx).1
      have hin : 0 < G.inDeg w := by
        unfold Graph.inDeg
        exact List.length_pos_of_mem (List.mem_filter.2 ⟨hc, by simp⟩)
      unfold Graph.deg at hdeg
      omega

private theorem eq_of_mem_inBall_of_deg_zero {G : Graph} {A : Finset ℕ} {u w : ℕ} {d : ℝ} {i : ℕ}
    (hw : w ∈ inBall G A u d i) (hdeg : G.deg w = 0) : w = u := by
  rw [inBall, mem_ballIn_iff] at hw
  obtain ⟨p, hp⟩ := dist_lt_top_iff.1 (lt_of_le_of_lt hw.2 (EReal.coe_lt_top _))
  cases p with
  | nil => exact absurd rfl hp.1.1
  | cons a rest =>
    cases rest with
    | nil =>
      have h1 : a = w := Option.some.inj hp.2.1
      have h2 : a = u := Option.some.inj hp.2.2
      omega
    | cons b rest' =>
      have haw : a = w := Option.some.inj hp.2.1
      subst haw
      have hadj : G.Adj a b := (adj_induce.1 (isPath_cons_cons.1 hp.1).2.1).1
      obtain ⟨c, hc⟩ := hadj
      have hout : 0 < G.outDeg a := by
        unfold Graph.outDeg
        exact List.length_pos_of_mem (List.mem_filter.2 ⟨hc, by simp⟩)
      unfold Graph.deg at hdeg
      omega

/-- Every degree-`0` vertex of `A` appears exactly once in `pathCoverAt G d lam chs pos A`. -/
theorem pathCoverAt_zeroDeg_count {G : Graph} (hG : G.IsValid) (hnn : G.IsNonneg) {d lam : ℝ}
    (hd : 0 ≤ d) (hlam : 0 < lam) (chs : List ℕ → PathCoverChoices G d lam) :
    ∀ (pos : List ℕ) (A : Finset ℕ), A ⊆ Finset.range G.n →
      (∑ v ∈ Finset.range (pathCoverAt G d lam chs pos A).graph.n,
        if G.deg ((pathCoverAt G d lam chs pos A).proj v) = 0 then 1 else 0) =
      ∑ w ∈ A, if G.deg w = 0 then 1 else 0 := by
  let f : ℕ → ℕ := fun w => if G.deg w = 0 then 1 else 0
  change ∀ pos A, A ⊆ Finset.range G.n →
    (∑ v ∈ Finset.range (pathCoverAt G d lam chs pos A).graph.n,
      f ((pathCoverAt G d lam chs pos A).proj v)) = ∑ w ∈ A, f w
  intro pos A
  induction hcard : A.card using Nat.strong_induction_on generalizing pos A with
  | ind m ih =>
    intro hA
    by_cases h0 : A.card = 0
    · have hAe : A = ∅ := Finset.card_eq_zero.1 h0
      subst hAe
      rw [pathCoverAt_empty, compactInduce_sum_proj]
    · by_cases h1 : A.card = 1
      · rw [pathCoverAt_card_one G d lam chs pos h1, compactInduce_sum_proj]
      · have hge2 : 2 ≤ A.card := by omega
        have hAne : A.Nonempty := Finset.card_pos.1 (by omega)
        set ch := chs pos
        set u := ch.pivot A
        have hu : u ∈ A := ch.pivot_mem A hAne
        have hu_lt : u < G.n := Finset.mem_range.1 (hA hu)
        set io := iOut G A u d lam
        set ii := iIn G A u d lam
        set Bout := outBall G A u d io
        set BoutBar := A \ outBall G A u d (io - 1)
        set Bin := inBall G A u d ii
        set BinBar := A \ inBall G A u d (ii - 1)
        have hBoutA : Bout ⊆ A := outBall_subset_of_mem hu
        have hBoutBarA : BoutBar ⊆ A := Finset.sdiff_subset
        have hBinA : Bin ⊆ A := inBall_subset_of_mem hu
        have hBinBarA : BinBar ⊆ A := Finset.sdiff_subset
        have hsum_single : ∀ S : Finset ℕ, u ∈ S → (∀ w ∈ S, G.deg w = 0 → w = u) →
            ∑ w ∈ S, f w = f u := by
          intro S huS huniq
          rw [← Finset.add_sum_erase S f huS]
          have hrest : ∑ w ∈ S.erase u, f w = 0 := by
            refine Finset.sum_eq_zero fun w hw => ?_
            have ⟨hne, hwS⟩ := Finset.mem_erase.1 hw
            simp only [f]
            split_ifs with hdeg
            · exact absurd (huniq w hwS hdeg) hne
            · rfl
          omega
        have hsum_sdiff_u : ∀ S : Finset ℕ, u ∈ S → S ⊆ A → (∀ w ∈ S, G.deg w = 0 → w = u) →
            (∑ w ∈ A \ S, f w) + f u = ∑ w ∈ A, f w := by
          intro S huS hSA huniq
          have hsplit := Finset.sum_sdiff (f := f) hSA
          rw [hsum_single S huS huniq] at hsplit
          omega
        have hBout_sum : ∑ w ∈ Bout, f w = f u :=
          hsum_single Bout (mem_outBall_self hu_lt hd)
            (fun w hw hd0 => eq_of_mem_outBall_of_deg_zero hw hd0)
        have hBin_sum : ∑ w ∈ Bin, f w = f u :=
          hsum_single Bin (mem_inBall_self hu_lt hd)
            (fun w hw hd0 => eq_of_mem_inBall_of_deg_zero hw hd0)
        have hBoutBar_sum : (∑ w ∈ BoutBar, f w) + f u = ∑ w ∈ A, f w :=
          hsum_sdiff_u (outBall G A u d (io - 1)) (mem_outBall_self hu_lt hd)
            (outBall_subset_of_mem hu) (fun w hw hd0 => eq_of_mem_outBall_of_deg_zero hw hd0)
        have hBinBar_sum : (∑ w ∈ BinBar, f w) + f u = ∑ w ∈ A, f w :=
          hsum_sdiff_u (inBall G A u d (ii - 1)) (mem_inBall_self hu_lt hd)
            (inBall_subset_of_mem hu) (fun w hw hd0 => eq_of_mem_inBall_of_deg_zero hw hd0)
        have hVmid_sum : ∑ w ∈ midVertices (ch.parOut A) (ch.parIn A) u Bout Bin, f w = f u := by
          refine hsum_single _ (inter_subset_midVertices _ _ _ _ _
            (Finset.mem_inter.2 ⟨mem_outBall_self hu_lt hd, mem_inBall_self hu_lt hd⟩)) ?_
          intro w hw hd0
          rcases Finset.mem_union.1 hw with hw1 | hw2
          · exact eq_of_mem_outBall_of_deg_zero
              (tildeOutVerts_subset hnn hu hu_lt hd (ch.parOut_spt A hAne hA) hw1) hd0
          · exact eq_of_mem_inBall_of_deg_zero
              (tildeInVerts_subset hG hnn hu (ch.parIn_spt A hAne hA) hw2) hd0
        have hTildeFwd_sum : ∑ w ∈ BoutBar ∩ Bin, f w = 0 := by
          refine Finset.sum_eq_zero fun w hw => ?_
          have ⟨hwBar, hwBin⟩ := Finset.mem_inter.1 hw
          simp only [f]
          split_ifs with hd0
          · have hwu : w = u := eq_of_mem_inBall_of_deg_zero hwBin hd0
            subst hwu
            exact absurd (mem_outBall_self hu_lt hd) (Finset.mem_sdiff.1 hwBar).2
          · rfl
        have hTildeBwd_sum : ∑ w ∈ Bout ∩ BinBar, f w = 0 := by
          refine Finset.sum_eq_zero fun w hw => ?_
          have ⟨hwBout, hwBar⟩ := Finset.mem_inter.1 hw
          simp only [f]
          split_ifs with hd0
          · have hwu : w = u := eq_of_mem_outBall_of_deg_zero hwBout hd0
            subst hwu
            exact absurd (mem_inBall_self hu_lt hd) (Finset.mem_sdiff.1 hwBar).2
          · rfl
        by_cases hfwd : G.degSum Bout ≤ G.degSum Bin
        · by_cases hcase1 : (G.degSum Bout : ℝ) < (1 - eps lam) * (G.degSum A : ℝ)
          · rw [pathCoverAt_case1_fwd chs pos hd hlam hA hge2 hfwd hcase1, layeredProj_sum_proj]
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
            rw [ih BoutBar.card (hcard ▸ card_sdiff_outBall_lt hu hu_lt hd) (pos ++ [0]) BoutBar rfl
                (Finset.Subset.trans hBoutBarA hA),
              ih Bout.card (hcard ▸ card_outBall_lt_of_case1 hlam hu hcase1) (pos ++ [1]) Bout rfl
                (Finset.Subset.trans hBoutA hA),
              hBout_sum]
            exact hBoutBar_sum
          · rw [pathCoverAt_case2_fwd chs pos hd hA hge2 hfwd hcase1, layeredProj_sum_proj]
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
            have hTildeA : BoutBar ∩ Bin ⊆ A := Finset.Subset.trans Finset.inter_subset_left hBoutBarA
            rw [ih (BoutBar ∩ Bin).card (hcard ▸ card_sdiff_outBall_inter_lt hu hu_lt hd)
                (pos ++ [0]) (BoutBar ∩ Bin) rfl (Finset.Subset.trans hTildeA hA),
              midGraph, compactInduce_sum_proj,
              ih BinBar.card (hcard ▸ card_sdiff_inBall_lt hu hu_lt hd) (pos ++ [1]) BinBar rfl
                (Finset.Subset.trans hBinBarA hA),
              hTildeFwd_sum, hVmid_sum]
            omega
        · by_cases hcase1 : (G.degSum Bin : ℝ) < (1 - eps lam) * (G.degSum A : ℝ)
          · rw [pathCoverAt_case1_bwd chs pos hd hlam hA hge2 hfwd hcase1, layeredProj_sum_proj]
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
            rw [ih Bin.card (hcard ▸ card_inBall_lt_of_case1 hlam hu hcase1) (pos ++ [0]) Bin rfl
                (Finset.Subset.trans hBinA hA),
              ih BinBar.card (hcard ▸ card_sdiff_inBall_lt hu hu_lt hd) (pos ++ [1]) BinBar rfl
                (Finset.Subset.trans hBinBarA hA),
              hBin_sum]
            omega
          · rw [pathCoverAt_case2_bwd chs pos hd hA hge2 hfwd hcase1, layeredProj_sum_proj]
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
              layeredProj_sum_proj]
            have hTildeA : Bout ∩ BinBar ⊆ A := Finset.Subset.trans Finset.inter_subset_left hBoutA
            rw [ih BoutBar.card (hcard ▸ card_sdiff_outBall_lt hu hu_lt hd) (pos ++ [0]) BoutBar rfl
                (Finset.Subset.trans hBoutBarA hA),
              midGraph, compactInduce_sum_proj,
              ih (Bout ∩ BinBar).card (hcard ▸ card_inter_sdiff_inBall_lt hu hu_lt hd)
                (pos ++ [1]) (Bout ∩ BinBar) rfl (Finset.Subset.trans hTildeA hA),
              hVmid_sum, hTildeBwd_sum]
            omega

/-- Vertex-count bound for `pathCoverAt`:
`(pathCoverAt G d lam chs pos A).graph.n ≤ A.card + 4 * G.degSum A`. -/
theorem pathCoverAt_n_le {G : Graph} (hG : G.IsValid) (hnn : G.IsNonneg) {d lam : ℝ}
    (hd : 0 ≤ d) (hlam_pos : 0 < lam)
    (hlam : 10000 * (Real.logb 2 (G.n : ℝ)) ^ 4 ≤ lam)
    (chs : List ℕ → PathCoverChoices G d lam) (pos : List ℕ)
    {A : Finset ℕ} (hA : A ⊆ Finset.range G.n) :
    (pathCoverAt G d lam chs pos A).graph.n ≤ A.card + 4 * G.degSum A := by
  set P := pathCoverAt G d lam chs pos A
  have hdeg : ∑ v ∈ Finset.range P.graph.n, G.deg (P.proj v) ≤ 4 * G.degSum A := by
    have hR := lemma_4_10_le_four_at hG hnn hd hlam_pos hlam chs pos hA
    exact_mod_cast hR
  have hzero : (∑ v ∈ Finset.range P.graph.n, if G.deg (P.proj v) = 0 then 1 else 0) ≤ A.card := by
    rw [pathCoverAt_zeroDeg_count hG hnn hd hlam_pos chs pos A hA]
    calc (∑ w ∈ A, if G.deg w = 0 then 1 else 0)
        ≤ ∑ _w ∈ A, 1 := Finset.sum_le_sum fun _ _ => by split_ifs <;> omega
      _ = A.card := by simp
  have hsplit : P.graph.n ≤
      (∑ v ∈ Finset.range P.graph.n, if G.deg (P.proj v) = 0 then 1 else 0) +
        ∑ v ∈ Finset.range P.graph.n, G.deg (P.proj v) := by
    rw [← Finset.sum_add_distrib]
    calc P.graph.n = ∑ _v ∈ Finset.range P.graph.n, 1 := by simp
      _ ≤ ∑ v ∈ Finset.range P.graph.n,
            ((if G.deg (P.proj v) = 0 then 1 else 0) + G.deg (P.proj v)) :=
          Finset.sum_le_sum fun v _ => by split_ifs <;> omega
  omega

/-- Constant-choice special case of `pathCoverAt_n_le`. -/
theorem pathCover_n_le {G : Graph} (hG : G.IsValid) (hnn : G.IsNonneg) {d lam : ℝ}
    (hd : 0 ≤ d) (hlam_pos : 0 < lam)
    (hlam : 10000 * (Real.logb 2 (G.n : ℝ)) ^ 4 ≤ lam) (ch : PathCoverChoices G d lam)
    {A : Finset ℕ} (hA : A ⊆ Finset.range G.n) :
    (pathCover G d lam ch A).graph.n ≤ A.card + 4 * G.degSum A :=
  pathCoverAt_n_le hG hnn hd hlam_pos hlam (fun _ => ch) [] hA

/-- **Linear bound on the number of recursive calls** (`pathCoverCallsAt`):
`pathCoverCallsAt G d lam chs pos A ≤ 16 * (A.card + G.degSum A + 1)`. -/
theorem pathCoverCallsAt_le {G : Graph} (hG : G.IsValid) (hnn : G.IsNonneg) {d lam : ℝ}
    (hd : 0 ≤ d) (hlam_pos : 0 < lam)
    (hlam : 10000 * (Real.logb 2 (G.n : ℝ)) ^ 4 ≤ lam)
    (chs : List ℕ → PathCoverChoices G d lam) (pos : List ℕ)
    {A : Finset ℕ} (hA : A ⊆ Finset.range G.n) :
    pathCoverCallsAt G d lam chs pos A ≤ 16 * (A.card + G.degSum A + 1) := by
  have h1 := pathCoverCallsAt_le_four_mul_n_add_one hd hlam_pos chs pos hA
  have h2 := pathCoverAt_n_le hG hnn hd hlam_pos hlam chs pos hA
  omega

/-- Constant-choice special case of `pathCoverCallsAt_le`. -/
theorem pathCoverCalls_le {G : Graph} (hG : G.IsValid) (hnn : G.IsNonneg) {d lam : ℝ}
    (hd : 0 ≤ d) (hlam_pos : 0 < lam)
    (hlam : 10000 * (Real.logb 2 (G.n : ℝ)) ^ 4 ≤ lam) (ch : PathCoverChoices G d lam)
    {A : Finset ℕ} (hA : A ⊆ Finset.range G.n) :
    pathCoverCalls G d lam ch A ≤ 16 * (A.card + G.degSum A + 1) :=
  pathCoverCallsAt_le hG hnn hd hlam_pos hlam (fun _ => ch) [] hA

/-- Top-level call-count bound on `Finset.range G.n`:
`pathCoverCallsAt G d lam chs pos (Finset.range G.n) ≤ 32 * (G.n + G.m + 1)`. -/
theorem pathCoverCallsAt_range_le {G : Graph} (hG : G.IsValid) (hnn : G.IsNonneg) {d lam : ℝ}
    (hd : 0 ≤ d) (hlam : 10000 * (Real.logb 2 ((G.n : ℝ) + 2)) ^ 4 ≤ lam)
    (chs : List ℕ → PathCoverChoices G d lam) (pos : List ℕ) :
    pathCoverCallsAt G d lam chs pos (Finset.range G.n) ≤ 32 * (G.n + G.m + 1) := by
  have h10000 : (10000 : ℝ) ≤ lam := by
    have hlog2 : (1 : ℝ) ≤ Real.logb 2 ((G.n : ℝ) + 2) := by
      rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      exact Real.logb_le_logb_of_le (by norm_num) (by norm_num)
        (by linarith [Nat.cast_nonneg (α := ℝ) G.n])
    have hpow : (1 : ℝ) ≤ (Real.logb 2 ((G.n : ℝ) + 2)) ^ 4 := one_le_pow₀ hlog2
    linarith
  have hlam_n : 10000 * (Real.logb 2 (G.n : ℝ)) ^ 4 ≤ lam := by
    by_cases hn0 : G.n = 0
    · rw [hn0]; simp; linarith
    · have hn_pos : (0 : ℝ) < (G.n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
      have hlog_nn : 0 ≤ Real.logb 2 (G.n : ℝ) :=
        Real.logb_nonneg (by norm_num) (by exact_mod_cast Nat.pos_of_ne_zero hn0)
      have hlog_le : Real.logb 2 (G.n : ℝ) ≤ Real.logb 2 ((G.n : ℝ) + 2) :=
        Real.logb_le_logb_of_le (by norm_num) hn_pos (by linarith)
      have hpow : (Real.logb 2 (G.n : ℝ)) ^ 4 ≤ (Real.logb 2 ((G.n : ℝ) + 2)) ^ 4 :=
        pow_le_pow_left₀ hlog_nn hlog_le 4
      linarith
  have h := pathCoverCallsAt_le hG hnn hd (by linarith) hlam_n chs pos (Finset.Subset.refl _)
  rw [Finset.card_range, hG.degSum_range] at h
  omega

end

end NegSSSP.PathCover
