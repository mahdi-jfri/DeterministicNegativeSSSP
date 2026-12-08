module

public import NegSSSP.PathCover.Size.Lemma49
public import NegSSSP.PathCover.Size.Lemma410
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Work count of `PathCover` and Lemma 4.10 (time part)

This file defines the recursive edge-access work count `pathCoverWork` of the model `pathCover`
and proves the work bound corresponding to Lemma 4.10 (`lem:degsize`, time part, Section 4.4 of
arXiv:2511.08551v1).

Departure from the paper:
1. In Case 1 of the proof of Lemma 4.10 (`4_pathcover.tex:381–388`), the paper charges the full
   size `∑_{v ∈ V(G')} deg_G(π(v)) = O(deg_G(A))` to construct `Layer(H̄^out, H^out)` and applies
   the `log(1 - ε)` drop to `deg_G(B̄^out)` as well as `deg_G(B^out)`. Both steps are erroneous:
   `deg_G(B̄^out)` can be as large as `deg_G(A) - 1`, and charging the full size of `G'` in Case 1
   yields `Ω(m²)` total work on a reversed directed path `n - 1 → … → 0` with edge weights `d + 1`
   and pivot `min A` (where `B^out = {k}` has degree `≤ 2` at every step `k = 0, …, n - 5` and
   `|E(G'_k)| = n - 1 - k`).
2. Constructing `Layer` incrementally in Case 1—reusing the larger recursive cover in place,
   scanning only the smaller side (`deg_G(B^out)` in Case 1 forward, `∑_{v ∈ V(H^in)} deg_G(π(v))`
   in Case 1 backward), and paying one unit per newly added inter-layer edge—splits the work into
   `pathCoverScanWork` and `pathCoverInterWork`. The inter-layer edge count telescopes across the
   recursion to at most `|E(G')| ≤ 4 deg_G(A)`, and `pathCoverScanWork` satisfies the induction
   with exponent `a = 1`:
   `pathCoverWork G d lam ch A ≤ 13 · log₂(deg_G(A) + 2) · deg_G(A) / ε`.
3. A word-RAM implementation with a binary heap pays `O(log n)` per edge access on top of
   `pathCoverWork`, yielding `O(√λ · m log² n)` total time at `A = V` (matching lines 386 and 416
   of the paper's proof, one `log n` factor above the `O(√λ · m log n)` stated in Theorem 4.5).
   See `corrections/paper.md`, entries 1 and 6.

Main results:
* `pathCoverScanWork`, `pathCoverInterWork`, `pathCoverWork`: the recursive work count of `pathCover`.
* `pathCoverInterWork_le_m`: the total number of inter-layer edges created across all recursive
  calls is at most `|E(pathCover G d lam ch A)|`.
* `lemma_4_10_work`: `(pathCoverWork G d lam ch A : ℝ) ≤ 13 · log₂(deg_G(A) + 2) · deg_G(A) / ε`.
-/

namespace NegSSSP.PathCover

open NegSSSP.Graph

/-! ## Recursive work counts -/

@[expose] public section

/-- Scan work of `pathCoverAt G d lam chs pos A`: edge accesses of interleaved growing, scanning the
small side in Case 1, computing `T^out, T^in, H^mid` in Case 2, and recursive scan work. -/
noncomputable def pathCoverScanWorkAt (G : Graph) (d lam : ℝ)
    (chs : List ℕ → PathCoverChoices G d lam) (pos : List ℕ) (A : Finset ℕ) : ℕ :=
  open Classical in
  if A.card = 0 then
    0
  else if A.card = 1 then
    G.degSum A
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
        let wBar := if _h : BoutBar.card < A.card then
            pathCoverScanWorkAt G d lam chs (pos ++ [0]) BoutBar else 0
        let wOut := if _h : Bout.card < A.card then
            pathCoverScanWorkAt G d lam chs (pos ++ [1]) Bout else 0
        2 * G.degSum Bout + G.degSum Bout + wOut + wBar
      else
        let wTilde := if _h : (BoutBar ∩ Bin).card < A.card then
            pathCoverScanWorkAt G d lam chs (pos ++ [0]) (BoutBar ∩ Bin) else 0
        let wBar := if _h : BinBar.card < A.card then
            pathCoverScanWorkAt G d lam chs (pos ++ [1]) BinBar else 0
        G.degSum Bout + G.degSum Bin + G.degSum A + wTilde + wBar
    else
      if (G.degSum Bin : ℝ) < (1 - eps lam) * (G.degSum A : ℝ) then
        let Hin := if _h : Bin.card < A.card then
            pathCoverAt G d lam chs (pos ++ [0]) Bin else compactInduce G ∅ ∅
        let wIn := if _h : Bin.card < A.card then
            pathCoverScanWorkAt G d lam chs (pos ++ [0]) Bin else 0
        let wBar := if _h : BinBar.card < A.card then
            pathCoverScanWorkAt G d lam chs (pos ++ [1]) BinBar else 0
        2 * G.degSum Bin + (∑ v ∈ Finset.range Hin.graph.n, G.deg (Hin.proj v)) + wIn + wBar
      else
        let wBar := if _h : BoutBar.card < A.card then
            pathCoverScanWorkAt G d lam chs (pos ++ [0]) BoutBar else 0
        let wTilde := if _h : (Bout ∩ BinBar).card < A.card then
            pathCoverScanWorkAt G d lam chs (pos ++ [1]) (Bout ∩ BinBar) else 0
        G.degSum Bout + G.degSum Bin + G.degSum A + wBar + wTilde
termination_by A.card

/-- Inter-layer edge creation work of `pathCoverAt G d lam chs pos A`: the number of new
inter-layer edges added at this call plus those added in recursive calls. -/
noncomputable def pathCoverInterWorkAt (G : Graph) (d lam : ℝ)
    (chs : List ℕ → PathCoverChoices G d lam) (pos : List ℕ) (A : Finset ℕ) : ℕ :=
  open Classical in
  if A.card = 0 then
    0
  else if A.card = 1 then
    0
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
            pathCoverAt G d lam chs (pos ++ [0]) BoutBar else compactInduce G ∅ ∅
        let Hout := if _h : Bout.card < A.card then
            pathCoverAt G d lam chs (pos ++ [1]) Bout else compactInduce G ∅ ∅
        let wBar := if _h : BoutBar.card < A.card then
            pathCoverInterWorkAt G d lam chs (pos ++ [0]) BoutBar else 0
        let wOut := if _h : Bout.card < A.card then
            pathCoverInterWorkAt G d lam chs (pos ++ [1]) Bout else 0
        (layeredInterEdges (G.induce A) [HoutBar, Hout]).length + wOut + wBar
      else
        let Hmid := midGraph G (ch.parOut A) (ch.parIn A) u Bout Bin
        let HoutTilde := if _h : (BoutBar ∩ Bin).card < A.card then
            pathCoverAt G d lam chs (pos ++ [0]) (BoutBar ∩ Bin) else compactInduce G ∅ ∅
        let HinBar := if _h : BinBar.card < A.card then
            pathCoverAt G d lam chs (pos ++ [1]) BinBar else compactInduce G ∅ ∅
        let wTilde := if _h : (BoutBar ∩ Bin).card < A.card then
            pathCoverInterWorkAt G d lam chs (pos ++ [0]) (BoutBar ∩ Bin) else 0
        let wBar := if _h : BinBar.card < A.card then
            pathCoverInterWorkAt G d lam chs (pos ++ [1]) BinBar else 0
        (layeredInterEdges (G.induce A) [HoutTilde, Hmid, HinBar]).length + wTilde + wBar
    else
      if (G.degSum Bin : ℝ) < (1 - eps lam) * (G.degSum A : ℝ) then
        let Hin := if _h : Bin.card < A.card then
            pathCoverAt G d lam chs (pos ++ [0]) Bin else compactInduce G ∅ ∅
        let HinBar := if _h : BinBar.card < A.card then
            pathCoverAt G d lam chs (pos ++ [1]) BinBar else compactInduce G ∅ ∅
        let wIn := if _h : Bin.card < A.card then
            pathCoverInterWorkAt G d lam chs (pos ++ [0]) Bin else 0
        let wBar := if _h : BinBar.card < A.card then
            pathCoverInterWorkAt G d lam chs (pos ++ [1]) BinBar else 0
        (layeredInterEdges (G.induce A) [Hin, HinBar]).length + wIn + wBar
      else
        let Hmid := midGraph G (ch.parOut A) (ch.parIn A) u Bout Bin
        let HoutBar := if _h : BoutBar.card < A.card then
            pathCoverAt G d lam chs (pos ++ [0]) BoutBar else compactInduce G ∅ ∅
        let HinTilde := if _h : (Bout ∩ BinBar).card < A.card then
            pathCoverAt G d lam chs (pos ++ [1]) (Bout ∩ BinBar) else compactInduce G ∅ ∅
        let Hout := layeredProj (G.induce A) [Hmid, HinTilde]
        let wBar := if _h : BoutBar.card < A.card then
            pathCoverInterWorkAt G d lam chs (pos ++ [0]) BoutBar else 0
        let wTilde := if _h : (Bout ∩ BinBar).card < A.card then
            pathCoverInterWorkAt G d lam chs (pos ++ [1]) (Bout ∩ BinBar) else 0
        (layeredInterEdges (G.induce A) [HoutBar, Hout]).length +
          (layeredInterEdges (G.induce A) [Hmid, HinTilde]).length + wBar + wTilde
termination_by A.card

/-- Total work count of `pathCoverAt G d lam chs pos A`: scan work plus inter-layer edge creation
work. -/
noncomputable def pathCoverWorkAt (G : Graph) (d lam : ℝ)
    (chs : List ℕ → PathCoverChoices G d lam) (pos : List ℕ) (A : Finset ℕ) : ℕ :=
  pathCoverScanWorkAt G d lam chs pos A + pathCoverInterWorkAt G d lam chs pos A

/-- Scan work of `pathCover G d lam ch A` (constant-choice special case). -/
noncomputable def pathCoverScanWork (G : Graph) (d lam : ℝ) (ch : PathCoverChoices G d lam)
    (A : Finset ℕ) : ℕ :=
  pathCoverScanWorkAt G d lam (fun _ => ch) [] A

/-- Inter-layer edge creation work of `pathCover G d lam ch A` (constant-choice special case). -/
noncomputable def pathCoverInterWork (G : Graph) (d lam : ℝ) (ch : PathCoverChoices G d lam)
    (A : Finset ℕ) : ℕ :=
  pathCoverInterWorkAt G d lam (fun _ => ch) [] A

/-- Total work count of `pathCover G d lam ch A` (constant-choice special case). -/
noncomputable def pathCoverWork (G : Graph) (d lam : ℝ) (ch : PathCoverChoices G d lam)
    (A : Finset ℕ) : ℕ :=
  pathCoverWorkAt G d lam (fun _ => ch) [] A

end

/-! ## Unfolding lemmas for `pathCoverScanWorkAt` -/

public section

theorem scanWorkAt_case1_fwd {G : Graph} {d lam : ℝ} (chs : List ℕ → PathCoverChoices G d lam)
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
    pathCoverScanWorkAt G d lam chs pos A =
      2 * G.degSum Bout + G.degSum Bout +
        pathCoverScanWorkAt G d lam chs (pos ++ [1]) Bout +
        pathCoverScanWorkAt G d lam chs (pos ++ [0]) BoutBar := by
  have hu : (chs pos).pivot A ∈ A := (chs pos).pivot_mem A (Finset.card_pos.1 (by omega))
  have hu_lt : (chs pos).pivot A < G.n := Finset.mem_range.1 (hA hu)
  have h0 : A.card ≠ 0 := by omega
  have h1 : A.card ≠ 1 := by omega
  have hlt1 := card_outBall_lt_of_case1 hlam hu hcase1
  have hlt2 := card_sdiff_outBall_lt (i := iOut G A ((chs pos).pivot A) d lam - 1) hu hu_lt hd
  dsimp only
  conv_lhs => rw [pathCoverScanWorkAt]
  simp only [h0, h1, hfwd, hcase1, hlt1, hlt2, ↓reduceIte, ↓reduceDIte]

theorem scanWorkAt_case2_fwd {G : Graph} {d lam : ℝ} (chs : List ℕ → PathCoverChoices G d lam)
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
    pathCoverScanWorkAt G d lam chs pos A =
      G.degSum Bout + G.degSum Bin + G.degSum A +
        pathCoverScanWorkAt G d lam chs (pos ++ [0]) (BoutBar ∩ Bin) +
        pathCoverScanWorkAt G d lam chs (pos ++ [1]) BinBar := by
  have hu : (chs pos).pivot A ∈ A := (chs pos).pivot_mem A (Finset.card_pos.1 (by omega))
  have hu_lt : (chs pos).pivot A < G.n := Finset.mem_range.1 (hA hu)
  have h0 : A.card ≠ 0 := by omega
  have h1 : A.card ≠ 1 := by omega
  have hlt1 := card_sdiff_outBall_inter_lt (i := iOut G A ((chs pos).pivot A) d lam - 1)
    (B := inBall G A ((chs pos).pivot A) d (iIn G A ((chs pos).pivot A) d lam)) hu hu_lt hd
  have hlt2 := card_sdiff_inBall_lt (i := iIn G A ((chs pos).pivot A) d lam - 1) hu hu_lt hd
  dsimp only
  conv_lhs => rw [pathCoverScanWorkAt]
  simp only [h0, h1, hfwd, hcase2, hlt1, hlt2, ↓reduceIte, ↓reduceDIte]

theorem scanWorkAt_case1_bwd {G : Graph} {d lam : ℝ} (chs : List ℕ → PathCoverChoices G d lam)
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
    let Hin := pathCoverAt G d lam chs (pos ++ [0]) Bin
    pathCoverScanWorkAt G d lam chs pos A =
      2 * G.degSum Bin + (∑ v ∈ Finset.range Hin.graph.n, G.deg (Hin.proj v)) +
        pathCoverScanWorkAt G d lam chs (pos ++ [0]) Bin +
        pathCoverScanWorkAt G d lam chs (pos ++ [1]) BinBar := by
  have hu : (chs pos).pivot A ∈ A := (chs pos).pivot_mem A (Finset.card_pos.1 (by omega))
  have hu_lt : (chs pos).pivot A < G.n := Finset.mem_range.1 (hA hu)
  have h0 : A.card ≠ 0 := by omega
  have h1 : A.card ≠ 1 := by omega
  have hlt1 := card_inBall_lt_of_case1 hlam hu hcase1
  have hlt2 := card_sdiff_inBall_lt (i := iIn G A ((chs pos).pivot A) d lam - 1) hu hu_lt hd
  dsimp only
  conv_lhs => rw [pathCoverScanWorkAt]
  simp only [h0, h1, hbwd, hcase1, hlt1, hlt2, ↓reduceIte, ↓reduceDIte]

theorem scanWorkAt_case2_bwd {G : Graph} {d lam : ℝ} (chs : List ℕ → PathCoverChoices G d lam)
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
    pathCoverScanWorkAt G d lam chs pos A =
      G.degSum Bout + G.degSum Bin + G.degSum A +
        pathCoverScanWorkAt G d lam chs (pos ++ [0]) BoutBar +
        pathCoverScanWorkAt G d lam chs (pos ++ [1]) (Bout ∩ BinBar) := by
  have hu : (chs pos).pivot A ∈ A := (chs pos).pivot_mem A (Finset.card_pos.1 (by omega))
  have hu_lt : (chs pos).pivot A < G.n := Finset.mem_range.1 (hA hu)
  have h0 : A.card ≠ 0 := by omega
  have h1 : A.card ≠ 1 := by omega
  have hlt1 := card_sdiff_outBall_lt (i := iOut G A ((chs pos).pivot A) d lam - 1) hu hu_lt hd
  have hlt2 := card_inter_sdiff_inBall_lt (i := iIn G A ((chs pos).pivot A) d lam - 1)
    (B := outBall G A ((chs pos).pivot A) d (iOut G A ((chs pos).pivot A) d lam)) hu hu_lt hd
  dsimp only
  conv_lhs => rw [pathCoverScanWorkAt]
  simp only [h0, h1, hbwd, hcase2, hlt1, hlt2, ↓reduceIte, ↓reduceDIte]

/-! ## Bounding `pathCoverInterWorkAt` by `|E(G')|` -/

/-- The total number of inter-layer edges created across all recursive calls of `pathCoverAt` is at
most the number of edges of the returned graph `pathCoverAt G d lam chs pos A`. -/
theorem pathCoverInterWorkAt_le_m {G : Graph} {d lam : ℝ} (hd : 0 ≤ d) (hlam : 0 < lam)
    (chs : List ℕ → PathCoverChoices G d lam) :
    ∀ (pos : List ℕ) (A : Finset ℕ), A ⊆ Finset.range G.n →
      pathCoverInterWorkAt G d lam chs pos A ≤ (pathCoverAt G d lam chs pos A).graph.m := by
  intro pos A
  induction hcard : A.card using Nat.strong_induction_on generalizing pos A with
  | ind n ih =>
    intro hA
    by_cases h0 : A.card = 0
    · conv_lhs => rw [pathCoverInterWorkAt]
      simp [h0]
    · by_cases h1 : A.card = 1
      · conv_lhs => rw [pathCoverInterWorkAt]
        simp [h1]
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
        by_cases hfwd : G.degSum Bout ≤ G.degSum Bin
        · by_cases hcase1 : (G.degSum Bout : ℝ) < (1 - eps lam) * (G.degSum A : ℝ)
          · have hlt1 := card_outBall_lt_of_case1 hlam hu hcase1
            have hlt2 := card_sdiff_outBall_lt (i := io - 1) hu hu_lt hd
            have ih_bar := ih BoutBar.card (hcard ▸ hlt2) (pos ++ [0]) BoutBar rfl
              (Finset.Subset.trans hBoutBarA hA)
            have ih_out := ih Bout.card (hcard ▸ hlt1) (pos ++ [1]) Bout rfl
              (Finset.Subset.trans hBoutA hA)
            rw [pathCoverAt_case1_fwd chs pos hd hlam hA hge2 hfwd hcase1, layeredProj_m_eq]
            conv_lhs => rw [pathCoverInterWorkAt]
            dsimp only [Bout, BoutBar, Bin, BinBar, io, ii, u, ch] at hfwd hcase1 hlt1 hlt2 ih_out ih_bar
            simp only [h0, h1, hfwd, hcase1, hlt1, hlt2, ↓reduceIte, ↓reduceDIte,
              List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
            omega
          · have hlt1 := card_sdiff_outBall_inter_lt (i := io - 1) (B := Bin) hu hu_lt hd
            have hlt2 := card_sdiff_inBall_lt (i := ii - 1) hu hu_lt hd
            have ih_tilde := ih (BoutBar ∩ Bin).card (hcard ▸ hlt1) (pos ++ [0]) (BoutBar ∩ Bin) rfl
              (Finset.Subset.trans (Finset.Subset.trans Finset.inter_subset_left hBoutBarA) hA)
            have ih_bar := ih BinBar.card (hcard ▸ hlt2) (pos ++ [1]) BinBar rfl
              (Finset.Subset.trans hBinBarA hA)
            rw [pathCoverAt_case2_fwd chs pos hd hA hge2 hfwd hcase1, layeredProj_m_eq]
            conv_lhs => rw [pathCoverInterWorkAt]
            dsimp only [Bout, BoutBar, Bin, BinBar, io, ii, u, ch] at hfwd hcase1 hlt1 hlt2 ih_tilde ih_bar
            simp only [h0, h1, hfwd, hcase1, hlt1, hlt2, ↓reduceIte, ↓reduceDIte,
              List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
            omega
        · by_cases hcase1 : (G.degSum Bin : ℝ) < (1 - eps lam) * (G.degSum A : ℝ)
          · have hlt1 := card_inBall_lt_of_case1 hlam hu hcase1
            have hlt2 := card_sdiff_inBall_lt (i := ii - 1) hu hu_lt hd
            have ih_in := ih Bin.card (hcard ▸ hlt1) (pos ++ [0]) Bin rfl
              (Finset.Subset.trans hBinA hA)
            have ih_bar := ih BinBar.card (hcard ▸ hlt2) (pos ++ [1]) BinBar rfl
              (Finset.Subset.trans hBinBarA hA)
            rw [pathCoverAt_case1_bwd chs pos hd hlam hA hge2 hfwd hcase1, layeredProj_m_eq]
            conv_lhs => rw [pathCoverInterWorkAt]
            dsimp only [Bout, BoutBar, Bin, BinBar, io, ii, u, ch] at hfwd hcase1 hlt1 hlt2 ih_in ih_bar
            simp only [h0, h1, hfwd, hcase1, hlt1, hlt2, ↓reduceIte, ↓reduceDIte,
              List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
            omega
          · have hlt1 := card_sdiff_outBall_lt (i := io - 1) hu hu_lt hd
            have hlt2 := card_inter_sdiff_inBall_lt (i := ii - 1) (B := Bout) hu hu_lt hd
            have ih_bar := ih BoutBar.card (hcard ▸ hlt1) (pos ++ [0]) BoutBar rfl
              (Finset.Subset.trans hBoutBarA hA)
            have ih_tilde := ih (Bout ∩ BinBar).card (hcard ▸ hlt2) (pos ++ [1]) (Bout ∩ BinBar) rfl
              (Finset.Subset.trans (Finset.Subset.trans Finset.inter_subset_left hBoutA) hA)
            rw [pathCoverAt_case2_bwd chs pos hd hA hge2 hfwd hcase1, layeredProj_m_eq]
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
            rw [layeredProj_m_eq]
            conv_lhs => rw [pathCoverInterWorkAt]
            dsimp only [Bout, BoutBar, Bin, BinBar, io, ii, u, ch] at hfwd hcase1 hlt1 hlt2 ih_bar ih_tilde
            simp only [h0, h1, hfwd, hcase1, hlt1, hlt2, ↓reduceIte, ↓reduceDIte,
              List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
            omega

/-- Constant-choice special case of `pathCoverInterWorkAt_le_m`. -/
theorem pathCoverInterWork_le_m {G : Graph} {d lam : ℝ} (hd : 0 ≤ d) (hlam : 0 < lam)
    (ch : PathCoverChoices G d lam) :
    ∀ A : Finset ℕ, A ⊆ Finset.range G.n →
      pathCoverInterWork G d lam ch A ≤ (pathCover G d lam ch A).graph.m :=
  fun A hA => pathCoverInterWorkAt_le_m hd hlam (fun _ => ch) [] A hA

/-! ## Bounding `pathCoverScanWorkAt` -/

/-- If `deg_G(A) = 0`, then `pathCoverScanWorkAt G d lam chs pos A = 0`. -/
theorem pathCoverScanWorkAt_eq_zero_of_degSum_eq_zero {G : Graph} (hG : G.IsValid)
    (hnn : G.IsNonneg) {d lam : ℝ} (hd : 0 ≤ d) (hlam : 0 < lam)
    (chs : List ℕ → PathCoverChoices G d lam) :
    ∀ (pos : List ℕ) (A : Finset ℕ), A ⊆ Finset.range G.n → G.degSum A = 0 →
      pathCoverScanWorkAt G d lam chs pos A = 0 := by
  intro pos A
  induction hcard : A.card using Nat.strong_induction_on generalizing pos A with
  | ind n ih =>
    intro hA hdeg0
    by_cases h0 : A.card = 0
    · conv_lhs => rw [pathCoverScanWorkAt]; simp [h0]
    · by_cases h1 : A.card = 1
      · conv_lhs => rw [pathCoverScanWorkAt]; simp [h0, h1, hdeg0]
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
        have hdeg_sub : ∀ B ⊆ A, G.degSum B = 0 := fun B hB =>
          Nat.eq_zero_of_le_zero (hdeg0 ▸ degSum_mono G hB)
        by_cases hfwd : G.degSum Bout ≤ G.degSum Bin
        · by_cases hcase1 : (G.degSum Bout : ℝ) < (1 - eps lam) * (G.degSum A : ℝ)
          · rw [scanWorkAt_case1_fwd chs pos hd hlam hA hge2 hfwd hcase1,
              ih Bout.card (hcard ▸ card_outBall_lt_of_case1 hlam hu hcase1) (pos ++ [1]) Bout rfl
                (Finset.Subset.trans hBoutA hA) (hdeg_sub Bout hBoutA),
              ih BoutBar.card (hcard ▸ card_sdiff_outBall_lt hu hu_lt hd) (pos ++ [0]) BoutBar rfl
                (Finset.Subset.trans hBoutBarA hA) (hdeg_sub BoutBar hBoutBarA),
              hdeg_sub Bout hBoutA]
          · rw [scanWorkAt_case2_fwd chs pos hd hA hge2 hfwd hcase1,
              ih (BoutBar ∩ Bin).card (hcard ▸ card_sdiff_outBall_inter_lt hu hu_lt hd)
                (pos ++ [0]) (BoutBar ∩ Bin) rfl
                (Finset.Subset.trans (Finset.Subset.trans Finset.inter_subset_left hBoutBarA) hA)
                (hdeg_sub _ (Finset.Subset.trans Finset.inter_subset_left hBoutBarA)),
              ih BinBar.card (hcard ▸ card_sdiff_inBall_lt hu hu_lt hd) (pos ++ [1]) BinBar rfl
                (Finset.Subset.trans hBinBarA hA) (hdeg_sub BinBar hBinBarA),
              hdeg_sub Bout hBoutA, hdeg_sub Bin hBinA, hdeg0]
        · by_cases hcase1 : (G.degSum Bin : ℝ) < (1 - eps lam) * (G.degSum A : ℝ)
          · rw [scanWorkAt_case1_bwd chs pos hd hlam hA hge2 hfwd hcase1,
              ih Bin.card (hcard ▸ card_inBall_lt_of_case1 hlam hu hcase1) (pos ++ [0]) Bin rfl
                (Finset.Subset.trans hBinA hA) (hdeg_sub Bin hBinA),
              ih BinBar.card (hcard ▸ card_sdiff_inBall_lt hu hu_lt hd) (pos ++ [1]) BinBar rfl
                (Finset.Subset.trans hBinBarA hA) (hdeg_sub BinBar hBinBarA),
              pathCoverAt_sum_deg_eq_zero_of_degSum_eq_zero hG hnn hd hlam chs (pos ++ [0])
                (Finset.Subset.trans hBinA hA) (hdeg_sub Bin hBinA),
              hdeg_sub Bin hBinA]
          · rw [scanWorkAt_case2_bwd chs pos hd hA hge2 hfwd hcase1,
              ih BoutBar.card (hcard ▸ card_sdiff_outBall_lt hu hu_lt hd) (pos ++ [0]) BoutBar rfl
                (Finset.Subset.trans hBoutBarA hA) (hdeg_sub BoutBar hBoutBarA),
              ih (Bout ∩ BinBar).card (hcard ▸ card_inter_sdiff_inBall_lt hu hu_lt hd)
                (pos ++ [1]) (Bout ∩ BinBar) rfl
                (Finset.Subset.trans (Finset.Subset.trans Finset.inter_subset_left hBoutA) hA)
                (hdeg_sub _ (Finset.Subset.trans Finset.inter_subset_left hBoutA)),
              hdeg_sub Bout hBoutA, hdeg_sub Bin hBinA, hdeg0]

/-- If `deg_G(A) = 0`, then `pathCoverScanWork G d lam ch A = 0`. -/
theorem pathCoverScanWork_eq_zero_of_degSum_eq_zero {G : Graph} (hG : G.IsValid) (hnn : G.IsNonneg)
    {d lam : ℝ} (hd : 0 ≤ d) (hlam : 0 < lam) (ch : PathCoverChoices G d lam) :
    ∀ A : Finset ℕ, A ⊆ Finset.range G.n → G.degSum A = 0 →
      pathCoverScanWork G d lam ch A = 0 :=
  fun A hA hdeg0 => pathCoverScanWorkAt_eq_zero_of_degSum_eq_zero hG hnn hd hlam (fun _ => ch) [] A hA hdeg0

end

/-- Scan-work bound function `6 (log₂ D + 1) D / ε` (and `0` for `D = 0`). -/
@[expose] public noncomputable def scanBound (lam : ℝ) (D : ℕ) : ℝ :=
  if D = 0 then 0 else 6 * (Real.logb 2 (D : ℝ) + 1) * (D : ℝ) / eps lam

/-- Case 1 recurrence step for `scanBound` (handles both forward `3 * DB` and backward `≤ 6 * DB`). -/
private theorem scanBound_case1_step {n DA DB DBbar DPrev : ℕ} {lam : ℝ} (hn : 2 ≤ n)
    (hlam : 10000 * (Real.logb 2 (n : ℝ)) ^ 4 ≤ lam) (hDA1 : 1 ≤ DA) (hDAmax : DA ≤ 2 * n ^ 2)
    (hDB_lt : (DB : ℝ) < (1 - eps lam) * (DA : ℝ))
    (hDB_spec : (DB : ℝ) ≤ (1 + eps' n lam) * (DPrev : ℝ))
    (hsum : DBbar + DPrev = DA) :
    6 * (DB : ℝ) + scanBound lam DB + scanBound lam DBbar ≤ scanBound lam DA := by
  have hlam_pos : 0 < lam := lt_of_lt_of_le (by norm_num) (ten_thousand_le_lam hn hlam)
  have heps_pos : 0 < eps lam := eps_pos hlam_pos
  have heps_le : eps lam ≤ 1 / 100 := eps_le_one_div_hundred hn hlam
  have heps'_nn : 0 ≤ eps' n lam := eps'_nonneg n hlam_pos
  have heps'_le : eps' n lam ≤ 1 / 100 := le_trans (eps'_le_eps hn hlam) heps_le
  have hDA_ne : DA ≠ 0 := by omega
  have hDA_pos : (0 : ℝ) < (DA : ℝ) := by exact_mod_cast hDA1
  have hlogDA_nn : 0 ≤ Real.logb 2 (DA : ℝ) := Real.logb_nonneg (by norm_num) (by exact_mod_cast hDA1)
  have hBbar_le : scanBound lam DBbar ≤ 6 * (Real.logb 2 (DA : ℝ) + 1) * (DBbar : ℝ) / eps lam := by
    by_cases h0 : DBbar = 0
    · subst h0; simp [scanBound]
    · simp only [scanBound, h0, ↓reduceIte]
      have hpos : (0 : ℝ) < (DBbar : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
      have hle : (DBbar : ℝ) ≤ (DA : ℝ) := by exact_mod_cast (by omega : DBbar ≤ DA)
      have hlog_le : Real.logb 2 (DBbar : ℝ) ≤ Real.logb 2 (DA : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num) hpos hle
      have h1 : 6 * (Real.logb 2 (DBbar : ℝ) + 1) * (DBbar : ℝ) ≤
          6 * (Real.logb 2 (DA : ℝ) + 1) * (DBbar : ℝ) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) DBbar]
      exact div_le_div_of_nonneg_right h1 (le_of_lt heps_pos)
  have hB_le : 6 * (DB : ℝ) + scanBound lam DB ≤
      6 * (Real.logb 2 (DA : ℝ) + 1) * (DPrev : ℝ) / eps lam := by
    by_cases h0 : DB = 0
    · subst h0
      simp only [Nat.cast_zero, mul_zero, scanBound, ↓reduceIte, add_zero]
      positivity
    · simp only [scanBound, h0, ↓reduceIte]
      have hDB_pos : (0 : ℝ) < (DB : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
      have h1e_pos : 0 < 1 - eps lam := by linarith
      have hlogDB_le : Real.logb 2 (DB : ℝ) ≤ Real.logb 2 (DA : ℝ) + Real.logb 2 (1 - eps lam) := by
        rw [← Real.logb_mul (ne_of_gt hDA_pos) (ne_of_gt h1e_pos)]
        have hcomm : (DA : ℝ) * (1 - eps lam) = (1 - eps lam) * (DA : ℝ) := mul_comm _ _
        rw [hcomm]
        exact Real.logb_le_logb_of_le (by norm_num) hDB_pos (le_of_lt hDB_lt)
      have hlog1_ge : -(1 : ℝ) ≤ Real.logb 2 (1 - eps lam) := by
        have hhalf : (2 : ℝ)⁻¹ ≤ 1 - eps lam := by linarith
        have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) hhalf
        rwa [Real.logb_inv, Real.logb_self_eq_one (by norm_num)] at this
      have hlog1_le : Real.logb 2 (1 - eps lam) ≤ -(144 / 100 : ℝ) * eps lam :=
        logb_one_sub_le heps_pos (by linarith)
      have heps'_prod : eps' n lam * (Real.logb 2 (DA : ℝ) + 1) ≤ (81 / 200 : ℝ) * eps lam :=
        eps'_mul_logb_add_one_le hn hlam hDA1 hDAmax
      -- Key inequality: `(6 ε + 6 (log DA + 1 + log(1 - ε))) * (1 + ε') ≤ 6 (log DA + 1)`.
      have hkey : (6 * eps lam + 6 * (Real.logb 2 (DA : ℝ) + 1 + Real.logb 2 (1 - eps lam))) *
          (1 + eps' n lam) ≤ 6 * (Real.logb 2 (DA : ℝ) + 1) := by
        have h1 : (6 * eps lam + 6 * (Real.logb 2 (DA : ℝ) + 1 + Real.logb 2 (1 - eps lam))) *
            (1 + eps' n lam) =
            6 * (Real.logb 2 (DA : ℝ) + 1) +
            6 * eps lam * (1 + eps' n lam) +
            6 * (eps' n lam * (Real.logb 2 (DA : ℝ) + 1)) +
            6 * Real.logb 2 (1 - eps lam) * (1 + eps' n lam) := by ring
        rw [h1]
        have h2 : 6 * eps lam * (1 + eps' n lam) ≤ (606 / 100 : ℝ) * eps lam := by nlinarith
        have h3 : 6 * Real.logb 2 (1 - eps lam) * (1 + eps' n lam) ≤ -(864 / 100 : ℝ) * eps lam := by
          nlinarith
        linarith
      have hcoef_nn : 0 ≤ 6 * eps lam + 6 * (Real.logb 2 (DA : ℝ) + 1 + Real.logb 2 (1 - eps lam)) := by
        linarith
      have hrew_lhs : 6 * (DB : ℝ) + 6 * (Real.logb 2 (DB : ℝ) + 1) * (DB : ℝ) / eps lam =
          (6 * eps lam + 6 * (Real.logb 2 (DB : ℝ) + 1)) * (DB : ℝ) / eps lam := by
        field_simp [ne_of_gt heps_pos]
      rw [hrew_lhs]
      refine div_le_div_of_nonneg_right ?_ (le_of_lt heps_pos)
      have h1 : (6 * eps lam + 6 * (Real.logb 2 (DB : ℝ) + 1)) * (DB : ℝ) ≤
          (6 * eps lam + 6 * (Real.logb 2 (DA : ℝ) + 1 + Real.logb 2 (1 - eps lam))) * (DB : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
      have h2 : (6 * eps lam + 6 * (Real.logb 2 (DA : ℝ) + 1 + Real.logb 2 (1 - eps lam))) * (DB : ℝ) ≤
          (6 * eps lam + 6 * (Real.logb 2 (DA : ℝ) + 1 + Real.logb 2 (1 - eps lam))) *
            ((1 + eps' n lam) * (DPrev : ℝ)) :=
        mul_le_mul_of_nonneg_left hDB_spec hcoef_nn
      have h3 : (6 * eps lam + 6 * (Real.logb 2 (DA : ℝ) + 1 + Real.logb 2 (1 - eps lam))) *
            ((1 + eps' n lam) * (DPrev : ℝ)) ≤
          6 * (Real.logb 2 (DA : ℝ) + 1) * (DPrev : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_right hkey (Nat.cast_nonneg (α := ℝ) DPrev)
        linarith
      linarith
  have hsumR : (DBbar : ℝ) + (DPrev : ℝ) = (DA : ℝ) := by exact_mod_cast hsum
  conv_rhs => simp only [scanBound, hDA_ne, ↓reduceIte]
  calc 6 * (DB : ℝ) + scanBound lam DB + scanBound lam DBbar
      ≤ 6 * (Real.logb 2 (DA : ℝ) + 1) * (DPrev : ℝ) / eps lam +
        6 * (Real.logb 2 (DA : ℝ) + 1) * (DBbar : ℝ) / eps lam := add_le_add hB_le hBbar_le
    _ = 6 * (Real.logb 2 (DA : ℝ) + 1) * ((DBbar : ℝ) + (DPrev : ℝ)) / eps lam := by ring
    _ = 6 * (Real.logb 2 (DA : ℝ) + 1) * (DA : ℝ) / eps lam := by rw [hsumR]

/-- Case 2 recurrence step for `scanBound`. -/
private theorem scanBound_case2_step {n DA D₁ D₂ : ℕ} {lam : ℝ} (hn : 2 ≤ n)
    (hlam : 10000 * (Real.logb 2 (n : ℝ)) ^ 4 ≤ lam) (hDA1 : 1 ≤ DA)
    (hD₁ : (D₁ : ℝ) ≤ 2 * eps lam * (DA : ℝ)) (hD₂ : (D₂ : ℝ) ≤ 2 * eps lam * (DA : ℝ)) :
    3 * (DA : ℝ) + scanBound lam D₁ + scanBound lam D₂ ≤ scanBound lam DA := by
  have hlam_pos : 0 < lam := lt_of_lt_of_le (by norm_num) (ten_thousand_le_lam hn hlam)
  have heps_pos : 0 < eps lam := eps_pos hlam_pos
  have heps_le : eps lam ≤ 1 / 100 := eps_le_one_div_hundred hn hlam
  have hDA_ne : DA ≠ 0 := by omega
  have hlogDA_nn : 0 ≤ Real.logb 2 (DA : ℝ) := Real.logb_nonneg (by norm_num) (by exact_mod_cast hDA1)
  have hbound : ∀ (D : ℕ), (D : ℝ) ≤ 2 * eps lam * (DA : ℝ) →
      scanBound lam D ≤ 12 * (Real.logb 2 (DA : ℝ) + 1) * (DA : ℝ) := by
    intro D hD
    by_cases h0 : D = 0
    · subst h0
      simp only [scanBound, ↓reduceIte]
      positivity
    · simp only [scanBound, h0, ↓reduceIte]
      have hpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
      have hle : (D : ℝ) ≤ (DA : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) DA]
      have hlog_le : Real.logb 2 (D : ℝ) ≤ Real.logb 2 (DA : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num) hpos hle
      have h1 : 6 * (Real.logb 2 (D : ℝ) + 1) * (D : ℝ) ≤
          6 * (Real.logb 2 (DA : ℝ) + 1) * (2 * eps lam * (DA : ℝ)) := by
        have h1a : 6 * (Real.logb 2 (D : ℝ) + 1) * (D : ℝ) ≤
            6 * (Real.logb 2 (DA : ℝ) + 1) * (D : ℝ) := by
          nlinarith [Nat.cast_nonneg (α := ℝ) D]
        have h1b : 6 * (Real.logb 2 (DA : ℝ) + 1) * (D : ℝ) ≤
            6 * (Real.logb 2 (DA : ℝ) + 1) * (2 * eps lam * (DA : ℝ)) :=
          mul_le_mul_of_nonneg_left hD (by linarith)
        linarith
      rw [div_le_iff₀ heps_pos]
      linarith
  have hb1 := hbound D₁ hD₁
  have hb2 := hbound D₂ hD₂
  conv_rhs => simp only [scanBound, hDA_ne, ↓reduceIte]
  rw [le_div_iff₀ heps_pos]
  have h1 : 3 * (DA : ℝ) ≤ 3 * (Real.logb 2 (DA : ℝ) + 1) * (DA : ℝ) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) DA]
  have hsum_le : (3 * (DA : ℝ) + scanBound lam D₁ + scanBound lam D₂) ≤
      27 * (Real.logb 2 (DA : ℝ) + 1) * (DA : ℝ) := by linarith
  have h27 : 27 * (Real.logb 2 (DA : ℝ) + 1) * (DA : ℝ) * eps lam ≤
      6 * (Real.logb 2 (DA : ℝ) + 1) * (DA : ℝ) := by
    have hpos : 0 ≤ (Real.logb 2 (DA : ℝ) + 1) * (DA : ℝ) := by positivity
    nlinarith
  have hmul := mul_le_mul_of_nonneg_right hsum_le (le_of_lt heps_pos)
  linarith

public section

/-- Upper bound on `pathCoverScanWorkAt`: at most `6 (log₂(deg_G(A)) + 1) deg_G(A) / ε`
(and `0` when `deg_G(A) = 0`). -/
theorem pathCoverScanWorkAt_le {G : Graph} (hG : G.IsValid) (hnn : G.IsNonneg) {d lam : ℝ}
    (hd : 0 ≤ d) (hlam1 : 1 ≤ lam)
    (hlam : 10000 * (Real.logb 2 (G.n : ℝ)) ^ 4 ≤ lam)
    (chs : List ℕ → PathCoverChoices G d lam) :
    ∀ (pos : List ℕ) (A : Finset ℕ), A ⊆ Finset.range G.n →
      (pathCoverScanWorkAt G d lam chs pos A : ℝ) ≤ scanBound lam (G.degSum A) := by
  have hlam_pos : 0 < lam := by linarith
  have heps_pos : 0 < eps lam := eps_pos hlam_pos
  have heps_le1 : eps lam ≤ 1 := by
    unfold eps
    have h1 : (1 : ℝ) ≤ Real.sqrt lam := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hlam1
    exact div_le_one_of_le₀ h1 (le_trans (by norm_num) h1)
  intro pos A
  induction hcard : A.card using Nat.strong_induction_on generalizing pos A with
  | ind m ih =>
    intro hA
    by_cases hdeg0 : G.degSum A = 0
    · rw [pathCoverScanWorkAt_eq_zero_of_degSum_eq_zero hG hnn hd hlam_pos chs pos A hA hdeg0, hdeg0]
      simp [scanBound]
    · have hDA1 : 1 ≤ G.degSum A := Nat.pos_of_ne_zero hdeg0
      by_cases hle1 : A.card ≤ 1
      · have h01 : A.card = 0 ∨ A.card = 1 := by omega
        rcases h01 with h0 | h1
        · have hAe : A = ∅ := Finset.card_eq_zero.1 h0
          subst hAe; simp [Graph.degSum] at hdeg0
        · conv_lhs => rw [pathCoverScanWorkAt]; simp [h1]
          simp only [scanBound, hdeg0, ↓reduceIte]
          rw [le_div_iff₀ heps_pos]
          have hlog_nn : 0 ≤ Real.logb 2 (G.degSum A : ℝ) :=
            Real.logb_nonneg (by norm_num) (by exact_mod_cast hDA1)
          have hDA_nn : (0 : ℝ) ≤ (G.degSum A : ℝ) := Nat.cast_nonneg _
          have h1 : (G.degSum A : ℝ) * eps lam ≤ (G.degSum A : ℝ) := by nlinarith
          nlinarith
      · have hge2 : 2 ≤ A.card := by omega
        have hn : 2 ≤ G.n := by
          have h1 : A.card ≤ (Finset.range G.n).card := Finset.card_le_card hA
          rw [Finset.card_range] at h1; omega
        have hDAmax : G.degSum A ≤ 2 * G.n ^ 2 :=
          le_trans (hG.degSum_le_two_mul_m hA) (Nat.mul_le_mul_left 2 (m_le_n_sq hG))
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
        have heps'_nn : 0 ≤ eps' G.n lam := eps'_nonneg G.n hlam_pos
        by_cases hfwd : G.degSum Bout ≤ G.degSum Bin
        · by_cases hcase1 : (G.degSum Bout : ℝ) < (1 - eps lam) * (G.degSum A : ℝ)
          · rw [scanWorkAt_case1_fwd chs pos hd hlam_pos hA hge2 hfwd hcase1]
            push_cast
            have ih_bar := ih BoutBar.card (hcard ▸ card_sdiff_outBall_lt hu hu_lt hd)
              (pos ++ [0]) BoutBar rfl (Finset.Subset.trans hBoutBarA hA)
            have ih_out := ih Bout.card (hcard ▸ card_outBall_lt_of_case1 hlam_pos hu hcase1)
              (pos ++ [1]) Bout rfl (Finset.Subset.trans hBoutA hA)
            have hstep := scanBound_case1_step hn hlam hDA1 hDAmax hcase1
              (iOut_spec hnn A u hd heps'_nn) (degSum_sdiff_add G (outBall_subset_of_mem hu))
            have hBout_nn : (0 : ℝ) ≤ (G.degSum Bout : ℝ) := Nat.cast_nonneg _
            linarith
          · rw [scanWorkAt_case2_fwd chs pos hd hA hge2 hfwd hcase1]
            push_cast
            have hTildeA : BoutBar ∩ Bin ⊆ A := Finset.Subset.trans Finset.inter_subset_left hBoutBarA
            have ih_tilde := ih (BoutBar ∩ Bin).card (hcard ▸ card_sdiff_outBall_inter_lt hu hu_lt hd)
              (pos ++ [0]) (BoutBar ∩ Bin) rfl (Finset.Subset.trans hTildeA hA)
            have ih_bar := ih BinBar.card (hcard ▸ card_sdiff_inBall_lt hu hu_lt hd)
              (pos ++ [1]) BinBar rfl (Finset.Subset.trans hBinBarA hA)
            have hBout_ge : (1 - eps lam) * (G.degSum A : ℝ) ≤ (G.degSum Bout : ℝ) := by linarith
            have hBin_ge : (1 - eps lam) * (G.degSum A : ℝ) ≤ (G.degSum Bin : ℝ) :=
              le_trans hBout_ge (by exact_mod_cast hfwd)
            have ⟨hBBout, hBBin⟩ := lemma_4_11 hG hnn hn hd hlam hu hBout_ge hBin_ge
            have hTilde_le : (G.degSum (BoutBar ∩ Bin) : ℝ) ≤ 2 * eps lam * (G.degSum A : ℝ) :=
              le_trans (by exact_mod_cast degSum_mono G Finset.inter_subset_left) hBBout
            have hstep := scanBound_case2_step hn hlam hDA1 hTilde_le hBBin
            have hBout_leA : (G.degSum Bout : ℝ) ≤ (G.degSum A : ℝ) := by
              exact_mod_cast degSum_mono G hBoutA
            have hBin_leA : (G.degSum Bin : ℝ) ≤ (G.degSum A : ℝ) := by
              exact_mod_cast degSum_mono G hBinA
            linarith
        · by_cases hcase1 : (G.degSum Bin : ℝ) < (1 - eps lam) * (G.degSum A : ℝ)
          · rw [scanWorkAt_case1_bwd chs pos hd hlam_pos hA hge2 hfwd hcase1]
            simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
            have ih_in := ih Bin.card (hcard ▸ card_inBall_lt_of_case1 hlam_pos hu hcase1)
              (pos ++ [0]) Bin rfl (Finset.Subset.trans hBinA hA)
            have ih_bar := ih BinBar.card (hcard ▸ card_sdiff_inBall_lt hu hu_lt hd)
              (pos ++ [1]) BinBar rfl (Finset.Subset.trans hBinBarA hA)
            have hHin_le := lemma_4_10_le_four_at hG hnn hd hlam_pos hlam chs (pos ++ [0])
              (Finset.Subset.trans hBinA hA)
            have hstep := scanBound_case1_step hn hlam hDA1 hDAmax hcase1
              (iIn_spec hG hnn A u hd heps'_nn) (degSum_sdiff_add G (inBall_subset_of_mem hu))
            linarith
          · rw [scanWorkAt_case2_bwd chs pos hd hA hge2 hfwd hcase1]
            push_cast
            have hTildeA : Bout ∩ BinBar ⊆ A := Finset.Subset.trans Finset.inter_subset_left hBoutA
            have ih_bar := ih BoutBar.card (hcard ▸ card_sdiff_outBall_lt hu hu_lt hd)
              (pos ++ [0]) BoutBar rfl (Finset.Subset.trans hBoutBarA hA)
            have ih_tilde := ih (Bout ∩ BinBar).card (hcard ▸ card_inter_sdiff_inBall_lt hu hu_lt hd)
              (pos ++ [1]) (Bout ∩ BinBar) rfl (Finset.Subset.trans hTildeA hA)
            have hBin_ge : (1 - eps lam) * (G.degSum A : ℝ) ≤ (G.degSum Bin : ℝ) := by linarith
            have hBout_ge : (1 - eps lam) * (G.degSum A : ℝ) ≤ (G.degSum Bout : ℝ) :=
              le_trans hBin_ge (by exact_mod_cast (by omega : G.degSum Bin ≤ G.degSum Bout))
            have ⟨hBBout, hBBin⟩ := lemma_4_11 hG hnn hn hd hlam hu hBout_ge hBin_ge
            have hTilde_le : (G.degSum (Bout ∩ BinBar) : ℝ) ≤ 2 * eps lam * (G.degSum A : ℝ) :=
              le_trans (by exact_mod_cast degSum_mono G Finset.inter_subset_right) hBBin
            have hstep := scanBound_case2_step hn hlam hDA1 hBBout hTilde_le
            have hBout_leA : (G.degSum Bout : ℝ) ≤ (G.degSum A : ℝ) := by
              exact_mod_cast degSum_mono G hBoutA
            have hBin_leA : (G.degSum Bin : ℝ) ≤ (G.degSum A : ℝ) := by
              exact_mod_cast degSum_mono G hBinA
            linarith

/-- Constant-choice special case of `pathCoverScanWorkAt_le`. -/
theorem pathCoverScanWork_le {G : Graph} (hG : G.IsValid) (hnn : G.IsNonneg) {d lam : ℝ}
    (hd : 0 ≤ d) (hlam1 : 1 ≤ lam)
    (hlam : 10000 * (Real.logb 2 (G.n : ℝ)) ^ 4 ≤ lam) (ch : PathCoverChoices G d lam) :
    ∀ A : Finset ℕ, A ⊆ Finset.range G.n →
      (pathCoverScanWork G d lam ch A : ℝ) ≤ scanBound lam (G.degSum A) :=
  fun A hA => pathCoverScanWorkAt_le hG hnn hd hlam1 hlam (fun _ => ch) [] A hA

/-- **Lemma 4.10** (`lem:degsize`, work/time part, Section 4.4, per-call choices).
The recursive edge-access work count of `pathCoverAt G d lam chs pos A` satisfies
`pathCoverWorkAt G d lam chs pos A ≤ 13 · log₂(deg_G(A) + 2) · deg_G(A) / ε`
(exponent `a = 1`, matching the paper's bound on edge accesses; a binary-heap implementation pays
an additional `O(log n)` per heap step). -/
theorem lemma_4_10_work_at {G : Graph} (hG : G.IsValid) (hnn : G.IsNonneg) {d lam : ℝ}
    (hd : 0 ≤ d) (hlam1 : 1 ≤ lam)
    (hlam : 10000 * (Real.logb 2 (G.n : ℝ)) ^ 4 ≤ lam)
    (chs : List ℕ → PathCoverChoices G d lam) (pos : List ℕ)
    {A : Finset ℕ} (hA : A ⊆ Finset.range G.n) :
    (pathCoverWorkAt G d lam chs pos A : ℝ) ≤
      13 * Real.logb 2 ((G.degSum A : ℝ) + 2) * (G.degSum A : ℝ) / eps lam := by
  have hlam_pos : 0 < lam := by linarith
  have heps_pos : 0 < eps lam := eps_pos hlam_pos
  have heps_le1 : eps lam ≤ 1 := by
    unfold eps
    have h1 : (1 : ℝ) ≤ Real.sqrt lam := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hlam1
    exact div_le_one_of_le₀ h1 (le_trans (by norm_num) h1)
  unfold pathCoverWorkAt
  push_cast
  by_cases hdeg0 : G.degSum A = 0
  · have hscan := pathCoverScanWorkAt_eq_zero_of_degSum_eq_zero hG hnn hd hlam_pos chs pos A hA hdeg0
    have hinter_le := pathCoverInterWorkAt_le_m hd hlam_pos chs pos A hA
    have hm0 := pathCoverAt_m_eq_zero_of_degSum_eq_zero hG hnn hd hlam_pos chs pos hA hdeg0
    have hinter : pathCoverInterWorkAt G d lam chs pos A = 0 := by omega
    simp [hscan, hinter, hdeg0]
  · have hDA1 : 1 ≤ G.degSum A := Nat.pos_of_ne_zero hdeg0
    have hscan := pathCoverScanWorkAt_le hG hnn hd hlam1 hlam chs pos A hA
    simp only [scanBound, hdeg0, ↓reduceIte] at hscan
    have hinter : (pathCoverInterWorkAt G d lam chs pos A : ℝ) ≤ 4 * (G.degSum A : ℝ) := by
      have h1 : pathCoverInterWorkAt G d lam chs pos A ≤ (pathCoverAt G d lam chs pos A).graph.m :=
        pathCoverInterWorkAt_le_m hd hlam_pos chs pos A hA
      have h2 := lemma_4_9_at hG hnn hd hlam_pos chs pos A hA
      have h3 : ∑ v ∈ Finset.range (pathCoverAt G d lam chs pos A).graph.n,
          (G.induce A).deg ((pathCoverAt G d lam chs pos A).proj v) ≤
          ∑ v ∈ Finset.range (pathCoverAt G d lam chs pos A).graph.n,
          G.deg ((pathCoverAt G d lam chs pos A).proj v) :=
        Finset.sum_le_sum fun _ _ => deg_induce_le G A _
      have h4 := lemma_4_10_le_four_at hG hnn hd hlam_pos hlam chs pos hA
      have h13 : (pathCoverInterWorkAt G d lam chs pos A : ℝ) ≤
          ((∑ v ∈ Finset.range (pathCoverAt G d lam chs pos A).graph.n,
            G.deg ((pathCoverAt G d lam chs pos A).proj v) : ℕ) : ℝ) := by
        exact_mod_cast le_trans h1 (le_trans h2 h3)
      exact le_trans h13 h4
    have hD_pos : (0 : ℝ) < (G.degSum A : ℝ) := by exact_mod_cast hDA1
    have hlog_ge1 : (1 : ℝ) ≤ Real.logb 2 ((G.degSum A : ℝ) + 2) := by
      rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith)
    have hlog_mono : Real.logb 2 (G.degSum A : ℝ) ≤ Real.logb 2 ((G.degSum A : ℝ) + 2) :=
      Real.logb_le_logb_of_le (by norm_num) hD_pos (by linarith)
    have hlog_add : Real.logb 2 (G.degSum A : ℝ) + 1 ≤ 2 * Real.logb 2 ((G.degSum A : ℝ) + 2) := by
      linarith
    have hscan2 : (pathCoverScanWorkAt G d lam chs pos A : ℝ) ≤
        12 * Real.logb 2 ((G.degSum A : ℝ) + 2) * (G.degSum A : ℝ) / eps lam := by
      have hnum : 6 * (Real.logb 2 (G.degSum A : ℝ) + 1) * (G.degSum A : ℝ) ≤
          12 * Real.logb 2 ((G.degSum A : ℝ) + 2) * (G.degSum A : ℝ) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) (G.degSum A)]
      exact le_trans hscan (div_le_div_of_nonneg_right hnum (le_of_lt heps_pos))
    have hinter2 : (pathCoverInterWorkAt G d lam chs pos A : ℝ) ≤
        1 * Real.logb 2 ((G.degSum A : ℝ) + 2) * (G.degSum A : ℝ) / eps lam := by
      by_cases hn2 : 2 ≤ G.n
      · have heps100 : eps lam ≤ 1 / 100 := eps_le_one_div_hundred hn2 hlam
        rw [le_div_iff₀ heps_pos]
        have h1 : 4 * (G.degSum A : ℝ) * eps lam ≤ (G.degSum A : ℝ) := by nlinarith
        have h2 : (G.degSum A : ℝ) ≤ 1 * Real.logb 2 ((G.degSum A : ℝ) + 2) * (G.degSum A : ℝ) := by
          nlinarith [Nat.cast_nonneg (α := ℝ) (G.degSum A)]
        have h3 : (pathCoverInterWorkAt G d lam chs pos A : ℝ) * eps lam ≤
            4 * (G.degSum A : ℝ) * eps lam :=
          mul_le_mul_of_nonneg_right hinter (le_of_lt heps_pos)
        linarith
      · have hcard : A.card ≤ 1 := by
          have h1 : A.card ≤ (Finset.range G.n).card := Finset.card_le_card hA
          rw [Finset.card_range] at h1; omega
        have hinter0 : pathCoverInterWorkAt G d lam chs pos A = 0 := by
          conv_lhs => rw [pathCoverInterWorkAt]
          have h01 : A.card = 0 ∨ A.card = 1 := by omega
          rcases h01 with h0 | h1
          · simp [h0]
          · simp [h1]
        rw [hinter0, Nat.cast_zero]
        positivity
    calc (pathCoverScanWorkAt G d lam chs pos A : ℝ) + (pathCoverInterWorkAt G d lam chs pos A : ℝ)
        ≤ 12 * Real.logb 2 ((G.degSum A : ℝ) + 2) * (G.degSum A : ℝ) / eps lam +
          1 * Real.logb 2 ((G.degSum A : ℝ) + 2) * (G.degSum A : ℝ) / eps lam :=
          add_le_add hscan2 hinter2
      _ = 13 * Real.logb 2 ((G.degSum A : ℝ) + 2) * (G.degSum A : ℝ) / eps lam := by ring

/-- **Lemma 4.10** (`lem:degsize`, work/time part, Section 4.4).
Constant-choice special case of `lemma_4_10_work_at`. -/
theorem lemma_4_10_work {G : Graph} (hG : G.IsValid) (hnn : G.IsNonneg) {d lam : ℝ}
    (hd : 0 ≤ d) (hlam1 : 1 ≤ lam)
    (hlam : 10000 * (Real.logb 2 (G.n : ℝ)) ^ 4 ≤ lam) (ch : PathCoverChoices G d lam)
    {A : Finset ℕ} (hA : A ⊆ Finset.range G.n) :
    (pathCoverWork G d lam ch A : ℝ) ≤
      13 * Real.logb 2 ((G.degSum A : ℝ) + 2) * (G.degSum A : ℝ) / eps lam :=
  lemma_4_10_work_at hG hnn hd hlam1 hlam (fun _ => ch) [] hA

end

end NegSSSP.PathCover
