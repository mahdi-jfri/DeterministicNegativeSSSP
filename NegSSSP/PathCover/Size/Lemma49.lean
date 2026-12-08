module

public import NegSSSP.PathCover.Size.Invariants

/-!
# Lemma 4.9: Edge bound of `PathCover` in terms of induced degrees

This file proves **Lemma 4.9** (`lem:projection size`, Section 4.4 of arXiv:2511.08551v1): for
`G' = pathCover G d lam ch A`,
`|E(G')| ≤ ∑_{v ∈ V(G')} deg_{G[A]}(π(v))`.

The proof proceeds by strong induction on `|A|` over all four recursive cases of `pathCover`
(Case 1 and Case 2, forward and backward). Because the model restricts the representatives of
`H^mid` in Case 2 to `M = B^out ∩ B^in` (see `corrections/paper.md`, entry 3), an edge
`(u, w)` of `G[V(H^mid)]` with `w ∈ V(H^mid) \ B^in` appears both inside `H^mid` and as an
inter-layer edge from `H^mid` to the later layer; we charge `|E(H^mid)|` to
`∑_{v ∈ V(H^mid)} inDeg_{G[V(H^mid)]}(π(v))` and the outgoing inter-layer edges of `H^mid` to
`∑_{v ∈ V(H^mid)} outDeg_{G[A]}(π(v))`, so their sum is still bounded by
`∑_{v ∈ V(H^mid)} deg_{G[A]}(π(v))`.
-/

namespace NegSSSP.PathCover

open NegSSSP.Graph

/-! ## Helper lemmas for layered edge bounds -/

private theorem midLayer_edges_le_sum_deg {G : Graph} (hG : G.IsValid) {A Vmid M : Finset ℕ}
    (hVA : Vmid ⊆ A) (hAn : A ⊆ Finset.range G.n) {Ps : List RepProj} {i : ℕ}
    (hi : i < Ps.length) (hPi : Ps[i] = compactInduce G Vmid M) :
    Ps[i].graph.m + layerInterCount (G.induce A) Ps i ≤
      ∑ v ∈ Finset.range Ps[i].graph.n, (G.induce A).deg (Ps[i].proj v) := by
  have hm_in : Ps[i].graph.m ≤
      ∑ v ∈ Finset.range Ps[i].graph.n, (G.induce A).inDeg (Ps[i].proj v) := by
    rw [hPi, compactInduce_m_eq_sum_inDeg hG (Finset.Subset.trans hVA hAn),
      compactInduce_sum_proj]
    exact Finset.sum_le_sum fun v _ => inDeg_induce_mono G hVA v
  have hinter_out : layerInterCount (G.induce A) Ps i ≤
      ∑ v ∈ Finset.range Ps[i].graph.n, (G.induce A).outDeg (Ps[i].proj v) :=
    layerInterCount_le_sum_outDeg (G.induce A) Ps hi
  simp only [Graph.deg, Finset.sum_add_distrib]
  omega

private theorem layeredProj_two_m_le_sum_deg {G : Graph} {A S₁ : Finset ℕ} (hS₁A : S₁ ⊆ A)
    {P₁ P₂ : RepProj} (hP₁v : P₁.IsValid (G.induce A)) (hP₂v : P₂.IsValid (G.induce A))
    (hP₁proj : P₁.ProjIn S₁) (hP₁rep : ∀ v ∈ S₁, (P₁.rep v).isSome)
    (hP₁m : P₁.graph.m ≤ ∑ v ∈ Finset.range P₁.graph.n, (G.induce S₁).deg (P₁.proj v))
    (hP₂m : P₂.graph.m ≤ ∑ v ∈ Finset.range P₂.graph.n, (G.induce A).deg (P₂.proj v)) :
    (layeredProj (G.induce A) [P₁, P₂]).graph.m ≤
      ∑ v ∈ Finset.range (layeredProj (G.induce A) [P₁, P₂]).graph.n,
        (G.induce A).deg ((layeredProj (G.induce A) [P₁, P₂]).proj v) := by
  have hPs : ∀ P ∈ [P₁, P₂], P.IsValid (G.induce A) := by
    intro P hP
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl <;> assumption
  have h0_le : (∑ u' ∈ Finset.range P₁.graph.n, (G.induce S₁).deg (P₁.proj u')) +
      layerInterCount (G.induce A) [P₁, P₂] 0 ≤
      ∑ u' ∈ Finset.range P₁.graph.n, (G.induce A).deg (P₁.proj u') :=
    layerInterCount_add_deg_le hS₁A (Finset.Subset.refl _) hPs (i := 0) (by simp)
      hP₁proj (fun v hv => ⟨0, by simp, le_rfl, hP₁rep v hv⟩)
  have h1_zero : layerInterCount (G.induce A) [P₁, P₂] 1 = 0 :=
    layerInterCount_last hPs rfl
  rw [layeredProj_m_eq, layeredInterEdges_length_eq_sum, layeredProj_sum_proj]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd,
    Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, h1_zero]
  omega

private theorem layeredProj_mid_two_m_le_sum_deg {G : Graph} (hG : G.IsValid)
    {A Vmid M : Finset ℕ} (hVA : Vmid ⊆ A) (hAn : A ⊆ Finset.range G.n) {P₂ : RepProj}
    (hP₂v : P₂.IsValid (G.induce A))
    (hP₂m : P₂.graph.m ≤ ∑ v ∈ Finset.range P₂.graph.n, (G.induce A).deg (P₂.proj v)) :
    let Hmid := compactInduce G Vmid M
    (layeredProj (G.induce A) [Hmid, P₂]).graph.m ≤
      ∑ v ∈ Finset.range (layeredProj (G.induce A) [Hmid, P₂]).graph.n,
        (G.induce A).deg ((layeredProj (G.induce A) [Hmid, P₂]).proj v) := by
  intro Hmid
  have hPs : ∀ P ∈ [Hmid, P₂], P.IsValid (G.induce A) := by
    intro P hP
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl
    · exact compactInduce_valid hG hVA (Finset.Subset.trans hVA hAn)
    · exact hP₂v
  have h0_le : Hmid.graph.m + layerInterCount (G.induce A) [Hmid, P₂] 0 ≤
      ∑ u' ∈ Finset.range Hmid.graph.n, (G.induce A).deg (Hmid.proj u') :=
    midLayer_edges_le_sum_deg hG hVA hAn (Ps := [Hmid, P₂]) (i := 0) (by simp) rfl
  have h1_zero : layerInterCount (G.induce A) [Hmid, P₂] 1 = 0 :=
    layerInterCount_last hPs rfl
  rw [layeredProj_m_eq, layeredInterEdges_length_eq_sum, layeredProj_sum_proj]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd,
    Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, h1_zero]
  omega

private theorem layeredProj_three_m_le_sum_deg {G : Graph} (hG : G.IsValid)
    {A S₁ Vmid M : Finset ℕ} (hS₁A : S₁ ⊆ A) (hVA : Vmid ⊆ A) (hAn : A ⊆ Finset.range G.n)
    {P₁ P₃ : RepProj} (hP₁v : P₁.IsValid (G.induce A)) (hP₃v : P₃.IsValid (G.induce A))
    (hP₁proj : P₁.ProjIn S₁) (hP₁rep : ∀ v ∈ S₁, (P₁.rep v).isSome)
    (hP₁m : P₁.graph.m ≤ ∑ v ∈ Finset.range P₁.graph.n, (G.induce S₁).deg (P₁.proj v))
    (hP₃m : P₃.graph.m ≤ ∑ v ∈ Finset.range P₃.graph.n, (G.induce A).deg (P₃.proj v)) :
    let Hmid := compactInduce G Vmid M
    (layeredProj (G.induce A) [P₁, Hmid, P₃]).graph.m ≤
      ∑ v ∈ Finset.range (layeredProj (G.induce A) [P₁, Hmid, P₃]).graph.n,
        (G.induce A).deg ((layeredProj (G.induce A) [P₁, Hmid, P₃]).proj v) := by
  intro Hmid
  have hPs : ∀ P ∈ [P₁, Hmid, P₃], P.IsValid (G.induce A) := by
    intro P hP
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl
    · exact hP₁v
    · exact compactInduce_valid hG hVA (Finset.Subset.trans hVA hAn)
    · exact hP₃v
  have h0_le : (∑ u' ∈ Finset.range P₁.graph.n, (G.induce S₁).deg (P₁.proj u')) +
      layerInterCount (G.induce A) [P₁, Hmid, P₃] 0 ≤
      ∑ u' ∈ Finset.range P₁.graph.n, (G.induce A).deg (P₁.proj u') :=
    layerInterCount_add_deg_le hS₁A (Finset.Subset.refl _) hPs (i := 0) (by simp)
      hP₁proj (fun v hv => ⟨0, by simp, le_rfl, hP₁rep v hv⟩)
  have h1_le : Hmid.graph.m + layerInterCount (G.induce A) [P₁, Hmid, P₃] 1 ≤
      ∑ u' ∈ Finset.range Hmid.graph.n, (G.induce A).deg (Hmid.proj u') :=
    midLayer_edges_le_sum_deg hG hVA hAn (Ps := [P₁, Hmid, P₃]) (i := 1) (by simp) rfl
  have h2_zero : layerInterCount (G.induce A) [P₁, Hmid, P₃] 2 = 0 :=
    layerInterCount_last hPs rfl
  rw [layeredProj_m_eq, layeredInterEdges_length_eq_sum, layeredProj_sum_proj]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd,
    Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, h2_zero]
  omega

public section

/-- **Lemma 4.9** (`lem:projection size`, Section 4.4, per-call choices).
If `G' = pathCoverAt G d lam chs pos A`, then the number of edges of `G'` is at most
`∑_{v ∈ V(G')} deg_{G[A]}(π(v))`. -/
theorem lemma_4_9_at {G : Graph} (hG : G.IsValid) (hnn : G.IsNonneg) {d lam : ℝ}
    (hd : 0 ≤ d) (hlam : 0 < lam) (chs : List ℕ → PathCoverChoices G d lam) :
    ∀ (pos : List ℕ) (A : Finset ℕ), A ⊆ Finset.range G.n →
      (pathCoverAt G d lam chs pos A).graph.m ≤
        ∑ v ∈ Finset.range (pathCoverAt G d lam chs pos A).graph.n,
          (G.induce A).deg ((pathCoverAt G d lam chs pos A).proj v) := by
  intro pos A
  induction hcard : A.card using Nat.strong_induction_on generalizing pos A with
  | ind n ih =>
    intro hA
    by_cases h0 : A.card = 0
    · have hAe : A = ∅ := Finset.card_eq_zero.1 h0
      subst hAe
      rw [pathCoverAt_empty, compactInduce_m_eq_sum_outDeg]
      simp
    · by_cases h1 : A.card = 1
      · rw [pathCoverAt_card_one G d lam chs pos h1, compactInduce_m_eq_sum_outDeg,
          compactInduce_sum_proj]
        exact Finset.sum_le_sum fun v _ => Nat.le_add_right _ _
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
          · rw [pathCoverAt_case1_fwd chs pos hd hlam hA hge2 hfwd hcase1]
            have hinvBar := pathCoverAt_invariants hG hnn hd hlam chs (pos ++ [0]) BoutBar
              (Finset.Subset.trans hBoutBarA hA)
            have hinvOut := pathCoverAt_invariants hG hnn hd hlam chs (pos ++ [1]) Bout
              (Finset.Subset.trans hBoutA hA)
            have ih_bar := ih BoutBar.card (hcard ▸ card_sdiff_outBall_lt hu hu_lt hd)
              (pos ++ [0]) BoutBar rfl (Finset.Subset.trans hBoutBarA hA)
            have ih_out := ih Bout.card (hcard ▸ card_outBall_lt_of_case1 hlam hu hcase1)
              (pos ++ [1]) Bout rfl (Finset.Subset.trans hBoutA hA)
            exact layeredProj_two_m_le_sum_deg hBoutBarA
              (RepProj.isValid_induce_mono hinvBar.1 hBoutBarA)
              (RepProj.isValid_induce_mono hinvOut.1 hBoutA)
              hinvBar.2.1 (fun v hv => (hinvBar.2.2 v).2 hv) ih_bar
              (le_trans ih_out (Finset.sum_le_sum fun _ _ => deg_induce_mono G hBoutA _))
          · rw [pathCoverAt_case2_fwd chs pos hd hA hge2 hfwd hcase1]
            have hTildeA : BoutBar ∩ Bin ⊆ A := Finset.Subset.trans Finset.inter_subset_left hBoutBarA
            have hVmidA : midVertices (ch.parOut A) (ch.parIn A) u Bout Bin ⊆ A :=
              midVertices_subset hG hnn hu hu_lt hd (ch.parOut_spt A hAne hA) (ch.parIn_spt A hAne hA)
            have hinvTilde := pathCoverAt_invariants hG hnn hd hlam chs (pos ++ [0]) (BoutBar ∩ Bin)
              (Finset.Subset.trans hTildeA hA)
            have hinvBar := pathCoverAt_invariants hG hnn hd hlam chs (pos ++ [1]) BinBar
              (Finset.Subset.trans hBinBarA hA)
            have ih_tilde := ih (BoutBar ∩ Bin).card (hcard ▸ card_sdiff_outBall_inter_lt hu hu_lt hd)
              (pos ++ [0]) (BoutBar ∩ Bin) rfl (Finset.Subset.trans hTildeA hA)
            have ih_bar := ih BinBar.card (hcard ▸ card_sdiff_inBall_lt hu hu_lt hd)
              (pos ++ [1]) BinBar rfl (Finset.Subset.trans hBinBarA hA)
            exact layeredProj_three_m_le_sum_deg hG hTildeA hVmidA hA
              (RepProj.isValid_induce_mono hinvTilde.1 hTildeA)
              (RepProj.isValid_induce_mono hinvBar.1 hBinBarA)
              hinvTilde.2.1 (fun v hv => (hinvTilde.2.2 v).2 hv) ih_tilde
              (le_trans ih_bar (Finset.sum_le_sum fun _ _ => deg_induce_mono G hBinBarA _))
        · by_cases hcase1 : (G.degSum Bin : ℝ) < (1 - eps lam) * (G.degSum A : ℝ)
          · rw [pathCoverAt_case1_bwd chs pos hd hlam hA hge2 hfwd hcase1]
            have hinvIn := pathCoverAt_invariants hG hnn hd hlam chs (pos ++ [0]) Bin
              (Finset.Subset.trans hBinA hA)
            have hinvBar := pathCoverAt_invariants hG hnn hd hlam chs (pos ++ [1]) BinBar
              (Finset.Subset.trans hBinBarA hA)
            have ih_in := ih Bin.card (hcard ▸ card_inBall_lt_of_case1 hlam hu hcase1)
              (pos ++ [0]) Bin rfl (Finset.Subset.trans hBinA hA)
            have ih_bar := ih BinBar.card (hcard ▸ card_sdiff_inBall_lt hu hu_lt hd)
              (pos ++ [1]) BinBar rfl (Finset.Subset.trans hBinBarA hA)
            exact layeredProj_two_m_le_sum_deg hBinA
              (RepProj.isValid_induce_mono hinvIn.1 hBinA)
              (RepProj.isValid_induce_mono hinvBar.1 hBinBarA)
              hinvIn.2.1 (fun v hv => (hinvIn.2.2 v).2 hv) ih_in
              (le_trans ih_bar (Finset.sum_le_sum fun _ _ => deg_induce_mono G hBinBarA _))
          · rw [pathCoverAt_case2_bwd chs pos hd hA hge2 hfwd hcase1]
            have hTildeA : Bout ∩ BinBar ⊆ A := Finset.Subset.trans Finset.inter_subset_left hBoutA
            have hVmidA : midVertices (ch.parOut A) (ch.parIn A) u Bout Bin ⊆ A :=
              midVertices_subset hG hnn hu hu_lt hd (ch.parOut_spt A hAne hA) (ch.parIn_spt A hAne hA)
            have hinvBar := pathCoverAt_invariants hG hnn hd hlam chs (pos ++ [0]) BoutBar
              (Finset.Subset.trans hBoutBarA hA)
            have hinvTilde := pathCoverAt_invariants hG hnn hd hlam chs (pos ++ [1]) (Bout ∩ BinBar)
              (Finset.Subset.trans hTildeA hA)
            have ih_bar := ih BoutBar.card (hcard ▸ card_sdiff_outBall_lt hu hu_lt hd)
              (pos ++ [0]) BoutBar rfl (Finset.Subset.trans hBoutBarA hA)
            have ih_tilde := ih (Bout ∩ BinBar).card (hcard ▸ card_inter_sdiff_inBall_lt hu hu_lt hd)
              (pos ++ [1]) (Bout ∩ BinBar) rfl (Finset.Subset.trans hTildeA hA)
            have hInnerV : (layeredProj (G.induce A)
                [midGraph G (ch.parOut A) (ch.parIn A) u Bout Bin,
                 pathCoverAt G d lam chs (pos ++ [1]) (Bout ∩ BinBar)]).IsValid (G.induce A) := by
              refine layeredProj_valid (hG.induce A) fun P hP => ?_
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
              rcases hP with rfl | rfl
              · exact compactInduce_valid hG hVmidA (Finset.Subset.trans hVmidA hA)
              · exact RepProj.isValid_induce_mono hinvTilde.1 hTildeA
            have hInnerM := layeredProj_mid_two_m_le_sum_deg hG hVmidA hA (M := Bout ∩ Bin)
              (RepProj.isValid_induce_mono hinvTilde.1 hTildeA)
              (le_trans ih_tilde (Finset.sum_le_sum fun _ _ => deg_induce_mono G hTildeA _))
            exact layeredProj_two_m_le_sum_deg hBoutBarA
              (RepProj.isValid_induce_mono hinvBar.1 hBoutBarA) hInnerV
              hinvBar.2.1 (fun v hv => (hinvBar.2.2 v).2 hv) ih_bar hInnerM

/-- **Lemma 4.9** (`lem:projection size`, Section 4.4).
Constant-choice special case of `lemma_4_9_at`. -/
theorem lemma_4_9 {G : Graph} (hG : G.IsValid) (hnn : G.IsNonneg) {d lam : ℝ}
    (hd : 0 ≤ d) (hlam : 0 < lam) (ch : PathCoverChoices G d lam) :
    ∀ A : Finset ℕ, A ⊆ Finset.range G.n →
      (pathCover G d lam ch A).graph.m ≤
        ∑ v ∈ Finset.range (pathCover G d lam ch A).graph.n,
          (G.induce A).deg ((pathCover G d lam ch A).proj v) :=
  fun A hA => lemma_4_9_at hG hnn hd hlam (fun _ => ch) [] A hA

end

end NegSSSP.PathCover
