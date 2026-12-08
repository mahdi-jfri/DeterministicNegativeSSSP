module

public import NegSSSP.PathCover.Size.Basic

/-!
# Structural invariants and degenerate cases of `pathCover`

This file proves the structural invariants of `pathCover` used throughout Section 4.4:

* `pathCover_invariants`: for every valid nonnegative graph `G`, `0 ≤ d`, `0 < lam`, and
  `A ⊆ Finset.range G.n`, the output `P = pathCover G d lam ch A` satisfies `P.IsValid (G.induce A)`,
  `P.ProjIn A`, and `∀ v, (P.rep v).isSome ↔ v ∈ A`.
* `pathCover_m_eq_zero_of_degSum_eq_zero`, `pathCover_sum_deg_eq_zero_of_degSum_eq_zero`, and
  `pathCover_sum_deg_eq_of_degSum_le_one`: degenerate cases `deg_G(A) = 0` and `deg_G(A) ≤ 1`.
-/

namespace NegSSSP.PathCover

open NegSSSP.Graph

public section

/-- Basic structural invariants of `pathCoverAt G d lam chs pos A`:
1. `P.IsValid (G.induce A)`,
2. `P.ProjIn A`,
3. `∀ v, (P.rep v).isSome ↔ v ∈ A`. -/
theorem pathCoverAt_invariants {G : Graph} (hG : G.IsValid) (hnn : G.IsNonneg) {d lam : ℝ}
    (hd : 0 ≤ d) (hlam : 0 < lam) (chs : List ℕ → PathCoverChoices G d lam) :
    ∀ (pos : List ℕ) (A : Finset ℕ), A ⊆ Finset.range G.n →
      let P := pathCoverAt G d lam chs pos A
      P.IsValid (G.induce A) ∧ P.ProjIn A ∧ (∀ v, (P.rep v).isSome ↔ v ∈ A) := by
  intro pos A
  induction hcard : A.card using Nat.strong_induction_on generalizing pos A with
  | ind n ih =>
    intro hA
    by_cases h0 : A.card = 0
    · have hAe : A = ∅ := Finset.card_eq_zero.1 h0
      subst hAe
      rw [pathCoverAt_empty]
      refine ⟨compactInduce_valid hG (Finset.Subset.refl _) hA, compactInduce_projIn G ∅ ∅, ?_⟩
      intro v; simp [compactInduce]
    · by_cases h1 : A.card = 1
      · rw [pathCoverAt_card_one G d lam chs pos h1]
        refine ⟨compactInduce_valid hG (Finset.Subset.refl _) hA, compactInduce_projIn G A A, ?_⟩
        intro v
        by_cases hv : v ∈ A
        · rw [compactInduce_rep_of_mem G hv hv]; simp [hv]
        · rw [compactInduce_rep_eq_none G (by simp [hv])]; simp [hv]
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
        have hBout_mono : outBall G A u d (io - 1) ⊆ Bout := outBall_mono hd (Nat.sub_le io 1)
        have hBin_mono : inBall G A u d (ii - 1) ⊆ Bin := inBall_mono hd (Nat.sub_le ii 1)
        have hBout_union : ∀ v ∈ A, v ∈ BoutBar ∨ v ∈ Bout := fun v hv => by
          by_cases h : v ∈ outBall G A u d (io - 1)
          · exact Or.inr (hBout_mono h)
          · exact Or.inl (Finset.mem_sdiff.2 ⟨hv, h⟩)
        have hBin_union : ∀ v ∈ A, v ∈ Bin ∨ v ∈ BinBar := fun v hv => by
          by_cases h : v ∈ inBall G A u d (ii - 1)
          · exact Or.inl (hBin_mono h)
          · exact Or.inr (Finset.mem_sdiff.2 ⟨hv, h⟩)
        by_cases hfwd : G.degSum Bout ≤ G.degSum Bin
        · by_cases hcase1 : (G.degSum Bout : ℝ) < (1 - eps lam) * (G.degSum A : ℝ)
          · rw [pathCoverAt_case1_fwd chs pos hd hlam hA hge2 hfwd hcase1]
            have ih_bar := ih BoutBar.card (hcard ▸ card_sdiff_outBall_lt hu hu_lt hd)
              (pos ++ [0]) BoutBar rfl (Finset.Subset.trans hBoutBarA hA)
            have ih_out := ih Bout.card (hcard ▸ card_outBall_lt_of_case1 hlam hu hcase1)
              (pos ++ [1]) Bout rfl (Finset.Subset.trans hBoutA hA)
            have hPs : ∀ P ∈ [pathCoverAt G d lam chs (pos ++ [0]) BoutBar,
                pathCoverAt G d lam chs (pos ++ [1]) Bout], P.IsValid (G.induce A) := by
              intro P hP
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
              rcases hP with rfl | rfl
              · exact RepProj.isValid_induce_mono ih_bar.1 hBoutBarA
              · exact RepProj.isValid_induce_mono ih_out.1 hBoutA
            have hProj : ∀ P ∈ [pathCoverAt G d lam chs (pos ++ [0]) BoutBar,
                pathCoverAt G d lam chs (pos ++ [1]) Bout], P.ProjIn A := by
              intro P hP
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
              rcases hP with rfl | rfl
              · exact fun x hx => hBoutBarA (ih_bar.2.1 x hx)
              · exact fun x hx => hBoutA (ih_out.2.1 x hx)
            refine ⟨layeredProj_valid (hG.induce A) hPs, layeredProj_projIn hProj, ?_⟩
            intro v
            change (layeredRep [pathCoverAt G d lam chs (pos ++ [0]) BoutBar,
              pathCoverAt G d lam chs (pos ++ [1]) Bout] v).isSome ↔ v ∈ A
            rw [layeredRep_isSome_iff]
            simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
              ih_bar.2.2, ih_out.2.2]
            exact ⟨fun h => h.elim (fun h1 => hBoutBarA h1) (fun h2 => hBoutA h2), hBout_union v⟩
          · rw [pathCoverAt_case2_fwd chs pos hd hA hge2 hfwd hcase1]
            have ih_tilde := ih (BoutBar ∩ Bin).card
              (hcard ▸ card_sdiff_outBall_inter_lt hu hu_lt hd)
              (pos ++ [0]) (BoutBar ∩ Bin) rfl
              (Finset.Subset.trans (Finset.Subset.trans Finset.inter_subset_left hBoutBarA) hA)
            have ih_bar := ih BinBar.card (hcard ▸ card_sdiff_inBall_lt hu hu_lt hd)
              (pos ++ [1]) BinBar rfl (Finset.Subset.trans hBinBarA hA)
            set Vmid := midVertices (ch.parOut A) (ch.parIn A) u Bout Bin
            set M := Bout ∩ Bin
            have hVmidA : Vmid ⊆ A :=
              midVertices_subset hG hnn hu hu_lt hd (ch.parOut_spt A hAne hA) (ch.parIn_spt A hAne hA)
            have hMVmid : M ⊆ Vmid := inter_subset_midVertices (ch.parOut A) (ch.parIn A) u Bout Bin
            have hMidValid : (midGraph G (ch.parOut A) (ch.parIn A) u Bout Bin).IsValid (G.induce A) :=
              compactInduce_valid hG hVmidA (Finset.Subset.trans hVmidA hA)
            have hMidProj : (midGraph G (ch.parOut A) (ch.parIn A) u Bout Bin).ProjIn A :=
              fun x hx => hVmidA (compactInduce_projIn G Vmid M x hx)
            have hMidRep : ∀ v, ((midGraph G (ch.parOut A) (ch.parIn A) u Bout Bin).rep v).isSome ↔ v ∈ M := by
              intro v
              by_cases hv : v ∈ M
              · rw [midGraph, compactInduce_rep_of_mem G hv (hMVmid hv)]; simp [hv]
              · have hnot : ¬ (v ∈ M ∧ v ∈ Vmid) := fun h => hv h.1
                rw [midGraph, compactInduce_rep_eq_none G hnot]; simp [hv]
            have hPs : ∀ P ∈ [pathCoverAt G d lam chs (pos ++ [0]) (BoutBar ∩ Bin),
                midGraph G (ch.parOut A) (ch.parIn A) u Bout Bin,
                pathCoverAt G d lam chs (pos ++ [1]) BinBar], P.IsValid (G.induce A) := by
              intro P hP
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
              rcases hP with rfl | rfl | rfl
              · exact RepProj.isValid_induce_mono ih_tilde.1 (Finset.Subset.trans Finset.inter_subset_left hBoutBarA)
              · exact hMidValid
              · exact RepProj.isValid_induce_mono ih_bar.1 hBinBarA
            have hProj : ∀ P ∈ [pathCoverAt G d lam chs (pos ++ [0]) (BoutBar ∩ Bin),
                midGraph G (ch.parOut A) (ch.parIn A) u Bout Bin,
                pathCoverAt G d lam chs (pos ++ [1]) BinBar], P.ProjIn A := by
              intro P hP
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
              rcases hP with rfl | rfl | rfl
              · exact fun x hx => hBoutBarA (Finset.inter_subset_left (ih_tilde.2.1 x hx))
              · exact hMidProj
              · exact fun x hx => hBinBarA (ih_bar.2.1 x hx)
            refine ⟨layeredProj_valid (hG.induce A) hPs, layeredProj_projIn hProj, ?_⟩
            intro v
            change (layeredRep [pathCoverAt G d lam chs (pos ++ [0]) (BoutBar ∩ Bin),
              midGraph G (ch.parOut A) (ch.parIn A) u Bout Bin,
              pathCoverAt G d lam chs (pos ++ [1]) BinBar] v).isSome ↔ v ∈ A
            rw [layeredRep_isSome_iff]
            simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
              ih_tilde.2.2, hMidRep, ih_bar.2.2]
            constructor
            · rintro (h1 | h2 | h3)
              · exact hBoutBarA (Finset.inter_subset_left h1)
              · exact hBoutA (Finset.inter_subset_left h2)
              · exact hBinBarA h3
            · intro hvA
              rcases hBin_union v hvA with hvBin | hvBinBar
              · rcases hBout_union v hvA with hvBoutBar | hvBout
                · exact Or.inl (Finset.mem_inter.2 ⟨hvBoutBar, hvBin⟩)
                · exact Or.inr (Or.inl (Finset.mem_inter.2 ⟨hvBout, hvBin⟩))
              · exact Or.inr (Or.inr hvBinBar)
        · by_cases hcase1 : (G.degSum Bin : ℝ) < (1 - eps lam) * (G.degSum A : ℝ)
          · rw [pathCoverAt_case1_bwd chs pos hd hlam hA hge2 hfwd hcase1]
            have ih_in := ih Bin.card (hcard ▸ card_inBall_lt_of_case1 hlam hu hcase1)
              (pos ++ [0]) Bin rfl (Finset.Subset.trans hBinA hA)
            have ih_bar := ih BinBar.card (hcard ▸ card_sdiff_inBall_lt hu hu_lt hd)
              (pos ++ [1]) BinBar rfl (Finset.Subset.trans hBinBarA hA)
            have hPs : ∀ P ∈ [pathCoverAt G d lam chs (pos ++ [0]) Bin,
                pathCoverAt G d lam chs (pos ++ [1]) BinBar], P.IsValid (G.induce A) := by
              intro P hP
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
              rcases hP with rfl | rfl
              · exact RepProj.isValid_induce_mono ih_in.1 hBinA
              · exact RepProj.isValid_induce_mono ih_bar.1 hBinBarA
            have hProj : ∀ P ∈ [pathCoverAt G d lam chs (pos ++ [0]) Bin,
                pathCoverAt G d lam chs (pos ++ [1]) BinBar], P.ProjIn A := by
              intro P hP
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
              rcases hP with rfl | rfl
              · exact fun x hx => hBinA (ih_in.2.1 x hx)
              · exact fun x hx => hBinBarA (ih_bar.2.1 x hx)
            refine ⟨layeredProj_valid (hG.induce A) hPs, layeredProj_projIn hProj, ?_⟩
            intro v
            change (layeredRep [pathCoverAt G d lam chs (pos ++ [0]) Bin,
              pathCoverAt G d lam chs (pos ++ [1]) BinBar] v).isSome ↔ v ∈ A
            rw [layeredRep_isSome_iff]
            simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
              ih_in.2.2, ih_bar.2.2]
            exact ⟨fun h => h.elim (fun h1 => hBinA h1) (fun h2 => hBinBarA h2), hBin_union v⟩
          · rw [pathCoverAt_case2_bwd chs pos hd hA hge2 hfwd hcase1]
            have ih_bar := ih BoutBar.card (hcard ▸ card_sdiff_outBall_lt hu hu_lt hd)
              (pos ++ [0]) BoutBar rfl (Finset.Subset.trans hBoutBarA hA)
            have ih_tilde := ih (Bout ∩ BinBar).card
              (hcard ▸ card_inter_sdiff_inBall_lt hu hu_lt hd)
              (pos ++ [1]) (Bout ∩ BinBar) rfl
              (Finset.Subset.trans (Finset.Subset.trans Finset.inter_subset_left hBoutA) hA)
            set Vmid := midVertices (ch.parOut A) (ch.parIn A) u Bout Bin
            set M := Bout ∩ Bin
            have hVmidA : Vmid ⊆ A :=
              midVertices_subset hG hnn hu hu_lt hd (ch.parOut_spt A hAne hA) (ch.parIn_spt A hAne hA)
            have hMVmid : M ⊆ Vmid := inter_subset_midVertices (ch.parOut A) (ch.parIn A) u Bout Bin
            have hMidValid : (midGraph G (ch.parOut A) (ch.parIn A) u Bout Bin).IsValid (G.induce A) :=
              compactInduce_valid hG hVmidA (Finset.Subset.trans hVmidA hA)
            have hMidProj : (midGraph G (ch.parOut A) (ch.parIn A) u Bout Bin).ProjIn A :=
              fun x hx => hVmidA (compactInduce_projIn G Vmid M x hx)
            have hMidRep : ∀ v, ((midGraph G (ch.parOut A) (ch.parIn A) u Bout Bin).rep v).isSome ↔ v ∈ M := by
              intro v
              by_cases hv : v ∈ M
              · rw [midGraph, compactInduce_rep_of_mem G hv (hMVmid hv)]; simp [hv]
              · have hnot : ¬ (v ∈ M ∧ v ∈ Vmid) := fun h => hv h.1
                rw [midGraph, compactInduce_rep_eq_none G hnot]; simp [hv]
            set Hout := layeredProj (G.induce A)
              [midGraph G (ch.parOut A) (ch.parIn A) u Bout Bin,
               pathCoverAt G d lam chs (pos ++ [1]) (Bout ∩ BinBar)]
            have hInnerPs : ∀ P ∈ [midGraph G (ch.parOut A) (ch.parIn A) u Bout Bin,
                pathCoverAt G d lam chs (pos ++ [1]) (Bout ∩ BinBar)], P.IsValid (G.induce A) := by
              intro P hP
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
              rcases hP with rfl | rfl
              · exact hMidValid
              · exact RepProj.isValid_induce_mono ih_tilde.1 (Finset.Subset.trans Finset.inter_subset_left hBoutA)
            have hInnerProj : ∀ P ∈ [midGraph G (ch.parOut A) (ch.parIn A) u Bout Bin,
                pathCoverAt G d lam chs (pos ++ [1]) (Bout ∩ BinBar)], P.ProjIn A := by
              intro P hP
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
              rcases hP with rfl | rfl
              · exact hMidProj
              · exact fun x hx => hBoutA (Finset.inter_subset_left (ih_tilde.2.1 x hx))
            have hInnerValid : Hout.IsValid (G.induce A) := layeredProj_valid (hG.induce A) hInnerPs
            have hInnerProjA : Hout.ProjIn A := layeredProj_projIn hInnerProj
            have hInnerRep : ∀ v, (Hout.rep v).isSome ↔ v ∈ Bout := by
              intro v
              change (layeredRep [midGraph G (ch.parOut A) (ch.parIn A) u Bout Bin,
                pathCoverAt G d lam chs (pos ++ [1]) (Bout ∩ BinBar)] v).isSome ↔ v ∈ Bout
              rw [layeredRep_isSome_iff]
              simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
                hMidRep, ih_tilde.2.2]
              constructor
              · rintro (h1 | h2)
                · exact Finset.inter_subset_left h1
                · exact Finset.inter_subset_left h2
              · intro hvB
                rcases hBin_union v (hBoutA hvB) with hvBin | hvBinBar
                · exact Or.inl (Finset.mem_inter.2 ⟨hvB, hvBin⟩)
                · exact Or.inr (Finset.mem_inter.2 ⟨hvB, hvBinBar⟩)
            have hOuterPs : ∀ P ∈ [pathCoverAt G d lam chs (pos ++ [0]) BoutBar, Hout],
                P.IsValid (G.induce A) := by
              intro P hP
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
              rcases hP with rfl | rfl
              · exact RepProj.isValid_induce_mono ih_bar.1 hBoutBarA
              · exact hInnerValid
            have hOuterProj : ∀ P ∈ [pathCoverAt G d lam chs (pos ++ [0]) BoutBar, Hout],
                P.ProjIn A := by
              intro P hP
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
              rcases hP with rfl | rfl
              · exact fun x hx => hBoutBarA (ih_bar.2.1 x hx)
              · exact hInnerProjA
            refine ⟨layeredProj_valid (hG.induce A) hOuterPs, layeredProj_projIn hOuterProj, ?_⟩
            intro v
            change (layeredRep [pathCoverAt G d lam chs (pos ++ [0]) BoutBar, Hout] v).isSome ↔ v ∈ A
            rw [layeredRep_isSome_iff]
            simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
              ih_bar.2.2, hInnerRep]
            exact ⟨fun h => h.elim (fun h1 => hBoutBarA h1) (fun h2 => hBoutA h2), hBout_union v⟩

/-- Basic structural invariants of `pathCover G d lam ch A` (constant-choice special case of
`pathCoverAt_invariants`). -/
theorem pathCover_invariants {G : Graph} (hG : G.IsValid) (hnn : G.IsNonneg) {d lam : ℝ}
    (hd : 0 ≤ d) (hlam : 0 < lam) (ch : PathCoverChoices G d lam) :
    ∀ A : Finset ℕ, A ⊆ Finset.range G.n →
      let P := pathCover G d lam ch A
      P.IsValid (G.induce A) ∧ P.ProjIn A ∧ (∀ v, (P.rep v).isSome ↔ v ∈ A) :=
  fun A hA => pathCoverAt_invariants hG hnn hd hlam (fun _ => ch) [] A hA

/-! ## Degenerate cases (`deg_G(A) = 0` and `deg_G(A) ≤ 1`) -/

/-- If `deg_G(A) = 0`, then `pathCoverAt G d lam chs pos A` has `0` edges. -/
theorem pathCoverAt_m_eq_zero_of_degSum_eq_zero {G : Graph} (hG : G.IsValid) (hnn : G.IsNonneg)
    {d lam : ℝ} (hd : 0 ≤ d) (hlam : 0 < lam) (chs : List ℕ → PathCoverChoices G d lam)
    (pos : List ℕ) {A : Finset ℕ} (hA : A ⊆ Finset.range G.n) (hdeg : G.degSum A = 0) :
    (pathCoverAt G d lam chs pos A).graph.m = 0 := by
  have hinv := pathCoverAt_invariants hG hnn hd hlam chs pos A hA
  have hm0 : (G.induce A).m = 0 := by
    have h1 := hG.two_mul_m_induce_le_degSum hA
    omega
  unfold Graph.m
  rw [List.length_eq_zero_iff, List.eq_nil_iff_forall_not_mem]
  intro e he
  have hadj := (hinv.1.2.1.2 e he).1
  obtain ⟨c, hc⟩ := hadj
  have hpos : 0 < (G.induce A).m := List.length_pos_of_mem hc
  omega

/-- If `deg_G(A) = 0`, then `pathCover G d lam ch A` has `0` edges. -/
theorem pathCover_m_eq_zero_of_degSum_eq_zero {G : Graph} (hG : G.IsValid) (hnn : G.IsNonneg)
    {d lam : ℝ} (hd : 0 ≤ d) (hlam : 0 < lam) (ch : PathCoverChoices G d lam)
    {A : Finset ℕ} (hA : A ⊆ Finset.range G.n) (hdeg : G.degSum A = 0) :
    (pathCover G d lam ch A).graph.m = 0 :=
  pathCoverAt_m_eq_zero_of_degSum_eq_zero hG hnn hd hlam (fun _ => ch) [] hA hdeg

/-- If `deg_G(A) = 0`, then `∑ v < P.n, G.deg (P.proj v) = 0` for `pathCoverAt`. -/
theorem pathCoverAt_sum_deg_eq_zero_of_degSum_eq_zero {G : Graph} (hG : G.IsValid)
    (hnn : G.IsNonneg) {d lam : ℝ} (hd : 0 ≤ d) (hlam : 0 < lam)
    (chs : List ℕ → PathCoverChoices G d lam) (pos : List ℕ) {A : Finset ℕ}
    (hA : A ⊆ Finset.range G.n) (hdeg : G.degSum A = 0) :
    ∑ v ∈ Finset.range (pathCoverAt G d lam chs pos A).graph.n,
      G.deg ((pathCoverAt G d lam chs pos A).proj v) = 0 := by
  have hinv := pathCoverAt_invariants hG hnn hd hlam chs pos A hA
  refine Finset.sum_eq_zero fun v hv => ?_
  have hmem : (pathCoverAt G d lam chs pos A).proj v ∈ A := hinv.2.1 v (Finset.mem_range.1 hv)
  have hle : G.deg ((pathCoverAt G d lam chs pos A).proj v) ≤ G.degSum A :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
  omega

/-- If `deg_G(A) = 0`, then `∑ v < P.n, G.deg (P.proj v) = 0`. -/
theorem pathCover_sum_deg_eq_zero_of_degSum_eq_zero {G : Graph} (hG : G.IsValid) (hnn : G.IsNonneg)
    {d lam : ℝ} (hd : 0 ≤ d) (hlam : 0 < lam) (ch : PathCoverChoices G d lam)
    {A : Finset ℕ} (hA : A ⊆ Finset.range G.n) (hdeg : G.degSum A = 0) :
    ∑ v ∈ Finset.range (pathCover G d lam ch A).graph.n,
      G.deg ((pathCover G d lam ch A).proj v) = 0 :=
  pathCoverAt_sum_deg_eq_zero_of_degSum_eq_zero hG hnn hd hlam (fun _ => ch) [] hA hdeg

/-- If `(G.induce A).m = 0` (which holds whenever `G.degSum A ≤ 1`), then `outBall G A u d i = {u}`
and `inBall G A u d i = {u}` for every `u ∈ A`. -/
private theorem balls_eq_singleton_of_m_induce_zero {G : Graph} {A : Finset ℕ} {u : ℕ} {d : ℝ}
    {i : ℕ} (hu_lt : u < G.n) (hd : 0 ≤ d) (hm0 : (G.induce A).m = 0) :
    outBall G A u d i = {u} ∧ inBall G A u d i = {u} := by
  have hno_adj : ∀ a b, ¬ (G.induce A).Adj a b := by
    intro a b ⟨c, hc⟩
    have hpos : 0 < (G.induce A).m := List.length_pos_of_mem hc
    omega
  constructor
  · ext v
    simp only [Finset.mem_singleton]
    constructor
    · intro hv
      rw [outBall, mem_ballOut_iff] at hv
      obtain ⟨p, hp⟩ := dist_lt_top_iff.1 (lt_of_le_of_lt hv.2 (EReal.coe_lt_top _))
      cases p with
      | nil => exact absurd rfl hp.1.1
      | cons a rest =>
        cases rest with
        | nil =>
          have h1 : a = u := Option.some.inj hp.2.1
          have h2 : a = v := Option.some.inj hp.2.2
          omega
        | cons b rest =>
          exact absurd (isPath_cons_cons.1 hp.1).2.1 (hno_adj a b)
    · rintro rfl; exact mem_outBall_self hu_lt hd
  · ext v
    simp only [Finset.mem_singleton]
    constructor
    · intro hv
      rw [inBall, mem_ballIn_iff] at hv
      obtain ⟨p, hp⟩ := dist_lt_top_iff.1 (lt_of_le_of_lt hv.2 (EReal.coe_lt_top _))
      cases p with
      | nil => exact absurd rfl hp.1.1
      | cons a rest =>
        cases rest with
        | nil =>
          have h1 : a = v := Option.some.inj hp.2.1
          have h2 : a = u := Option.some.inj hp.2.2
          omega
        | cons b rest =>
          exact absurd (isPath_cons_cons.1 hp.1).2.1 (hno_adj a b)
    · rintro rfl; exact mem_inBall_self hu_lt hd

/-- If `G.degSum A ≤ 1`, then every vertex of `A` appears exactly once in
`pathCoverAt G d lam chs pos A`, so `∑ v < P.n, G.deg (P.proj v) = G.degSum A`. -/
theorem pathCoverAt_sum_deg_eq_of_degSum_le_one {G : Graph} (hG : G.IsValid)
    {d lam : ℝ} (hd : 0 ≤ d) (hlam : 0 < lam) (chs : List ℕ → PathCoverChoices G d lam) :
    ∀ (pos : List ℕ) (A : Finset ℕ), A ⊆ Finset.range G.n → G.degSum A ≤ 1 →
      ∑ v ∈ Finset.range (pathCoverAt G d lam chs pos A).graph.n,
        G.deg ((pathCoverAt G d lam chs pos A).proj v) = G.degSum A := by
  intro pos A
  induction hcard : A.card using Nat.strong_induction_on generalizing pos A with
  | ind n ih =>
    intro hA hdeg
    by_cases h0 : A.card = 0
    · have hAe : A = ∅ := Finset.card_eq_zero.1 h0
      subst hAe
      rw [pathCoverAt_empty, compactInduce_sum_proj]
      simp [Graph.degSum]
    · by_cases h1 : A.card = 1
      · rw [pathCoverAt_card_one G d lam chs pos h1, compactInduce_sum_proj]
        rfl
      · have hge2 : 2 ≤ A.card := by omega
        have hAne : A.Nonempty := Finset.card_pos.1 (by omega)
        set ch := chs pos
        set u := ch.pivot A
        have hu : u ∈ A := ch.pivot_mem A hAne
        have hu_lt : u < G.n := Finset.mem_range.1 (hA hu)
        have hm0 : (G.induce A).m = 0 := by
          have := hG.two_mul_m_induce_le_degSum hA; omega
        set io := iOut G A u d lam
        set ii := iIn G A u d lam
        have hBo : outBall G A u d io = {u} :=
          (balls_eq_singleton_of_m_induce_zero hu_lt hd hm0).1
        have hBoPrev : outBall G A u d (io - 1) = {u} :=
          (balls_eq_singleton_of_m_induce_zero hu_lt hd hm0).1
        have hBi : inBall G A u d ii = {u} :=
          (balls_eq_singleton_of_m_induce_zero hu_lt hd hm0).2
        have hBiPrev : inBall G A u d (ii - 1) = {u} :=
          (balls_eq_singleton_of_m_induce_zero hu_lt hd hm0).2
        have hfwd : G.degSum (outBall G A u d io) ≤ G.degSum (inBall G A u d ii) := by
          rw [hBo, hBi]
        have hdisj : G.degSum (A \ {u}) + G.degSum {u} = G.degSum A :=
          degSum_sdiff_add G (Finset.singleton_subset_iff.2 hu)
        by_cases hcase1 : (G.degSum (outBall G A u d io) : ℝ) < (1 - eps lam) * (G.degSum A : ℝ)
        · rw [pathCoverAt_case1_fwd chs pos hd hlam hA hge2 hfwd hcase1, layeredProj_sum_proj]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          have hbar_eq : A \ outBall G A u d (io - 1) = A \ {u} := by rw [hBoPrev]
          have ih_bar := ih (A \ outBall G A u d (io - 1)).card
            (hcard ▸ card_sdiff_outBall_lt hu hu_lt hd) (pos ++ [0])
            (A \ outBall G A u d (io - 1)) rfl
            (Finset.Subset.trans Finset.sdiff_subset hA)
            (le_trans (degSum_mono G Finset.sdiff_subset) hdeg)
          have ih_out := ih (outBall G A u d io).card
            (hcard ▸ card_outBall_lt_of_case1 hlam hu hcase1) (pos ++ [1])
            (outBall G A u d io) rfl
            (Finset.Subset.trans (outBall_subset_of_mem hu) hA)
            (le_trans (degSum_mono G (outBall_subset_of_mem hu)) hdeg)
          rw [ih_bar, ih_out, hbar_eq, hBo, hdisj]
        · rw [pathCoverAt_case2_fwd chs pos hd hA hge2 hfwd hcase1, layeredProj_sum_proj]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          have hbar_eq : A \ outBall G A u d (io - 1) = A \ {u} := by rw [hBoPrev]
          have hbinbar_eq : A \ inBall G A u d (ii - 1) = A \ {u} := by rw [hBiPrev]
          have hinter_empty : (A \ outBall G A u d (io - 1)) ∩ inBall G A u d ii = ∅ := by
            rw [hbar_eq, hBi]
            ext v; simp
          have hanc_self : ∀ (par : ℕ → ℕ) (fuel : ℕ), ancestorChain par u fuel u = [u] := by
            intro par fuel; cases fuel <;> simp [ancestorChain]
          have hVmid_eq : midVertices (ch.parOut A) (ch.parIn A) u
              (outBall G A u d io) (inBall G A u d ii) = {u} := by
            rw [hBo, hBi]
            simp [midVertices, tildeOutVerts, tildeInVerts, hanc_self]
          have ih_bar := ih (A \ inBall G A u d (ii - 1)).card
            (hcard ▸ card_sdiff_inBall_lt hu hu_lt hd) (pos ++ [1])
            (A \ inBall G A u d (ii - 1)) rfl
            (Finset.Subset.trans Finset.sdiff_subset hA)
            (le_trans (degSum_mono G Finset.sdiff_subset) hdeg)
          rw [hinter_empty, pathCoverAt_empty, compactInduce_sum_proj, midGraph,
            compactInduce_sum_proj, hVmid_eq, ih_bar, hbinbar_eq]
          simp only [Finset.sum_empty, zero_add]
          change G.degSum {u} + G.degSum (A \ {u}) = G.degSum A
          omega

/-- If `G.degSum A ≤ 1`, then every vertex of `A` appears exactly once in `pathCover G d lam ch A`,
so `∑ v < P.n, G.deg (P.proj v) = G.degSum A`. -/
theorem pathCover_sum_deg_eq_of_degSum_le_one {G : Graph} (hG : G.IsValid)
    {d lam : ℝ} (hd : 0 ≤ d) (hlam : 0 < lam) (ch : PathCoverChoices G d lam) :
    ∀ A : Finset ℕ, A ⊆ Finset.range G.n → G.degSum A ≤ 1 →
      ∑ v ∈ Finset.range (pathCover G d lam ch A).graph.n,
        G.deg ((pathCover G d lam ch A).proj v) = G.degSum A :=
  fun A hA hdeg => pathCoverAt_sum_deg_eq_of_degSum_le_one hG hd hlam (fun _ => ch) [] A hA hdeg

end

end NegSSSP.PathCover
