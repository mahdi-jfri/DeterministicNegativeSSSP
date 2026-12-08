module

public import NegSSSP.PathCover.Model

/-!
# Correctness of `PathCover` (Section 4.3) and Theorem 4.5 (correctness part)

This file proves the correctness of the algorithm `PathCover` from Section 4.3 of
arXiv:2511.08551v1, by strong induction on `|A|`:

* `pathCover_correct`: for every `A ⊆ Finset.range G.n`, `pathCover G d lam ch A` is a valid
  projection onto `G[A]` with all vertices mapping into `A`, is `lam · d`-clustered, assigns
  representatives to exactly the vertices of `A`, and covers every path of `G[A]` (with vertices in
  `A`) of length at most `d` by a lift starting at the representative of its first vertex.
* `theorem_4_5_correct`: for `A = Finset.range G.n`, the output is a valid graph and satisfies
  `G.IsRepPathCover G' π rep d lam` (Definition 4.4 with representatives and `CoversFromRep`, the
  correctness part of Theorem 4.5 used by Section 5).

The proof follows Section 4.3 step by step:
1. Base cases `|A| = 0` and `|A| = 1`.
2. Case 1 (forward growing stops first): layered projection `(H̄^out, H^out)`.
3. Case 2 (forward growing stops first): layered projection `(H̃^out, H^mid, H̄^in)`, splitting a
   path at the first vertex `a ∉ B̄^out ∩ B^in` and (when `a ∈ B^in`) at the first vertex `b ∉ M`.
4. Case 1 (backward growing stops first): symmetric layered projection `(H^in, H̄^in)`.
5. Case 2 (backward growing stops first): nested layered projection
   `Layer(H̄^out, Layer(H^mid, H̃^in))`.

Departure from the paper: uses the two fixes in `corrections/paper.md`, entries 3 and 4:
`H^mid` assigns representatives only to `M = B^out ∩ B^in`, and the symmetric Case 2 nests
`Layer(H̄^out, Layer(H^mid, H̃^in))`.
-/

namespace NegSSSP.PathCover

open NegSSSP.Graph

/-! ## Inductive invariant -/

@[expose] public section

/-- The inductive correctness property of `PathCover(A)` proved in Section 4.3:
`P` is a valid projection onto `G[A]` whose vertices all map into `A`, `P.graph` is
`lam · d`-clustered, `P.rep` is defined on exactly `A`, and every path of `G[A]` with vertices in
`A` and weight at most `d` has a lift starting at `P.repFun (Start p)`. -/
def PathCoverCorrect (G : Graph) (d lam : ℝ) (A : Finset ℕ) (P : RepProj) : Prop :=
  P.IsValid (G.induce A) ∧
  P.ProjIn A ∧
  P.graph.IsClustered (lam * d) ∧
  (∀ v, (P.rep v).isSome ↔ v ∈ A) ∧
  ∀ p, (G.induce A).IsPath p → (∀ v ∈ p, v ∈ A) → ((G.induce A).weight p : ℝ) ≤ d →
    P.graph.CoversFromRep P.proj P.repFun p

end

/-! ## Path splitting and weight monotonicity helpers -/

/-- Split a list `p` at its first element outside `S`: either every element lies in `S`, or
`p = p₁ ++ a :: p₂` with every element of `p₁` in `S` and `a ∉ S`. -/
private theorem split_first_not_mem (S : Finset ℕ) (p : List ℕ) :
    (∀ v ∈ p, v ∈ S) ∨ ∃ p₁ a p₂, p = p₁ ++ a :: p₂ ∧ (∀ v ∈ p₁, v ∈ S) ∧ a ∉ S := by
  induction p with
  | nil => exact Or.inl (by simp)
  | cons x rest ih =>
    by_cases hx : x ∈ S
    · rcases ih with hall | ⟨p₁, a, p₂, rfl, h1, ha⟩
      · exact Or.inl (by intro v hv; rcases List.mem_cons.1 hv with rfl | hv; exacts [hx, hall v hv])
      · refine Or.inr ⟨x :: p₁, a, p₂, rfl, ?_, ha⟩
        intro v hv
        rcases List.mem_cons.1 hv with rfl | hv
        · exact hx
        · exact h1 v hv
    · exact Or.inr ⟨[], x, rest, rfl, by simp, hx⟩

/-- In a nonnegative-weight graph, splitting a path `p₁ ++ p₂` (both nonempty) gives paths `p₁` and
`p₂` each of weight at most `weight (p₁ ++ p₂)`. -/
private theorem weight_split_append_le {H : Graph} (hnn : H.IsNonneg) {p₁ p₂ : List ℕ}
    (h₁ : p₁ ≠ []) (h₂ : p₂ ≠ []) :
    H.weight p₁ ≤ H.weight (p₁ ++ p₂) ∧ H.weight p₂ ≤ H.weight (p₁ ++ p₂) := by
  cases hl₁ : p₁.getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.1 hl₁) h₁
  | some u =>
    cases hh₂ : p₂.head? with
    | none => exact absurd (List.head?_eq_none_iff.1 hh₂) h₂
    | some v =>
      rw [weight_append hl₁ hh₂]
      have hw₁ := weight_nonneg_of_isNonneg hnn p₁
      have hw₂ := weight_nonneg_of_isNonneg hnn p₂
      have hwt := wt_nonneg_of_isNonneg hnn u v
      omega

/-- Extract a lift with `head? = P.rep s` from `CoversFromRep` when `P.rep s` is `some`. -/
private theorem coversFromRep_head_eq_rep {P : RepProj} {p : List ℕ} {s : ℕ}
    (hcov : P.graph.CoversFromRep P.proj P.repFun p) (hhead : p.head? = some s)
    (hrep : (P.rep s).isSome) :
    ∃ p', P.graph.IsPath p' ∧ p'.map P.proj = p ∧ p'.head? = P.rep s := by
  obtain ⟨p', hp', hmap, hstart⟩ := hcov
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hrep
  refine ⟨p', hp', hmap, ?_⟩
  rw [hstart, hhead, Option.map_some, RepProj.repFun, hx, Option.getD_some]

/-- Turn a lift with `head? = P.rep s` into `CoversFromRep`. -/
private theorem coversFromRep_of_head_eq_rep {P : RepProj} {p p' : List ℕ} {s : ℕ}
    (hp' : P.graph.IsPath p') (hmap : p'.map P.proj = p)
    (hhead : p.head? = some s) (hstart : p'.head? = P.rep s) (hrep : (P.rep s).isSome) :
    P.graph.CoversFromRep P.proj P.repFun p := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hrep
  refine ⟨p', hp', hmap, ?_⟩
  rw [hstart, hx, hhead, Option.map_some, RepProj.repFun, hx, Option.getD_some]

/-! ## General 2-layer covering lemma (Case 1 forward/backward and nested Case 2 backward) -/

/-- General 2-layer correctness lemma: given two valid, `(lam · d)`-clustered projections `P₀, P₁`
onto `G[A]` with representative domains `S₀ ⊆ B` and `S₁ ⊆ B` covering `B` (`B \ S₀ ⊆ S₁`),
such that `P₀` covers `d`-paths inside `S₀`, `P₁` covers `d`-paths inside `S₁`, and every `d`-path
in `G[B]` starting in `B \ S₀` stays inside `S₁`, the layered projection `Layer([P₀, P₁] → G[A])`
is valid on `G[A]`, `(lam · d)`-clustered, has representative domain `B`, and covers every `d`-path
of `G[B]` starting at `rep`. -/
private theorem layeredProj_two_correct {G : Graph} (hG : G.IsValid) (hnn : G.IsNonneg)
    {d lam : ℝ} {A B S₀ S₁ : Finset ℕ} {P₀ P₁ : RepProj}
    (hBA : B ⊆ A) (hS₀ : S₀ ⊆ B) (hS₁ : S₁ ⊆ B) (hcovB : B \ S₀ ⊆ S₁)
    (hV₀ : P₀.IsValid (G.induce A)) (hV₁ : P₁.IsValid (G.induce A))
    (hProj₀ : P₀.ProjIn A) (hProj₁ : P₁.ProjIn A)
    (hC₀ : P₀.graph.IsClustered (lam * d)) (hC₁ : P₁.graph.IsClustered (lam * d))
    (hRep₀ : ∀ v, (P₀.rep v).isSome ↔ v ∈ S₀)
    (hRep₁ : ∀ v, (P₁.rep v).isSome ↔ v ∈ S₁)
    (hCov₀ : ∀ p, (G.induce B).IsPath p → (∀ v ∈ p, v ∈ S₀) → ((G.induce B).weight p : ℝ) ≤ d →
      P₀.graph.CoversFromRep P₀.proj P₀.repFun p)
    (hCov₁ : ∀ p, (G.induce B).IsPath p → (∀ v ∈ p, v ∈ S₁) → ((G.induce B).weight p : ℝ) ≤ d →
      P₁.graph.CoversFromRep P₁.proj P₁.repFun p)
    (hStep : ∀ a p, a ∈ B \ S₀ → (G.induce B).IsPath p → (∀ v ∈ p, v ∈ B) →
      p.head? = some a → ((G.induce B).weight p : ℝ) ≤ d → ∀ v ∈ p, v ∈ S₁) :
    let L := layeredProj (G.induce A) [P₀, P₁]
    L.IsValid (G.induce A) ∧
    L.ProjIn A ∧
    L.graph.IsClustered (lam * d) ∧
    (∀ v, (L.rep v).isSome ↔ v ∈ B) ∧
    ∀ p, (G.induce B).IsPath p → (∀ v ∈ p, v ∈ B) → ((G.induce B).weight p : ℝ) ≤ d →
      L.graph.CoversFromRep L.proj L.repFun p := by
  intro L
  have hGA : (G.induce A).IsValid := hG.induce A
  have hPs : ∀ P ∈ ([P₀, P₁] : List RepProj), P.IsValid (G.induce A) := by
    intro P hP; simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl <;> assumption
  have hValid : L.IsValid (G.induce A) := layeredProj_valid hGA hPs
  have hProj : L.ProjIn A := layeredProj_projIn fun P hP => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl <;> assumption
  have hClust : L.graph.IsClustered (lam * d) := layeredProj_isClustered hGA hPs fun P hP => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl <;> assumption
  -- Exact representative domain: `S₀ ∪ S₁ = B`.
  have hRepDom : ∀ v, (L.rep v).isSome ↔ v ∈ B := by
    intro v
    change (layeredRep [P₀, P₁] v).isSome ↔ v ∈ B
    simp only [layeredRep]
    cases h0 : P₀.rep v with
    | some x =>
      have hv0 : v ∈ S₀ := (hRep₀ v).1 (by simp [h0])
      simp [hS₀ hv0]
    | none =>
      have hv0 : v ∉ S₀ := fun h => by have := (hRep₀ v).2 h; simp [h0] at this
      cases h1 : P₁.rep v with
      | some y =>
        have hv1 : v ∈ S₁ := (hRep₁ v).1 (by simp [h1])
        simp [hS₁ hv1]
      | none =>
        have hv1 : v ∉ S₁ := fun h => by have := (hRep₁ v).2 h; simp [h1] at this
        simp only [Option.map_none, Option.isSome_none, Bool.false_eq_true, false_iff]
        intro hvB
        exact hv1 (hcovB (Finset.mem_sdiff.2 ⟨hvB, hv0⟩))
  -- Exact `L.rep` formulas on `S₀` and `B \ S₀`.
  have hRep_S₀ : ∀ v ∈ S₀, L.rep v = (P₀.rep v).map (layerOffset [P₀, P₁] 0 + ·) := by
    intro v hv
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 ((hRep₀ v).2 hv)
    simp [L, layeredProj, layeredRep, hx]
  have hRep_diff : ∀ v ∈ B \ S₀, L.rep v = (P₁.rep v).map (layerOffset [P₀, P₁] 1 + ·) := by
    intro v hv
    have hv0 : P₀.rep v = none := by
      cases h0 : P₀.rep v with
      | none => rfl
      | some x => exact absurd ((hRep₀ v).1 (by simp [h0])) (Finset.mem_sdiff.1 hv).2
    have hv1 : (P₁.rep v).isSome := (hRep₁ v).2 (hcovB hv)
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hv1
    simp [L, layeredProj, layeredRep, layerOffset, hv0, hy, Nat.add_comm]
  refine ⟨hValid, hProj, hClust, hRepDom, ?_⟩
  -- Covering every `d`-path `p` of `G[B]` with vertices in `B`.
  intro p hp hB hwt
  have hnnB : (G.induce B).IsNonneg := isNonneg_induce hnn B
  cases hhead : p.head? with
  | none => exact absurd (List.head?_eq_none_iff.1 hhead) hp.1
  | some s =>
    have hsB : s ∈ B := hB s (List.mem_of_head? hhead)
    rcases split_first_not_mem S₀ p with hall | ⟨p₁, a, p₂, heq, hp₁S₀, ha_not⟩
    · -- Case A: `p` lies completely in `S₀`. Lift in layer 0 (`P₀`).
      have hsS₀ : s ∈ S₀ := hall s (List.mem_of_head? hhead)
      obtain ⟨p', hp', hmap, hstart⟩ :=
        coversFromRep_head_eq_rep (hCov₀ p hp hall hwt) hhead ((hRep₀ s).2 hsS₀)
      obtain ⟨hq, hqm, -⟩ := layeredProj_lift_path hGA hPs (i := 0) (by simp) hp'
      refine coversFromRep_of_head_eq_rep hq (by rw [hqm]; exact hmap) hhead ?_ ((hRepDom s).2 hsB)
      rw [List.head?_map, hstart, ← hRep_S₀ s hsS₀]
    · -- Case B: `p = p₁ ++ a :: p₂` with `p₁ ⊆ S₀` and `a ∈ B \ S₀`.
      have haB : a ∈ B := hB a (by rw [heq]; exact List.mem_append_right _ (by simp))
      have ha_diff : a ∈ B \ S₀ := Finset.mem_sdiff.2 ⟨haB, ha_not⟩
      have hp₂ : (G.induce B).IsPath (a :: p₂) :=
        hp.of_suffix ⟨p₁, heq.symm⟩ (List.cons_ne_nil _ _)
      have hp₂B : ∀ v ∈ a :: p₂, v ∈ B := fun v hv => hB v (by rw [heq]; exact List.mem_append_right _ hv)
      have hwt₂ : ((G.induce B).weight (a :: p₂) : ℝ) ≤ d := by
        cases p₁ with
        | nil => simpa [heq] using hwt
        | cons x rest =>
          have hle := (weight_split_append_le hnnB (List.cons_ne_nil x rest) (List.cons_ne_nil a p₂)).2
          rw [← heq] at hle
          exact le_trans (Int.cast_le.2 hle) hwt
      have hp₂S₁ : ∀ v ∈ a :: p₂, v ∈ S₁ := hStep a (a :: p₂) ha_diff hp₂ hp₂B rfl hwt₂
      obtain ⟨p₂', hp₂', hmap₂, hstart₂⟩ :=
        coversFromRep_head_eq_rep (hCov₁ (a :: p₂) hp₂ hp₂S₁ hwt₂) rfl ((hRep₁ a).2 (hcovB ha_diff))
      cases p₁ with
      | nil =>
        -- `p = a :: p₂`: lift in layer 1 (`P₁`).
        simp only [List.nil_append] at heq
        have hsa : s = a := Option.some.inj (by rw [← hhead, heq]; rfl)
        subst hsa
        obtain ⟨hq, hqm, -⟩ := layeredProj_lift_path hGA hPs (i := 1) (by simp) hp₂'
        refine coversFromRep_of_head_eq_rep hq (by rw [hqm]; exact hmap₂.trans heq.symm) hhead ?_ ((hRepDom s).2 hsB)
        rw [List.head?_map, hstart₂, ← hRep_diff s ha_diff]
      | cons x rest =>
        -- Both `p₁ = x :: rest` and `a :: p₂` are nonempty: join layer 0 and layer 1.
        have hp₁_ne : x :: rest ≠ [] := List.cons_ne_nil _ _
        have ⟨hp₁, _, hadj_raw⟩ := isPath_of_append (heq ▸ hp) hp₁_ne (List.cons_ne_nil a p₂)
        have hwt₁ : ((G.induce B).weight (x :: rest) : ℝ) ≤ d := by
          have hle := (weight_split_append_le hnnB hp₁_ne (List.cons_ne_nil a p₂)).1
          rw [← heq] at hle
          exact le_trans (Int.cast_le.2 hle) hwt
        have hhead₁ : (x :: rest).head? = some s := by
          have := hhead; rw [heq] at this; simpa using this
        have hsS₀ : s ∈ S₀ := hp₁S₀ s (List.mem_of_head? hhead₁)
        obtain ⟨p₁', hp₁', hmap₁, hstart₁⟩ :=
          coversFromRep_head_eq_rep (hCov₀ (x :: rest) hp₁ hp₁S₀ hwt₁) hhead₁ ((hRep₀ s).2 hsS₀)
        have hlast₁ : (x :: rest).getLast? = some ((x :: rest).getLast hp₁_ne) :=
          List.getLast?_eq_some_getLast hp₁_ne
        have hadjA : (G.induce A).Adj ((x :: rest).getLast hp₁_ne) a := by
          have h1 := adj_induce.1 hadj_raw
          exact adj_induce.2 ⟨h1.1, hBA h1.2.1, hBA h1.2.2⟩
        have hstart₂' : p₂'.head?.map (layerOffset [P₀, P₁] 1 + ·) = layeredRep [P₀, P₁] a := by
          rw [hstart₂]; exact (hRep_diff a ha_diff).symm
        obtain ⟨hq, hqm, hqh⟩ :=
          layeredProj_join_lifts hGA hPs (i := 0) (j := 1) (by simp) (by simp) (by omega)
            hp₁' hmap₁ hp₂' hmap₂ hlast₁ rfl hadjA hstart₂'
        refine coversFromRep_of_head_eq_rep hq (by rw [hqm, ← heq]) hhead ?_ ((hRepDom s).2 hsB)
        rw [hqh, hstart₁, ← hRep_S₀ s hsS₀]

/-! ## Case 2 (forward growing stops first): 3-layer covering with `a` and `b` -/

/-- **Section 4.3, Case 2 (forward growing stops first).** Correctness of
`Layer([H̃^out, H^mid, H̄^in] → G[A])` following the paper's proof with vertices `a` and `b`,
with `H^mid`'s representatives restricted to `M = B^out ∩ B^in`. -/
private theorem case2_fwd_correct {G : Graph} (hG : G.IsValid) (hnn : G.IsNonneg)
    {d lam : ℝ} {A : Finset ℕ} {u : ℕ} {io ii : ℕ} {parOut parIn : ℕ → ℕ}
    {HoutTilde HinBar : RepProj}
    (hd : 0 ≤ d) (hA : A ⊆ Finset.range G.n) (hu : u ∈ A)
    (hio1 : 1 ≤ io) (hii1 : 1 ≤ ii)
    (hio_le : (io : ℝ) ≤ lam / 4) (hii_le : (ii : ℝ) ≤ lam / 4)
    (hsptOut : (G.induce (outBall G A u d io)).IsSPT u parOut)
    (hsptIn : ((G.induce (inBall G A u d ii)).reverse).IsSPT u parIn)
    (hHoutTilde : PathCoverCorrect G d lam ((A \ outBall G A u d (io - 1)) ∩ inBall G A u d ii) HoutTilde)
    (hHinBar : PathCoverCorrect G d lam (A \ inBall G A u d (ii - 1)) HinBar) :
    let Bout := outBall G A u d io
    let Bin := inBall G A u d ii
    let Hmid := midGraph G parOut parIn u Bout Bin
    PathCoverCorrect G d lam A (layeredProj (G.induce A) [HoutTilde, Hmid, HinBar]) := by
  intro Bout Bin Hmid
  set BoutBar := A \ outBall G A u d (io - 1)
  set BinBar := A \ inBall G A u d (ii - 1)
  set S₀ := BoutBar ∩ Bin
  set M := Bout ∩ Bin
  set Vmid := midVertices parOut parIn u Bout Bin
  set Ps : List RepProj := [HoutTilde, Hmid, HinBar]
  set L := layeredProj (G.induce A) Ps
  have hu_lt : u < G.n := Finset.mem_range.1 (hA hu)
  have hGA : (G.induce A).IsValid := hG.induce A
  have hnnA : (G.induce A).IsNonneg := isNonneg_induce hnn A
  have hS₀A : S₀ ⊆ A := Finset.Subset.trans Finset.inter_subset_left Finset.sdiff_subset
  have hBinBarA : BinBar ⊆ A := Finset.sdiff_subset
  have hVmidA : Vmid ⊆ A := midVertices_subset hG hnn hu hu_lt hd hsptOut hsptIn
  have hMVmid : M ⊆ Vmid := inter_subset_midVertices parOut parIn u Bout Bin
  have hBout_mono : outBall G A u d (io - 1) ⊆ Bout := outBall_mono hd (by omega)
  have hBin_mono : inBall G A u d (ii - 1) ⊆ Bin := inBall_mono hd (by omega)
  -- Validity, projection, and clustering of all three layers.
  have hV₀ : HoutTilde.IsValid (G.induce A) := RepProj.isValid_induce_mono hHoutTilde.1 hS₀A
  have hV₁ : Hmid.IsValid (G.induce A) :=
    compactInduce_valid hG hVmidA (Finset.Subset.trans hVmidA hA)
  have hV₂ : HinBar.IsValid (G.induce A) := RepProj.isValid_induce_mono hHinBar.1 hBinBarA
  have hPs : ∀ P ∈ Ps, P.IsValid (G.induce A) := by
    intro P hP; simp only [Ps, List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl <;> assumption
  have hValid : L.IsValid (G.induce A) := layeredProj_valid hGA hPs
  have hProj : L.ProjIn A := layeredProj_projIn fun P hP => by
    simp only [Ps, List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl
    · exact fun x hx => hS₀A (hHoutTilde.2.1 x hx)
    · exact fun x hx => hVmidA (compactInduce_projIn G Vmid M x hx)
    · exact fun x hx => hBinBarA (hHinBar.2.1 x hx)
  have hClust_mid : Hmid.graph.IsClustered (lam * d) :=
    midGraph_isClustered hG hnn hu hu_lt hd hsptOut hsptIn hio_le hii_le
  have hClust : L.graph.IsClustered (lam * d) := layeredProj_isClustered hGA hPs fun P hP => by
    simp only [Ps, List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl
    · exact hHoutTilde.2.2.1
    · exact hClust_mid
    · exact hHinBar.2.2.1
  -- Exact representative domain of `Hmid` is `M`.
  have hRepMid : ∀ v, (Hmid.rep v).isSome ↔ v ∈ M := by
    intro v
    by_cases hv : v ∈ M
    · have h1 : Hmid.rep v = some ((Vmid.sort (· ≤ ·)).idxOf v) :=
        compactInduce_rep_of_mem G hv (hMVmid hv)
      simp [h1, hv]
    · have h1 : Hmid.rep v = none :=
        compactInduce_rep_eq_none G (show ¬ (v ∈ M ∧ v ∈ Vmid) by tauto)
      simp [h1, hv]
  -- Exact representative domain of `L` is `A`.
  have hRepDom : ∀ v, (L.rep v).isSome ↔ v ∈ A := by
    intro v
    change (layeredRep Ps v).isSome ↔ v ∈ A
    simp only [Ps, layeredRep]
    cases h0 : HoutTilde.rep v with
    | some x =>
      have hv0 : v ∈ S₀ := (hHoutTilde.2.2.2.1 v).1 (by simp [h0])
      simp [hS₀A hv0]
    | none =>
      have hv0 : v ∉ S₀ := fun h => by have := (hHoutTilde.2.2.2.1 v).2 h; simp [h0] at this
      cases h1 : Hmid.rep v with
      | some y =>
        have hv1 : v ∈ M := (hRepMid v).1 (by simp [h1])
        simp [hVmidA (hMVmid hv1)]
      | none =>
        have hv1 : v ∉ M := fun h => by have := (hRepMid v).2 h; simp [h1] at this
        cases h2 : HinBar.rep v with
        | some z =>
          have hv2 : v ∈ BinBar := (hHinBar.2.2.2.1 v).1 (by simp [h2])
          simp [hBinBarA hv2]
        | none =>
          have hv2 : v ∉ BinBar := fun h => by have := (hHinBar.2.2.2.1 v).2 h; simp [h2] at this
          simp only [Option.map_none, Option.isSome_none, Bool.false_eq_true, false_iff]
          intro hvA
          by_cases hvin : v ∈ Bin
          · by_cases hvob : v ∈ outBall G A u d (io - 1)
            · exact hv1 (Finset.mem_inter.2 ⟨hBout_mono hvob, hvin⟩)
            · exact hv0 (Finset.mem_inter.2 ⟨Finset.mem_sdiff.2 ⟨hvA, hvob⟩, hvin⟩)
          · exact hv2 (Finset.mem_sdiff.2 ⟨hvA, fun h => hvin (hBin_mono h)⟩)
  -- Exact `L.rep` formulas on the 3 disjoint partition pieces `S₀`, `M \ S₀`, `A \ Bin`.
  have hRep₀_eq : ∀ v ∈ S₀, L.rep v = (HoutTilde.rep v).map (layerOffset Ps 0 + ·) := by
    intro v hv
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 ((hHoutTilde.2.2.2.1 v).2 hv)
    simp [L, Ps, layeredProj, layeredRep, hx]
  have hRep₁_eq : ∀ v ∈ M, v ∉ S₀ → L.rep v = (Hmid.rep v).map (layerOffset Ps 1 + ·) := by
    intro v hvM hvnot
    have h0 : HoutTilde.rep v = none := by
      cases h : HoutTilde.rep v with
      | none => rfl
      | some x => exact absurd ((hHoutTilde.2.2.2.1 v).1 (by simp [h])) hvnot
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 ((hRepMid v).2 hvM)
    simp [L, Ps, layeredProj, layeredRep, layerOffset, h0, hy, Nat.add_comm]
  have hRep₂_eq : ∀ v ∈ A, v ∉ Bin → L.rep v = (HinBar.rep v).map (layerOffset Ps 2 + ·) := by
    intro v hvA hvnot
    have h0 : HoutTilde.rep v = none := by
      cases h : HoutTilde.rep v with
      | none => rfl
      | some x =>
        exact absurd (Finset.mem_inter.1 ((hHoutTilde.2.2.2.1 v).1 (by simp [h]))).2 hvnot
    have h1 : Hmid.rep v = none := by
      cases h : Hmid.rep v with
      | none => rfl
      | some y =>
        exact absurd (Finset.mem_inter.1 ((hRepMid v).1 (by simp [h]))).2 hvnot
    have hvBB : v ∈ BinBar := Finset.mem_sdiff.2 ⟨hvA, fun h => hvnot (hBin_mono h)⟩
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 ((hHinBar.2.2.2.1 v).2 hvBB)
    simp only [L, Ps, layeredProj, layeredRep, layerOffset, h0, h1, hz, Option.map_some,
      List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]
    congr 1; omega
  -- Helper: lift any path `q` whose vertices all lie in `M` inside `Hmid`.
  have hLiftMid : ∀ q a, (G.induce A).IsPath q → (∀ v ∈ q, v ∈ M) → q.head? = some a →
      ∃ q', Hmid.graph.IsPath q' ∧ q'.map Hmid.proj = q ∧ q'.head? = Hmid.rep a := by
    intro q a hq hqM hqh
    have haM : a ∈ M := hqM a (List.mem_of_head? hqh)
    obtain ⟨hq', hmap, -⟩ := compactInduce_lift_path hG (repSet := M) (isPath_of_induce hq)
      (fun v hv => hMVmid (hqM v hv))
    refine ⟨q.map (Vmid.sort (· ≤ ·)).idxOf, hq', hmap, ?_⟩
    rw [List.head?_map, hqh, Option.map_some,
      show Hmid.rep a = some ((Vmid.sort (· ≤ ·)).idxOf a) from
        compactInduce_rep_of_mem G haM (hMVmid haM)]
  -- Helper: join a lifted path in layer 0 (`HoutTilde`) to any path `q'` in `L` whose start is `L.rep a` in layer `j > 0`.
  have hPrependLayer0 : ∀ (p₁ p₂ q' : List ℕ) (s a : ℕ) (j : ℕ) (hj : j < Ps.length)
      (h0j : 0 < j) (v' : ℕ),
      (G.induce A).IsPath (p₁ ++ p₂) → (∀ v ∈ p₁, v ∈ S₀) →
      ((G.induce A).weight (p₁ ++ p₂) : ℝ) ≤ d →
      (p₁ ++ p₂).head? = some s → p₂.head? = some a →
      L.graph.IsPath q' → q'.map L.proj = p₂ →
      q'.head? = some (layerOffset Ps j + v') →
      v' < Ps[j].graph.n → Ps[j].proj v' = a →
      L.rep a = some (layerOffset Ps j + v') →
      L.graph.CoversFromRep L.proj L.repFun (p₁ ++ p₂) := by
    intro p₁ p₂ q' s a j hj h0j v' hp h1S₀ hwt hhead hhead₂ hq' hqmap hqhead hv' hpv' hrepa
    have hsA : s ∈ A := by
      cases p₁ with
      | nil =>
        have hsa : s = a := by simpa [hhead₂] using hhead.symm
        subst hsa
        exact (hRepDom s).1 (by simp [hrepa])
      | cons x rest =>
        have hsx : x = s := Option.some.inj (by simpa using hhead)
        exact hS₀A (h1S₀ s (hsx ▸ List.mem_cons_self ..))
    cases p₁ with
    | nil =>
      simp only [List.nil_append] at hhead ⊢
      have hsa : s = a := Option.some.inj (by rw [← hhead, hhead₂])
      subst hsa
      exact coversFromRep_of_head_eq_rep hq' hqmap hhead (hqhead.trans hrepa.symm) ((hRepDom s).2 hsA)
    | cons x rest =>
      have hp₁_ne : x :: rest ≠ [] := List.cons_ne_nil _ _
      have hp₂_ne : p₂ ≠ [] := by intro h; simp [h] at hhead₂
      have ⟨hp₁, _, hadj_raw⟩ := isPath_of_append hp hp₁_ne hp₂_ne
      have hwt₁ : ((G.induce A).weight (x :: rest) : ℝ) ≤ d :=
        le_trans (Int.cast_le.2 (weight_split_append_le hnnA hp₁_ne hp₂_ne).1) hwt
      have ⟨hp₁S₀, hwt₁_eq⟩ := isPath_induce_of_mem_of_induce hp₁ h1S₀
      have hhead₁ : (x :: rest).head? = some s := by simpa using hhead
      have hsS₀ : s ∈ S₀ := h1S₀ s (List.mem_of_head? hhead₁)
      obtain ⟨p₁', hp₁', hmap₁, hstart₁⟩ :=
        coversFromRep_head_eq_rep
          (hHoutTilde.2.2.2.2 (x :: rest) hp₁S₀ h1S₀ (by rwa [hwt₁_eq]))
          hhead₁ ((hHoutTilde.2.2.2.1 s).2 hsS₀)
      obtain ⟨hlift₁, hlift₁_map, -⟩ := layeredProj_lift_path hGA hPs (i := 0) (by simp [Ps]) hp₁'
      cases hp₁_last : p₁'.getLast? with
      | none => exact absurd (List.getLast?_eq_none_iff.1 hp₁_last) hp₁'.1
      | some u' =>
        have hu' : u' < HoutTilde.graph.n := hp₁'.lt_n (List.mem_of_getLast? hp₁_last)
        have hpu : HoutTilde.proj u' = (x :: rest).getLast hp₁_ne := by
          have := congrArg List.getLast? hmap₁
          rw [List.getLast?_map, hp₁_last, Option.map_some,
            List.getLast?_eq_some_getLast hp₁_ne] at this
          exact Option.some.inj this
        have ha_eq : p₂.head hp₂_ne = a := by
          have := hhead₂; rw [List.head?_eq_some_head hp₂_ne] at this; exact Option.some.inj this
        have hadj' : (G.induce A).Adj (Ps[0].proj u') (Ps[j].proj v') := by
          change (G.induce A).Adj (HoutTilde.proj u') (Ps[j].proj v')
          rw [hpu, hpv', ← ha_eq]; exact hadj_raw
        have hEdge := layeredProj_inter_adj hGA (i := 0) (j := j) (by simp [Ps]) hj h0j hu' hadj'
          (by rw [hpv']; exact hrepa)
        have hlast_q₁ : (p₁'.map (layerOffset Ps 0 + ·)).getLast? = some (layerOffset Ps 0 + u') := by
          rw [List.getLast?_map, hp₁_last, Option.map_some]
        refine coversFromRep_of_head_eq_rep (isPath_append hlift₁ hq' hlast_q₁ hqhead hEdge)
          (by rw [List.map_append, hlift₁_map]; change p₁'.map HoutTilde.proj ++ q'.map L.proj = _; rw [hmap₁, hqmap])
          hhead ?_ ((hRepDom s).2 hsA)
        rw [List.head?_append_of_ne_nil _ hlift₁.1, List.head?_map, hstart₁, ← hRep₀_eq s hsS₀]
  refine ⟨hValid, hProj, hClust, hRepDom, ?_⟩
  -- Main path-covering argument of Section 4.3, Case 2.
  intro p hp hmemA hwt
  cases hhead : p.head? with
  | none => exact absurd (List.head?_eq_none_iff.1 hhead) hp.1
  | some s =>
    have hsA : s ∈ A := hmemA s (List.mem_of_head? hhead)
    rcases split_first_not_mem S₀ p with hall | ⟨p₁, a, p₂, heq, hp₁S₀, ha_notS₀⟩
    · -- Completely inside `S₀ = B̄^out ∩ B^in`: lift in layer 0 (`H̃^out`).
      have hsS₀ : s ∈ S₀ := hall s (List.mem_of_head? hhead)
      have ⟨hpS₀, hwt_eq⟩ := isPath_induce_of_mem_of_induce hp hall
      obtain ⟨p', hp', hmap, hstart⟩ :=
        coversFromRep_head_eq_rep (hHoutTilde.2.2.2.2 p hpS₀ hall (by rwa [hwt_eq]))
          hhead ((hHoutTilde.2.2.2.1 s).2 hsS₀)
      obtain ⟨hq, hqm, -⟩ := layeredProj_lift_path hGA hPs (i := 0) (by simp [Ps]) hp'
      refine coversFromRep_of_head_eq_rep hq (by rw [hqm]; exact hmap) hhead ?_ ((hRepDom s).2 hsA)
      rw [List.head?_map, hstart, ← hRep₀_eq s hsS₀]
    · -- `p = p₁ ++ a :: p₂` with `p₁ ⊆ S₀` and `a ∈ A \ (B̄^out ∩ B^in)`.
      have haA : a ∈ A := hmemA a (by rw [heq]; exact List.mem_append_right _ (by simp))
      have hp₂ : (G.induce A).IsPath (a :: p₂) :=
        hp.of_suffix ⟨p₁, heq.symm⟩ (List.cons_ne_nil _ _)
      have hp₂A : ∀ v ∈ a :: p₂, v ∈ A :=
        fun v hv => hmemA v (by rw [heq]; exact List.mem_append_right _ hv)
      have hwt₂ : ((G.induce A).weight (a :: p₂) : ℝ) ≤ d := by
        cases p₁ with
        | nil => simpa [heq] using hwt
        | cons x rest =>
          have hle := (weight_split_append_le hnnA (List.cons_ne_nil x rest) (List.cons_ne_nil a p₂)).2
          rw [← heq] at hle
          exact le_trans (Int.cast_le.2 hle) hwt
      by_cases ha_in : a ∈ Bin
      · -- Subcase B: `a ∈ B^in`, hence `a ∈ (A \ B̄^out) ∩ B^in = outBall (io - 1) ∩ B^in`.
        have ha_ob : a ∈ outBall G A u d (io - 1) := by
          by_contra hnot
          exact ha_notS₀ (Finset.mem_inter.2 ⟨Finset.mem_sdiff.2 ⟨haA, hnot⟩, ha_in⟩)
        have hp₂_Bout : ∀ v ∈ a :: p₂, v ∈ Bout := by
          have hstep := outBall_step_of_path hnn ha_ob hp₂ rfl hwt₂
          have hio_eq : io - 1 + 1 = io := by omega
          simpa [Bout, hio_eq] using hstep
        have haM : a ∈ M := Finset.mem_inter.2 ⟨hBout_mono ha_ob, ha_in⟩
        rcases split_first_not_mem M (a :: p₂) with hallM | ⟨q₁, b, q₂, hqeq, hq₁M, hb_notM⟩
        · -- Subcase B1: all of `a :: p₂` stays in `M ⊆ V(H^mid)`. Lift in layer 1 (`H^mid`).
          obtain ⟨q', hq', hqmap, hqstart⟩ := hLiftMid (a :: p₂) a hp₂ hallM rfl
          obtain ⟨hqL, hqLmap, -⟩ := layeredProj_lift_path hGA hPs (i := 1) (by simp [Ps]) hq'
          obtain ⟨v', hv'⟩ := Option.isSome_iff_exists.1 ((hRepMid a).2 haM)
          have hv'_valid := hV₁.2.2 a v' hv'
          rw [heq]
          exact hPrependLayer0 p₁ (a :: p₂) (q'.map (layerOffset Ps 1 + ·)) s a 1 (by simp [Ps])
            (by omega) v' (heq ▸ hp) hp₁S₀ (heq ▸ hwt) (heq ▸ hhead) rfl hqL
            (by rw [hqLmap]; exact hqmap) (by rw [List.head?_map, hqstart, hv', Option.map_some])
            hv'_valid.1 hv'_valid.2 (by rw [hRep₁_eq a haM ha_notS₀, hv', Option.map_some])
        · -- Subcase B2: `b` is the first vertex of `a :: p₂` outside `M`, so `b ∈ A \ B^in`.
          have hq₁_ne : q₁ ≠ [] := by
            intro hnil; rw [hnil, List.nil_append] at hqeq
            have hab : a = b := (List.cons.inj hqeq).1
            exact hb_notM (hab ▸ haM)
          have hb_Bout : b ∈ Bout := hp₂_Bout b (by rw [hqeq]; exact List.mem_append_right _ (by simp))
          have hb_notBin : b ∉ Bin := fun h => hb_notM (Finset.mem_inter.2 ⟨hb_Bout, h⟩)
          have hbA : b ∈ A := hp₂A b (by rw [hqeq]; exact List.mem_append_right _ (by simp))
          have ⟨hq₁_path, hq₂_path, hadj_qb⟩ := isPath_of_append (hqeq ▸ hp₂) hq₁_ne (List.cons_ne_nil b q₂)
          have hq₁_head : q₁.head? = some a := by
            have := congrArg List.head? hqeq
            rw [List.head?_cons, List.head?_append_of_ne_nil _ hq₁_ne] at this
            exact this.symm
          have hwt_q₂ : ((G.induce A).weight (b :: q₂) : ℝ) ≤ d := by
            have hle := (weight_split_append_le hnnA hq₁_ne (List.cons_ne_nil b q₂)).2
            rw [← hqeq] at hle
            exact le_trans (Int.cast_le.2 hle) hwt₂
          have hq₂A : ∀ v ∈ b :: q₂, v ∈ A :=
            fun v hv => hp₂A v (by rw [hqeq]; exact List.mem_append_right _ hv)
          have hq₂_BinBar : ∀ v ∈ b :: q₂, v ∈ BinBar := by
            have hii_eq : ii - 1 + 1 = ii := by omega
            have hb_diff : b ∈ A \ inBall G A u d (ii - 1 + 1) := by
              rw [hii_eq]; exact Finset.mem_sdiff.2 ⟨hbA, hb_notBin⟩
            exact inBall_step_of_path hnn hb_diff hq₂_path hq₂A rfl hwt_q₂
          -- Lift `q₁` in layer 1 (`H^mid`) and `b :: q₂` in layer 2 (`H̄^in`), then join.
          obtain ⟨q₁', hq₁', hmap₁, hstart₁⟩ := hLiftMid q₁ a hq₁_path hq₁M hq₁_head
          have ⟨hq₂BB, hwt_q₂_eq⟩ := isPath_induce_of_mem_of_induce hq₂_path hq₂_BinBar
          have hbBB : b ∈ BinBar := hq₂_BinBar b (by simp)
          obtain ⟨q₂', hq₂', hmap₂, hstart₂⟩ :=
            coversFromRep_head_eq_rep
              (hHinBar.2.2.2.2 (b :: q₂) hq₂BB hq₂_BinBar (by rwa [hwt_q₂_eq]))
              rfl ((hHinBar.2.2.2.1 b).2 hbBB)
          have hstart₂' : q₂'.head?.map (layerOffset Ps 2 + ·) = layeredRep Ps b := by
            rw [hstart₂]; exact (hRep₂_eq b hbA hb_notBin).symm
          obtain ⟨hjoin_p, hjoin_map, hjoin_head⟩ :=
            layeredProj_join_lifts hGA hPs (i := 1) (j := 2) (by simp [Ps]) (by simp [Ps]) (by omega)
              hq₁' hmap₁ hq₂' hmap₂ (List.getLast?_eq_some_getLast hq₁_ne) rfl hadj_qb hstart₂'
          obtain ⟨v', hv'⟩ := Option.isSome_iff_exists.1 ((hRepMid a).2 haM)
          have hv'_valid := hV₁.2.2 a v' hv'
          rw [heq]
          exact hPrependLayer0 p₁ (a :: p₂)
            (q₁'.map (layerOffset Ps 1 + ·) ++ q₂'.map (layerOffset Ps 2 + ·)) s a 1 (by simp [Ps])
            (by omega) v' (heq ▸ hp) hp₁S₀ (heq ▸ hwt) (heq ▸ hhead) rfl hjoin_p
            (by rw [hjoin_map, ← hqeq])
            (by rw [hjoin_head, hstart₁, hv', Option.map_some])
            hv'_valid.1 hv'_valid.2 (by rw [hRep₁_eq a haM ha_notS₀, hv', Option.map_some])
      · -- Subcase A: `a ∈ A \ B^in`. Then `a :: p₂` stays in `B̄^in`: lift in layer 2 (`H̄^in`).
        have hp₂_BinBar : ∀ v ∈ a :: p₂, v ∈ BinBar := by
          have hii_eq : ii - 1 + 1 = ii := by omega
          have ha_diff : a ∈ A \ inBall G A u d (ii - 1 + 1) := by
            rw [hii_eq]; exact Finset.mem_sdiff.2 ⟨haA, ha_in⟩
          exact inBall_step_of_path hnn ha_diff hp₂ hp₂A rfl hwt₂
        have ⟨hp₂BB, hwt₂_eq⟩ := isPath_induce_of_mem_of_induce hp₂ hp₂_BinBar
        have haBB : a ∈ BinBar := hp₂_BinBar a (by simp)
        obtain ⟨q', hq', hqmap, hqstart⟩ :=
          coversFromRep_head_eq_rep
            (hHinBar.2.2.2.2 (a :: p₂) hp₂BB hp₂_BinBar (by rwa [hwt₂_eq]))
            rfl ((hHinBar.2.2.2.1 a).2 haBB)
        obtain ⟨hqL, hqLmap, -⟩ := layeredProj_lift_path hGA hPs (i := 2) (by simp [Ps]) hq'
        obtain ⟨v', hv'⟩ := Option.isSome_iff_exists.1 ((hHinBar.2.2.2.1 a).2 haBB)
        have hv'_valid := hV₂.2.2 a v' hv'
        rw [heq]
        exact hPrependLayer0 p₁ (a :: p₂) (q'.map (layerOffset Ps 2 + ·)) s a 2 (by simp [Ps])
          (by omega) v' (heq ▸ hp) hp₁S₀ (heq ▸ hwt) (heq ▸ hhead) rfl hqL
          (by rw [hqLmap]; exact hqmap) (by rw [List.head?_map, hqstart, hv', Option.map_some])
          hv'_valid.1 hv'_valid.2 (by rw [hRep₂_eq a haA ha_in, hv', Option.map_some])

/-! ## Main correctness theorems (Section 4.3 and Theorem 4.5) -/

public section

/-- **Section 4.3 (Correctness of `PathCover`, per-call choices).** By strong induction on `|A|`,
for every choice family `chs`, position `pos`, and `A ⊆ Finset.range G.n`,
`pathCoverAt G d lam chs pos A` is a valid projection onto `G[A]` with all vertices mapping into
`A`, is `lam · d`-clustered, has representatives on exactly `A`, and covers every path of `G[A]`
(with vertices in `A`) of weight at most `d` with a lift starting at the representative of its first
vertex. -/
theorem pathCoverAt_correct {G : Graph} (hG : G.IsValid) (hnn : G.IsNonneg) {d lam : ℝ}
    (hd : 0 ≤ d) (hlam : 10000 * (Real.logb 2 G.n) ^ 4 ≤ lam)
    (chs : List ℕ → PathCoverChoices G d lam) (pos : List ℕ) (A : Finset ℕ)
    (hA : A ⊆ Finset.range G.n) :
    PathCoverCorrect G d lam A (pathCoverAt G d lam chs pos A) := by
  -- Strong induction on `n = A.card`, generalized over `pos`.
  suffices ∀ n (pos : List ℕ) (A : Finset ℕ), A.card = n → A ⊆ Finset.range G.n →
      PathCoverCorrect G d lam A (pathCoverAt G d lam chs pos A) from
    this A.card pos A rfl hA
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro pos A hcard hA
    have hlam_nn : 0 ≤ lam := by
      have h0 : (0 : ℝ) ≤ 10000 * (Real.logb 2 G.n) ^ 4 := by positivity
      linarith
    -- Base case `|A| = 0`.
    by_cases h0 : A.card = 0
    · have hAe : A = ∅ := Finset.card_eq_zero.1 h0
      subst hAe
      rw [pathCoverAt_empty]
      refine ⟨compactInduce_valid hG (Finset.Subset.refl _) hA, compactInduce_projIn G ∅ ∅,
        compactInduce_isClustered_of_card_le_one (by simp) (mul_nonneg hlam_nn hd), ?_, ?_⟩
      · intro v; simp [compactInduce]
      · intro p hp hmem _
        cases p with
        | nil => exact absurd rfl hp.1
        | cons a _ => exact absurd (hmem a (by simp)) (by simp)
    -- Base case `|A| = 1`.
    by_cases h1 : A.card = 1
    · rw [pathCoverAt_card_one G d lam chs pos h1]
      refine ⟨compactInduce_valid hG (Finset.Subset.refl _) hA, compactInduce_projIn G A A,
        compactInduce_isClustered_of_card_le_one (by omega) (mul_nonneg hlam_nn hd), ?_, ?_⟩
      · intro v
        by_cases hv : v ∈ A
        · simp [compactInduce_rep_of_mem G hv hv, hv]
        · simp [compactInduce_rep_eq_none G (show ¬ (v ∈ A ∧ v ∈ A) by tauto), hv]
      · intro p hp hmem _
        obtain ⟨hp', hmap, -⟩ := compactInduce_lift_path hG (repSet := A) (isPath_of_induce hp) hmem
        cases hhead : p.head? with
        | none => exact absurd (List.head?_eq_none_iff.1 hhead) hp.1
        | some s =>
          have hsA : s ∈ A := hmem s (List.mem_of_head? hhead)
          refine ⟨p.map (A.sort (· ≤ ·)).idxOf, hp', hmap, ?_⟩
          simp only [List.head?_map, hhead, Option.map_some, RepProj.repFun,
            compactInduce_rep_of_mem G hsA hsA, Option.getD_some]
    -- Recursive step: `2 ≤ A.card`, so `2 ≤ G.n` and `0 < lam`.
    have hge2 : 2 ≤ A.card := by omega
    have hn2 : 2 ≤ G.n := by
      have hle : A.card ≤ (Finset.range G.n).card := Finset.card_le_card hA
      simp only [Finset.card_range] at hle; omega
    have hlam_pos : 0 < lam := by
      have hlog1 : (1 : ℝ) ≤ Real.logb 2 G.n := by
        rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
        exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hn2)
      have hpow1 : (1 : ℝ) ≤ (Real.logb 2 G.n) ^ 4 := one_le_pow₀ hlog1
      linarith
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
    have hio1 : 1 ≤ io := one_le_iOut G A u d lam
    have hii1 : 1 ≤ ii := one_le_iIn G A u d lam
    have ⟨hio_le, hii_le⟩ := lemma_4_8 hG hnn hn2 hd hlam hu hA
    have hBoutA : Bout ⊆ A := outBall_subset_of_mem hu
    have hBinA : Bin ⊆ A := inBall_subset_of_mem hu
    have hBoutBarA : BoutBar ⊆ A := Finset.sdiff_subset
    have hBinBarA : BinBar ⊆ A := Finset.sdiff_subset
    have hBout_mono : outBall G A u d (io - 1) ⊆ Bout := outBall_mono hd (by omega)
    have hBin_mono : inBall G A u d (ii - 1) ⊆ Bin := inBall_mono hd (by omega)
    -- Step properties for `d`-paths leaving `BoutBar` or `Bin`.
    have hStep_fwd : ∀ a p, a ∈ A \ BoutBar → (G.induce A).IsPath p → (∀ v ∈ p, v ∈ A) →
        p.head? = some a → ((G.induce A).weight p : ℝ) ≤ d → ∀ v ∈ p, v ∈ Bout := by
      intro a p ha hp _ hhead hwt
      have ha_ob : a ∈ outBall G A u d (io - 1) := by
        have h1 := Finset.mem_sdiff.1 ha
        by_contra hnot
        exact h1.2 (Finset.mem_sdiff.2 ⟨h1.1, hnot⟩)
      have hio_eq : io - 1 + 1 = io := by omega
      simpa [Bout, hio_eq] using outBall_step_of_path hnn ha_ob hp hhead hwt
    have hStep_bwd : ∀ a p, a ∈ A \ Bin → (G.induce A).IsPath p → (∀ v ∈ p, v ∈ A) →
        p.head? = some a → ((G.induce A).weight p : ℝ) ≤ d → ∀ v ∈ p, v ∈ BinBar := by
      intro a p ha hp hmem hhead hwt
      have hii_eq : ii - 1 + 1 = ii := by omega
      have ha' : a ∈ A \ inBall G A u d (ii - 1 + 1) := by simpa [Bin, hii_eq] using ha
      exact inBall_step_of_path hnn ha' hp hmem hhead hwt
    by_cases hfwd : G.degSum Bout ≤ G.degSum Bin
    · -- Forward growing stops first.
      by_cases hcase1 : (G.degSum Bout : ℝ) < (1 - eps lam) * (G.degSum A : ℝ)
      · -- Case 1 (forward).
        rw [pathCoverAt_case1_fwd chs pos hd hlam_pos hA hge2 hfwd hcase1]
        have hlt_out : Bout.card < n := hcard ▸ card_outBall_lt_of_case1 hlam_pos hu hcase1
        have hlt_bar : BoutBar.card < n := hcard ▸ card_sdiff_outBall_lt hu hu_lt hd
        have ih_bar := ih BoutBar.card hlt_bar (pos ++ [0]) BoutBar rfl
          (Finset.Subset.trans hBoutBarA hA)
        have ih_out := ih Bout.card hlt_out (pos ++ [1]) Bout rfl (Finset.Subset.trans hBoutA hA)
        have hcovA : A \ BoutBar ⊆ Bout := fun v hv => by
          have h1 := Finset.mem_sdiff.1 hv
          by_contra hnot
          exact h1.2 (Finset.mem_sdiff.2 ⟨h1.1, fun h => hnot (hBout_mono h)⟩)
        exact layeredProj_two_correct hG hnn (Finset.Subset.refl A) hBoutBarA hBoutA hcovA
          (RepProj.isValid_induce_mono ih_bar.1 hBoutBarA)
          (RepProj.isValid_induce_mono ih_out.1 hBoutA)
          (fun x hx => hBoutBarA (ih_bar.2.1 x hx)) (fun x hx => hBoutA (ih_out.2.1 x hx))
          ih_bar.2.2.1 ih_out.2.2.1 ih_bar.2.2.2.1 ih_out.2.2.2.1
          (fun p hp hS hwt => by
            have ⟨hp', hw'⟩ := isPath_induce_of_mem_of_induce hp hS
            exact ih_bar.2.2.2.2 p hp' hS (by rwa [hw']))
          (fun p hp hS hwt => by
            have ⟨hp', hw'⟩ := isPath_induce_of_mem_of_induce hp hS
            exact ih_out.2.2.2.2 p hp' hS (by rwa [hw']))
          hStep_fwd
      · -- Case 2 (forward).
        rw [pathCoverAt_case2_fwd chs pos hd hA hge2 hfwd hcase1]
        have hlt_tilde : (BoutBar ∩ Bin).card < n :=
          hcard ▸ card_sdiff_outBall_inter_lt hu hu_lt hd
        have hlt_bar : BinBar.card < n := hcard ▸ card_sdiff_inBall_lt hu hu_lt hd
        have ih_tilde := ih (BoutBar ∩ Bin).card hlt_tilde (pos ++ [0]) (BoutBar ∩ Bin) rfl
          (Finset.Subset.trans (Finset.Subset.trans Finset.inter_subset_left hBoutBarA) hA)
        have ih_bar := ih BinBar.card hlt_bar (pos ++ [1]) BinBar rfl
          (Finset.Subset.trans hBinBarA hA)
        exact case2_fwd_correct hG hnn hd hA hu hio1 hii1 hio_le hii_le
          (ch.parOut_spt A hAne hA) (ch.parIn_spt A hAne hA) ih_tilde ih_bar
    · -- Backward growing stops first.
      by_cases hcase1 : (G.degSum Bin : ℝ) < (1 - eps lam) * (G.degSum A : ℝ)
      · -- Case 1 (backward).
        rw [pathCoverAt_case1_bwd chs pos hd hlam_pos hA hge2 hfwd hcase1]
        have hlt_in : Bin.card < n := hcard ▸ card_inBall_lt_of_case1 hlam_pos hu hcase1
        have hlt_bar : BinBar.card < n := hcard ▸ card_sdiff_inBall_lt hu hu_lt hd
        have ih_in := ih Bin.card hlt_in (pos ++ [0]) Bin rfl (Finset.Subset.trans hBinA hA)
        have ih_bar := ih BinBar.card hlt_bar (pos ++ [1]) BinBar rfl
          (Finset.Subset.trans hBinBarA hA)
        have hcovA : A \ Bin ⊆ BinBar := fun v hv => by
          have h1 := Finset.mem_sdiff.1 hv
          exact Finset.mem_sdiff.2 ⟨h1.1, fun h => h1.2 (hBin_mono h)⟩
        exact layeredProj_two_correct hG hnn (Finset.Subset.refl A) hBinA hBinBarA hcovA
          (RepProj.isValid_induce_mono ih_in.1 hBinA)
          (RepProj.isValid_induce_mono ih_bar.1 hBinBarA)
          (fun x hx => hBinA (ih_in.2.1 x hx)) (fun x hx => hBinBarA (ih_bar.2.1 x hx))
          ih_in.2.2.1 ih_bar.2.2.1 ih_in.2.2.2.1 ih_bar.2.2.2.1
          (fun p hp hS hwt => by
            have ⟨hp', hw'⟩ := isPath_induce_of_mem_of_induce hp hS
            exact ih_in.2.2.2.2 p hp' hS (by rwa [hw']))
          (fun p hp hS hwt => by
            have ⟨hp', hw'⟩ := isPath_induce_of_mem_of_induce hp hS
            exact ih_bar.2.2.2.2 p hp' hS (by rwa [hw']))
          hStep_bwd
      · -- Case 2 (backward): nested `Layer(H̄^out, Layer(H^mid, H̃^in))`.
        rw [pathCoverAt_case2_bwd chs pos hd hA hge2 hfwd hcase1]
        have hlt_bar : BoutBar.card < n := hcard ▸ card_sdiff_outBall_lt hu hu_lt hd
        have hlt_tilde : (Bout ∩ BinBar).card < n :=
          hcard ▸ card_inter_sdiff_inBall_lt hu hu_lt hd
        have ih_bar := ih BoutBar.card hlt_bar (pos ++ [0]) BoutBar rfl
          (Finset.Subset.trans hBoutBarA hA)
        have ih_tilde := ih (Bout ∩ BinBar).card hlt_tilde (pos ++ [1]) (Bout ∩ BinBar) rfl
          (Finset.Subset.trans (Finset.Subset.trans Finset.inter_subset_left hBoutA) hA)
        set M := Bout ∩ Bin
        set Vmid := midVertices (ch.parOut A) (ch.parIn A) u Bout Bin
        set Hmid := midGraph G (ch.parOut A) (ch.parIn A) u Bout Bin
        have hVmidA : Vmid ⊆ A :=
          midVertices_subset hG hnn hu hu_lt hd (ch.parOut_spt A hAne hA) (ch.parIn_spt A hAne hA)
        have hMVmid : M ⊆ Vmid := inter_subset_midVertices (ch.parOut A) (ch.parIn A) u Bout Bin
        have hRepMid : ∀ v, (Hmid.rep v).isSome ↔ v ∈ M := by
          intro v
          by_cases hv : v ∈ M
          · have h1 : Hmid.rep v = some ((Vmid.sort (· ≤ ·)).idxOf v) :=
              compactInduce_rep_of_mem G hv (hMVmid hv)
            simp [h1, hv]
          · have h1 : Hmid.rep v = none :=
              compactInduce_rep_eq_none G (show ¬ (v ∈ M ∧ v ∈ Vmid) by tauto)
            simp [h1, hv]
        -- Inner layer `H^out = Layer([H^mid, H̃^in] → G[A])` is a full cover of `G[B^out]`.
        have hcovBout : Bout \ M ⊆ Bout ∩ BinBar := fun v hv => by
          have ⟨hv1, hv2⟩ := Finset.mem_sdiff.1 hv
          have hv_notBin : v ∉ Bin := fun h => hv2 (Finset.mem_inter.2 ⟨hv1, h⟩)
          exact Finset.mem_inter.2 ⟨hv1, Finset.mem_sdiff.2 ⟨hBoutA hv1, fun h => hv_notBin (hBin_mono h)⟩⟩
        have hInner := layeredProj_two_correct hG hnn hBoutA Finset.inter_subset_left
          Finset.inter_subset_left hcovBout
          (compactInduce_valid hG hVmidA (Finset.Subset.trans hVmidA hA))
          (RepProj.isValid_induce_mono ih_tilde.1 (Finset.Subset.trans Finset.inter_subset_left hBoutA))
          (fun x hx => hVmidA (compactInduce_projIn G Vmid M x hx))
          (fun x hx => hBoutA (Finset.inter_subset_left (ih_tilde.2.1 x hx)))
          (midGraph_isClustered hG hnn hu hu_lt hd (ch.parOut_spt A hAne hA) (ch.parIn_spt A hAne hA)
            hio_le hii_le)
          ih_tilde.2.2.1 hRepMid ih_tilde.2.2.2.1
          (fun p hp hM _ => by
            obtain ⟨hp', hmap, -⟩ := compactInduce_lift_path hG (repSet := M)
              (isPath_of_induce hp) (fun v hv => hMVmid (hM v hv))
            cases hhead : p.head? with
            | none => exact absurd (List.head?_eq_none_iff.1 hhead) hp.1
            | some s =>
              have hsM : s ∈ M := hM s (List.mem_of_head? hhead)
              refine ⟨p.map (Vmid.sort (· ≤ ·)).idxOf, hp', hmap, ?_⟩
              simp only [List.head?_map, hhead, Option.map_some, RepProj.repFun,
                compactInduce_rep_of_mem G hsM (hMVmid hsM), Option.getD_some])
          (fun p hp hS hwt => by
            have ⟨hp', hw'⟩ := isPath_induce_of_mem_of_induce hp hS
            exact ih_tilde.2.2.2.2 p hp' hS (by rwa [hw']))
          (fun a p ha hp hB hhead hwt v hv => by
            have ⟨haB, haNotM⟩ := Finset.mem_sdiff.1 ha
            have haNotBin : a ∉ Bin := fun h => haNotM (Finset.mem_inter.2 ⟨haB, h⟩)
            have ⟨hpA, hwA⟩ := isPath_induce_of_mem_of_induce (B := A) hp (fun w hw => hBoutA (hB w hw))
            have hvBB := hStep_bwd a p (Finset.mem_sdiff.2 ⟨hBoutA haB, haNotBin⟩)
              hpA (fun w hw => hBoutA (hB w hw)) hhead (by rwa [hwA]) v hv
            exact Finset.mem_inter.2 ⟨hB v hv, hvBB⟩)
        -- Outer layer `Layer([H̄^out, H^out] → G[A])` is a full cover of `G[A]`.
        have hcovA : A \ BoutBar ⊆ Bout := fun v hv => by
          have h1 := Finset.mem_sdiff.1 hv
          by_contra hnot
          exact h1.2 (Finset.mem_sdiff.2 ⟨h1.1, fun h => hnot (hBout_mono h)⟩)
        exact layeredProj_two_correct hG hnn (Finset.Subset.refl A) hBoutBarA hBoutA hcovA
          (RepProj.isValid_induce_mono ih_bar.1 hBoutBarA) hInner.1
          (fun x hx => hBoutBarA (ih_bar.2.1 x hx)) hInner.2.1
          ih_bar.2.2.1 hInner.2.2.1 ih_bar.2.2.2.1 hInner.2.2.2.1
          (fun p hp hS hwt => by
            have ⟨hp', hw'⟩ := isPath_induce_of_mem_of_induce hp hS
            exact ih_bar.2.2.2.2 p hp' hS (by rwa [hw']))
          (fun p hp hS hwt => by
            have ⟨hp', hw'⟩ := isPath_induce_of_mem_of_induce hp hS
            exact hInner.2.2.2.2 p hp' hS (by rwa [hw']))
          hStep_fwd

/-- **Section 4.3 (Correctness of `PathCover`).** Special case of `pathCoverAt_correct` for a fixed
choice `ch` across all calls. -/
theorem pathCover_correct {G : Graph} (hG : G.IsValid) (hnn : G.IsNonneg) {d lam : ℝ}
    (hd : 0 ≤ d) (hlam : 10000 * (Real.logb 2 G.n) ^ 4 ≤ lam)
    (ch : PathCoverChoices G d lam) (A : Finset ℕ) (hA : A ⊆ Finset.range G.n) :
    PathCoverCorrect G d lam A (pathCover G d lam ch A) :=
  pathCoverAt_correct hG hnn hd hlam (fun _ => ch) [] A hA

/-- **Theorem 4.5 (correctness part, per-call choices).** Calling `pathCoverAt` on `Finset.range G.n`
produces a valid graph `P.graph` that is a `d`-path cover of `G` with diameter slack `lam` and
representatives of all vertices of `G`, such that every simple path of length at most `d` has a
lift starting at the representative of its first vertex (`G.IsRepPathCover`). -/
theorem theorem_4_5_correct_at {G : Graph} (hG : G.IsValid) (hnn : G.IsNonneg) {d lam : ℝ}
    (hd : 0 ≤ d) (hlam : 10000 * (Real.logb 2 G.n) ^ 4 ≤ lam)
    (chs : List ℕ → PathCoverChoices G d lam) (pos : List ℕ) :
    let P := pathCoverAt G d lam chs pos (Finset.range G.n)
    P.graph.IsValid ∧ G.IsRepPathCover P.graph P.proj P.repFun d lam := by
  intro P
  have hcorr := pathCoverAt_correct hG hnn hd hlam chs pos (Finset.range G.n) (Finset.Subset.refl _)
  have hPvalidG : P.IsValid G := RepProj.isValid_of_induce hcorr.1
  have hReps : P.graph.HasReps P.proj P.repFun {v | v < G.n} :=
    RepProj.hasReps_of_isValid hPvalidG fun v hv => (hcorr.2.2.2.1 v).2 (Finset.mem_range.2 hv)
  have hCovRep : ∀ p, G.IsSimplePath p → (G.weight p : ℝ) ≤ d →
      P.graph.CoversFromRep P.proj P.repFun p := by
    intro p hp hwt
    have hmem : ∀ v ∈ p, v ∈ Finset.range G.n := fun v hv => Finset.mem_range.2 (hp.1.lt_n hv)
    have hpA : (G.induce (Finset.range G.n)).IsPath p := isPath_induce_of_mem hp.1 hmem
    have hwtA : ((G.induce (Finset.range G.n)).weight p : ℝ) ≤ d := by
      rw [weight_induce hmem]; exact hwt
    exact hcorr.2.2.2.2 p hpA hmem hwtA
  have hCov : G.IsPathCovering P.graph P.proj d := fun p hp hwt => by
    obtain ⟨p', hp', hmap, -⟩ := hCovRep p hp hwt
    exact ⟨p', hp', hmap⟩
  exact ⟨hPvalidG.1, ⟨hPvalidG.2.1, hCov, hcorr.2.2.1⟩, hReps, hCovRep⟩

/-- **Theorem 4.5 (correctness part).** Special case of `theorem_4_5_correct_at` for a fixed choice
`ch` across all calls. -/
theorem theorem_4_5_correct {G : Graph} (hG : G.IsValid) (hnn : G.IsNonneg) {d lam : ℝ}
    (hd : 0 ≤ d) (hlam : 10000 * (Real.logb 2 G.n) ^ 4 ≤ lam)
    (ch : PathCoverChoices G d lam) :
    let P := pathCover G d lam ch (Finset.range G.n)
    P.graph.IsValid ∧ G.IsRepPathCover P.graph P.proj P.repFun d lam :=
  theorem_4_5_correct_at hG hnn hd hlam (fun _ => ch) []

end

end NegSSSP.PathCover
