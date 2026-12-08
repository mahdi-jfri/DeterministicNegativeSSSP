module

public import NegSSSP.Dijkstra.Step
public import NegSSSP.Dijkstra.NonnegSSSP
public import NegSSSP.PathCover.Growing

/-!
# Abstract interleaved ball growing for Section 4.2

This file develops the integer-parameter stopping indices and abstract growing invariants used by
the Word-RAM interleaved ball-growing procedures (`GrowStep.lean`, `GrowInterleave.lean`,
`GrowRead.lean`):

* `stopOut G A u d a b` and `stopIn G A u d a b`: the smallest `i ≥ 1` such that
  `a * G.degSum (ball i) ≤ b * G.degSum (ball (i - 1))` (with integer radius step `d : ℕ` and
  `1 ≤ a ≤ b`). Existence, minimality, word-size bounds (`stopOut_mul_d_le`, `stopOut_le`), and
  symmetry `stopOut G.reverse A u d a b = stopIn G A u d a b`.
* `SameGraph` bridges (`representsGraph_of_sameGraph`, `validOff2_sameGraph_reverse`,
  `validOff2_reverse_sameGraph`) connecting `NegSSSP.Wram.wadjNat` on `G` and `Grev`
  (`SameGraph Grev G.reverse`) directly to `RepresentsGraph` and `ValidOff2`.
* `GrowSide`, `growSideInit`, `GrowSideInv`: single-side growing invariant with exact `accesses`
  accounting (`done_accesses_eq`, `not_done_accesses_lt`, `deg_zero_sett_nil`), step preservation
  across `dijStep` (`after_dijStep`) and `O(1)` shell-advance (`checkShell`), ball/inner-ball
  extraction (`prevBall_filter`), and shortest-path tree proofs (`isSPT_out`, `isSPT_in`) matching
  `PathCoverChoices`.
-/

@[expose] public section

namespace NegSSSP.Dijkstra

open NegSSSP NegSSSP.PathCover NegSSSP.Wram WordRAM.Std

/-! ### `SameGraph` bridges for `RepresentsGraph` and `ValidOff2` -/

/-- If `SameGraph G₁ G₂`, then `graphWAdj G₁` represents `G₂`. -/
theorem representsGraph_of_sameGraph {G₁ G₂ : Graph} (h : SameGraph G₁ G₂)
    (hv₂ : G₂.IsValid) (hn₂ : G₂.IsNonneg) :
    RepresentsGraph G₂ (graphWAdj G₁) := by
  have hv₁ : G₁.IsValid := h.isValid.mpr hv₂
  have hn₁ : G₁.IsNonneg := h.isNonneg.mpr hn₂
  have hrep₁ := representsGraph_graphWAdj hv₁ hn₁
  refine ⟨?_, ?_, ?_⟩
  · intro u hu e he
    rw [← h.1] at hu ⊢
    exact hrep₁.1 u hu e he
  · intro u hu v c
    rw [← h.1] at hu
    rw [hrep₁.2.1 u hu v c, h.2.mem_iff]
  · intro u hu
    rw [← h.1] at hu
    rw [hrep₁.2.2 u hu, h.outDeg u]

/-- Secondary offsets from any `Grev` with `SameGraph Grev G.reverse` give `G.inDeg`. -/
theorem validOff2_sameGraph_reverse {G Grev : Graph} (hrev : SameGraph Grev G.reverse)
    (hv : G.IsValid) (hn : G.IsNonneg) :
    ValidOff2 G.n (offsets G.n (adjOfW (graphWAdj Grev))) G.inDeg := by
  have hrep : RepresentsGraph G.reverse (graphWAdj Grev) :=
    representsGraph_of_sameGraph hrev hv.reverse (Graph.isNonneg_reverse hn)
  have h1 := validOff2_offsets G.n (graphWAdj Grev)
  refine ⟨h1.1, fun v hv' => ?_⟩
  obtain ⟨hle, heq⟩ := h1.2 v hv'
  dsimp only at heq
  rw [hrep.2.2 v hv', Graph.outDeg_reverse] at heq
  exact ⟨hle, heq⟩

/-- Secondary offsets from `G` give `G.reverse.inDeg` (= `G.outDeg`). -/
theorem validOff2_reverse_self {G : Graph} (hv : G.IsValid) (hn : G.IsNonneg) :
    ValidOff2 G.reverse.n (offsets G.n (adjOfW (graphWAdj G))) G.reverse.inDeg := by
  have hrep : RepresentsGraph G (graphWAdj G) := representsGraph_graphWAdj hv hn
  have h1 := validOff2_offsets G.n (graphWAdj G)
  refine ⟨h1.1, fun v hv' => ?_⟩
  obtain ⟨hle, heq⟩ := h1.2 v hv'
  dsimp only at heq
  rw [hrep.2.2 v hv', ← Graph.inDeg_reverse] at heq
  exact ⟨hle, heq⟩

/-- `wadjNat` on `Grev` (with `SameGraph Grev G.reverse`) equals `Dijkstra.wadj` at size `G.n`. -/
theorem wadjNat_sameGraph_eq {o b wt : ℕ} {G₁ G₂ : Graph} (h : SameGraph G₁ G₂) :
    NegSSSP.Wram.wadjNat o b wt G₁ = NegSSSP.Dijkstra.wadj o b wt G₂.n (graphWAdj G₁) := by
  rw [wadjNat_eq_dijWadj, h.1]

/-- Out-balls of `G.reverse` equal in-balls of `G`. -/
theorem outBall_reverse {G : Graph} (hv : G.IsValid) (A : Finset ℕ) (u : ℕ) (d : ℝ) (i : ℕ) :
    outBall G.reverse A u d i = inBall G A u d i := by
  unfold outBall inBall
  rw [Graph.reverse_induce, (hv.induce A).ballIn_eq_ballOut_reverse]

/-! ### Integer stopping indices `stopOut` and `stopIn` -/

/-- Integer stopping index for forward ball growing: the smallest `i ≥ 1` such that
`a * G.degSum (outBall G A u d i) ≤ b * G.degSum (outBall G A u d (i - 1))`. -/
noncomputable def stopOut (G : Graph) (A : Finset ℕ) (u d a b : ℕ) : ℕ :=
  open Classical in
  if h : ∃ i, 1 ≤ i ∧
      a * G.degSum (outBall G A u (d : ℝ) i) ≤
        b * G.degSum (outBall G A u (d : ℝ) (i - 1)) then
    Nat.find h
  else 1

/-- Integer stopping index for backward ball growing: the smallest `i ≥ 1` such that
`a * G.degSum (inBall G A u d i) ≤ b * G.degSum (inBall G A u d (i - 1))`. -/
noncomputable def stopIn (G : Graph) (A : Finset ℕ) (u d a b : ℕ) : ℕ :=
  open Classical in
  if h : ∃ i, 1 ≤ i ∧
      a * G.degSum (inBall G A u (d : ℝ) i) ≤
        b * G.degSum (inBall G A u (d : ℝ) (i - 1)) then
    Nat.find h
  else 1

/-- Monotonicity of `outBall` in the radius index `i`. -/
theorem outBall_mono_nat (G : Graph) (A : Finset ℕ) (u d : ℕ) {i j : ℕ} (hij : i ≤ j) :
    outBall G A u (d : ℝ) i ⊆ outBall G A u (d : ℝ) j := by
  intro v hv
  simp only [outBall, Graph.mem_ballOut_iff] at hv ⊢
  refine ⟨hv.1, le_trans hv.2 (EReal.coe_le_coe_iff.mpr ?_)⟩
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hij) (Nat.cast_nonneg d)

/-- Every vertex in `outBall G A u d i` reaches `u`'s ball at distance at most `(G.n - 1) * G.maxWeight`,
so `outBall` stabilizes once `k * d ≥ (G.n - 1) * G.maxWeight`. -/
theorem outBall_eq_of_ge_diam {G : Graph} (hn : G.IsNonneg) (A : Finset ℕ) (u d k : ℕ)
    (hk : (G.n - 1) * G.maxWeight ≤ k * d) :
    outBall G A u (d : ℝ) (k + 1) = outBall G A u (d : ℝ) k := by
  apply Finset.Subset.antisymm _ (outBall_mono_nat G A u d (Nat.le_succ k))
  intro v hv
  simp only [outBall, Graph.mem_ballOut_iff] at hv ⊢
  refine ⟨hv.1, ?_⟩
  have hreach : (G.induce A).Reaches u v :=
    Graph.dist_lt_top_iff.mp (lt_of_le_of_lt hv.2 (EReal.coe_lt_top _))
  obtain ⟨p, hp⟩ := hreach
  obtain ⟨q, hq, hnd, -, -⟩ :
      ∃ q, (G.induce A).IsPathFromTo u v q ∧ q.Nodup ∧
        (G.induce A).weight q ≤ (G.induce A).weight p ∧ ∀ x ∈ q, x ∈ p := by
    rcases Graph.exists_simple_or_negCycle hp with hsimp | ⟨c, hc, _⟩
    · exact hsimp
    · exact absurd hc (Graph.no_negCycle_of_isNonneg (Graph.isNonneg_induce hn A) c)
  have hwt : (G.induce A).weight q ≤ ((G.n - 1 : ℕ) : ℤ) * ((G.induce A).maxWeight : ℤ) :=
    Graph.weight_le_of_simple_path hq.1 hnd
  have hmw : (G.induce A).maxWeight ≤ G.maxWeight := Graph.maxWeight_induce_le G A
  have hle_int : (G.induce A).weight q ≤ ((k * d : ℕ) : ℤ) := by
    have h1 : ((G.n - 1 : ℕ) : ℤ) * ((G.induce A).maxWeight : ℤ) ≤
        ((G.n - 1 : ℕ) : ℤ) * (G.maxWeight : ℤ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hmw) (Int.natCast_nonneg _)
    have h2 : ((G.n - 1 : ℕ) : ℤ) * (G.maxWeight : ℤ) ≤ ((k * d : ℕ) : ℤ) := by
      exact_mod_cast hk
    omega
  refine le_trans (Graph.dist_le_weight hq) ?_
  have hcast : ((k : ℝ) * (d : ℝ)) = ((k * d : ℕ) : ℝ) := by push_cast; rfl
  rw [hcast]
  exact_mod_cast hle_int

/-- Forward integer stopping index always exists when `a ≤ b`. -/
theorem exists_stopOut {G : Graph} (hn : G.IsNonneg) (A : Finset ℕ) (u d a b : ℕ)
    (hab : a ≤ b) :
    ∃ i, 1 ≤ i ∧
      a * G.degSum (outBall G A u (d : ℝ) i) ≤
        b * G.degSum (outBall G A u (d : ℝ) (i - 1)) := by
  by_cases hd : d = 0
  · subst hd
    refine ⟨1, le_rfl, ?_⟩
    have heq : outBall G A u ((0 : ℕ) : ℝ) 1 = outBall G A u ((0 : ℕ) : ℝ) 0 := by
      simp [outBall]
    rw [Nat.sub_self, heq]
    exact Nat.mul_le_mul_right _ hab
  · let k := (G.n - 1) * G.maxWeight / d + 1
    have hk : (G.n - 1) * G.maxWeight ≤ k * d := by
      have hdpos : 0 < d := Nat.pos_of_ne_zero hd
      have hdiv := Nat.div_add_mod ((G.n - 1) * G.maxWeight) d
      have hmod := Nat.mod_lt ((G.n - 1) * G.maxWeight) hdpos
      dsimp only [k]
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm _ d]
      omega
    refine ⟨k + 1, Nat.succ_le_succ (Nat.zero_le _), ?_⟩
    rw [Nat.add_sub_cancel, outBall_eq_of_ge_diam hn A u d k hk]
    exact Nat.mul_le_mul_right _ hab

/-- `stopOut` on `G.reverse` equals `stopIn` on `G`. -/
theorem stopOut_reverse {G : Graph} (hv : G.IsValid) (A : Finset ℕ) (u d a b : ℕ) :
    stopOut G.reverse A u d a b = stopIn G A u d a b := by
  have heq : ∀ i, G.reverse.degSum (outBall G.reverse A u (d : ℝ) i) =
      G.degSum (inBall G A u (d : ℝ) i) := fun i => by
    rw [Graph.degSum_reverse, outBall_reverse hv]
  have hiff : ∀ i,
      (1 ≤ i ∧ a * G.reverse.degSum (outBall G.reverse A u (d : ℝ) i) ≤
        b * G.reverse.degSum (outBall G.reverse A u (d : ℝ) (i - 1))) ↔
      (1 ≤ i ∧ a * G.degSum (inBall G A u (d : ℝ) i) ≤
        b * G.degSum (inBall G A u (d : ℝ) (i - 1))) := fun i => by
    rw [heq i, heq (i - 1)]
  unfold stopOut stopIn
  split_ifs with h1 h2 h2
  · exact Nat.find_congr' (hiff _)
  · exfalso; obtain ⟨i, hi⟩ := h1; exact h2 ⟨i, (hiff i).mp hi⟩
  · exfalso; obtain ⟨i, hi⟩ := h2; exact h1 ⟨i, (hiff i).mpr hi⟩
  · rfl

/-- Backward integer stopping index always exists when `G.IsValid`, `G.IsNonneg`, and `a ≤ b`. -/
theorem exists_stopIn {G : Graph} (hv : G.IsValid) (hn : G.IsNonneg) (A : Finset ℕ) (u d a b : ℕ)
    (hab : a ≤ b) :
    ∃ i, 1 ≤ i ∧
      a * G.degSum (inBall G A u (d : ℝ) i) ≤
        b * G.degSum (inBall G A u (d : ℝ) (i - 1)) := by
  obtain ⟨i, hi1, hi2⟩ := exists_stopOut (Graph.isNonneg_reverse hn) A u d a b hab
  refine ⟨i, hi1, ?_⟩
  rwa [Graph.degSum_reverse, Graph.degSum_reverse, outBall_reverse hv, outBall_reverse hv] at hi2

theorem one_le_stopOut (G : Graph) (A : Finset ℕ) (u d a b : ℕ) :
    1 ≤ stopOut G A u d a b := by
  unfold stopOut
  split_ifs with h
  · exact (Nat.find_spec h).1
  · exact le_rfl

theorem one_le_stopIn (G : Graph) (A : Finset ℕ) (u d a b : ℕ) :
    1 ≤ stopIn G A u d a b := by
  unfold stopIn
  split_ifs with h
  · exact (Nat.find_spec h).1
  · exact le_rfl

theorem stopOut_spec {G : Graph} (hn : G.IsNonneg) (A : Finset ℕ) (u d a b : ℕ) (hab : a ≤ b) :
    a * G.degSum (outBall G A u (d : ℝ) (stopOut G A u d a b)) ≤
      b * G.degSum (outBall G A u (d : ℝ) (stopOut G A u d a b - 1)) := by
  have hex := exists_stopOut hn A u d a b hab
  unfold stopOut
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  exact (Nat.find_spec hex).2

theorem lt_stopOut_gt {G : Graph} (hn : G.IsNonneg) (A : Finset ℕ) (u d a b : ℕ) (hab : a ≤ b)
    {i : ℕ} (hi1 : 1 ≤ i) (hi : i < stopOut G A u d a b) :
    b * G.degSum (outBall G A u (d : ℝ) (i - 1)) <
      a * G.degSum (outBall G A u (d : ℝ) i) := by
  have hex := exists_stopOut hn A u d a b hab
  unfold stopOut at hi
  rw [dite_eq_left_of_eq_true (eq_true hex)] at hi
  have hmin := Nat.find_min hex hi
  push Not at hmin
  exact hmin hi1

theorem stopIn_spec {G : Graph} (hv : G.IsValid) (hn : G.IsNonneg) (A : Finset ℕ) (u d a b : ℕ)
    (hab : a ≤ b) :
    a * G.degSum (inBall G A u (d : ℝ) (stopIn G A u d a b)) ≤
      b * G.degSum (inBall G A u (d : ℝ) (stopIn G A u d a b - 1)) := by
  have hex := exists_stopIn hv hn A u d a b hab
  unfold stopIn
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  exact (Nat.find_spec hex).2

theorem lt_stopIn_gt {G : Graph} (hv : G.IsValid) (hn : G.IsNonneg) (A : Finset ℕ) (u d a b : ℕ)
    (hab : a ≤ b) {i : ℕ} (hi1 : 1 ≤ i) (hi : i < stopIn G A u d a b) :
    b * G.degSum (inBall G A u (d : ℝ) (i - 1)) <
      a * G.degSum (inBall G A u (d : ℝ) i) := by
  have hex := exists_stopIn hv hn A u d a b hab
  unfold stopIn at hi
  rw [dite_eq_left_of_eq_true (eq_true hex)] at hi
  have hmin := Nat.find_min hex hi
  push Not at hmin
  exact hmin hi1

/-- Upper bound on `stopOut * d` for word-size arithmetic. -/
theorem stopOut_mul_d_le {G : Graph} (hn : G.IsNonneg) (A : Finset ℕ) (u d a b : ℕ)
    (hab : a ≤ b) :
    stopOut G A u d a b * d ≤ (G.n - 1) * G.maxWeight + 2 * d := by
  have hex := exists_stopOut hn A u d a b hab
  unfold stopOut
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  by_cases hd : d = 0
  · subst hd; simp
  · let k := (G.n - 1) * G.maxWeight / d + 1
    have hdpos : 0 < d := Nat.pos_of_ne_zero hd
    have hk : (G.n - 1) * G.maxWeight ≤ k * d := by
      have hdiv := Nat.div_add_mod ((G.n - 1) * G.maxWeight) d
      have hmod := Nat.mod_lt ((G.n - 1) * G.maxWeight) hdpos
      dsimp only [k]
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm _ d]
      omega
    have hsat : 1 ≤ k + 1 ∧
        a * G.degSum (outBall G A u (d : ℝ) (k + 1)) ≤
          b * G.degSum (outBall G A u (d : ℝ) (k + 1 - 1)) := by
      refine ⟨Nat.succ_le_succ (Nat.zero_le _), ?_⟩
      rw [Nat.add_sub_cancel, outBall_eq_of_ge_diam hn A u d k hk]
      exact Nat.mul_le_mul_right _ hab
    have hle : Nat.find hex ≤ k + 1 := Nat.find_min' hex hsat
    have hkd : (k + 1) * d ≤ (G.n - 1) * G.maxWeight + 2 * d := by
      have hdiv := Nat.div_mul_le_self ((G.n - 1) * G.maxWeight) d
      dsimp only [k]
      nlinarith
    exact le_trans (Nat.mul_le_mul_right d hle) hkd

/-- Upper bound on `stopOut` itself for word-size arithmetic. -/
theorem stopOut_le {G : Graph} (hn : G.IsNonneg) (A : Finset ℕ) (u d a b : ℕ) (hab : a ≤ b) :
    stopOut G A u d a b ≤ (G.n - 1) * G.maxWeight + 2 := by
  have hex := exists_stopOut hn A u d a b hab
  unfold stopOut
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  by_cases hd : d = 0
  · subst hd
    have h1 : 1 ≤ 1 ∧ a * G.degSum (outBall G A u ((0 : ℕ) : ℝ) 1) ≤
        b * G.degSum (outBall G A u ((0 : ℕ) : ℝ) (1 - 1)) := by
      refine ⟨le_rfl, ?_⟩
      have heq : outBall G A u ((0 : ℕ) : ℝ) 1 = outBall G A u ((0 : ℕ) : ℝ) 0 := by simp [outBall]
      rw [Nat.sub_self, heq]
      exact Nat.mul_le_mul_right _ hab
    have := Nat.find_min' hex h1
    omega
  · let k := (G.n - 1) * G.maxWeight / d + 1
    have hdpos : 0 < d := Nat.pos_of_ne_zero hd
    have hk : (G.n - 1) * G.maxWeight ≤ k * d := by
      have hdiv := Nat.div_add_mod ((G.n - 1) * G.maxWeight) d
      have hmod := Nat.mod_lt ((G.n - 1) * G.maxWeight) hdpos
      dsimp only [k]
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm _ d]
      omega
    have hsat : 1 ≤ k + 1 ∧
        a * G.degSum (outBall G A u (d : ℝ) (k + 1)) ≤
          b * G.degSum (outBall G A u (d : ℝ) (k + 1 - 1)) := by
      refine ⟨Nat.succ_le_succ (Nat.zero_le _), ?_⟩
      rw [Nat.add_sub_cancel, outBall_eq_of_ge_diam hn A u d k hk]
      exact Nat.mul_le_mul_right _ hab
    have hle : Nat.find hex ≤ k + 1 := Nat.find_min' hex hsat
    have hk_le : (G.n - 1) * G.maxWeight / d ≤ (G.n - 1) * G.maxWeight := Nat.div_le_self _ _
    omega

/-! ### Out-ball characterization without `st.L ≤ r` -/

/-- When `scanning = false`, if all settled vertices already lie in `ballOut (G.induce A) u r` and
either the heap is empty or every unsettled key exceeds `r`, then `sett.toFinset` equals
`ballOut (G.induce A) u r`. -/
theorem DijInv.settled_eq_ballOut_of_sub {G : Graph} {W : ℕ → List (ℕ × ℕ)} {extraDeg : ℕ → ℕ}
    {A : Finset ℕ} {u : ℕ} {st : DijCore} (h : DijInv G W extraDeg A u st)
    (hns : st.scanning = false) {r : ℕ}
    (hsub : st.sett.toFinset ⊆ (G.induce A).ballOut u (r : ℝ))
    (hstop : st.heapEmpty ∨ ∀ w dw, w ∉ st.sett → st.tent w = some dw → r < dw) :
    st.sett.toFinset = (G.induce A).ballOut u (r : ℝ) := by
  apply Finset.Subset.antisymm hsub
  intro v hv
  rw [Graph.mem_ballOut_iff] at hv
  rw [List.mem_toFinset]
  by_contra hnv
  rcases hstop with hemp | hgt
  · rw [h.dist_eq_top_of_empty hns hemp hnv] at hv
    exact not_le_of_gt (EReal.coe_lt_top (r : ℝ)) hv.2
  · let K := max st.L (r + 1)
    have hK : ∀ w dw, w ∉ st.sett → st.tent w = some dw → K ≤ dw := by
      intro w dw hnw htw
      exact max_le (h.unsettled_ge w dw hnw htw) (hgt w dw hnw htw)
    have hlb := h.dist_of_unsettled hns (le_max_left _ _) hK hnv
    have hle : ((K : ℝ) : EReal) ≤ ((r : ℝ) : EReal) := le_trans hlb hv.2
    rw [EReal.coe_le_coe_iff] at hle
    have hKr : K ≤ r := by exact_mod_cast hle
    have : r + 1 ≤ K := le_max_right _ _
    omega

/-! ### Abstract single-side growing state and invariant -/

/-- Abstract state of one growing side (either out-side on `G` or in-side on `G.reverse`). -/
structure GrowSide where
  core : DijCore
  idx : ℕ
  prevDeg : ℕ
  done : Bool

/-- Initial growing state at pivot `u`. -/
def growSideInit (u : ℕ) : GrowSide where
  core := dijCoreInit u
  idx := 0
  prevDeg := 0
  done := false

/-- Whether the heap has no unsettled vertex with key at most `r`. -/
def DijCore.shellDone (st : DijCore) (r : ℕ) : Prop :=
  st.heapEmpty ∨ ∀ w dw, w ∉ st.sett → st.tent w = some dw → r < dw

/-- Single-side growing invariant on `G[A]` from `u` with radius step `d` and ratio `b / a`. -/
structure GrowSideInv (G : Graph) (W : ℕ → List (ℕ × ℕ)) (A : Finset ℕ) (u d a b : ℕ)
    (gs : GrowSide) : Prop where
  dij : DijInv G W G.inDeg A u gs.core
  hasWork : gs.core.scanning = true → gs.core.hasWork W
  a_pos : 1 ≤ a
  ab_le : a ≤ b
  idx_le : gs.idx ≤ stopOut G A u d a b
  sett_sub : gs.core.sett.toFinset ⊆ outBall G A u (d : ℝ) gs.idx
  prevDeg_eq : 1 ≤ gs.idx → gs.prevDeg = G.degSum (outBall G A u (d : ℝ) (gs.idx - 1))
  prev_sub : 1 ≤ gs.idx → outBall G A u (d : ℝ) (gs.idx - 1) ⊆ gs.core.sett.toFinset
  done_spec : gs.done = true →
    gs.idx = stopOut G A u d a b ∧ gs.core.scanning = false ∧
    gs.core.shellDone (gs.idx * d)
  not_done_spec : gs.done = false →
    gs.core.scanning = true ∨
    ∃ w dw, w ∉ gs.core.sett ∧ gs.core.tent w = some dw ∧ dw ≤ gs.idx * d

/-- Initialization preserves `GrowSideInv`. -/
theorem growSideInv_init {G : Graph} {W : ℕ → List (ℕ × ℕ)} {A : Finset ℕ} {u d a b : ℕ}
    (hv : G.IsValid) (hn : G.IsNonneg) (hrep : RepresentsGraph G W)
    (hu : u < G.n) (huA : u ∈ A) (ha : 1 ≤ a) (hab : a ≤ b) :
    GrowSideInv G W A u d a b (growSideInit u) where
  dij := dijInv_init G.inDeg hv hn hrep hu huA
  hasWork := by simp [growSideInit, dijCoreInit]
  a_pos := ha
  ab_le := hab
  idx_le := Nat.zero_le _
  sett_sub := by simp [growSideInit, dijCoreInit]
  prevDeg_eq := by simp [growSideInit]
  prev_sub := by simp [growSideInit]
  done_spec := by simp [growSideInit]
  not_done_spec := fun _ => Or.inr ⟨u, 0, by simp [growSideInit, dijCoreInit],
    by simp [growSideInit, dijCoreInit], by simp [growSideInit]⟩

/-- When finished, the settled set is exactly `outBall G A u d (stopOut G A u d a b)`. -/
theorem GrowSideInv.done_sett_eq {G : Graph} {W : ℕ → List (ℕ × ℕ)} {A : Finset ℕ}
    {u d a b : ℕ} {gs : GrowSide} (h : GrowSideInv G W A u d a b gs) (hd : gs.done = true) :
    gs.core.sett.toFinset = outBall G A u (d : ℝ) (stopOut G A u d a b) := by
  obtain ⟨hidx, hns, hsd⟩ := h.done_spec hd
  have hcast : ((gs.idx * d : ℕ) : ℝ) = (gs.idx : ℝ) * (d : ℝ) := by push_cast; rfl
  have hsub : gs.core.sett.toFinset ⊆ (G.induce A).ballOut u ((gs.idx * d : ℕ) : ℝ) := by
    rw [hcast]; exact h.sett_sub
  have heq := h.dij.settled_eq_ballOut_of_sub hns hsub hsd
  rw [hcast] at heq
  simpa [outBall, hidx] using heq

/-- When finished, `gs.core.accesses` equals `G.degSum (outBall G A u d (stopOut ...))`. -/
theorem GrowSideInv.done_accesses_eq {G : Graph} {W : ℕ → List (ℕ × ℕ)} {A : Finset ℕ}
    {u d a b : ℕ} {gs : GrowSide} (h : GrowSideInv G W A u d a b gs) (hd : gs.done = true) :
    gs.core.accesses = G.degSum (outBall G A u (d : ℝ) (stopOut G A u d a b)) := by
  obtain ⟨-, hns, -⟩ := h.done_spec hd
  rw [h.dij.degSum_eq.1 hns, h.done_sett_eq hd]

/-- When finished, the pivot `u` is settled. -/
theorem GrowSideInv.done_src_mem {G : Graph} {W : ℕ → List (ℕ × ℕ)} {A : Finset ℕ}
    {u d a b : ℕ} {gs : GrowSide} (h : GrowSideInv G W A u d a b gs) (hd : gs.done = true) :
    u ∈ gs.core.sett := by
  rw [← List.mem_toFinset, h.done_sett_eq hd, outBall, Graph.mem_ballOut_iff]
  refine ⟨h.dij.src_lt, ?_⟩
  have h0 : (G.induce A).dist u u ≤ 0 := Graph.dist_self_le_zero h.dij.src_lt
  refine le_trans h0 ?_
  have hnn : (0 : ℝ) ≤ (stopOut G A u d a b : ℝ) * (d : ℝ) := by positivity
  exact_mod_cast hnn

/-- While not finished and `G.deg u > 0`, `gs.core.accesses` is strictly less than
`G.degSum (outBall ... stopOut)`. -/
theorem GrowSideInv.not_done_accesses_lt {G : Graph} {W : ℕ → List (ℕ × ℕ)} {A : Finset ℕ}
    {u d a b : ℕ} {gs : GrowSide} (h : GrowSideInv G W A u d a b gs)
    (hnd : gs.done = false) (hdeg : 0 < G.deg u) :
    gs.core.accesses < G.degSum (outBall G A u (d : ℝ) (stopOut G A u d a b)) := by
  have hsub_stop : gs.core.sett.toFinset ⊆ outBall G A u (d : ℝ) (stopOut G A u d a b) :=
    Finset.Subset.trans h.sett_sub (outBall_mono_nat G A u d h.idx_le)
  rcases h.not_done_spec hnd with hsc | ⟨w, dw, hnw, htw, hdw⟩
  · have hwork := h.hasWork hsc
    have hacc := h.dij.accesses_eq
    simp only [hsc, ↓reduceIte] at hacc
    have hsum : ∑ v ∈ gs.core.sett.toFinset, ((W v).length + G.inDeg v) =
        G.degSum gs.core.sett.toFinset := by
      unfold Graph.degSum Graph.deg
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [h.dij.rep.2.2 v (h.dij.sett_lt v (List.mem_toFinset.mp hv))]
    rw [hsum] at hacc
    have hpos : 0 < ((W gs.core.cur).length - gs.core.edgePos) + gs.core.extraRem := by
      rcases hwork with h1 | h2 <;> omega
    have hle : G.degSum gs.core.sett.toFinset ≤
        G.degSum (outBall G A u (d : ℝ) (stopOut G A u d a b)) :=
      Finset.sum_le_sum_of_subset hsub_stop
    omega
  · cases hsc : gs.core.scanning with
    | true =>
      have hwork := h.hasWork hsc
      have hacc := h.dij.accesses_eq
      simp only [hsc, ↓reduceIte] at hacc
      have hsum : ∑ v ∈ gs.core.sett.toFinset, ((W v).length + G.inDeg v) =
          G.degSum gs.core.sett.toFinset := by
        unfold Graph.degSum Graph.deg
        refine Finset.sum_congr rfl fun v hv => ?_
        rw [h.dij.rep.2.2 v (h.dij.sett_lt v (List.mem_toFinset.mp hv))]
      rw [hsum] at hacc
      have hpos : 0 < ((W gs.core.cur).length - gs.core.edgePos) + gs.core.extraRem := by
        rcases hwork with h1 | h2 <;> omega
      have hle : G.degSum gs.core.sett.toFinset ≤
          G.degSum (outBall G A u (d : ℝ) (stopOut G A u d a b)) :=
        Finset.sum_le_sum_of_subset hsub_stop
      omega
    | false =>
      have hacc : gs.core.accesses = G.degSum gs.core.sett.toFinset := h.dij.degSum_eq.1 hsc
      have hw_ball : w ∈ outBall G A u (d : ℝ) (stopOut G A u d a b) := by
        apply outBall_mono_nat G A u d h.idx_le
        rw [outBall, Graph.mem_ballOut_iff]
        refine ⟨(h.dij.seen_lt w dw htw).1, ?_⟩
        obtain ⟨p, hp, hwp⟩ := h.dij.reach w dw htw
        refine le_trans (Graph.dist_le_weight hp) ?_
        rw [hwp]
        have hcast : ((gs.idx * d : ℕ) : ℝ) = (gs.idx : ℝ) * (d : ℝ) := by push_cast; rfl
        rw [← hcast]
        exact_mod_cast hdw
      have hw_deg : 0 < G.deg w := by
        by_cases hwu : w = u
        · rwa [hwu]
        · have hp := h.dij.deg_pos_of_ne_src hwu htw
          rw [h.dij.rep.2.2 w (h.dij.seen_lt w dw htw).1] at hp
          exact hp
      have hins : insert w gs.core.sett.toFinset ⊆ outBall G A u (d : ℝ) (stopOut G A u d a b) :=
        Finset.insert_subset_iff.mpr ⟨hw_ball, hsub_stop⟩
      have hsum_le : G.degSum (insert w gs.core.sett.toFinset) ≤
          G.degSum (outBall G A u (d : ℝ) (stopOut G A u d a b)) :=
        Finset.sum_le_sum_of_subset hins
      rw [Graph.degSum, Finset.sum_insert (by rwa [List.mem_toFinset])] at hsum_le
      change G.deg w + G.degSum gs.core.sett.toFinset ≤ _ at hsum_le
      omega

/-- Always `gs.core.accesses ≤ G.degSum (outBall ... stopOut)`. -/
theorem GrowSideInv.accesses_le_stop {G : Graph} {W : ℕ → List (ℕ × ℕ)} {A : Finset ℕ}
    {u d a b : ℕ} {gs : GrowSide} (h : GrowSideInv G W A u d a b gs) :
    gs.core.accesses ≤ G.degSum (outBall G A u (d : ℝ) (stopOut G A u d a b)) := by
  have h1 := h.dij.degSum_eq.2
  have h2 : G.degSum gs.core.sett.toFinset ≤
      G.degSum (outBall G A u (d : ℝ) (stopOut G A u d a b)) :=
    Finset.sum_le_sum_of_subset (Finset.Subset.trans h.sett_sub (outBall_mono_nat G A u d h.idx_le))
  omega

/-- If `G.deg u = 0`, then `u` has no incident edges, so `outBall G A u d i = {u}` for all `i`,
and `G.degSum (outBall G A u d i) = 0`. -/
theorem outBall_eq_singleton_of_deg_zero {G : Graph} {A : Finset ℕ} {u : ℕ}
    (hu : u < G.n) (hdeg : G.deg u = 0) (d : ℝ) (hd : 0 ≤ d) (i : ℕ) :
    outBall G A u d i = {u} := by
  ext v
  simp only [outBall, Graph.mem_ballOut_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨_, hle⟩
    have hreach : (G.induce A).Reaches u v :=
      Graph.dist_lt_top_iff.mp (lt_of_le_of_lt hle (EReal.coe_lt_top _))
    obtain ⟨p, hp⟩ := hreach
    cases p with
    | nil => exact absurd rfl hp.1.1
    | cons a rest =>
      have ha : a = u := Option.some.inj hp.2.1
      subst ha
      cases rest with
      | nil => exact (Option.some.inj hp.2.2).symm
      | cons b rest' =>
        have hadj : (G.induce A).Adj a b := (List.isChain_cons_cons.mp hp.1.2.2).1
        obtain ⟨c, hc⟩ := (Graph.adj_induce.mp hadj).1
        have hout : 0 < G.outDeg a := by
          unfold Graph.outDeg
          rw [List.length_pos_iff_exists_mem]
          exact ⟨(a, b, c), List.mem_filter.mpr ⟨hc, by simp⟩⟩
        unfold Graph.deg at hdeg; omega
  · rintro rfl
    refine ⟨hu, le_trans (Graph.dist_self_le_zero hu) ?_⟩
    have hnn : (0 : ℝ) ≤ (i : ℝ) * d := mul_nonneg (Nat.cast_nonneg i) hd
    exact_mod_cast hnn

theorem degSum_outBall_eq_zero_of_deg_zero {G : Graph} {A : Finset ℕ} {u : ℕ}
    (hu : u < G.n) (hdeg : G.deg u = 0) (d i : ℕ) :
    G.degSum (outBall G A u (d : ℝ) i) = 0 := by
  rw [outBall_eq_singleton_of_deg_zero hu hdeg (d : ℝ) (Nat.cast_nonneg d) i]
  simp [Graph.degSum, hdeg]

/-- When `G.deg u = 0` and `gs.done = false`, no vertex can have been settled yet (so `sett = []`
and `accesses = 0`). -/
theorem GrowSideInv.deg_zero_sett_nil {G : Graph} {W : ℕ → List (ℕ × ℕ)} {A : Finset ℕ}
    {u d a b : ℕ} {gs : GrowSide} (h : GrowSideInv G W A u d a b gs)
    (hnd : gs.done = false) (hdeg : G.deg u = 0) :
    gs.core.sett = [] ∧ gs.core.accesses = 0 ∧ gs.core.scanning = false := by
  have hsub : gs.core.sett.toFinset ⊆ {u} := by
    rw [← outBall_eq_singleton_of_deg_zero h.dij.src_lt hdeg (d : ℝ)
      (Nat.cast_nonneg d) gs.idx]
    exact h.sett_sub
  have hacc0 : gs.core.accesses = 0 := by
    have h1 := h.accesses_le_stop
    rw [degSum_outBall_eq_zero_of_deg_zero h.dij.src_lt hdeg] at h1
    omega
  have hno_scan : gs.core.scanning = false := by
    by_contra hsc
    have hsc' : gs.core.scanning = true := by cases h1 : gs.core.scanning <;> simp_all
    have hwork := h.hasWork hsc'
    obtain ⟨hcur, -, -, -, -⟩ := h.dij.scan_spec hsc'
    have hcu : gs.core.cur = u := Finset.mem_singleton.mp (hsub (List.mem_toFinset.mpr hcur))
    have hlen : (W u).length + G.inDeg u = 0 := by
      rw [h.dij.rep.2.2 u h.dij.src_lt]; exact hdeg
    rcases hwork with h1 | h2
    · rw [hcu] at h1; omega
    · obtain ⟨-, -, -, -, hex⟩ := h.dij.scan_spec hsc'
      rw [hcu] at hex; omega
  have hnil : gs.core.sett = [] := by
    rcases h.not_done_spec hnd with hsc | ⟨w, dw, hnw, htw, -⟩
    · simp [hno_scan] at hsc
    · have hwu : w = u := by
        by_contra hne
        obtain ⟨p, hp, -⟩ := h.dij.reach w dw htw
        cases p with
        | nil => exact absurd rfl hp.1.1
        | cons x rest =>
          have hx : x = u := Option.some.inj hp.2.1
          subst hx
          cases rest with
          | nil => exact hne (Option.some.inj hp.2.2).symm
          | cons y rest' =>
            have hadj := (List.isChain_cons_cons.mp hp.1.2.2).1
            obtain ⟨c, hc⟩ := (Graph.adj_induce.mp hadj).1
            have hout : 0 < G.outDeg x := by
              unfold Graph.outDeg
              rw [List.length_pos_iff_exists_mem]
              exact ⟨(x, y, c), List.mem_filter.mpr ⟨hc, by simp⟩⟩
            unfold Graph.deg at hdeg; omega
      rw [hwu] at hnw
      cases hset : gs.core.sett with
      | nil => rfl
      | cons z zs =>
        have hz : z ∈ gs.core.sett.toFinset := by rw [List.mem_toFinset, hset]; simp
        have hzu : z = u := Finset.mem_singleton.mp (hsub hz)
        subst hzu
        exact absurd (by rw [hset]; simp) hnw
  exact ⟨hnil, hacc0, hno_scan⟩

/-! ### Preservation across `dijStep` and `growCheckShell` -/

/-- Properties of `core'` immediately after `dijStep` on a non-finished growing side. -/
theorem GrowSideInv.after_dijStep {G : Graph} {W : ℕ → List (ℕ × ℕ)} {A : Finset ℕ}
    {u d a b : ℕ} {gs : GrowSide} (h : GrowSideInv G W A u d a b gs)
    (hnd : gs.done = false) {core' : DijCore} {ret : ℕ}
    (hpost : DijStepPost G W G.inDeg A u gs.core core' ret) :
    ret = 1 ∧
    DijInv G W G.inDeg A u core' ∧
    (core'.scanning = true → core'.hasWork W) ∧
    core'.sett.toFinset ⊆ outBall G A u (d : ℝ) gs.idx ∧
    (1 ≤ gs.idx → outBall G A u (d : ℝ) (gs.idx - 1) ⊆ core'.sett.toFinset) ∧
    (0 < G.deg u → core'.accesses = gs.core.accesses + 1) ∧
    (G.deg u = 0 → core'.scanning = false ∧ core'.heapEmpty ∧ core'.sett = [u] ∧
      core'.accesses = 0) := by
  obtain ⟨hinv', hhw', hret_or, hret0, hret1⟩ := hpost
  have hret : ret = 1 := by
    rcases hret_or with rfl | rfl
    · obtain ⟨-, hns, hemp⟩ := hret0 rfl
      rcases h.not_done_spec hnd with hsc | ⟨w, dw, hnw, htw, -⟩
      · simp [hns] at hsc
      · rw [hemp w hnw] at htw; simp at htw
    · rfl
  obtain ⟨-, hscan_step, hnscan_step⟩ := hret1 hret
  refine ⟨hret, hinv', hhw', ?_, ?_, ?_, ?_⟩
  · -- `core'.sett.toFinset ⊆ outBall ... gs.idx`
    cases hsc : gs.core.scanning with
    | true =>
      obtain ⟨-, hsett⟩ := hscan_step hsc
      rw [hsett]; exact h.sett_sub
    | false =>
      obtain ⟨v, dv, hmin, hsett, -⟩ := hnscan_step hsc
      rcases h.not_done_spec hnd with hsc' | ⟨w, dw, hnw, htw, hdw⟩
      · simp [hsc] at hsc'
      · have hdv_le : dv ≤ gs.idx * d := le_trans (hmin.2.2 w dw hnw htw) hdw
        have hv_ball : v ∈ outBall G A u (d : ℝ) gs.idx := by
          rw [outBall, Graph.mem_ballOut_iff]
          refine ⟨(h.dij.seen_lt v dv hmin.2.1).1, ?_⟩
          obtain ⟨p, hp, hwp⟩ := h.dij.reach v dv hmin.2.1
          refine le_trans (Graph.dist_le_weight hp) ?_
          rw [hwp]
          have hcast : ((gs.idx * d : ℕ) : ℝ) = (gs.idx : ℝ) * (d : ℝ) := by push_cast; rfl
          rw [← hcast]
          exact_mod_cast hdv_le
        intro x hx
        rw [hsett, List.mem_toFinset, List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact h.sett_sub (List.mem_toFinset.mpr hx)
        · exact hv_ball
  · -- `prev_sub`
    intro hi1 x hx
    have hx' := h.prev_sub hi1 hx
    cases hsc : gs.core.scanning with
    | true =>
      obtain ⟨-, hsett⟩ := hscan_step hsc
      rw [hsett]; exact hx'
    | false =>
      obtain ⟨v, dv, -, hsett, -⟩ := hnscan_step hsc
      rw [hsett, List.mem_toFinset, List.mem_append]
      exact Or.inl (List.mem_toFinset.mp hx')
  · -- `0 < G.deg u → core'.accesses = gs.core.accesses + 1`
    intro hdeg
    cases hsc : gs.core.scanning with
    | true => exact (hscan_step hsc).1
    | false =>
      obtain ⟨v, dv, hmin, -, hacc_step⟩ := hnscan_step hsc
      apply hacc_step
      by_cases hvu : v = u
      · subst hvu; rw [h.dij.rep.2.2 v h.dij.src_lt]; exact hdeg
      · exact h.dij.deg_pos_of_ne_src hvu hmin.2.1
  · -- `G.deg u = 0`
    intro hdeg
    obtain ⟨hnil, -, hns⟩ := h.deg_zero_sett_nil hnd hdeg
    obtain ⟨v, dv, hmin, hsett, -⟩ := hnscan_step hns
    have hvu : v = u := by
      by_contra hne
      have hp := h.dij.deg_pos_of_ne_src hne hmin.2.1
      obtain ⟨p, hp_path, -⟩ := h.dij.reach v dv hmin.2.1
      cases p with
      | nil => exact absurd rfl hp_path.1.1
      | cons x rest =>
        have hx : x = u := Option.some.inj hp_path.2.1
        subst hx
        cases rest with
        | nil => exact hne (Option.some.inj hp_path.2.2).symm
        | cons y rest' =>
          have hadj := (List.isChain_cons_cons.mp hp_path.1.2.2).1
          obtain ⟨c, hc⟩ := (Graph.adj_induce.mp hadj).1
          have hout : 0 < G.outDeg x := by
            unfold Graph.outDeg
            rw [List.length_pos_iff_exists_mem]
            exact ⟨(x, y, c), List.mem_filter.mpr ⟨hc, by simp⟩⟩
          unfold Graph.deg at hdeg; omega
    have hsett_u : core'.sett = [u] := by rw [hsett, hvu, hnil]; rfl
    have hacc0 : core'.accesses = 0 := by
      have h1 := hinv'.degSum_eq.2
      rw [hsett_u] at h1
      simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Graph.degSum,
        Finset.sum_singleton] at h1
      omega
    have hns' : core'.scanning = false := by
      by_contra hsc'
      have hsc'' : core'.scanning = true := by cases h1 : core'.scanning <;> simp_all
      have hwork' := hhw' hsc''
      obtain ⟨hcur', -, -, -, hex'⟩ := hinv'.scan_spec hsc''
      rw [hsett_u, List.mem_singleton] at hcur'
      have hlen : (W u).length + G.inDeg u = 0 := by
        rw [hinv'.rep.2.2 u hinv'.src_lt]; exact hdeg
      rcases hwork' with h1 | h2
      · rw [hcur'] at h1; omega
      · rw [hcur'] at hex'; omega
    have hemp' : core'.heapEmpty := by
      intro w hnw
      by_contra htn
      obtain ⟨dw, htw⟩ := Option.ne_none_iff_exists'.mp htn
      have hne : w ≠ u := fun hwu => hnw (by rw [hsett_u, hwu]; simp)
      obtain ⟨p, hp_path, -⟩ := hinv'.reach w dw htw
      cases p with
      | nil => exact absurd rfl hp_path.1.1
      | cons x rest =>
        have hx : x = u := Option.some.inj hp_path.2.1
        rw [hx] at hp_path
        cases rest with
        | nil => exact hne (Option.some.inj hp_path.2.2).symm
        | cons y rest' =>
          have hadj := (List.isChain_cons_cons.mp hp_path.1.2.2).1
          obtain ⟨c, hc⟩ := (Graph.adj_induce.mp hadj).1
          have hout : 0 < G.outDeg u := by
            unfold Graph.outDeg
            rw [List.length_pos_iff_exists_mem]
            exact ⟨(u, y, c), List.mem_filter.mpr ⟨hc, by simp⟩⟩
          unfold Graph.deg at hdeg; omega
    exact ⟨hns', hemp', hsett_u, hacc0⟩

/-- Pure shell-advance lemma for the `O(1)` shell check after `dijStep`:
if `core'.scanning = false` and `core'.shellDone (idx * d)` holds, advances `idx` (at most once)
and determines whether the stopping condition has been met. -/
theorem growSideInv_after_shellDone {G : Graph} {W : ℕ → List (ℕ × ℕ)} {A : Finset ℕ}
    {u d a b idx prevDeg : ℕ} {core' : DijCore}
    (hinv : DijInv G W G.inDeg A u core')
    (hhw : core'.scanning = true → core'.hasWork W)
    (ha : 1 ≤ a) (hab : a ≤ b)
    (hidx_le : idx ≤ stopOut G A u d a b)
    (hsub : core'.sett.toFinset ⊆ outBall G A u (d : ℝ) idx)
    (hprevDeg : 1 ≤ idx → prevDeg = G.degSum (outBall G A u (d : ℝ) (idx - 1)))
    (hprevSub : 1 ≤ idx → outBall G A u (d : ℝ) (idx - 1) ⊆ core'.sett.toFinset)
    (hns : core'.scanning = false)
    (hsd : core'.shellDone (idx * d)) :
    let curDeg := core'.accesses
    -- Branch 1: `idx ≥ 1` and `a * curDeg ≤ b * prevDeg` -> stop at `idx`
    ((1 ≤ idx ∧ a * curDeg ≤ b * prevDeg) →
      GrowSideInv G W A u d a b ⟨core', idx, prevDeg, true⟩) ∧
    -- Branch 2: otherwise advance `idx₁ := idx + 1`, `prevDeg₁ := curDeg`
    ((idx = 0 ∨ b * prevDeg < a * curDeg) →
      (core'.shellDone ((idx + 1) * d) →
        GrowSideInv G W A u d a b ⟨core', idx + 1, curDeg, true⟩) ∧
      ((∃ w dw, w ∉ core'.sett ∧ core'.tent w = some dw ∧ dw ≤ (idx + 1) * d) →
        GrowSideInv G W A u d a b ⟨core', idx + 1, curDeg, false⟩)) := by
  have hcast : ((idx * d : ℕ) : ℝ) = (idx : ℝ) * (d : ℝ) := by push_cast; rfl
  have hsett_eq : core'.sett.toFinset = outBall G A u (d : ℝ) idx := by
    have hsub' : core'.sett.toFinset ⊆ (G.induce A).ballOut u ((idx * d : ℕ) : ℝ) := by
      rw [hcast]; exact hsub
    have heq := hinv.settled_eq_ballOut_of_sub hns hsub' hsd
    rwa [hcast] at heq
  have hdeg_eq : core'.accesses = G.degSum (outBall G A u (d : ℝ) idx) := by
    rw [hinv.degSum_eq.1 hns, hsett_eq]
  refine ⟨?_, ?_⟩
  · -- Branch 1: stop at `idx`
    rintro ⟨hi1, hstop_cond⟩
    have hidx_eq : idx = stopOut G A u d a b := by
      by_contra hne
      have hlt : idx < stopOut G A u d a b := Nat.lt_of_le_of_ne hidx_le hne
      have hgt := lt_stopOut_gt hinv.nonneg A u d a b hab hi1 hlt
      rw [hdeg_eq, hprevDeg hi1] at hstop_cond
      omega
    exact {
      dij := hinv
      hasWork := hhw
      a_pos := ha
      ab_le := hab
      idx_le := le_of_eq hidx_eq
      sett_sub := hsub
      prevDeg_eq := hprevDeg
      prev_sub := hprevSub
      done_spec := fun _ => ⟨hidx_eq, hns, hsd⟩
      not_done_spec := by simp
    }
  · -- Branch 2: advance to `idx + 1`
    intro hcond
    have hidx1_le : idx + 1 ≤ stopOut G A u d a b := by
      rcases hcond with rfl | hgt
      · exact one_le_stopOut G A u d a b
      · have hne : idx ≠ stopOut G A u d a b := by
          intro heq
          have hi1 : 1 ≤ idx := by rw [heq]; exact one_le_stopOut G A u d a b
          have hsp := stopOut_spec hinv.nonneg A u d a b hab
          rw [← heq] at hsp
          rw [hdeg_eq, hprevDeg hi1] at hgt
          omega
        omega
    have hsub1 : core'.sett.toFinset ⊆ outBall G A u (d : ℝ) (idx + 1) :=
      Finset.Subset.trans hsub (outBall_mono_nat G A u d (Nat.le_succ idx))
    refine ⟨?_, ?_⟩
    · -- Subbranch 2a: `ball(idx + 1) = ball(idx)` -> stop at `idx + 1`!
      intro hsd1
      have hcast1 : (((idx + 1) * d : ℕ) : ℝ) = ((idx + 1 : ℕ) : ℝ) * (d : ℝ) := by push_cast; rfl
      have hsett_eq1 : core'.sett.toFinset = outBall G A u (d : ℝ) (idx + 1) := by
        have hsub1' : core'.sett.toFinset ⊆ (G.induce A).ballOut u (((idx + 1) * d : ℕ) : ℝ) := by
          rw [hcast1]; exact hsub1
        have heq := hinv.settled_eq_ballOut_of_sub hns hsub1' hsd1
        rwa [hcast1] at heq
      have hball_eq : outBall G A u (d : ℝ) (idx + 1) = outBall G A u (d : ℝ) idx :=
        hsett_eq1.symm.trans hsett_eq
      have hidx1_eq : idx + 1 = stopOut G A u d a b := by
        by_contra hne
        have hlt : idx + 1 < stopOut G A u d a b := Nat.lt_of_le_of_ne hidx1_le hne
        have hgt := lt_stopOut_gt hinv.nonneg A u d a b hab (by omega) hlt
        rw [Nat.add_sub_cancel, hball_eq] at hgt
        have hle := Nat.mul_le_mul_right (G.degSum (outBall G A u (d : ℝ) idx)) hab
        omega
      exact {
        dij := hinv
        hasWork := hhw
        a_pos := ha
        ab_le := hab
        idx_le := le_of_eq hidx1_eq
        sett_sub := hsub1
        prevDeg_eq := fun _ => by rw [Nat.add_sub_cancel]; exact hdeg_eq
        prev_sub := fun _ => by rw [Nat.add_sub_cancel, hsett_eq]
        done_spec := fun _ => ⟨hidx1_eq, hns, hsd1⟩
        not_done_spec := by simp
      }
    · -- Subbranch 2b: not done at `idx + 1`
      intro hex
      exact {
        dij := hinv
        hasWork := hhw
        a_pos := ha
        ab_le := hab
        idx_le := hidx1_le
        sett_sub := hsub1
        prevDeg_eq := fun _ => by rw [Nat.add_sub_cancel]; exact hdeg_eq
        prev_sub := fun _ => by rw [Nat.add_sub_cancel, hsett_eq]
        done_spec := by simp
        not_done_spec := fun _ => Or.inr hex
      }

/-! ### Inner ball extraction and shortest-path trees -/

/-- Filtering the settled list of a finished growing side by `dist[v] ≤ (stop - 1) * d` yields a
duplicate-free list whose finset is `outBall G A u d (stopOut G A u d a b - 1)`. -/
theorem GrowSideInv.prevBall_filter {G : Graph} {W : ℕ → List (ℕ × ℕ)} {A : Finset ℕ}
    {u d a b : ℕ} {gs : GrowSide} (h : GrowSideInv G W A u d a b gs) (hd : gs.done = true) :
    let prevL := gs.core.sett.filter fun v => decide ((gs.core.tent v).getD 0 ≤ (gs.idx - 1) * d)
    prevL.Nodup ∧
    prevL.toFinset = outBall G A u (d : ℝ) (stopOut G A u d a b - 1) := by
  obtain ⟨hidx, hns, -⟩ := h.done_spec hd
  refine ⟨h.dij.sett_nodup.filter _, ?_⟩
  ext v
  simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨hv, hle⟩
    obtain ⟨dv, hdv, -, -⟩ := h.dij.sett_tent v hv
    rw [hdv, Option.getD_some] at hle
    rw [outBall, Graph.mem_ballOut_iff]
    refine ⟨h.dij.sett_lt v hv, ?_⟩
    rw [h.dij.dist_of_settled hns hv hdv, ← hidx]
    have hcast : (((gs.idx - 1) * d : ℕ) : ℝ) = ((gs.idx - 1 : ℕ) : ℝ) * (d : ℝ) := by
      push_cast; rfl
    rw [← hcast]
    exact_mod_cast hle
  · intro hv
    have hv_ball : v ∈ outBall G A u (d : ℝ) (stopOut G A u d a b) :=
      outBall_mono_nat G A u d (Nat.sub_le _ _) hv
    have hv_sett : v ∈ gs.core.sett := by
      rw [← List.mem_toFinset, h.done_sett_eq hd]; exact hv_ball
    obtain ⟨dv, hdv, -, -⟩ := h.dij.sett_tent v hv_sett
    refine ⟨hv_sett, ?_⟩
    rw [hdv, Option.getD_some]
    rw [outBall, Graph.mem_ballOut_iff] at hv
    have hdist := hv.2
    rw [h.dij.dist_of_settled hns hv_sett hdv, ← hidx] at hdist
    have hcast : (((gs.idx - 1) * d : ℕ) : ℝ) = ((gs.idx - 1 : ℕ) : ℝ) * (d : ℝ) := by
      push_cast; rfl
    rw [← hcast, EReal.coe_le_coe_iff] at hdist
    exact_mod_cast hdist

/-- Any parent function agreeing with `par` on a vertex set `B` preserves `(G.induce B).IsSPT u`. -/
theorem isSPT_induce_congr {G : Graph} {B : Finset ℕ} {u : ℕ} {par par' : ℕ → ℕ}
    (hspt : (G.induce B).IsSPT u par)
    (hagree : ∀ v ∈ B, par' v = par v) :
    (G.induce B).IsSPT u par' := by
  intro v hreach
  obtain ⟨p, hp, hnd, hwt, hpar⟩ := hspt v hreach
  refine ⟨p, hp, hnd, hwt, fun i hi => ?_⟩
  have hmem : p[i + 1] ∈ B := by
    have hlen : 2 ≤ p.length := by omega
    exact Graph.mem_of_isPath_induce hp.1 hlen p[i + 1] (List.getElem_mem (by omega))
  rw [hagree p[i + 1] hmem]
  exact hpar i hi

/-- **Out-side SPT.** When forward growing finishes, `gs.core.par` (and any `par'` agreeing with it
on `gs.core.sett`) is an SPT of `G.induce (outBall G A u d (stopOut ...))` rooted at `u`. -/
theorem GrowSideInv.isSPT_out {G : Graph} {W : ℕ → List (ℕ × ℕ)} {A : Finset ℕ}
    {u d a b : ℕ} {gs : GrowSide} (h : GrowSideInv G W A u d a b gs) (hd : gs.done = true)
    {par' : ℕ → ℕ} (hagree : ∀ v ∈ gs.core.sett, par' v = gs.core.par v) :
    (G.induce (outBall G A u (d : ℝ) (stopOut G A u d a b))).IsSPT u par' := by
  obtain ⟨-, hns, -⟩ := h.done_spec hd
  have hspt := (h.dij.isSPT_settled hns (h.done_src_mem hd)).1
  have hsett := h.done_sett_eq hd
  rw [hsett] at hspt
  refine isSPT_induce_congr hspt ?_
  intro v hv
  rw [← hsett, List.mem_toFinset] at hv
  exact hagree v hv

/-- **In-side SPT.** When backward growing (on `G.reverse`) finishes, `gs.core.par` (and any `par'`
agreeing with it on `gs.core.sett`) is an SPT of
`(G.induce (inBall G A u d (stopIn ...))).reverse` rooted at `u`, matching `PathCoverChoices`. -/
theorem GrowSideInv.isSPT_in {G : Graph} {W : ℕ → List (ℕ × ℕ)} {A : Finset ℕ}
    {u d a b : ℕ} {gs : GrowSide} (h : GrowSideInv G.reverse W A u d a b gs) (hd : gs.done = true)
    {par' : ℕ → ℕ} (hagree : ∀ v ∈ gs.core.sett, par' v = gs.core.par v) :
    ((G.induce (inBall G A u (d : ℝ) (stopIn G A u d a b))).reverse).IsSPT u par' := by
  have hvG : G.IsValid := by
    have hrr : G.reverse.reverse = G := by
      cases G; simp [Graph.reverse, List.map_map, Function.comp_def]
    rw [← hrr]; exact h.dij.valid.reverse
  have hspt := h.isSPT_out hd hagree
  rw [stopOut_reverse hvG, outBall_reverse hvG, Graph.reverse_induce] at hspt
  exact hspt

end NegSSSP.Dijkstra
