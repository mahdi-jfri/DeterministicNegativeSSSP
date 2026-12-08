module

public import NegSSSP.Dijkstra.FullRun
public import NegSSSP.Spec.Programs

/-!
# Bridging `dijRun` to `NegSSSP.Spec.nonnegSSSPSpec`

This file proves that the weighted CSR layout `NegSSSP.Wram.wadjNat` of `NegSSSP/Wram/GraphLayout.lean`
is identical to `NegSSSP.Dijkstra.wadj` on `graphWAdj G`, and wraps `dijRun` in two thin procedures:
* `dijEncodeDists (h, n)`: converts the raw `(D, P, R)` output of `dijRun` (`dijResult h G s`)
  into `DistWord`-encoded distances (`0` for unreachable, `2 * d + 1` for reachable distance `d`)
  in `O(n + 1)` steps.
* `dijNonnegSSSP (runP, encP) (o, b, wt, n, m, s, h)`: runs `dijRun` and `dijEncodeDists`, meeting
  `NegSSSP.Spec.nonnegSSSPSpec` with cost `NegSSSP.Spec.nonnegSSSPCost`
  (`O((n + m + 1) ⌈log₂ (n + 2)⌉)`).
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace NegSSSP.Dijkstra

open NegSSSP NegSSSP.Wram NegSSSP.Spec

/-! ### Layout equality between `Wram.wadjNat` and `Dijkstra.wadj` -/

theorem outAdj_eq_adjOfW_graphWAdj (G : Graph) : outAdj G = adjOfW (graphWAdj G) := by
  funext u
  simp only [outAdj, outEdges, adjOfW, graphWAdj, List.map_map]
  rfl

theorem wTargetsNat_eq_targets_wtOfW (G : Graph) :
    wTargetsNat G = targets G.n (wtOfW (graphWAdj G)) := by
  simp only [wTargetsNat, targets, outWts, outEdges, List.map_flatMap]
  congr 1; funext a
  simp only [wtOfW, graphWAdj, List.map_map]
  rfl

theorem wadjNat_eq_dijWadj (o b wt : ℕ) (G : Graph) :
    NegSSSP.Wram.wadjNat o b wt G = NegSSSP.Dijkstra.wadj o b wt G.n (graphWAdj G) := by
  simp only [NegSSSP.Wram.wadjNat, NegSSSP.Dijkstra.wadj,
    outAdj_eq_adjOfW_graphWAdj, wTargetsNat_eq_targets_wtOfW]

/-! ### Arithmetic bounds from `WordFits nonnegSSSPFit G w` -/

theorem Graph.m_le_n_sq {G : Graph} (hv : G.IsValid) : G.m ≤ G.n * G.n := by
  unfold Graph.m
  have hnd : (G.edges.map fun e => (e.1, e.2.1)).Nodup := hv.2
  have hsub : (G.edges.map fun e => (e.1, e.2.1)).toFinset ⊆
      Finset.range G.n ×ˢ Finset.range G.n := by
    intro p hp
    rw [List.mem_toFinset, List.mem_map] at hp
    obtain ⟨e, he, rfl⟩ := hp
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (hv.1 e he).1,
      Finset.mem_range.mpr (hv.1 e he).2⟩
  calc G.edges.length
      = (G.edges.map fun e => (e.1, e.2.1)).length := (List.length_map _).symm
    _ = (G.edges.map fun e => (e.1, e.2.1)).toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ (Finset.range G.n ×ˢ Finset.range G.n).card := Finset.card_le_card hsub
    _ = G.n * G.n := by simp [Finset.card_product]

theorem wordFits_bounds {G : Graph} {w : ℕ} (hv : G.IsValid)
    (hwf : WordFits nonnegSSSPFit G w) :
    2 * (G.n * G.maxWeight) + 1 < 2 ^ w ∧ G.m + 1 < 2 ^ w := by
  unfold WordFits nonnegSSSPFit at hwf
  have hm := Graph.m_le_n_sq hv
  have h1 : (G.n + 2) ^ 3 = G.n * G.n * G.n + 6 * (G.n * G.n) + 12 * G.n + 8 := by ring
  have h2 : (G.maxWeight + 2) ^ 3 =
      G.maxWeight * G.maxWeight * G.maxWeight + 6 * (G.maxWeight * G.maxWeight) +
      12 * G.maxWeight + 8 := by ring
  have h3 : 2 * (G.n * G.maxWeight) + 1 < (G.n + 2) ^ 3 * (G.maxWeight + 2) ^ 3 := by
    have ha : 2 * G.n + 1 ≤ (G.n + 2) ^ 3 := by nlinarith
    have hb : G.maxWeight + 1 ≤ (G.maxWeight + 2) ^ 3 := by nlinarith
    nlinarith
  have h4 : G.m + 1 < (G.n + 2) ^ 3 * (G.maxWeight + 2) ^ 3 := by
    have ha : G.n * G.n + 2 ≤ (G.n + 2) ^ 3 := by omega
    have hb : 1 ≤ (G.maxWeight + 2) ^ 3 := by omega
    nlinarith
  exact ⟨lt_trans h3 hwf, lt_trans h4 hwf⟩

theorem dist_le_n_mul_maxWeight {G : Graph} {s v d : ℕ}
    (_hv : G.IsValid) (hn : G.IsNonneg)
    (hreach : G.Reaches s v) (hdist : G.dist s v = ((d : ℝ) : EReal)) :
    d ≤ G.n * G.maxWeight := by
  obtain ⟨p, hp⟩ := hreach
  obtain ⟨q, hq, hnd, -, -⟩ :
      ∃ q, G.IsPathFromTo s v q ∧ q.Nodup ∧ G.weight q ≤ G.weight p ∧ ∀ x ∈ q, x ∈ p := by
    rcases Graph.exists_simple_or_negCycle hp with hsimp | ⟨c, hc, _⟩
    · exact hsimp
    · exact absurd hc (Graph.no_negCycle_of_isNonneg hn c)
  have hle_wt : G.weight q ≤ ((G.n - 1) * G.maxWeight : ℕ) :=
    Graph.weight_le_of_simple_path hq.1 hnd
  have hdist_le : G.dist s v ≤ ((G.weight q : ℝ) : EReal) := Graph.dist_le_weight hq
  rw [hdist] at hdist_le
  have hle_real : (d : ℝ) ≤ (G.weight q : ℝ) := by exact_mod_cast hdist_le
  have hle_int : (d : ℤ) ≤ G.weight q := by exact_mod_cast hle_real
  have hle_nat : d ≤ (G.n - 1) * G.maxWeight := by omega
  exact le_trans hle_nat (Nat.mul_le_mul_right _ (Nat.sub_le _ _))

theorem log2_add_one_le_lg (n : ℕ) : Nat.log 2 n + 1 ≤ lg n := by
  unfold lg
  by_cases hn : n = 0
  · subst hn; decide
  · have hpow : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 hn
    have hlt : 2 ^ Nat.log 2 n < n + 2 := by omega
    have hclog : Nat.log 2 n < Nat.clog 2 (n + 2) := by
      by_contra hge
      push Not at hge
      have h1 : n + 2 ≤ 2 ^ Nat.clog 2 (n + 2) := Nat.le_pow_clog (by decide) (n + 2)
      have h2 : 2 ^ Nat.clog 2 (n + 2) ≤ 2 ^ Nat.log 2 n := Nat.pow_le_pow_right (by decide) hge
      omega
    omega

/-! ### Distance encoding loop (`dijEncodeDists`) -/

/-- Prefix-encoded distance list for the post-processing loop of `dijEncodeDists`. -/
def encodeDistPrefix (D R : List ℕ) (i : ℕ) : List ℕ :=
  (List.range i).map (fun j => if R.getD j 0 = 2 then 2 * D.getD j 0 + 1 else 0) ++ D.drop i

@[simp, sep_len]
theorem length_encodeDistPrefix {D R : List ℕ} {i : ℕ} (hi : i ≤ D.length) :
    (encodeDistPrefix D R i).length = D.length := by
  simp [encodeDistPrefix]; omega

theorem encodeDistPrefix_zero (D R : List ℕ) : encodeDistPrefix D R 0 = D := by
  simp [encodeDistPrefix]

theorem encodeDistPrefix_getElem {D R : List ℕ} {i : ℕ} (hi : i < D.length) :
    (encodeDistPrefix D R i)[i]'(by rw [length_encodeDistPrefix (le_of_lt hi)]; exact hi) =
      D.getD i 0 := by
  simp only [encodeDistPrefix]
  rw [List.getElem_append_right (by simp)]
  simp only [List.length_map, List.length_range, Nat.sub_self, List.getElem_drop, Nat.add_zero]
  exact (List.getD_eq_getElem _ _ hi).symm

theorem encodeDistPrefix_set {D R : List ℕ} {i : ℕ} (hi : i < D.length) :
    (encodeDistPrefix D R i).set i (if R.getD i 0 = 2 then 2 * D.getD i 0 + 1 else 0) =
      encodeDistPrefix D R (i + 1) := by
  refine List.ext_getElem (by simp [length_encodeDistPrefix (le_of_lt hi),
    length_encodeDistPrefix (Nat.succ_le_of_lt hi)]) fun j hj1 hj2 => ?_
  rw [List.length_set, length_encodeDistPrefix (le_of_lt hi)] at hj1
  by_cases hji : j = i
  · subst hji
    rw [List.getElem_set_self]
    simp only [encodeDistPrefix]
    rw [List.getElem_append_left (by simp : j < ((List.range (j + 1)).map _).length),
      List.getElem_map, List.getElem_range]
  · rw [List.getElem_set_ne (Ne.symm hji)]
    by_cases hlt : j < i
    · simp only [encodeDistPrefix]
      rw [List.getElem_append_left (by simp; omega : j < ((List.range i).map _).length),
        List.getElem_append_left (by simp; omega : j < ((List.range (i + 1)).map _).length),
        List.getElem_map, List.getElem_map, List.getElem_range, List.getElem_range]
    · simp only [encodeDistPrefix]
      rw [List.getElem_append_right (by simp; omega : ((List.range i).map _).length ≤ j),
        List.getElem_append_right (by simp; omega : ((List.range (i + 1)).map _).length ≤ j)]
      simp only [List.getElem_drop, List.length_map, List.length_range]
      congr 1; omega

theorem isDistList_encodeDistPrefix_full {G : Graph} {s : ℕ} {D P R : List ℕ}
    (hres : DijFullResult G s D P R) :
    IsDistList G s (encodeDistPrefix D R G.n) := by
  obtain ⟨hDl, -, -, -, hR, hDist, hUnr⟩ := hres
  refine ⟨by rw [length_encodeDistPrefix (by omega), hDl], fun v hv => ?_⟩
  have hget : (encodeDistPrefix D R G.n).getD v 0 =
      if R.getD v 0 = 2 then 2 * D.getD v 0 + 1 else 0 := by
    rw [List.getD_eq_getElem _ _ (by rw [length_encodeDistPrefix (by omega), hDl]; exact hv)]
    simp only [encodeDistPrefix]
    rw [List.getElem_append_left (by simp; omega : v < ((List.range G.n).map _).length),
      List.getElem_map, List.getElem_range]
  rw [hget]
  by_cases hreach : G.Reaches s v
  · have hrv2 : R.getD v 0 = 2 := (hR v hv).1.mpr hreach
    simp only [hrv2, ↓reduceIte]
    right
    refine ⟨(D.getD v 0 : ℤ), ?_, ?_⟩
    · simpa using hDist v hv hreach
    · simp [encInt]
  · have hrv0 : R.getD v 0 = 0 := (hR v hv).2.mpr hreach
    have hne2 : R.getD v 0 ≠ 2 := by omega
    simp only [hne2, ↓reduceIte]
    left
    exact ⟨hUnr v hv hreach, rfl⟩

/-- Encode the raw `(D, P, R)` output of `dijRun` at `h` into `DistWord`-encoded `ds` at `h`
(keeping `P` at `h + n` and discarding `R` at `h + 2 * n`). -/
wram_def dijEncodeDists (h, n) {
  rBase := h + n + n
  for i in 0 .. n {
    rv := mem[rBase + i]
    if rv == 2 {
      d := mem[h + i]
      mem[h + i] := d + d + 1
    } else {
      mem[h + i] := 0
    }
  }
  return 0
}

/-- Specification of `dijEncodeDists`. -/
def dijEncodeDistsSpec (w : ℕ) : Spec (Graph × ℕ) where
  pre := fun (G, s) args =>
    ⨆ (h : ℕ),
      ⌜args = [h, G.n] ∧ G.IsValid ∧ G.IsNonneg ∧
        h + 3 * G.n < 2 ^ w ∧ 2 * (G.n * G.maxWeight) + 1 < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      dijResult h G s
  post := fun (G, s) args ret =>
    ⨆ (h : ℕ) (ds : List ℕ) (par : List ℕ),
      ⌜args = [h, G.n] ∧ ret = 0 ∧ IsDistList G s ds ∧ IsParList G s par⌝ *
      Assn.list h ds * Assn.list (h + G.n) par * Assn.gc

/-- Explicit step bound for `dijEncodeDists`. -/
def dijEncodeDistsCost (n : ℕ) : ℕ := 50 * n + 40

theorem dijEncodeDists_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some dijEncodeDists) :
    Meets w p f ((dijEncodeDistsSpec w).withCost fun x _ => dijEncodeDistsCost x.1.n) := by
  have hS' : Meets w p f
      { pre := fun (G, s) args =>
          ⨆ (h : ℕ) (D : List ℕ) (P : List ℕ) (R : List ℕ),
            ⌜args = [h, G.n] ∧ G.IsValid ∧ G.IsNonneg ∧
              h + 3 * G.n < 2 ^ w ∧ 2 * (G.n * G.maxWeight) + 1 < 2 ^ w ∧ 2 < 2 ^ w ∧
              DijFullResult G s D P R⌝ *
            Assn.list h D * Assn.list (h + G.n) P * Assn.list (h + 2 * G.n) R *
            $ (dijEncodeDistsCost G.n : ℤ)
        post := (dijEncodeDistsSpec w).post } := by
    sep_enter ⟨G, s⟩ with hv hn hfit hd2 hw2 hres
    obtain ⟨hDl, hPl, hRl, hspt, hR, hDist, hUnr⟩ := hres
    sep_step
    have hrbase : rBase = h + 2 * G.n := by wr_omega
    subst hrbase
    sep_apply (congrArg (Assn.list h) (encodeDistPrefix_zero D R)).symm
    sep_for (fun i (sR : ℕ × ℕ) =>
        (⟨[h, G.n, h + 2 * G.n, i, sR.1, sR.2],
          i ≤ G.n,
          35 * (G.n - i) + 15,
          [Assn.list h (encodeDistPrefix D R i),
           Assn.list (h + G.n) P,
           Assn.list (h + 2 * G.n) R]⟩ : SInv))
      with ⟨rvR, dR⟩
    · have hlE : (encodeDistPrefix D R i).length = G.n := by
        rw [length_encodeDistPrefix (by wr_omega), hDl]
      have hRi : R[i]'(by wr_omega) = R.getD i 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
      sep_step; sep_step
      · -- `R.getD i 0 = 2`: reachable
        have hcond' : R.getD i 0 = 2 := by
          have hi2 : h + 2 * G.n + i - (h + 2 * G.n) = i := by wr_omega
          rw [← hRi]; simpa [hi2] using hcond
        have hreach : G.Reaches s i := (hR i hhi).1.mp hcond'
        have hDi : (encodeDistPrefix D R i)[i]'(by wr_omega) = D.getD i 0 :=
          encodeDistPrefix_getElem (by wr_omega)
        have hD_le : D.getD i 0 ≤ G.n * G.maxWeight :=
          dist_le_n_mul_maxWeight hv hn hreach (hDist i hhi hreach)
        sep_step
        have hd_eq : d = D.getD i 0 := by rw [hd, hDi]
        subst hd_eq
        sep_run
        have hset := encodeDistPrefix_set (D := D) (R := R) (show i < D.length by wr_omega)
        simp only [hcond', ↓reduceIte] at hset
        rw [show D.getD i 0 + D.getD i 0 + 1 = 2 * D.getD i 0 + 1 by omega, hset]
      · -- `R.getD i 0 ≠ 2`: unreachable
        have hcond' : R.getD i 0 ≠ 2 := by
          have hi2 : h + 2 * G.n + i - (h + 2 * G.n) = i := by wr_omega
          rw [← hRi]; simpa [hi2] using hcond
        sep_run
        have hset := encodeDistPrefix_set (D := D) (R := R) (show i < D.length by wr_omega)
        simp only [hcond', ↓reduceIte] at hset
        exact hset
    · sep_run
      · exact isDistList_encodeDistPrefix_full ⟨hDl, hPl, hRl, hspt, hR, hDist, hUnr⟩
      · exact ⟨hPl, hspt⟩
    · simp only [dijEncodeDistsCost]; push_cast; wr_omega
  refine hS'.conseq (fun ⟨G, s⟩ args => ?_) (fun _ _ _ => Assn.le_mul_gc _)
  simp only [Spec.withCost, dijEncodeDistsSpec, dijResult]
  rw [Assn.iSup_mul]
  refine iSup_le fun h => ?_
  rw [Assn.mul_iSup, Assn.iSup_mul]
  refine iSup_le fun D => ?_
  rw [Assn.mul_iSup, Assn.iSup_mul]
  refine iSup_le fun P => ?_
  rw [Assn.mul_iSup, Assn.iSup_mul]
  refine iSup_le fun R => ?_
  refine le_trans ?_ (Assn.le_mul_gc _)
  refine le_trans ?_
    (Assn.le_iSup_of h (Assn.le_iSup_of D (Assn.le_iSup_of P (Assn.le_iSup_of R le_rfl))))
  have hre : ⌜args = [h, G.n] ∧ G.IsValid ∧ G.IsNonneg ∧
      h + 3 * G.n < 2 ^ w ∧ 2 * (G.n * G.maxWeight) + 1 < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      (⌜DijFullResult G s D P R⌝ * Assn.list h D * Assn.list (h + G.n) P *
        Assn.list (h + 2 * G.n) R) * $ (dijEncodeDistsCost G.n : ℤ) ≤
      ⌜args = [h, G.n] ∧ G.IsValid ∧ G.IsNonneg ∧
        h + 3 * G.n < 2 ^ w ∧ 2 * (G.n * G.maxWeight) + 1 < 2 ^ w ∧ 2 < 2 ^ w ∧
        DijFullResult G s D P R⌝ *
      Assn.list h D * Assn.list (h + G.n) P * Assn.list (h + 2 * G.n) R *
      $ (dijEncodeDistsCost G.n : ℤ) := by
    have hpure : (⌜args = [h, G.n] ∧ G.IsValid ∧ G.IsNonneg ∧
        h + 3 * G.n < 2 ^ w ∧ 2 * (G.n * G.maxWeight) + 1 < 2 ^ w ∧ 2 < 2 ^ w⌝ *
        ⌜DijFullResult G s D P R⌝ : Assn) ≤
        ⌜args = [h, G.n] ∧ G.IsValid ∧ G.IsNonneg ∧
        h + 3 * G.n < 2 ^ w ∧ 2 * (G.n * G.maxWeight) + 1 < 2 ^ w ∧ 2 < 2 ^ w ∧
        DijFullResult G s D P R⌝ := by
      intro g c hc
      obtain ⟨g₁, g₂, c₁, c₂, -, rfl, rfl, ⟨⟨h1, h2, h3, h4, h5, h6⟩, rfl, rfl⟩, ⟨h7, rfl, rfl⟩⟩ := hc
      exact ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, by simp, by simp⟩
    have hl : ⌜args = [h, G.n] ∧ G.IsValid ∧ G.IsNonneg ∧
        h + 3 * G.n < 2 ^ w ∧ 2 * (G.n * G.maxWeight) + 1 < 2 ^ w ∧ 2 < 2 ^ w⌝ *
        (⌜DijFullResult G s D P R⌝ * Assn.list h D * Assn.list (h + G.n) P *
          Assn.list (h + 2 * G.n) R) * $ (dijEncodeDistsCost G.n : ℤ) =
        (⌜args = [h, G.n] ∧ G.IsValid ∧ G.IsNonneg ∧
          h + 3 * G.n < 2 ^ w ∧ 2 * (G.n * G.maxWeight) + 1 < 2 ^ w ∧ 2 < 2 ^ w⌝ *
          ⌜DijFullResult G s D P R⌝) *
        (Assn.list h D * Assn.list (h + G.n) P * Assn.list (h + 2 * G.n) R *
          $ (dijEncodeDistsCost G.n : ℤ)) := by ac_rfl
    have hr : ⌜args = [h, G.n] ∧ G.IsValid ∧ G.IsNonneg ∧
        h + 3 * G.n < 2 ^ w ∧ 2 * (G.n * G.maxWeight) + 1 < 2 ^ w ∧ 2 < 2 ^ w ∧
        DijFullResult G s D P R⌝ *
        Assn.list h D * Assn.list (h + G.n) P * Assn.list (h + 2 * G.n) R *
        $ (dijEncodeDistsCost G.n : ℤ) =
        ⌜args = [h, G.n] ∧ G.IsValid ∧ G.IsNonneg ∧
        h + 3 * G.n < 2 ^ w ∧ 2 * (G.n * G.maxWeight) + 1 < 2 ^ w ∧ 2 < 2 ^ w ∧
        DijFullResult G s D P R⌝ *
        (Assn.list h D * Assn.list (h + G.n) P * Assn.list (h + 2 * G.n) R *
          $ (dijEncodeDistsCost G.n : ℤ)) := by ac_rfl
    rw [hl, hr]
    exact Assn.mul_le_mul_of_le hpure le_rfl
  exact hre

/-! ### Top-level wrapper `dijNonnegSSSP` meeting `NegSSSP.Spec.nonnegSSSPSpec` -/

/-- Full nonnegative-weight SSSP matching `NegSSSP.Spec.nonnegSSSPSpec`:
calls `dijRun`, encodes output distances via `dijEncodeDists`, and returns `h + 16 * n + 16`. -/
wram_def dijNonnegSSSP (runP encP : ℕ) (o, b, wt, n, m, s, h) {
  x := runP(o, b, wt, n, s, h)
  y := encP(h, n)
  return x + n + n + n + n + n + n + n + 5
}

/-- Explicit step bound for `dijNonnegSSSP` (including `dijRunScratch n` credits to form the
linear-size tank for `dijRun` from the caller's creditless free cells). -/
def dijNonnegSSSPCost (Trun : ℕ → ℕ → ℕ) (n m : ℕ) : ℕ :=
  Trun n m + dijEncodeDistsCost n + dijRunScratch n + 60

private theorem free_eq_tank_zero (a k : ℕ) :
    Assn.free a k = Assn.tank a (k + 0) * $ (-(k : ℤ)) := by
  simp [Assn.tank, mul_assoc, ← Assn.credits_add]

theorem dijNonnegSSSP_meets {w : ℕ} {p : Program} {f runP encP : ℕ} {Trun : ℕ → ℕ → ℕ}
    (hp : p.procs[f]? = some (dijNonnegSSSP runP encP))
    (hrun : Meets w p runP ((dijRunSpec w).withCost fun x _ => Trun x.1.n x.1.m))
    (henc : Meets w p encP ((dijEncodeDistsSpec w).withCost fun x _ => dijEncodeDistsCost x.1.n)) :
    Meets w p f ((nonnegSSSPSpec w).withCost fun x _ => dijNonnegSSSPCost Trun x.1.n x.1.m) := by
  sep_enter ⟨G, s, r⟩ with hv hn hs hwf hfit
  have hfit' : h + (16 * G.n + 16) < 2 ^ w := by simpa [nonnegSSSPSpace] using hfit
  have hrun_fit : h + dijRunScratch G.n < 2 ^ w := by unfold dijRunScratch; wr_omega
  obtain ⟨hd2_lt, hm_lt⟩ := wordFits_bounds hv hwf
  have hmw_lt : G.n * G.maxWeight < 2 ^ w := by wr_omega
  have hrep : RepresentsGraph G (graphWAdj G) := representsGraph_graphWAdj hv hn
  have hfree_split : Assn.free h (nonnegSSSPSpace G.n) =
      Assn.free h (dijRunScratch G.n) * Assn.free (h + dijRunScratch G.n) (7 * G.n + 5) := by
    have hsum : nonnegSSSPSpace G.n = dijRunScratch G.n + (7 * G.n + 5) := by
      unfold nonnegSSSPSpace dijRunScratch; omega
    rw [hsum, Assn.free_add']
  sep_apply hfree_split
  sep_apply free_eq_tank_zero h (dijRunScratch G.n)
  sep_apply wadjNat_eq_dijWadj o b wt G
  sep_step from (G, graphWAdj G, s, 0)
  sep_step from (G, s) with hdl hpl
  sep_apply (wadjNat_eq_dijWadj o b wt G).symm
  have hret_addr : h + dijRunScratch G.n + G.n + G.n + G.n + G.n + G.n + G.n + G.n + 5 =
      h + nonnegSSSPSpace G.n := by
    unfold dijRunScratch nonnegSSSPSpace; omega
  sep_run
  simp only [dijNonnegSSSPCost, dijRunScratch]; push_cast; wr_omega

/-- `dijNonnegSSSP` meets `NegSSSP.Spec.nonnegSSSPSpec` in `O((n + m + 1) ⌈log₂ (n + 2)⌉)` time. -/
theorem dijNonnegSSSP_meetsO {w : ℕ} {p : Program}
    {f runP encP startP stepP popSettleP stepWorkP popP siftDownP bestP relaxEdgeP unseenP decKeyP
      checkFinP pushP siftUpP : ℕ}
    (hp : p.procs[f]? = some (dijNonnegSSSP runP encP))
    (hrun : p.procs[runP]? = some (dijRun startP stepP))
    (henc : p.procs[encP]? = some dijEncodeDists)
    (hstart : p.procs[startP]? = some dijStart)
    (hstep : p.procs[stepP]? = some (dijStep popSettleP stepWorkP))
    (hpopS : p.procs[popSettleP]? = some (dijPopSettle popP))
    (hpop : p.procs[popP]? = some (heapPop siftDownP))
    (hsd : p.procs[siftDownP]? = some (heapSiftDown bestP))
    (hbest : p.procs[bestP]? = some heapBestChild)
    (hwork : p.procs[stepWorkP]? = some (dijStepWork relaxEdgeP checkFinP))
    (hrel : p.procs[relaxEdgeP]? = some (dijRelaxEdge unseenP decKeyP))
    (hunseen : p.procs[unseenP]? = some (dijRelaxUnseen pushP))
    (hdec : p.procs[decKeyP]? = some (dijRelaxDecKey siftUpP))
    (hpush : p.procs[pushP]? = some (heapPush siftUpP))
    (hsu : p.procs[siftUpP]? = some heapSiftUp)
    (hfin : p.procs[checkFinP]? = some dijCheckFinish) :
    MeetsO w p f (nonnegSSSPSpec w) fun x _ => nonnegSSSPCost x.1 := by
  obtain ⟨K, hK⟩ := dijRun_meetsO (w := w) hrun hstart hstep hpopS hpop hsd hbest hwork hrel
    hunseen hdec hpush hsu hfin
  refine MeetsO.of_meets
    (dijNonnegSSSP_meets (Trun := fun n m => K * ((n + m + 1) * (Nat.log 2 n + 1))) hp hK
      (dijEncodeDists_meets henc))
    ⟨K + 120, fun ⟨⟨G, s, r⟩, args⟩ => ?_⟩
  simp only [dijNonnegSSSPCost, dijEncodeDistsCost, dijRunScratch, nonnegSSSPCost]
  have hlog : Nat.log 2 G.n + 1 ≤ lg G.n := log2_add_one_le_lg G.n
  have hlg_pos : 1 ≤ lg G.n := by have := log2_add_one_le_lg G.n; omega
  have h1 : K * ((G.n + G.m + 1) * (Nat.log 2 G.n + 1)) ≤ K * ((G.n + G.m + 1) * lg G.n) :=
    Nat.mul_le_mul_left K (Nat.mul_le_mul_left _ hlog)
  have h2 : 50 * G.n + 40 + (9 * G.n + 11) + 60 ≤ 120 * ((G.n + G.m + 1) * lg G.n) := by
    have : G.n + 1 ≤ (G.n + G.m + 1) * lg G.n := by nlinarith
    omega
  have h3 : K * ((G.n + G.m + 1) * lg G.n) + 120 * ((G.n + G.m + 1) * lg G.n) =
      (K + 120) * ((G.n + G.m + 1) * lg G.n) := by ring
  omega

end NegSSSP.Dijkstra
