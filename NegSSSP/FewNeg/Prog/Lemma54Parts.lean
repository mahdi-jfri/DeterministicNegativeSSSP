module

public import WordRAM.Sep.Tactic
public import WordRAM.Sep.CostSpec
public import WordRAM.Syntax
public import NegSSSP.Wram.SignedInt
public import NegSSSP.Wram.GraphLayout
public import NegSSSP.Wram.WeightOps
public import NegSSSP.Wram.Compact
public import NegSSSP.FewNeg.Lemma54
public import NegSSSP.Spec.Programs
import NegSSSP.Graph.Dist
import NegSSSP.Graph.NegCycle

/-!
# Helper procedures and word-size bounds for Lemma 5.4

This file provides the arithmetic bounds and three linear-time helper procedures used by the
word-RAM program of Lemma 5.4 (`NegSSSP/FewNeg/Prog/Lemma54.lean`):

1. **Word-size bounds** from `WordFits lemma54Fit G w` (`lemma54Fit = 6`):
   * `wordFits_two_lt`, `lemma54_pot_fit`, `lemma54_adjustFits`, `lemma54_wordFits_adjust`, and
     `lemma54_unadjust_fit` (every intermediate sum and final adjusted distance fits in `2 ^ w`).
2. **`maxAbsWeight`**: computes `W = G.maxWeight` by scanning `wTargets G` with `zAbs`, in
   `O(m + 1)` steps.
3. **`buildSccPotential`**: computes `encPhi G.n (lemma54Potential G comp)` from `comp` and `W`
   with `zNegNat`, in `O(n + 1)` steps.
4. **`unadjustDists`**: recovers `DistWord`s for `dist_G(s, ·)` (`lemma54Dist`) from Dijkstra's
   `DistWord`s on `G_φ` and `encPhi G.n φ` with `zAdd` and `zSub`, in `O(n + 1)` steps.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std
open NegSSSP.Wram NegSSSP.Spec

namespace NegSSSP.FewNeg

/-! ### Word-size and distance bounds for Lemma 5.4 -/

private theorem foldr_max_le_iff_parts (l : List ℕ) (b : ℕ) :
    l.foldr max 0 ≤ b ↔ ∀ x ∈ l, x ≤ b := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.foldr_cons, max_le_iff, List.mem_cons, forall_eq_or_imp, ih]

theorem wordFits_two_lt {e : ℕ} {G : Graph} {w : ℕ} (he : 1 ≤ e) (hfit : WordFits e G w) :
    2 < 2 ^ w := by
  unfold WordFits at hfit
  have h1p : 2 ≤ 2 ^ e := by
    calc 2 = 2 ^ 1 := (Nat.pow_one 2).symm
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by omega) he
  have h2a : 2 ≤ (G.n + 2) ^ e := le_trans h1p (Nat.pow_le_pow_left (by omega) e)
  have h2b : 2 ≤ (G.maxWeight + 2) ^ e := le_trans h1p (Nat.pow_le_pow_left (by omega) e)
  have hmul : 4 ≤ (G.n + 2) ^ e * (G.maxWeight + 2) ^ e := Nat.mul_le_mul h2a h2b
  omega

/-- Key polynomial domination: `2 * ((n + 2)^3 * (W + 2)) + 2 < (n + 2)^6 * (W + 2)^6`. -/
theorem lemma54_poly_lt_two_pow {G : Graph} {w : ℕ} (hfit : WordFits lemma54Fit G w) :
    2 * ((G.n + 2) ^ 3 * (G.maxWeight + 2)) + 2 < 2 ^ w := by
  unfold WordFits lemma54Fit at hfit
  have hn : 2 ≤ G.n + 2 := by omega
  have hW : 2 ≤ G.maxWeight + 2 := by omega
  have hn3 : 8 ≤ (G.n + 2) ^ 3 := by
    have : 2 ^ 3 ≤ (G.n + 2) ^ 3 := Nat.pow_le_pow_left hn 3
    omega
  have hW5 : 32 ≤ (G.maxWeight + 2) ^ 5 := by
    have : 2 ^ 5 ≤ (G.maxWeight + 2) ^ 5 := Nat.pow_le_pow_left hW 5
    omega
  have hsplit : (G.n + 2) ^ 6 * (G.maxWeight + 2) ^ 6 =
      ((G.n + 2) ^ 3 * (G.maxWeight + 2)) * ((G.n + 2) ^ 3 * (G.maxWeight + 2) ^ 5) := by ring
  have hfac : 4 ≤ (G.n + 2) ^ 3 * (G.maxWeight + 2) ^ 5 :=
    le_trans (by omega) (Nat.mul_le_mul hn3 hW5)
  have hmul : 4 * ((G.n + 2) ^ 3 * (G.maxWeight + 2)) ≤ (G.n + 2) ^ 6 * (G.maxWeight + 2) ^ 6 := by
    rw [hsplit, Nat.mul_comm 4]
    exact Nat.mul_le_mul_left _ hfac
  have hpos : 8 ≤ (G.n + 2) ^ 3 * (G.maxWeight + 2) :=
    le_trans (by omega) (Nat.mul_le_mul hn3 hW)
  omega

theorem lemma54_pot_fit {G : Graph} {w : ℕ} (hfit : WordFits lemma54Fit G w) :
    2 * (G.maxWeight * G.n) < 2 ^ w := by
  have hpoly := lemma54_poly_lt_two_pow hfit
  have h1 : G.maxWeight * G.n ≤ (G.n + 2) ^ 3 * (G.maxWeight + 2) := by
    have hna : G.n ≤ (G.n + 2) ^ 3 := by
      calc G.n ≤ G.n + 2 := by omega
        _ = (G.n + 2) ^ 1 := (Nat.pow_one _).symm
        _ ≤ (G.n + 2) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.mul_comm G.maxWeight G.n]
    exact Nat.mul_le_mul hna (by omega)
  omega

theorem lemma54_adjustFits {G : Graph} (hG : G.IsValid)
    (hscc : ∀ e ∈ G.edges, e.2.1 ∈ G.scc e.1 → 0 ≤ e.2.2)
    {comp : ℕ → ℕ} (htopo : G.IsTopoSCC comp)
    (hbound : ∀ v < G.n, comp v ≤ G.n) {w : ℕ} (hfit : WordFits lemma54Fit G w) :
    AdjustFits w G (lemma54Potential G comp) := by
  have hpoly := lemma54_poly_lt_two_pow hfit
  have hwn1 : 2 * (G.maxWeight * (G.n + 1)) < 2 ^ w := by
    have h1 : G.maxWeight * (G.n + 1) ≤ (G.n + 2) ^ 3 * (G.maxWeight + 2) := by
      have hna : G.n + 1 ≤ (G.n + 2) ^ 3 := by
        calc G.n + 1 ≤ G.n + 2 := by omega
          _ = (G.n + 2) ^ 1 := (Nat.pow_one _).symm
          _ ≤ (G.n + 2) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul hna (by omega)
    omega
  intro e he
  have hlt := hG.1 e he
  have hw_abs : e.2.2.natAbs ≤ G.maxWeight := by
    have hwt := hG.wt_eq_of_mem he
    have habs := Graph.natAbs_wt_le_maxWeight G e.1 e.2.1
    rwa [hwt] at habs
  have hpu_abs : (lemma54Potential G comp e.1).natAbs ≤ G.maxWeight * G.n :=
    lemma54Potential_natAbs_le (hbound e.1 hlt.1)
  have h1_abs : (e.2.2 + lemma54Potential G comp e.1).natAbs ≤ G.maxWeight * (G.n + 1) := by
    have htri := Int.natAbs_add_le e.2.2 (lemma54Potential G comp e.1)
    have hmul : G.maxWeight * (G.n + 1) = G.maxWeight * G.n + G.maxWeight := by ring
    omega
  have h2_mem : (e.1, e.2.1, e.2.2 + lemma54Potential G comp e.1 - lemma54Potential G comp e.2.1) ∈
      (G.adjust (lemma54Potential G comp)).edges :=
    List.mem_map.mpr ⟨e, he, rfl⟩
  have ⟨h2_lo, h2_hi⟩ := lemma54_adjust_weight_bounds hG hscc htopo hbound _ h2_mem
  have h2_abs : (e.2.2 + lemma54Potential G comp e.1 - lemma54Potential G comp e.2.1).natAbs ≤
      G.maxWeight * (G.n + 1) := by
    have hnat : ((e.2.2 + lemma54Potential G comp e.1 - lemma54Potential G comp e.2.1).natAbs : ℤ) ≤
        ((G.maxWeight * (G.n + 1) : ℕ) : ℤ) := by
      rw [Int.natAbs_of_nonneg h2_lo]; push_cast; exact h2_hi
    exact Int.ofNat_le.mp hnat
  exact ⟨encInt_lt_of_natAbs_lt (by omega), encInt_lt_of_natAbs_lt (by omega)⟩

theorem lemma54_wordFits_adjust {G : Graph} (hG : G.IsValid)
    (hscc : ∀ e ∈ G.edges, e.2.1 ∈ G.scc e.1 → 0 ≤ e.2.2)
    {comp : ℕ → ℕ} (htopo : G.IsTopoSCC comp)
    (hbound : ∀ v < G.n, comp v ≤ G.n) {w : ℕ} (hfit : WordFits lemma54Fit G w) :
    WordFits nonnegSSSPFit (G.adjust (lemma54Potential G comp)) w := by
  unfold WordFits nonnegSSSPFit
  unfold WordFits lemma54Fit at hfit
  have hmw : (G.adjust (lemma54Potential G comp)).maxWeight ≤ G.maxWeight * (G.n + 1) :=
    lemma54_adjust_maxWeight_le hG hscc htopo hbound
  have hn_eq : (G.adjust (lemma54Potential G comp)).n = G.n := rfl
  rw [hn_eq]
  have hmw2 : (G.adjust (lemma54Potential G comp)).maxWeight + 2 ≤ (G.n + 2) * (G.maxWeight + 2) := by
    have hexp : (G.n + 2) * (G.maxWeight + 2) = G.maxWeight * (G.n + 1) + G.maxWeight + 2 * G.n + 4 := by
      ring
    omega
  have hpow : ((G.adjust (lemma54Potential G comp)).maxWeight + 2) ^ 3 ≤
      (G.n + 2) ^ 3 * (G.maxWeight + 2) ^ 3 := by
    calc ((G.adjust (lemma54Potential G comp)).maxWeight + 2) ^ 3
        ≤ ((G.n + 2) * (G.maxWeight + 2)) ^ 3 := Nat.pow_le_pow_left hmw2 3
      _ = (G.n + 2) ^ 3 * (G.maxWeight + 2) ^ 3 := Nat.mul_pow _ _ 3
  have hW_pow : (G.maxWeight + 2) ^ 3 ≤ (G.maxWeight + 2) ^ 6 :=
    Nat.pow_le_pow_right (by omega) (by omega)
  calc (G.n + 2) ^ 3 * ((G.adjust (lemma54Potential G comp)).maxWeight + 2) ^ 3
      ≤ (G.n + 2) ^ 3 * ((G.n + 2) ^ 3 * (G.maxWeight + 2) ^ 3) := Nat.mul_le_mul_left _ hpow
    _ = (G.n + 2) ^ 6 * (G.maxWeight + 2) ^ 3 := by ring
    _ ≤ (G.n + 2) ^ 6 * (G.maxWeight + 2) ^ 6 := Nat.mul_le_mul_left _ hW_pow
    _ < 2 ^ w := hfit

/-- Any finite distance in a valid nonnegative graph `H` lies in `[0, H.n * H.maxWeight]`. -/
theorem dist_coe_bounds_of_isNonneg {H : Graph} (hnn : H.IsNonneg) {s u : ℕ} {z : ℤ}
    (hz : H.dist s u = ((z : ℝ) : EReal)) :
    0 ≤ z ∧ z ≤ (H.n : ℤ) * (H.maxWeight : ℤ) := by
  have hge0 : (0 : EReal) ≤ ((z : ℝ) : EReal) := hz ▸ Graph.dist_nonneg_of_isNonneg hnn s u
  have hz0 : 0 ≤ z := by
    have : (0 : ℝ) ≤ (z : ℝ) := EReal.coe_le_coe_iff.mp hge0
    exact_mod_cast this
  have hr : H.Reaches s u := Graph.dist_ne_top_iff.mp (by rw [hz]; exact EReal.coe_ne_top _)
  have hno : ∀ c, ¬ H.IsNegCycle c := Graph.no_negCycle_of_isNonneg hnn
  obtain ⟨p, hp_ft, hnd, hp_dist⟩ := Graph.exists_simple_shortest_of_no_negCycle hno hr
  have hlen : p.length ≤ H.n := Graph.IsPath.length_le_of_nodup hp_ft.1 hnd
  have hwt_le : H.weight p ≤ (H.n : ℤ) * (H.maxWeight : ℤ) := by
    have h1 := Graph.weight_le_length_mul_maxWeight H p
    have h2 : (p.length : ℤ) * (H.maxWeight : ℤ) ≤ (H.n : ℤ) * (H.maxWeight : ℤ) :=
      mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hlen) (Int.natCast_nonneg _)
    omega
  have hzeq : H.weight p = z := by
    have hcoe : ((H.weight p : ℝ) : EReal) = ((z : ℝ) : EReal) := hp_dist.trans hz
    have hreal : (H.weight p : ℝ) = (z : ℝ) := EReal.coe_eq_coe_iff.mp hcoe
    exact_mod_cast hreal
  exact ⟨hz0, hzeq ▸ hwt_le⟩

/-! ### Helper 1: `maxAbsWeight` -/

/-- Scan `wTargets G` at `wt` (length `m`) and return `G.maxWeight` using `zAbs`. -/
wram_def maxAbsWeight (zAbsP : ℕ) (wt, m) {
  mx := 0
  for i in 0 .. m {
    x := mem[wt + i]
    a := zAbsP(x)
    if mx < a {
      mx := a
    }
  }
  return mx
}

def maxAbsWeightSpec (w : ℕ) : Spec Graph where
  pre G args := ⨆ (wt : ℕ),
    ⌜args = [wt, G.m] ∧ EdgesValid G ∧ 2 < 2 ^ w⌝ * Assn.list wt (wTargets G)
  post G args v := ⨆ (wt : ℕ),
    ⌜args = [wt, G.m] ∧ v = G.maxWeight⌝ * Assn.list wt (wTargets G)

private theorem foldr_max_wTargets_eq_maxWeight {G : Graph} (hG : EdgesValid G) :
    ((wTargets G).map fun x => (decInt x).natAbs).foldr max 0 = G.maxWeight := by
  unfold Graph.maxWeight
  apply le_antisymm
  · rw [foldr_max_le_iff_parts]
    intro y hy
    rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
    rcases (mem_wTargets_iff hG).mp hx with ⟨e, he, rfl⟩
    rw [decInt_encInt]
    exact (foldr_max_le_iff_parts _ _).mp le_rfl _ (List.mem_map_of_mem he)
  · rw [foldr_max_le_iff_parts]
    intro y hy
    rcases List.mem_map.mp hy with ⟨e, he, rfl⟩
    have hx : encInt e.2.2 ∈ wTargets G := (mem_wTargets_iff hG).mpr ⟨e, he, rfl⟩
    have hmem : e.2.2.natAbs ∈ (wTargets G).map (fun x => (decInt x).natAbs) :=
      List.mem_map.mpr ⟨encInt e.2.2, hx, by rw [decInt_encInt]⟩
    exact (foldr_max_le_iff_parts _ _).mp le_rfl _ hmem

private theorem foldr_max_take_succ_fn (f : ℕ → ℕ) {l : List ℕ} {i : ℕ} (hi : i < l.length) :
    ((l.map f).take (i + 1)).foldr max 0 = max (((l.map f).take i).foldr max 0) (f l[i]) := by
  have h1 : (l.map f).take (i + 1) = (l.map f).take i ++ [f l[i]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using hi)]; simp
  rw [h1]
  induction (l.map f).take i with
  | nil => simp
  | cons y ys ih => simp only [List.cons_append, List.foldr_cons, ih]; omega

theorem maxAbsWeight_meets {w : ℕ} {p : Program} {f zAbsP : ℕ}
    (hp : p.procs[f]? = some (maxAbsWeight zAbsP))
    (habs : Meets w p zAbsP ((zAbsSpec w).withCost fun _ _ => 15)) :
    Meets w p f ((maxAbsWeightSpec w).withCost fun G _ => 55 * G.m + 20) := by
  sep_enter G with hG hw
  have hlen : (wTargets G).length = G.m := length_wTargets_eq hG
  let fn : ℕ → ℕ := fun x => (decInt x).natAbs
  sep_step
  sep_for (fun i (t : ℕ × ℕ) =>
      ⟨[wt, G.m, (((wTargets G).map fn).take i).foldr max 0, i, t.1, t.2],
       i ≤ G.m, 45 * (G.m - i) + 5, [Assn.list wt (wTargets G)]⟩) with ⟨x, a⟩
  · sep_step
    have hx_enc : x_1 = encInt (decInt ((wTargets G)[i]'(by omega))) := by
      rw [hx_1, encInt_decInt]
    sep_step from (decInt ((wTargets G)[i]'(by omega)))
    have hfold := foldr_max_take_succ_fn fn (l := wTargets G) (i := i) (by omega)
    sep_run
    · rw [hfold, ha_1]; change _ = max _ (decInt _).natAbs; dsimp only [fn] at hcond ⊢; omega
    · rw [hfold]; change _ = max _ (decInt _).natAbs; dsimp only [fn] at hcond ha_1 ⊢; omega
  · sep_run
    rw [← hlen, ← List.length_map (f := fn), List.take_length]
    exact foldr_max_wTargets_eq_maxWeight hG

theorem maxAbsWeight_meetsO {w : ℕ} {p : Program} {f zAbsP : ℕ}
    (hp : p.procs[f]? = some (maxAbsWeight zAbsP))
    (habs : p.procs[zAbsP]? = some zAbs) :
    MeetsO w p f (maxAbsWeightSpec w) fun G _ => G.m + 1 :=
  MeetsO.of_meets (maxAbsWeight_meets hp (zAbs_meets habs))
    ⟨55, fun _ => by dsimp; wr_omega⟩

/-! ### Helper 2: `buildSccPotential` -/

/-- Build `encPhi G.n (lemma54Potential G comp)` at `phiAddr` from `comp` at `compAddr` and `W`. -/
wram_def buildSccPotential (zNegNatP : ℕ) (compAddr, phiAddr, n, W) {
  for v in 0 .. n {
    c := mem[compAddr + v]
    p := W * c
    e := zNegNatP(p)
    mem[phiAddr + v] := e
  }
  return 0
}

def buildSccPotentialSpec (w : ℕ) : Spec (Graph × List ℕ) where
  pre := fun (G, comp) args => ⨆ (cAddr : ℕ) (pAddr : ℕ),
    ⌜args = [cAddr, pAddr, G.n, G.maxWeight] ∧ comp.length = G.n ∧
      (∀ v < G.n, comp.getD v 0 ≤ G.n) ∧ 1 < 2 ^ w ∧ 2 * (G.maxWeight * G.n) < 2 ^ w⌝ *
      Assn.list cAddr comp * Assn.list pAddr (List.replicate G.n 0)
  post := fun (G, comp) args v => ⨆ (cAddr : ℕ) (pAddr : ℕ),
    ⌜args = [cAddr, pAddr, G.n, G.maxWeight] ∧ v = 0⌝ *
      Assn.list cAddr comp *
      Assn.list pAddr (encPhi G.n (lemma54Potential G fun u => comp.getD u 0))

theorem buildSccPotential_meets {w : ℕ} {p : Program} {f zNegNatP : ℕ}
    (hp : p.procs[f]? = some (buildSccPotential zNegNatP))
    (hnn : Meets w p zNegNatP ((zNegNatSpec w).withCost fun _ _ => 15)) :
    Meets w p f ((buildSccPotentialSpec w).withCost fun x _ => 65 * x.1.n + 20) := by
  sep_enter ⟨G, comp⟩ with hclen hbound hw hfit
  set φ := lemma54Potential G (fun u => comp.getD u 0) with hφ_def
  have h0 : List.replicate G.n 0 = (encPhi G.n φ).take 0 ++ List.replicate (G.n - 0) 0 := by simp
  sep_apply (congrArg (Assn.list pAddr) h0)
  sep_for (fun v (t : ℕ × ℕ × ℕ) =>
      ⟨[cAddr, pAddr, G.n, G.maxWeight, v, t.1, t.2.1, t.2.2],
       v ≤ G.n, 55 * (G.n - v) + 5,
       [Assn.list cAddr comp,
        Assn.list pAddr ((encPhi G.n φ).take v ++ List.replicate (G.n - v) 0)]⟩)
    with ⟨c, prod, e⟩
  · have hcv_le : comp[v]'(by omega) ≤ G.n := by
      have := hbound v hhi
      rwa [List.getD_eq_getElem _ _ (by omega)] at this
    have hmul_le : G.maxWeight * comp[v]'(by omega) ≤ G.maxWeight * G.n :=
      Nat.mul_le_mul_left G.maxWeight hcv_le
    have henc_lt : encInt (-((G.maxWeight * comp[v]'(by omega) : ℕ) : ℤ)) < 2 ^ w := by
      refine encInt_lt_of_natAbs_lt ?_
      simp only [Int.natAbs_neg, Int.natAbs_natCast]
      omega
    sep_step
    sep_step
    sep_step from (G.maxWeight * comp[v]'(by omega))
    sep_run
    refine set_take_append_rep (by simp) (by simp; omega) ?_
    simp only [encPhi, List.getElem_map, List.getElem_range, he_1]
    congr 1
    simp only [φ, lemma54Potential, sccPotential, List.getD_eq_getElem _ _ (show v < comp.length by omega)]
    push_cast; ring
  · sep_run

theorem buildSccPotential_meetsO {w : ℕ} {p : Program} {f zNegNatP : ℕ}
    (hp : p.procs[f]? = some (buildSccPotential zNegNatP))
    (hnn : p.procs[zNegNatP]? = some zNegNat) :
    MeetsO w p f (buildSccPotentialSpec w) fun x _ => x.1.n + 1 :=
  MeetsO.of_meets (buildSccPotential_meets hp (zNegNat_meets hnn))
    ⟨65, fun _ => by dsimp; wr_omega⟩

/-! ### Helper 3: `unadjustDists` -/

/-- Unadjust a single `DistWord` `d` of `G_φ` at vertex `u` with source `s`. -/
def unadjustDistWord (φ : ℕ → ℤ) (s u d : ℕ) : ℕ :=
  if d = 0 then 0 else encInt (decInt (d - 1) + φ u - φ s) + 1

/-- Unadjust the entire `DistWord` list `dsPhi` of `G_φ`. -/
def unadjustDistList (φ : ℕ → ℤ) (s : ℕ) (dsPhi : List ℕ) : List ℕ :=
  (List.range dsPhi.length).map fun u => unadjustDistWord φ s u (dsPhi.getD u 0)

@[simp, sep_len] theorem length_unadjustDistList (φ : ℕ → ℤ) (s : ℕ) (dsPhi : List ℕ) :
    (unadjustDistList φ s dsPhi).length = dsPhi.length := by
  simp [unadjustDistList]

/-- Correctness of `unadjustDistList`: recovers `IsDistList G s` via `lemma_5_4_dist`. -/
theorem isDistList_unadjustDistList {G : Graph} (hG : G.IsValid)
    (hscc : ∀ e ∈ G.edges, e.2.1 ∈ G.scc e.1 → 0 ≤ e.2.2)
    {comp : ℕ → ℕ} (htopo : G.IsTopoSCC comp)
    {s : ℕ} {dsPhi : List ℕ}
    (hds : IsDistList (G.adjust (lemma54Potential G comp)) s dsPhi) :
    IsDistList G s (unadjustDistList (lemma54Potential G comp) s dsPhi) := by
  set φ := lemma54Potential G comp
  have hlen : dsPhi.length = G.n := hds.1
  refine ⟨by simp [hlen], fun u hu => ?_⟩
  have hdu := hds.2 u hu
  have hget : (unadjustDistList φ s dsPhi).getD u 0 = unadjustDistWord φ s u (dsPhi.getD u 0) := by
    rw [List.getD_eq_getElem _ _ (by simp [hlen]; exact hu)]
    simp [unadjustDistList]
  rw [hget]
  obtain ⟨_, _, h54⟩ := lemma_5_4_dist hG hscc htopo s (dφ := (G.adjust φ).dist s) (fun _ _ => rfl)
  have hdist_eq : G.dist s u = lemma54Dist φ s ((G.adjust φ).dist s) u := (h54 u hu).symm
  rw [hdist_eq]
  rcases hdu with ⟨htop, h0⟩ | ⟨z, hz, henc⟩
  · left
    refine ⟨?_, ?_⟩
    · unfold lemma54Dist; rw [htop, EReal.top_add_coe]
    · simp only [unadjustDistWord, h0, ↓reduceIte]
  · right
    refine ⟨z + φ u - φ s, ?_, ?_⟩
    · unfold lemma54Dist
      rw [hz, ← EReal.coe_add]
      congr 1; push_cast; ring
    · simp only [unadjustDistWord, henc, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        ↓reduceIte, Nat.add_sub_cancel, decInt_encInt]

/-- Recover `DistWord`s for `G` from Dijkstra's `DistWord`s on `G_φ` and `encPhi G.n φ`. -/
wram_def unadjustDists (zAddP zSubP : ℕ) (dsPhiAddr, phiAddr, dsOutAddr, n, s) {
  ps := mem[phiAddr + s]
  for u in 0 .. n {
    d := mem[dsPhiAddr + u]
    if d == 0 {
      mem[dsOutAddr + u] := 0
    } else {
      pu := mem[phiAddr + u]
      t1 := zAddP(d - 1, pu)
      t2 := zSubP(t1, ps)
      mem[dsOutAddr + u] := t2 + 1
    }
  }
  return 0
}

def unadjustDistsSpec (w : ℕ) : Spec (Graph × (ℕ → ℤ) × ℕ × List ℕ) where
  pre := fun (G, φ, s, dsPhi) args => ⨆ (dAddr : ℕ) (pAddr : ℕ) (oAddr : ℕ),
    ⌜args = [dAddr, pAddr, oAddr, G.n, s] ∧ G.IsValid ∧ s < G.n ∧
      (G.adjust φ).IsNonneg ∧ (G.adjust φ).maxWeight ≤ G.maxWeight * (G.n + 1) ∧
      (∀ v < G.n, (φ v).natAbs ≤ G.maxWeight * G.n) ∧
      IsDistList (G.adjust φ) s dsPhi ∧ WordFits lemma54Fit G w⌝ *
      Assn.list dAddr dsPhi * Assn.list pAddr (encPhi G.n φ) *
      Assn.list oAddr (List.replicate G.n 0)
  post := fun (G, φ, s, dsPhi) args v => ⨆ (dAddr : ℕ) (pAddr : ℕ) (oAddr : ℕ),
    ⌜args = [dAddr, pAddr, oAddr, G.n, s] ∧ v = 0⌝ *
      Assn.list dAddr dsPhi * Assn.list pAddr (encPhi G.n φ) *
      Assn.list oAddr (unadjustDistList φ s dsPhi)

theorem unadjustDists_meets {w : ℕ} {p : Program} {f zAddP zSubP : ℕ}
    (hp : p.procs[f]? = some (unadjustDists zAddP zSubP))
    (hadd : Meets w p zAddP ((zAddSpec w).withCost fun _ _ => 35))
    (hsub : Meets w p zSubP ((zSubSpec w).withCost fun _ _ => 35)) :
    Meets w p f ((unadjustDistsSpec w).withCost fun x _ => 135 * x.1.n + 30) := by
  sep_enter ⟨G, φ, s, dsPhi⟩ with hG hs hnn hmw hphi hds hfit
  have hw : 2 < 2 ^ w := wordFits_two_lt (by unfold lemma54Fit; omega) hfit
  have hpoly := lemma54_poly_lt_two_pow hfit
  have hdlen : dsPhi.length = G.n := hds.1
  have h0 : List.replicate G.n 0 =
      (unadjustDistList φ s dsPhi).take 0 ++ List.replicate (G.n - 0) 0 := by simp
  sep_apply (congrArg (Assn.list oAddr) h0)
  sep_step
  have hps_eq : ps = encInt (φ s) := by rw [hps]; simp [encPhi]
  subst hps_eq
  sep_for (fun u (t : ℕ × ℕ × ℕ × ℕ) =>
      ⟨[dAddr, pAddr, oAddr, G.n, s, encInt (φ s), u, t.1, t.2.1, t.2.2.1, t.2.2.2],
       u ≤ G.n, 125 * (G.n - u) + 5,
       [Assn.list dAddr dsPhi, Assn.list pAddr (encPhi G.n φ),
        Assn.list oAddr ((unadjustDistList φ s dsPhi).take u ++ List.replicate (G.n - u) 0)]⟩)
    with ⟨d, pu, t1, t2⟩
  · sep_step
    have hd_get : dsPhi[u]'(by omega) = dsPhi.getD u 0 :=
      (List.getD_eq_getElem _ 0 (by omega)).symm
    sep_step
    · -- `dsPhi[u] = 0`: `+∞` stays `0`
      sep_run
      refine set_take_append_rep (by simp [hdlen]) (by simp [hdlen]; omega) ?_
      simp only [unadjustDistList, List.getElem_map, List.getElem_range, ← hd_get,
        unadjustDistWord, hcond, ↓reduceIte]
    · -- `dsPhi[u] ≠ 0`: finite integer `z`, add `φ u` and subtract `φ s`
      have hdu := hds.2 u hhi
      rw [← hd_get] at hdu
      rcases hdu with ⟨_, h0⟩ | ⟨z, hz, henc⟩
      · exact absurd h0 hcond
      · have ⟨hz0, hz_hi⟩ := dist_coe_bounds_of_isNonneg hnn hz
        have hgn : (G.adjust φ).n = G.n := rfl
        rw [hgn] at hz_hi
        have hz_le : z ≤ (G.n : ℤ) * ((G.maxWeight : ℤ) * ((G.n : ℤ) + 1)) :=
          le_trans hz_hi (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hmw) (Int.natCast_nonneg _))
        have hpu_abs := hphi u hhi
        have hps_abs := hphi s hs
        have h1_abs : (z + φ u).natAbs ≤ G.n * (G.maxWeight * (G.n + 1)) + G.maxWeight * G.n := by
          have ht := Int.natAbs_add_le z (φ u)
          have hzn : z.natAbs ≤ G.n * (G.maxWeight * (G.n + 1)) := by
            have : (z.natAbs : ℤ) ≤ ((G.n * (G.maxWeight * (G.n + 1)) : ℕ) : ℤ) := by
              rw [Int.natAbs_of_nonneg hz0]; push_cast; exact hz_le
            exact Int.ofNat_le.mp this
          omega
        have h2_abs : (z + φ u - φ s).natAbs ≤
            G.n * (G.maxWeight * (G.n + 1)) + G.maxWeight * G.n + G.maxWeight * G.n := by
          have ht := Int.natAbs_sub_le (z + φ u) (φ s)
          omega
        have hbound_poly : G.n * (G.maxWeight * (G.n + 1)) + G.maxWeight * G.n + G.maxWeight * G.n ≤
            (G.n + 2) ^ 3 * (G.maxWeight + 2) := by
          have h1 : G.n * (G.maxWeight * (G.n + 1)) + G.maxWeight * G.n + G.maxWeight * G.n =
              G.maxWeight * (G.n * (G.n + 3)) := by ring
          have h2 : G.n * (G.n + 3) ≤ (G.n + 2) ^ 3 := by
            have : (G.n + 2) ^ 3 = G.n ^ 3 + 6 * G.n ^ 2 + 12 * G.n + 8 := by ring
            have : G.n * (G.n + 3) = G.n ^ 2 + 3 * G.n := by ring
            omega
          rw [h1, Nat.mul_comm]
          exact Nat.mul_le_mul h2 (by omega)
        have hfit1 : encInt (z + φ u) < 2 ^ w := encInt_lt_of_natAbs_lt (by omega)
        have hfit2 : encInt (z + φ u - φ s) + 1 < 2 ^ w := by
          have := encInt_le_two_mul_natAbs (z + φ u - φ s); omega
        sep_step
        have hpu_eq : pu_1 = encInt (φ u) := by rw [hpu_1]; simp [encPhi]
        subst hpu_eq
        have hd_sub : dsPhi[u]'(by omega) - 1 = encInt z := by omega
        sep_step from (z, φ u)
        sep_step from (z + φ u, φ s)
        sep_run
        refine set_take_append_rep (by simp [hdlen]) (by simp [hdlen]; omega) ?_
        simp only [unadjustDistList, List.getElem_map, List.getElem_range, ← hd_get,
          unadjustDistWord, hcond, ↓reduceIte, ht2_1, hd_sub, decInt_encInt]
  · sep_run

theorem unadjustDists_meetsO {w : ℕ} {p : Program} {f zAddP zSubP : ℕ}
    (hp : p.procs[f]? = some (unadjustDists zAddP zSubP))
    (hadd : p.procs[zAddP]? = some zAdd) (hsub : p.procs[zSubP]? = some zSub) :
    MeetsO w p f (unadjustDistsSpec w) fun x _ => x.1.n + 1 :=
  MeetsO.of_meets (unadjustDists_meets hp (zAdd_meets hadd) (zSub_meets hsub))
    ⟨135, fun _ => by dsimp; wr_omega⟩

end NegSSSP.FewNeg
