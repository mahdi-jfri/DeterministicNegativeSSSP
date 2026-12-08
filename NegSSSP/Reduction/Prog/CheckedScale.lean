module

public import NegSSSP.Reduction.Prog.Spec
public import NegSSSP.Reduction.Prog.WeightHelpers
public import NegSSSP.Reduction.Prog.CheckPotential
public import NegSSSP.Reduction.Prog.TreeDist
public import NegSSSP.Wram.Filter

import NegSSSP.Graph.NegCycle
import NegSSSP.Reduction.PathDist
import NegSSSP.Reduction.Scale
import Mathlib.Tactic.Linarith

/-!
# WordRAM implementation of `checkedScale`

This file implements deterministic `checkedScale` ([BCF23, `alg:scale`], made deterministic via
`checkPotential`) as two modular WordRAM procedures:

* `buildScaleTrim`: given `wadj o b wt G` and `W > 0`, computes `H_full = buildScaleGraph G W`
  and `H_trim = trimHeavyEdges H_full` in `O(n + m + 1)` steps and
  `scaleTrimSpace n m = 6 * m + 7 * n + 4` heap cells.
* `checkedScale`: calls `buildScaleTrim`, invokes the restricted SSSP solver (`fRS` meeting
  `restrictedSSSPSpec w space`), computes `treeDist` via `computeTreeDist`, verifies
  `checkPotential H_full d` via `checkPot`, and on success writes `encPhi G.n φ` to `phiOut`
  with `φ(v) = W * d(v)` (and writes `ok ∈ {0, 1}` to `okOut`, returning the new heap pointer).

Correctness bridges directly to `checkedScale_of_par_some` and `checkedScale_of_par_none` in
`NegSSSP/Reduction/Prog/Spec.lean`.
-/

@[expose] public section

namespace NegSSSP.Reduction

open WordRAM WordRAM.Sep WordRAM.Std
open NegSSSP NegSSSP.Graph NegSSSP.Wram NegSSSP.Spec

/-! ## Word-size, space, and helper lemmas for `checkedScale` -/

/-- Sufficient word-size condition for one call to `checkedScale` on `(G, W)`. -/
def CheckedScaleFits (G : Graph) (W w : ℕ) : Prop :=
  2 * ((G.n + 1) ^ 2 + G.maxWeight + (G.n + 1) * W + 6) < 2 ^ w ∧
  (G.n + 3) ^ (2 * restrictedSSSPFit) < 2 ^ w ∧
  G.m + G.n < 2 ^ w

/-- Heap cells used by `buildScaleTrim`: `wtScaled`, `H_full`, and `graphFilterWeightLe`. -/
def scaleTrimSpace (n m : ℕ) : ℕ := 6 * m + 7 * n + 4

/-- Exact heap cells used by `checkedScale` given `space` and `mTrim = H_trim.m`. -/
def checkedScaleSpace (space : ℕ → ℕ → ℕ) (n m mTrim : ℕ) : ℕ :=
  scaleTrimSpace n m + space (n + 1) mTrim + treeDistSpace (n + 1)

theorem filterWeightLe_eq_trimHeavyEdges (H : Graph) :
    filterWeightLe H (H.n : ℤ) = trimHeavyEdges H := rfl

private theorem buildScaleGraph_nm (G : Graph) (W : ℕ) :
    (buildScaleGraph G W).n = G.n + 1 ∧ (buildScaleGraph G W).m = G.m + G.n := by
  simp [buildScaleGraph, addSource, scaleEdgeWeights, Graph.m]

private theorem scaleEdgeWeights_edgesValid {G : Graph} (hG : EdgesValid G) (W : ℕ) :
    EdgesValid (scaleEdgeWeights G W) := by
  intro e he
  simp only [scaleEdgeWeights, List.mem_map] at he
  obtain ⟨e', he', rfl⟩ := he
  exact hG e' he'

private theorem buildScaleGraph_edgesValid {G : Graph} (hG : EdgesValid G) (W : ℕ) :
    EdgesValid (buildScaleGraph G W) := by
  intro e he
  have hnm := buildScaleGraph_nm G W
  simp only [buildScaleGraph, addSource, scaleEdgeWeights, List.mem_append, List.mem_map,
    List.mem_range] at he
  rcases he with ⟨e', he', rfl⟩ | ⟨v, hv, rfl⟩
  · have := hG e' he'; dsimp only; rw [hnm.1]; exact ⟨by omega, by omega⟩
  · dsimp only; rw [hnm.1]; exact ⟨by omega, by omega⟩

private theorem ceilDiv_plus_one_bounds {z : ℤ} {W M : ℕ} (hW : 0 < W)
    (hlow : -(3 * (W : ℤ)) < z) (habs : z.natAbs ≤ M) :
    (-1 : ℤ) ≤ ceilDiv z W + 1 ∧ ceilDiv z W + 1 ≤ (M : ℤ) + 2 := by
  have hWpos : (0 : ℤ) < (W : ℤ) := Int.natCast_pos.mpr hW
  have hlow' : -(2 * (W : ℤ)) ≤ z + (W : ℤ) - 1 := by omega
  have hge : (-2 : ℤ) ≤ ceilDiv z W := by
    unfold ceilDiv
    have h1 : (-2 : ℤ) * (W : ℤ) ≤ z + (W : ℤ) - 1 := by linarith
    exact (Int.le_ediv_iff_mul_le hWpos).mpr h1
  have hzle : z ≤ (M : ℤ) := by omega
  have hle : ceilDiv z W ≤ (M : ℤ) + 1 := by
    unfold ceilDiv
    have h1 : z + (W : ℤ) - 1 < ((M : ℤ) + 2) * (W : ℤ) := by nlinarith
    have h2 : (z + (W : ℤ) - 1) / (W : ℤ) < (M : ℤ) + 2 :=
      (Int.ediv_lt_iff_lt_mul hWpos).mpr h1
    omega
  exact ⟨by omega, by omega⟩

private theorem wordFits_trimHeavyEdges {G : Graph} (hG : G.IsValid) {W w : ℕ} (hW : 0 < W)
    (hlow : ∀ e ∈ G.edges, -(3 * (W : ℤ)) < e.2.2)
    (hfit : (G.n + 3) ^ (2 * restrictedSSSPFit) < 2 ^ w) :
    WordFits restrictedSSSPFit (trimHeavyEdges (buildScaleGraph G W)) w := by
  have hpre := scaleCall_isPreRestricted hG hW hlow
  unfold WordFits
  have h1 : ((trimHeavyEdges (buildScaleGraph G W)).n + 2) ^ restrictedSSSPFit ≤
      (G.n + 3) ^ restrictedSSSPFit := by
    rw [hpre.2.2.1]
  have h2 : ((trimHeavyEdges (buildScaleGraph G W)).maxWeight + 2) ^ restrictedSSSPFit ≤
      (G.n + 3) ^ restrictedSSSPFit := by
    apply Nat.pow_le_pow_left
    have := hpre.2.2.2.2; rw [hpre.2.2.1] at this; omega
  calc ((trimHeavyEdges (buildScaleGraph G W)).n + 2) ^ restrictedSSSPFit *
        ((trimHeavyEdges (buildScaleGraph G W)).maxWeight + 2) ^ restrictedSSSPFit
      ≤ (G.n + 3) ^ restrictedSSSPFit * (G.n + 3) ^ restrictedSSSPFit :=
        Nat.mul_le_mul h1 h2
    _ = (G.n + 3) ^ (2 * restrictedSSSPFit) := by
        rw [← Nat.pow_add, show restrictedSSSPFit + restrictedSSSPFit =
          2 * restrictedSSSPFit by omega]
    _ < 2 ^ w := hfit

private theorem treeDist_trim_bounds {G : Graph} (hG : G.IsValid) {W : ℕ} (hW : 0 < W)
    (hlow : ∀ e ∈ G.edges, -(3 * (W : ℤ)) < e.2.2) (par : ℕ → ℕ)
    {v : ℕ} {d : ℤ} (hd : treeDist (trimHeavyEdges (buildScaleGraph G W)) G.n par v = some d) :
    -((G.n : ℤ)) ≤ d ∧ d ≤ ((G.n : ℤ) * (G.n + 1 : ℤ)) := by
  have hpre := scaleCall_isPreRestricted hG hW hlow
  set H := trimHeavyEdges (buildScaleGraph G W)
  have hs : G.n < H.n := by rw [hpre.2.2.1]; omega
  have hge := treeDist_ge_of_edges_ge hs par (B := -1)
    (fun e he => (hpre.2.1.1 e he).1) (by omega) hd
  have hle := treeDist_le_of_edges_le hs par (B := (H.n : ℤ))
    (fun e he => (hpre.2.1.1 e he).2) (by omega) hd
  rw [hpre.2.2.1] at hge hle
  simp only [Nat.add_sub_cancel] at hge hle
  push_cast at hge hle
  exact ⟨by linarith, by linarith⟩

private theorem buildScaleGraph_edge_abs_le {G : Graph} {W : ℕ} (hW : 0 < W)
    (hlow : ∀ e ∈ G.edges, -(3 * (W : ℤ)) < e.2.2)
    {e : ℕ × ℕ × ℤ} (he : e ∈ (buildScaleGraph G W).edges) :
    (-1 : ℤ) ≤ e.2.2 ∧ e.2.2 ≤ (G.maxWeight : ℤ) + 2 := by
  simp only [buildScaleGraph, addSource, scaleEdgeWeights, List.mem_append, List.mem_map,
    List.mem_range] at he
  rcases he with ⟨e', he', rfl⟩ | ⟨v, _, rfl⟩
  · exact ceilDiv_plus_one_bounds hW (hlow e' he') (Graph.natAbs_le_maxWeight he')
  · dsimp only; exact ⟨by omega, by omega⟩

private theorem treeDist_trim_encInt_lt {G : Graph} (hG : G.IsValid) {W w : ℕ} (hW : 0 < W)
    (hlow : ∀ e ∈ G.edges, -(3 * (W : ℤ)) < e.2.2)
    (hfit1 : 2 * ((G.n + 1) ^ 2 + G.maxWeight + (G.n + 1) * W + 6) < 2 ^ w) (par : ℕ → ℕ)
    {v : ℕ} {d : ℤ} (hd : treeDist (trimHeavyEdges (buildScaleGraph G W)) G.n par v = some d) :
    encInt d < 2 ^ w := by
  have hb := treeDist_trim_bounds hG hW hlow par hd
  have hbound : -(((G.n + 1) ^ 2 : ℕ) : ℤ) ≤ d ∧ d ≤ (((G.n + 1) ^ 2 : ℕ) : ℤ) := by
    push_cast; constructor <;> nlinarith
  exact encInt_lt_of_natAbs_lt (by omega)

private theorem buildScaleGraph_edge_add_encInt_lt {G : Graph} (hG : G.IsValid) {W w : ℕ}
    (hW : 0 < W) (hlow : ∀ e ∈ G.edges, -(3 * (W : ℤ)) < e.2.2)
    (hfit1 : 2 * ((G.n + 1) ^ 2 + G.maxWeight + (G.n + 1) * W + 6) < 2 ^ w) (par : ℕ → ℕ)
    {e : ℕ × ℕ × ℤ} (he : e ∈ (buildScaleGraph G W).edges) {du : ℤ}
    (hdu : treeDist (trimHeavyEdges (buildScaleGraph G W)) G.n par e.1 = some du) :
    encInt (du + e.2.2) < 2 ^ w := by
  have hdb := treeDist_trim_bounds hG hW hlow par hdu
  have heb := buildScaleGraph_edge_abs_le hW hlow he
  have hbound : -(((G.n + 1) ^ 2 + G.maxWeight + 2 : ℕ) : ℤ) ≤ du + e.2.2 ∧
      du + e.2.2 ≤ (((G.n + 1) ^ 2 + G.maxWeight + 2 : ℕ) : ℤ) := by
    push_cast; constructor <;> nlinarith
  exact encInt_lt_of_natAbs_lt (by omega)

private theorem free_split_of_le (a k r : ℕ) (hk : k ≤ r) :
    Assn.free a r = Assn.free a k * Assn.free (a + k) (r - k) := by
  unfold Assn.free
  have heq : r = k + (r - k) := by omega
  conv_lhs => rw [heq]
  exact list_replicate_split a k (r - k)

private theorem free_to_tank_zero (a k : ℕ) :
    Assn.free a k = Assn.tank a (k + 0) * $ (-(k : ℤ)) := by
  unfold Assn.tank
  rw [Nat.add_zero, mul_assoc, ← Assn.credits_add]
  simp

/-! ## Helper procedure: `buildScaleTrim` -/

/-- Build `H_full = buildScaleGraph G W` and `H_trim = trimHeavyEdges H_full` in
`scaleTrimSpace G.n G.m = 6 * G.m + 7 * G.n + 4` cells starting at `h`, returning `H_trim.m`.

Output layout relative to `h`:
* `H_full`: `oFull = h + m`, `bFull = h + m + n + 2`, `wtFull = h + 2 * m + 2 * n + 2`.
* `hFilt = h + 3 * m + 3 * n + 2`.
* `H_trim`: `oTrim = hFilt + (m + n)`, `bTrim = hFilt + (n + 2) + (m + n)`,
  `wtTrim = hFilt + (n + 2) + 2 * (m + n)`.
* Free heap continues at `h + scaleTrimSpace n m`. -/
wram_def buildScaleTrim (cdP addSrcP filtP : ℕ) (o, b, wt, n, m, W, h) {
  wtSc := h
  x := cdP(wt, wtSc, m, W)
  oFull := h + m
  bFull := oFull + n + 2
  wtFull := bFull + m + n
  x := addSrcP(o, b, wtSc, oFull, bFull, wtFull, n, m)
  hFilt := wtFull + m + n
  encB := n + 1 + n + 1
  mTrim := filtP(oFull, bFull, wtFull, n + 1, m + n, encB, hFilt)
  return mTrim
}

def buildScaleTrimSpec (w : ℕ) : Spec (Graph × ℕ) where
  pre := fun (G, W) args => ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (h : ℕ),
    ⌜args = [o, b, wt, G.n, G.m, W, h] ∧ G.IsValid ∧ 0 < W ∧
      (∀ e ∈ G.edges, -(3 * (W : ℤ)) < e.2.2) ∧
      CheckedScaleFits G W w ∧ h + scaleTrimSpace G.n G.m < 2 ^ w⌝ *
      wadj o b wt G * Assn.free h (2 ^ w - h)
  post := fun (G, W) args mTrim => ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (h : ℕ),
    let H_full := buildScaleGraph G W
    let H_trim := trimHeavyEdges H_full
    let hFilt := h + 3 * G.m + 3 * G.n + 2
    ⌜args = [o, b, wt, G.n, G.m, W, h] ∧ mTrim = H_trim.m⌝ *
      wadj o b wt G *
      wadj (h + G.m) (h + G.m + G.n + 2) (h + 2 * G.m + 2 * G.n + 2) H_full *
      wadj (hFilt + (G.m + G.n)) (hFilt + (G.n + 2) + (G.m + G.n))
        (hFilt + (G.n + 2) + 2 * (G.m + G.n)) H_trim *
      Assn.gc * Assn.free (h + scaleTrimSpace G.n G.m) (2 ^ w - (h + scaleTrimSpace G.n G.m))

private theorem free_split_scaleTrim (h n m r : ℕ) (hr : scaleTrimSpace n m ≤ r) :
    Assn.free h r =
      Assn.list h (List.replicate m 0) *
      Assn.list (h + m) (List.replicate (n + 2) 0) *
      Assn.list (h + m + n + 2) (List.replicate (m + n) 0) *
      Assn.list (h + 2 * m + 2 * n + 2) (List.replicate (m + n) 0) *
      Assn.free (h + 3 * m + 3 * n + 2) (filterSpace (n + 1) (m + n)) *
      Assn.free (h + scaleTrimSpace n m) (r - scaleTrimSpace n m) := by
  have hsp : scaleTrimSpace n m =
      m + ((n + 2) + ((m + n) + ((m + n) + filterSpace (n + 1) (m + n)))) := by
    unfold scaleTrimSpace filterSpace; omega
  rw [free_split_of_le h (scaleTrimSpace n m) r hr]
  have hfst : Assn.free h (scaleTrimSpace n m) =
      Assn.list h (List.replicate m 0) *
      Assn.list (h + m) (List.replicate (n + 2) 0) *
      Assn.list (h + m + n + 2) (List.replicate (m + n) 0) *
      Assn.list (h + 2 * m + 2 * n + 2) (List.replicate (m + n) 0) *
      Assn.free (h + 3 * m + 3 * n + 2) (filterSpace (n + 1) (m + n)) := by
    unfold Assn.free
    rw [hsp,
      list_replicate_split h m (n + 2 + (m + n + (m + n + filterSpace (n + 1) (m + n)))),
      list_replicate_split (h + m) (n + 2) (m + n + (m + n + filterSpace (n + 1) (m + n))),
      list_replicate_split (h + m + (n + 2)) (m + n) (m + n + filterSpace (n + 1) (m + n)),
      list_replicate_split (h + m + (n + 2) + (m + n)) (m + n) (filterSpace (n + 1) (m + n))]
    simp only [show h + m + (n + 2) = h + m + n + 2 by omega,
      show h + m + n + 2 + (m + n) = h + 2 * m + 2 * n + 2 by omega,
      show h + 2 * m + 2 * n + 2 + (m + n) = h + 3 * m + 3 * n + 2 by omega, mul_assoc]
  rw [hfst]

theorem buildScaleTrim_meets {w : ℕ} {p : Program} {f cdP addSrcP filtP : ℕ}
    (hp : p.procs[f]? = some (buildScaleTrim cdP addSrcP filtP))
    (hcd : Meets w p cdP ((arrCeilDivPlusOneSpec w).withCost fun x _ => 85 * x.1.length + 20))
    (has : Meets w p addSrcP ((graphAddSourceSpec w).withCost fun G _ => 45 * G.m + 45 * G.n + 120))
    (hfl : Meets w p filtP ((graphFilterWeightLeSpec w).withCost fun x _ =>
      145 * x.1.m + 75 * x.1.n + 120)) :
    Meets w p f ((buildScaleTrimSpec w).withCost fun x _ => 310 * x.1.m + 310 * x.1.n + 450) := by
  sep_enter ⟨G, W⟩ with hG hW hlow hfits hsp
  obtain ⟨hfit1, hfit2, hmn⟩ := hfits
  have hw2 : 2 < 2 ^ w := by
    have : 1 ≤ (G.n + 1) ^ 2 := by nlinarith
    omega
  have hsp_le : scaleTrimSpace G.n G.m ≤ 2 ^ w - h := by omega
  sep_apply free_split_scaleTrim h G.n G.m (2 ^ w - h) hsp_le
  set zs := (List.range G.n).flatMap (outWts G)
  have hzs_len : zs.length = G.m := by
    have h1 : (zs.map encInt).length = G.m := length_wTargets_eq hG.1
    simpa using h1
  have hzs_fit : ∀ z ∈ zs, z.natAbs + W < 2 ^ w ∧ encInt (ceilDiv z W + 1) < 2 ^ w := by
    intro z hz
    obtain ⟨e, he, rfl⟩ := (flatMap_outWts_mem_iff hG.1).mp hz
    have habs : e.2.2.natAbs ≤ G.maxWeight := Graph.natAbs_le_maxWeight he
    have hcb := ceilDiv_plus_one_bounds hW (hlow e he) habs
    have hnat : (ceilDiv e.2.2 W + 1).natAbs ≤ G.maxWeight + 2 := by omega
    have hWle : W ≤ (G.n + 1) * W := Nat.le_mul_of_pos_left W (Nat.succ_pos _)
    exact ⟨by omega, encInt_lt_of_natAbs_lt (by omega)⟩
  have hwadj_G : wadj o b wt G =
      Assn.list o (offsets G.n (outAdj G)) * Assn.list b (targets G.n (outAdj G)) *
        Assn.list wt (zs.map encInt) := rfl
  sep_apply hwadj_G
  sep_step
  -- Step 1: arrCeilDivPlusOne
  sep_step from (zs, W)
  -- Reconstruct wadj of G_sc = scaleEdgeWeights G W
  set G_sc := scaleEdgeWeights G W
  have hGsc_n : G_sc.n = G.n := rfl
  have hGsc_m : G_sc.m = G.m := by simp [G_sc, scaleEdgeWeights, Graph.m]
  have hGsc_ev : EdgesValid G_sc := scaleEdgeWeights_edgesValid hG.1 W
  have hwtSc_eq : zs.map (fun z => encInt (ceilDiv z W + 1)) = wTargets G_sc :=
    (wTargets_scaleEdgeWeights G W).symm
  have hwadj_Gsc :
      Assn.list o (offsets G.n (outAdj G)) * Assn.list b (targets G.n (outAdj G)) *
        Assn.list h (zs.map fun z => encInt (ceilDiv z W + 1)) =
      wadj o b h G_sc := by
    rw [hwtSc_eq]; unfold wadj; rw [hGsc_n, outAdj_scaleEdgeWeights]; rfl
  sep_apply hwadj_Gsc
  -- Step 2: graphAddSource
  have hsp_raw : h + 6 * G.m + 7 * G.n + 4 < 2 ^ w := by unfold scaleTrimSpace at hsp; omega
  sep_step; sep_step; sep_step
  sep_step from G_sc
  -- Restore wadj o b wt G from wadj o b h G_sc and Assn.list wt (zs.map encInt)
  sep_apply hwadj_Gsc.symm
  sep_apply hwadj_G.symm
  -- Step 3: graphFilterWeightLe on H_full
  set H_full := buildScaleGraph G W
  have hHf_nm := buildScaleGraph_nm G W
  have hHf_n : H_full.n = G.n + 1 := hHf_nm.1
  have hHf_m : H_full.m = G.m + G.n := hHf_nm.2
  have hHf_ev : EdgesValid H_full := buildScaleGraph_edgesValid hG.1 W
  have hencB : G.n + 1 + G.n + 1 = encInt ((H_full.n : ℕ) : ℤ) := by
    rw [hHf_n, encInt_ofNat]; omega
  sep_step; sep_step
  have hft_tank :
      Assn.free (h + 3 * G.m + 3 * G.n + 2) (filterSpace (G.n + 1) (G.m + G.n)) =
        Assn.tank (h + 3 * G.m + 3 * G.n + 2) (filterSpace H_full.n H_full.m + 0) *
        $ (- ((filterSpace (G.n + 1) (G.m + G.n) : ℕ) : ℤ)) := by
    rw [hHf_n, hHf_m]; exact free_to_tank_zero _ _
  sep_apply hft_tank
  have hfit_flt : h + 3 * G.m + 3 * G.n + 2 + filterSpace H_full.n H_full.m < 2 ^ w := by
    rw [hHf_n, hHf_m]; unfold filterSpace; omega
  sep_step from (H_full, (H_full.n : ℤ), 0)
  rw [filterWeightLe_eq_trimHeavyEdges] at *
  sep_run
  unfold filterSpace; wr_omega

/-! ## Helper procedure: `runRestrictedAndDist` -/

/-- Build `H_full` and `H_trim`, run `rsP` (`restrictedSSSPSpec`), and run `tdP`
(`computeTreeDist`). Returns `hEnd = h + checkedScaleSpace space n m H_trim.m`, with
`reached` at `hEnd - treeDistSpace (n + 1)` and `dists` at `hEnd - treeDistSpace (n + 1) + n + 1`. -/
wram_def runRestrictedAndDist (bstP rsP tdP : ℕ) (o, b, wt, n, m, W, h) {
  mTrim := bstP(o, b, wt, n, m, W, h)
  hFilt := h + 3 * m + 3 * n + 2
  oTrim := hFilt + m + n
  bTrim := oTrim + n + 2
  wtTrim := bTrim + m + n
  hRS := h + 6 * m + 7 * n + 4
  hTD := rsP(oTrim, bTrim, wtTrim, n + 1, mTrim, n, hRS)
  hEnd := tdP(oTrim, bTrim, wtTrim, hRS, n + 1, n, hTD)
  return hEnd
}

def runRestrictedAndDistSpec (w : ℕ) (space : ℕ → ℕ → ℕ) : Spec (Graph × ℕ) where
  pre := fun (G, W) args => ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (h : ℕ),
    ⌜args = [o, b, wt, G.n, G.m, W, h] ∧ G.IsValid ∧ 0 < W ∧
      (∀ e ∈ G.edges, -(3 * (W : ℤ)) < e.2.2) ∧
      CheckedScaleFits G W w ∧
      h + checkedScaleSpace space G.n G.m (trimHeavyEdges (buildScaleGraph G W)).m < 2 ^ w⌝ *
      wadj o b wt G * Assn.free h (2 ^ w - h)
  post := fun (G, W) args hEnd =>
    let H_full := buildScaleGraph G W
    let H_trim := trimHeavyEdges H_full
    ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (h : ℕ) (par : List ℕ) (reached : List ℕ) (dists : List ℕ),
      let hTD := h + scaleTrimSpace G.n G.m + space (G.n + 1) H_trim.m
      ⌜args = [o, b, wt, G.n, G.m, W, h] ∧
        hEnd = hTD + treeDistSpace (G.n + 1) ∧
        par.length = H_trim.n ∧
        (H_trim.IsRestricted G.n → IsParList H_trim G.n par) ∧
        RepresentsDistOpt H_trim.n (treeDist H_trim G.n fun x => par.getD x 0) reached dists⌝ *
        wadj o b wt G *
        wadj (h + G.m) (h + G.m + G.n + 2) (h + 2 * G.m + 2 * G.n + 2) H_full *
        Assn.list (h + scaleTrimSpace G.n G.m) par *
        Assn.list hTD reached * Assn.list (hTD + (G.n + 1)) dists *
        Assn.gc * Assn.free hEnd (2 ^ w - hEnd)

theorem runRestrictedAndDist_meets {w : ℕ} {p : Program} {f bstP rsP tdP : ℕ}
    {space : ℕ → ℕ → ℕ} {C_rs : ℕ}
    (hp : p.procs[f]? = some (runRestrictedAndDist bstP rsP tdP))
    (hbst : Meets w p bstP ((buildScaleTrimSpec w).withCost fun x _ => 310 * x.1.m + 310 * x.1.n + 450))
    (hrs : Meets w p rsP ((restrictedSSSPSpec w space).withCost fun x _ =>
      C_rs * restrictedSSSPCost x.1))
    (htd : Meets w p tdP ((computeTreeDistSpec w).withCost fun x _ => 70 * x.1.m + 570 * x.1.n + 400)) :
    Meets w p f ((runRestrictedAndDistSpec w space).withCost fun x _ =>
      let H_trim := trimHeavyEdges (buildScaleGraph x.1 x.2)
      C_rs * restrictedSSSPCost H_trim + 400 * x.1.m + 1100 * x.1.n + 1600) := by
  sep_enter ⟨G, W⟩ with hG hW hlow hfits hsp
  obtain ⟨hfit1, hfit2, hmn⟩ := hfits
  set H_full := buildScaleGraph G W
  set H_trim := trimHeavyEdges H_full
  have hpre := scaleCall_isPreRestricted hG hW hlow
  have hHt_val : H_trim.IsValid := hpre.1
  have hHt_pre : IsPreRestricted H_trim G.n := hpre.2.1
  have hHt_n : H_trim.n = G.n + 1 := hpre.2.2.1
  have hHt_m_le : H_trim.m ≤ G.m + G.n := hpre.2.2.2.1
  have hHt_wf : WordFits restrictedSSSPFit H_trim w :=
    wordFits_trimHeavyEdges hG hW hlow hfit2
  have hw2 : 2 < 2 ^ w := by
    have : 1 ≤ (G.n + 1) ^ 2 := by nlinarith
    omega
  have hsp_unfold :
      h + scaleTrimSpace G.n G.m + space (G.n + 1) H_trim.m + treeDistSpace (G.n + 1) < 2 ^ w := by
    unfold checkedScaleSpace at hsp; omega
  have hst_sp : h + scaleTrimSpace G.n G.m < 2 ^ w := by omega
  have hst_raw : scaleTrimSpace G.n G.m = 6 * G.m + 7 * G.n + 4 := rfl
  -- Step 1: buildScaleTrim
  sep_step from (G, W)
  sep_step; sep_step; sep_step; sep_step; sep_step
  -- Step 2: fRS
  set hRS_addr := h + scaleTrimSpace G.n G.m
  sep_apply free_split_of_le hRS_addr (space (G.n + 1) H_trim.m) (2 ^ w - hRS_addr) (by omega)
  have hfree_rs :
      Assn.free hRS_addr (space (G.n + 1) H_trim.m) =
        Assn.free hRS_addr (space H_trim.n H_trim.m) *
          Assn.tank (hRS_addr + space H_trim.n H_trim.m) 0 := by
    rw [hHt_n]; unfold Assn.tank Assn.free; simp
  sep_apply hfree_rs
  have hhRS_sp : hRS + space H_trim.n H_trim.m < 2 ^ w := by rw [hHt_n]; omega
  sep_step from (H_trim, G.n, 0)
  -- Step 3: computeTreeDist
  set hTD_addr := hRS_addr + space (G.n + 1) H_trim.m
  have hhTD_eq : hTD = hTD_addr := by rw [hhTD, hHt_n]; omega
  have hTD_free_eq :
      Assn.free hTD_addr (2 ^ w - hRS_addr - space (G.n + 1) H_trim.m) =
        Assn.free hTD (treeDistSpace H_trim.n + (2 ^ w - (hTD_addr + treeDistSpace H_trim.n))) := by
    rw [hhTD_eq, hHt_n]; congr 1; omega
  sep_apply hTD_free_eq
  have hhTD_sp : hTD + treeDistSpace H_trim.n < 2 ^ w := by rw [hhTD_eq, hHt_n]; omega
  have htd_fits : ∀ v < H_trim.n, ∀ d,
      treeDist H_trim G.n (fun x => par.getD x 0) v = some d → encInt d < 2 ^ w :=
    fun _ _ _ hd => treeDist_trim_encInt_lt hG hW hlow hfit1 _ hd
  sep_step from (H_trim, G.n, par, 2 ^ w - (hTD_addr + treeDistSpace H_trim.n))
  have hhEnd_eq : hEnd = hTD_addr + treeDistSpace (G.n + 1) := by
    rw [hhEnd, hhTD_eq, hHt_n]
  have hfree_end :
      Assn.free (hTD + treeDistSpace H_trim.n) (2 ^ w - (hTD_addr + treeDistSpace H_trim.n)) =
        Assn.free hEnd (2 ^ w - hEnd) := by
    rw [hhEnd, hhTD_eq]
  have hr_eq : Assn.list hTD reached = Assn.list hTD_addr reached := by rw [hhTD_eq]
  have hd_eq : Assn.list (hTD + H_trim.n) dists = Assn.list (hTD_addr + (G.n + 1)) dists := by
    rw [hhTD_eq, hHt_n]
  have hpar_eq : Assn.list hRS par = Assn.list (h + scaleTrimSpace G.n G.m) par := by
    congr 1; omega
  sep_apply hpar_eq
  sep_apply hfree_end
  sep_apply hr_eq
  sep_apply hd_eq
  sep_apply (show Assn.tank (hRS + space H_trim.n H_trim.m) 0 = 1 by
    unfold Assn.tank Assn.free; simp)
  sep_run

/-! ## Main procedure: `checkedScaleProg` -/

/-- Execute deterministic `checkedScale` on `(G, W)`:
call `rdP` (`runRestrictedAndDist`), verify `checkPotential H_full d` via `chkP`, write
`ok ∈ {0, 1}` to `okOut`, and if `ok = 1` write `encPhi G.n φ` to `phiOut`. Returns `hEnd`. -/
wram_def checkedScaleProg (rdP chkP mulP : ℕ) (o, b, wt, n, m, W, phiOut, okOut, h) {
  hEnd := rdP(o, b, wt, n, m, W, h)
  oFull := h + m
  bFull := oFull + n + 2
  wtFull := bFull + m + n
  hTD := hEnd - (9 * n + 10)
  ok := chkP(oFull, bFull, wtFull, hTD, hTD + n + 1, n + 1)
  mem[okOut] := ok
  if ok == 1 {
    x := mulP(hTD + n + 1, phiOut, n, W)
  }
  return hEnd
}

def checkedScaleSpec (w : ℕ) (space : ℕ → ℕ → ℕ) : Spec (Graph × ℕ) where
  pre := fun (G, W) args => ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (phiOut : ℕ) (okOut : ℕ)
      (oldOk : ℕ) (h : ℕ),
    ⌜args = [o, b, wt, G.n, G.m, W, phiOut, okOut, h] ∧ G.IsValid ∧ 0 < W ∧
      (∀ e ∈ G.edges, -(3 * (W : ℤ)) < e.2.2) ∧
      CheckedScaleFits G W w ∧
      h + checkedScaleSpace space G.n G.m (trimHeavyEdges (buildScaleGraph G W)).m < 2 ^ w⌝ *
      wadj o b wt G * Assn.list phiOut (List.replicate G.n 0) * (okOut ↦ oldOk) *
      Assn.free h (2 ^ w - h)
  post := fun (G, W) args hEnd => ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (phiOut : ℕ) (okOut : ℕ)
      (ok : ℕ) (phiWords : List ℕ) (h : ℕ),
    ⌜args = [o, b, wt, G.n, G.m, W, phiOut, okOut, h] ∧
      hEnd = h + checkedScaleSpace space G.n G.m (trimHeavyEdges (buildScaleGraph G W)).m ∧
      (ok = 0 ∨ ok = 1) ∧ phiWords.length = G.n ∧
      (ok = 1 → ∃ φ : ℕ → ℤ, phiWords = encPhi G.n φ ∧
        (∀ e ∈ (G.adjust φ).edges, -(2 * (W : ℤ)) < e.2.2) ∧
        (∀ v < G.n, -((G.n * W : ℕ) : ℤ) ≤ φ v ∧ φ v ≤ 0)) ∧
      (ok = 0 → HasNegCycle G)⌝ *
      wadj o b wt G * Assn.list phiOut phiWords * (okOut ↦ ok) *
      Assn.gc * Assn.free hEnd (2 ^ w - hEnd)

private theorem dists_take_eq_encPhi {n : ℕ} {d : ℕ → Option ℤ} {reached dists : List ℕ}
    (hrep : RepresentsDistOpt (n + 1) d reached dists)
    (hsome : ∀ v < n, (d v).isSome = true) :
    dists.take n = ((List.range n).map fun v => (d v).getD 0).map encInt := by
  apply List.ext_getElem
  · simp [hrep.2.1]
  · intro i hi1 hi2
    have hi : i < n := by simp [hrep.2.1] at hi1; exact hi1
    rw [List.getElem_take, List.getElem_map, List.getElem_map, List.getElem_range]
    have hsi := hsome i hi
    cases hdi : d i with
    | none => simp [hdi] at hsi
    | some z =>
      have hv := hrep.2.2 i (by omega)
      rw [hdi] at hv
      rw [← List.getD_eq_getElem _ 0 (by rw [hrep.2.1]; omega), hv.2]; rfl

theorem checkedScale_meets {w : ℕ} {p : Program} {f rdP chkP mulP : ℕ}
    {space : ℕ → ℕ → ℕ} {C_rs : ℕ}
    (hp : p.procs[f]? = some (checkedScaleProg rdP chkP mulP))
    (hrd : Meets w p rdP ((runRestrictedAndDistSpec w space).withCost fun x _ =>
      let H_trim := trimHeavyEdges (buildScaleGraph x.1 x.2)
      C_rs * restrictedSSSPCost H_trim + 400 * x.1.m + 1100 * x.1.n + 1600))
    (hchk : Meets w p chkP ((checkPotSpec w).withCost fun x _ => 150 * x.1.m + 100 * x.1.n + 45))
    (hmul : Meets w p mulP ((arrMulNatZSpec w).withCost fun x _ => 70 * x.1.length + 20)) :
    Meets w p f ((checkedScaleSpec w space).withCost fun x _ =>
      let H_trim := trimHeavyEdges (buildScaleGraph x.1 x.2)
      C_rs * restrictedSSSPCost H_trim + 600 * x.1.m + 1450 * x.1.n + 2000) := by
  sep_enter ⟨G, W⟩ with hG hW hlow hfits hsp
  obtain ⟨hfit1, hfit2, hmn⟩ := hfits
  set H_full := buildScaleGraph G W
  set H_trim := trimHeavyEdges H_full
  have hHf_nm := buildScaleGraph_nm G W
  have hHf_ev : EdgesValid H_full := buildScaleGraph_edgesValid hG.1 W
  have hHt_n : H_trim.n = G.n + 1 := (scaleCall_isPreRestricted hG hW hlow).2.2.1
  have hw2 : 2 < 2 ^ w := by
    have : 1 ≤ (G.n + 1) ^ 2 := by nlinarith
    omega
  -- Step 1: runRestrictedAndDist
  sep_step from (G, W)
  have htd_space : treeDistSpace (G.n + 1) = 9 * G.n + 10 := by unfold treeDistSpace; omega
  have hsp_raw : h + 6 * G.m + 7 * G.n + 4 + space (G.n + 1) H_trim.m + (9 * G.n + 10) < 2 ^ w := by
    unfold checkedScaleSpace scaleTrimSpace treeDistSpace at hsp; omega
  have hst_raw : scaleTrimSpace G.n G.m = 6 * G.m + 7 * G.n + 4 := rfl
  sep_step; sep_step; sep_step; sep_step
  -- Step 2: checkPot on H_full
  set d_fn := treeDist H_trim G.n fun x => par.getD x 0
  have hrep_full : RepresentsDistOpt H_full.n d_fn reached dists := by
    rwa [hHf_nm.1, ← hHt_n]
  have hchk_fits : ∀ e ∈ H_full.edges, ∀ du, d_fn e.1 = some du →
      encInt (du + e.2.2) < 2 ^ w :=
    fun _ he _ hdu => buildScaleGraph_edge_add_encInt_lt hG hW hlow hfit1 _ he hdu
  have hhTD_eq : hTD = h + scaleTrimSpace G.n G.m + space (G.n + 1) H_trim.m := by
    rw [hhTD, hhEnd, htd_space]; dsimp only [H_trim, H_full]; omega
  sep_step from (H_full, d_fn, reached, dists)
  sep_step
  have hend_eq : hEnd = h + checkedScaleSpace space G.n G.m H_trim.m := by
    unfold checkedScaleSpace; omega
  -- Step 3: branch on ok == 1
  sep_step
  · -- ok = 1: checkPotential H_full d_fn = true
    have hchk_true : checkPotential H_full d_fn = true := by
      by_contra hfalse
      have hbf : checkPotential H_full d_fn = false := Bool.eq_false_iff.mpr hfalse
      rw [hbf] at hok; simp at hok; omega
    have hsome_all : ∀ v < G.n, (d_fn v).isSome = true := by
      have hall := (Bool.and_eq_true _ _).mp hchk_true |>.1
      simp only [List.all_eq_true, List.mem_range] at hall
      intro v hv; exact hall v (by rw [hHf_nm.1]; omega)
    have hcs := checkedScale_of_par_some hG hW hlow (fun x => par.getD x 0) hchk_true
    set d_vals : List ℤ := (List.range G.n).map fun v => (d_fn v).getD 0
    have hd_len : d_vals.length = G.n := by simp [d_vals]
    have hd_take : dists.take G.n = d_vals.map encInt :=
      dists_take_eq_encPhi (by rwa [hHt_n] at h_4) hsome_all
    have hd_split : Assn.list (h + scaleTrimSpace G.n G.m + space (G.n + 1) H_trim.m + (G.n + 1)) dists =
        Assn.list (h + scaleTrimSpace G.n G.m + space (G.n + 1) H_trim.m + (G.n + 1)) (d_vals.map encInt) *
          Assn.list (h + scaleTrimSpace G.n G.m + space (G.n + 1) H_trim.m + (G.n + 1) + G.n) (dists.drop G.n) := by
      conv_lhs => rw [← List.take_append_drop G.n dists, Assn.list_append, hd_take]
      simp [hd_len]
    sep_apply hd_split
    have hmul_fit : ∀ z ∈ d_vals, encInt ((W : ℤ) * z) < 2 ^ w := by
      intro z hz
      simp only [d_vals, List.mem_map, List.mem_range] at hz
      obtain ⟨v, hv, rfl⟩ := hz
      have hphi : -((G.n * W : ℕ) : ℤ) ≤ (W : ℤ) * (d_fn v).getD 0 ∧
          (W : ℤ) * (d_fn v).getD 0 ≤ 0 := hcs.2 v hv
      have hnat : ((W : ℤ) * (d_fn v).getD 0).natAbs ≤ G.n * W := by omega
      have hle : G.n * W ≤ (G.n + 1) * W := Nat.mul_le_mul_right W (Nat.le_succ _)
      exact encInt_lt_of_natAbs_lt (by omega)
    sep_step from (d_vals, W)
    have hphi_exists : ∃ φ : ℕ → ℤ,
        d_vals.map (fun z => encInt ((W : ℤ) * z)) = encPhi G.n φ ∧
        (∀ e ∈ (G.adjust φ).edges, -(2 * (W : ℤ)) < e.2.2) ∧
        (∀ v < G.n, -((G.n * W : ℕ) : ℤ) ≤ φ v ∧ φ v ≤ 0) :=
      ⟨fun v => (W : ℤ) * (d_fn v).getD 0,
        by simp [d_vals, encPhi, List.map_map, Function.comp_def], hcs.1, hcs.2⟩
    sep_run
    · dsimp only [H_trim, H_full]; wr_omega
    · intro _; exact hphi_exists
  · -- ok = 0: checkPotential H_full d_fn = false → HasNegCycle G
    have hchk_false : checkPotential H_full d_fn = false := by
      cases hcv : checkPotential H_full d_fn with
      | false => rfl
      | true => rw [hcv] at hok; simp at hok; omega
    have hneg : HasNegCycle G :=
      checkedScale_of_par_none hG hW hlow (fun x => par.getD x 0)
        (fun hR => (h_3 hR).2) hchk_false
    have hok0 : ok = 0 := by rw [hchk_false] at hok; simpa using hok
    sep_run
    dsimp only [H_trim, H_full]; wr_omega

/-! ## Module and `NoRand` -/

def checkedScaleMod (rsName : String) : Module String := ⟨[
  ("buildScaleTrim", fun idx =>
    buildScaleTrim (idx "arrCeilDivPlusOne") (idx "bcfGraphAddSource") (idx "graphFilterWeightLe")),
  ("runRestrictedAndDist", fun idx =>
    runRestrictedAndDist (idx "buildScaleTrim") (idx rsName) (idx "computeTreeDist")),
  ("checkedScale", fun idx =>
    checkedScaleProg (idx "runRestrictedAndDist") (idx "checkPot") (idx "arrMulNatZ"))
]⟩

theorem checkedScaleMod_noRand (rsName : String) : (checkedScaleMod rsName).NoRand := by
  wram_no_rand

end NegSSSP.Reduction
