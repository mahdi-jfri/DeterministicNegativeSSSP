module

public import WordRAM.Std.Bits
public import NegSSSP.KSSSP.Prog.Recursion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Top-level program and Lemma 5.3 (`restrictedSSSP_meetsO`)

This file assembles the complete deterministic word-RAM program for Lemma 5.3 (`kSSSP` on a
restricted graph, Section 5.1 of the paper):

* `computeSpace C_sp E_sp`: computes `C_sp * (n + 2) ^ E_sp` in `O(E_sp) = O(1)` steps;
* `computeLam lamC clog2P`: computes `lam = lamC * (lg n) ^ 6` via `WordRAM.Std.clog2` in
  `O(lg n)` steps;
* `restrictedSSSPProg`: computes `lam`, calls `kSSSPRec` with `k = n` starting at `h + n` to get
  exact distances `ds`, calls `buildSPT` to write shortest-path-tree parents `par` at `h`, drops
  scratch and excess tank space into `Assn.gc`, and returns `h + restrictedSSSPSpace S_pc E_pc n m`;
* `kssspMod`: the single module combining all `NegSSSP.KSSSP` procedures (`kssspMod_noRand` proves
  it uses no `rand`);
* `restrictedSSSP_meetsO`: proves that `idx "restrictedSSSP"` meets
  `NegSSSP.Spec.restrictedSSSPSpec w (restrictedSSSPSpace S_pc E_pc)` with cost
  `NegSSSP.Spec.restrictedSSSPCost` (`(H.n + H.m + 1) * (lg H.n) ^ 8`), parameterized by
  `KSSSPParams c lamC S_pc E_pc spacePC` and `MeetsO` hypotheses for `fPC`, `f54`, and `f55`;
* `kssspParams_satisfiable` and `kssspParams_of_const`: show that the parameter hypotheses
  `KSSSPParams` are satisfiable (non-vacuous).
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std NegSSSP.Wram NegSSSP.Spec

namespace NegSSSP.KSSSP

/-! ## Helper 1: Computing `C_sp * (n + 2) ^ E_sp` (`computeSpace`) -/

/-- Computes `C_sp * (n + 2) ^ E_sp` in `O(E_sp) = O(1)` word-RAM steps. -/
wram_def computeSpace (C_sp E_sp : ℕ) (n) {
  acc := C_sp
  base := n + 2
  for i in 0 .. E_sp {
    acc := acc * base
  }
  return acc
}

def computeSpaceSpec (w C_sp E_sp : ℕ) : Spec ℕ where
  pre n args := ⌜args = [n] ∧ 1 ≤ C_sp ∧ 1 ≤ E_sp ∧ C_sp * (n + 2) ^ E_sp < 2 ^ w⌝
  post n args v := ⌜args = [n] ∧ v = C_sp * (n + 2) ^ E_sp⌝

theorem computeSpace_meets {w : ℕ} {p : Program} {f C_sp E_sp : ℕ}
    (hp : p.procs[f]? = some (computeSpace C_sp E_sp)) :
    Meets w p f ((computeSpaceSpec w C_sp E_sp).withCost fun _ _ => 35 * E_sp + 30) := by
  sep_enter n with hC1 hE1 hfit
  have h1pow : 1 ≤ (n + 2) ^ E_sp := Nat.one_le_pow E_sp _ (by omega)
  have hC_lt : C_sp < 2 ^ w := by
    have : C_sp ≤ C_sp * (n + 2) ^ E_sp := Nat.le_mul_of_pos_right C_sp h1pow
    omega
  have hn2_lt : n + 2 < 2 ^ w := by
    have h1 : n + 2 ≤ (n + 2) ^ E_sp := le_self_pow₀ (by omega) (by omega)
    have h2 : (n + 2) ^ E_sp ≤ C_sp * (n + 2) ^ E_sp := Nat.le_mul_of_pos_left _ hC1
    omega
  have hE_lt : E_sp < 2 ^ w := by
    have h1 : E_sp < 2 ^ E_sp := Nat.lt_two_pow_self
    have h2 : 2 ^ E_sp ≤ (n + 2) ^ E_sp := Nat.pow_le_pow_left (by omega) E_sp
    have h3 : (n + 2) ^ E_sp ≤ C_sp * (n + 2) ^ E_sp := Nat.le_mul_of_pos_left _ hC1
    omega
  sep_step
  sep_step
  have hacc0 : C_sp = C_sp * (n + 2) ^ 0 := by simp
  rw [hacc0]
  sep_for (fun i =>
      ⟨[n, C_sp * (n + 2) ^ i, n + 2, i],
       i ≤ E_sp,
       20 * (E_sp - i) + 10,
       []⟩)
  · have hstep_eq : C_sp * (n + 2) ^ i * (n + 2) = C_sp * (n + 2) ^ (i + 1) := by
      rw [pow_succ]; ring
    have hstep_lt : C_sp * (n + 2) ^ i * (n + 2) < 2 ^ w := by
      rw [hstep_eq]
      have hle : (n + 2) ^ (i + 1) ≤ (n + 2) ^ E_sp := Nat.pow_le_pow_right (by omega) (by omega)
      exact lt_of_le_of_lt (Nat.mul_le_mul_left C_sp hle) hfit
    sep_run
  · sep_run

/-! ## Helper 2: Computing `lam = lamC * (lg n) ^ 6` (`computeLam`) -/

/-- Computes `lamC * (lg n) ^ 6` using `clog2` (`WordRAM.Std.bitsMod`). -/
wram_def computeLam (lamC clog2P : ℕ) (n) {
  L := clog2P(n + 2)
  L2 := L * L
  L4 := L2 * L2
  L6 := L4 * L2
  return lamC * L6
}

def computeLamSpec (w lamC : ℕ) : Spec ℕ where
  pre n args := ⌜args = [n] ∧ 1 ≤ lamC ∧ 2 < 2 ^ w ∧ n + 2 < 2 ^ w ∧
    lamC * lg n ^ 6 < 2 ^ w⌝
  post n args v := ⌜args = [n] ∧ v = lamC * lg n ^ 6⌝

private theorem size_add_two_le_lg (n : ℕ) : Nat.size (n + 2) ≤ lg n + 1 := by
  refine Nat.size_le.mpr ?_
  have h1 : n + 2 ≤ 2 ^ lg n := Nat.le_pow_clog (by omega) (n + 2)
  have h2 : 2 ^ lg n < 2 ^ (lg n + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
  omega

theorem computeLam_meets {w : ℕ} {p : Program} {f lamC clog2P K_clog : ℕ}
    (hp : p.procs[f]? = some (computeLam lamC clog2P))
    (hclog : Meets w p clog2P ((clog2Spec w).withCost fun x _ => K_clog * (Nat.size x + 1))) :
    Meets w p f ((computeLamSpec w lamC).withCost fun n _ =>
      K_clog * (lg n + 2) + 50) := by
  sep_enter n with hlam1 h2w hn2 hfit
  have hL1 : 1 ≤ lg n := clog2_add_two_pos n
  have hL6_pos : 1 ≤ lg n ^ 6 := Nat.one_le_pow 6 _ hL1
  have hL6_lt : lg n ^ 6 < 2 ^ w := by
    have : lg n ^ 6 ≤ lamC * lg n ^ 6 := Nat.le_mul_of_pos_left _ hlam1
    omega
  have hlam_lt : lamC < 2 ^ w := by
    have : lamC ≤ lamC * lg n ^ 6 := Nat.le_mul_of_pos_right lamC hL6_pos
    omega
  have hL2_lt : lg n * lg n < 2 ^ w := by
    have h1 : lg n * lg n = lg n ^ 2 := by ring
    have h2 : lg n ^ 2 ≤ lg n ^ 6 := Nat.pow_le_pow_right hL1 (by omega)
    omega
  have hL4_lt : (lg n * lg n) * (lg n * lg n) < 2 ^ w := by
    have h1 : (lg n * lg n) * (lg n * lg n) = lg n ^ 4 := by ring
    have h2 : lg n ^ 4 ≤ lg n ^ 6 := Nat.pow_le_pow_right hL1 (by omega)
    omega
  have hL6_eq : ((lg n * lg n) * (lg n * lg n)) * (lg n * lg n) = lg n ^ 6 := by ring
  sep_step from (n + 2)
  change L = lg n at hL
  rw [hL]
  sep_step
  rw [hL2]
  sep_step
  sep_step
  rw [hL6, hL4, hL6_eq]
  sep_run
  have hsz := size_add_two_le_lg n
  have hnat : K_clog * (Nat.size (n + 2) + 1) + 45 ≤ K_clog * (lg n + 2) + 50 := by
    have := Nat.mul_le_mul_left K_clog (show Nat.size (n + 2) + 1 ≤ lg n + 2 by omega)
    omega
  have hz : ((K_clog * (Nat.size (n + 2) + 1) + 45 : ℕ) : ℤ) ≤
      ((K_clog * (lg n + 2) + 50 : ℕ) : ℤ) := Int.ofNat_le.mpr hnat
  push_cast at hz ⊢
  linarith

/-! ## Top-level procedure (`restrictedSSSPProg`) -/

/-- Top-level word-RAM program for Lemma 5.3 (`restrictedSSSPSpec`).
Computes `lam`, runs `kSSSPRec` with `k = n` writing distances at `h + n`, builds parent array
`par` at `h` via `buildSPT`, and returns `h + restrictedSSSPSpace S_pc E_pc n m`. -/
wram_def restrictedSSSPProg (computeLamP recP buildSPTP computeSpaceP : ℕ)
    (o, b, wt, n, m, s, h) {
  lam := computeLamP(n)
  h1 := recP(o, b, wt, n, m, s, n, lam, h + n)
  ign := buildSPTP(o, b, wt, h + n, h, n)
  sp := computeSpaceP(n)
  return h + sp
}

theorem restrictedSSSPProg_meets {w : ℕ} {p : Program}
    {f computeLamP recP buildSPTP computeSpaceP : ℕ}
    {c : ℝ} {lamC S_pc E_pc K_PC K_54 K_55 K_clog : ℕ} {spacePC : ℕ → ℕ → ℕ → ℕ}
    (hP : KSSSPParams c lamC S_pc E_pc spacePC)
    (hp : p.procs[f]? = some (restrictedSSSPProg computeLamP recP buildSPTP computeSpaceP))
    (hlamP : Meets w p computeLamP ((computeLamSpec w lamC).withCost fun n _ =>
      K_clog * (lg n + 2) + 50))
    (hrecP : Meets w p recP ((kSSSPRecSpec w lamC S_pc E_pc).withCost fun inp _ =>
      (kSSSPDepth (lamC * lg inp.N ^ 6) inp.k + 1) *
        (recLevelCostConst K_PC K_54 K_55 lamC * (inp.N + inp.M + 1) * lg inp.N ^ 7)))
    (hsptP : Meets w p buildSPTP ((buildSPTSpec w).withCost fun x _ =>
      120 * x.1.m + 95 * x.1.n + 30))
    (hspP : Meets w p computeSpaceP ((computeSpaceSpec w (S_pc + 1000) (kssspSpaceExp E_pc + 1)).withCost
      fun _ _ => 35 * (kssspSpaceExp E_pc + 1) + 30)) :
    Meets w p f ((restrictedSSSPSpec w (restrictedSSSPSpace S_pc E_pc)).withCost fun x _ =>
      (recLevelCostConst K_PC K_54 K_55 lamC + 3 * K_clog + 35 * kssspSpaceExp E_pc + 475) *
        restrictedSSSPCost x.1) := by
  sep_enter ⟨H, s, r⟩ with hH hPR hfit hspFit
  set sp := restrictedSSSPSpace S_pc E_pc H.n H.m
  set lam := lamC * lg H.n ^ 6
  set recSp := (kSSSPDepth lam H.n + 1) * levelSpace S_pc E_pc H.n
  have hI : LevelInv lamC H.n H.m w H s H.n := LevelInv.of_top hH hPR hfit
  have h2w : 2 < 2 ^ w := two_lt_two_pow_of_wordFits hI.wordFits_top
  have h2lam_lt : 2 * lam < 2 ^ w := two_mul_lam_lt_two_pow hP hI.wordFits_top
  have hlam1 : 1 ≤ lamC := by have := hP.hlam_lo; omega
  have hHn2_lt : H.n + 2 < 2 ^ w := by
    have h1 := pow_le_wordFits (e := 1) (by omega) hI.wordFits_top
    simpa using h1
  have htot_le : H.n + recSp ≤ sp := total_space_le_restrictedSSSPSpace S_pc E_pc lam H.n H.m
  -- Step 1: `lam := computeLamP(H.n)`
  sep_step from H.n
  -- Split `Assn.free h sp` into `H.n` (for `par`), `recSp` (for `kSSSPRec`), and unused tail;
  -- `Assn.tank (h + sp) r` remains untouched in the frame.
  have hsp_split : sp = H.n + (recSp + (sp - H.n - recSp)) := by omega
  sep_apply (congrArg (Assn.free h) hsp_split)
  sep_apply Assn.free_add h H.n (recSp + (sp - H.n - recSp))
  sep_apply Assn.free_add' (h + H.n) recSp (sp - H.n - recSp)
  -- Step 2: `h1 := recP(o, b, wt, H.n, H.m, s, H.n, lam, h + H.n)`
  have hrec_fit : h + H.n + recSp < 2 ^ w := by omega
  sep_step from (⟨H, s, H.n, H.n, H.m⟩ : RecInput)
    with _ _ hh1_hi hds_bd hds_cond
  -- Step 3: `ign := buildSPTP(o, b, wt, h + H.n, h, H.n)`
  have hspt_fit : 2 * (recDistBound H.n + H.maxWeight) + 1 < 2 ^ w := top_buildSPT_fit hPR hfit
  sep_step from (H, s, recDistBound H.n, ds) with hparLen hpar_cond
  have hpar_ok : H.IsRestricted s → IsParList H s par := fun hR =>
    hpar_cond hR (hds_cond (goodInput_of_top hR))
  -- Step 4: `sp := computeSpaceP(H.n)`
  have hC1 : 1 ≤ S_pc + 1000 := by omega
  have hE1 : 1 ≤ kssspSpaceExp E_pc + 1 := by omega
  have hsp_lt : (S_pc + 1000) * (H.n + 2) ^ (kssspSpaceExp E_pc + 1) < 2 ^ w := by
    change sp < 2 ^ w; omega
  sep_step from H.n
  have hsp_eq : sp_1 = sp := hsp_1
  rw [hsp_eq]
  -- Return `h + sp` (framing `Assn.tank (h + sp) r` untouched)
  sep_run
  -- Credit bound
  have hL1 : 1 ≤ lg H.n := clog2_add_two_pos H.n
  have hR_pos : 1 ≤ restrictedSSSPCost H := by
    unfold restrictedSSSPCost
    exact Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  have hrec_cost :
      (kSSSPDepth lam H.n + 1) *
        (recLevelCostConst K_PC K_54 K_55 lamC * (H.n + H.m + 1) * lg H.n ^ 7) ≤
      recLevelCostConst K_PC K_54 K_55 lamC * restrictedSSSPCost H :=
    total_cost_le_restrictedSSSPCost _ lam H
  have hlg_le_R : lg H.n + 2 ≤ 3 * restrictedSSSPCost H := by
    unfold restrictedSSSPCost
    have h1 : lg H.n ≤ lg H.n ^ 8 := le_self_pow₀ hL1 (by omega)
    have h2 : lg H.n ^ 8 ≤ (H.n + H.m + 1) * lg H.n ^ 8 := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hclog_le : K_clog * (lg H.n + 2) ≤ 3 * K_clog * restrictedSSSPCost H := by
    calc K_clog * (lg H.n + 2) ≤ K_clog * (3 * restrictedSSSPCost H) :=
          Nat.mul_le_mul_left K_clog hlg_le_R
      _ = 3 * K_clog * restrictedSSSPCost H := by ring
  have hspt_le : 120 * H.m + 95 * H.n + 30 ≤ 125 * restrictedSSSPCost H := by
    unfold restrictedSSSPCost
    have h1 : 1 ≤ lg H.n ^ 8 := Nat.one_le_pow 8 _ hL1
    have h2 : H.n + H.m + 1 ≤ (H.n + H.m + 1) * lg H.n ^ 8 := Nat.le_mul_of_pos_right _ h1
    omega
  have hsp_cost : 35 * (kssspSpaceExp E_pc + 1) + 30 ≤
      (35 * kssspSpaceExp E_pc + 65) * restrictedSSSPCost H := by
    have h1 : 35 * (kssspSpaceExp E_pc + 1) + 30 = 35 * kssspSpaceExp E_pc + 65 := by ring
    rw [h1]
    exact Nat.le_mul_of_pos_right _ hR_pos
  have hconst_le : 50 + 150 ≤ 200 * restrictedSSSPCost H := by omega
  have htot_nat :
      (K_clog * (lg H.n + 2) + 50) +
      (kSSSPDepth lam H.n + 1) *
        (recLevelCostConst K_PC K_54 K_55 lamC * (H.n + H.m + 1) * lg H.n ^ 7) +
      (120 * H.m + 95 * H.n + 30) +
      (35 * (kssspSpaceExp E_pc + 1) + 30) + 150 ≤
      (recLevelCostConst K_PC K_54 K_55 lamC + 3 * K_clog + 35 * kssspSpaceExp E_pc + 475) *
        restrictedSSSPCost H := by
    have hexp :
        (recLevelCostConst K_PC K_54 K_55 lamC + 3 * K_clog + 35 * kssspSpaceExp E_pc + 475) *
          restrictedSSSPCost H =
        recLevelCostConst K_PC K_54 K_55 lamC * restrictedSSSPCost H +
        3 * K_clog * restrictedSSSPCost H +
        (35 * kssspSpaceExp E_pc + 65) * restrictedSSSPCost H +
        125 * restrictedSSSPCost H +
        200 * restrictedSSSPCost H +
        85 * restrictedSSSPCost H := by ring
    rw [hexp]; omega
  have hz :
      (((K_clog * (lg H.n + 2) + 50) +
        (kSSSPDepth lam H.n + 1) *
          (recLevelCostConst K_PC K_54 K_55 lamC * (H.n + H.m + 1) * lg H.n ^ 7) +
        (120 * H.m + 95 * H.n + 30) +
        (35 * (kssspSpaceExp E_pc + 1) + 30) + 150 : ℕ) : ℤ) ≤
      (((recLevelCostConst K_PC K_54 K_55 lamC + 3 * K_clog + 35 * kssspSpaceExp E_pc + 475) *
        restrictedSSSPCost H : ℕ) : ℤ) := Int.ofNat_le.mpr htot_nat
  push_cast at hz ⊢
  linarith

/-! ## Complete `kSSSP` module and main theorem (`restrictedSSSP_meetsO`) -/

/-- Top-level procedures of `kSSSP`: `kSSSPComputeSpace`, `kSSSPComputeLam`, `restrictedSSSP`. -/
noncomputable def kssspTopMod (lamC S_pc E_pc : ℕ) : Module String := ⟨[
  ("kSSSPComputeSpace", fun _ => computeSpace (S_pc + 1000) (kssspSpaceExp E_pc + 1)),
  ("kSSSPComputeLam", fun idx => computeLam lamC (idx "clog2")),
  ("restrictedSSSP", fun idx => restrictedSSSPProg
    (idx "kSSSPComputeLam") (idx "kSSSPRec") (idx "buildSPT") (idx "kSSSPComputeSpace"))
]⟩

theorem kssspTopMod_noRand (lamC S_pc E_pc : ℕ) : (kssspTopMod lamC S_pc E_pc).NoRand := by
  wram_no_rand

/-- Complete module containing all `NegSSSP.KSSSP` procedures (30 deterministic procedures).
Depends on `arrayMod`, `bitsMod`, `adjMod`, `signedIntMod`, `weightOpsMod`, `filterMod`,
`sccMod`, `sccRunnerMod`, and the three external callees `fPC` (Theorem 4.5), `f54` (Lemma 5.4),
and `f55` (Lemma 5.5). -/
noncomputable def kssspMod (lamC S_pc E_pc fPC f54 f55 : ℕ) : Module String :=
  ⟨restoreWeightsMod.procs ++ buildGCMod.procs ++ buildLayeredMod.procs ++
    potCombineMod.procs ++ buildSPTMod.procs ++ (oneLevelMod fPC f54).procs ++
    (kssspRecMod f55).procs ++ (kssspTopMod lamC S_pc E_pc).procs⟩

theorem kssspMod_noRand (lamC S_pc E_pc fPC f54 f55 : ℕ) :
    (kssspMod lamC S_pc E_pc fPC f54 f55).NoRand := by
  intro nb hmem idx
  simp only [kssspMod, List.mem_append] at hmem
  rcases hmem with ((((((h | h) | h) | h) | h) | h) | h) | h
  · exact restoreWeightsMod_noRand nb h idx
  · exact buildGCMod_noRand nb h idx
  · exact buildLayeredMod_noRand nb h idx
  · exact potCombineMod_noRand nb h idx
  · exact buildSPTMod_noRand nb h idx
  · exact oneLevelMod_noRand fPC f54 nb h idx
  · exact kssspRecMod_noRand f55 nb h idx
  · exact kssspTopMod_noRand lamC S_pc E_pc nb h idx

/-- **Lemma 5.3 on the word RAM**: in every program placing `kssspMod` and the
standard/Wram library modules together with callees `fPC` (`pathCoverSpec`), `f54` (`lemma54Spec`),
and `f55` (`lemma55Spec`), the deterministic procedure `idx "restrictedSSSP"` meets
`restrictedSSSPSpec w (restrictedSSSPSpace S_pc E_pc)` with cost
`restrictedSSSPCost H = (H.n + H.m + 1) * (lg H.n) ^ 8`. -/
theorem restrictedSSSP_meetsO {w : ℕ} {p : Program} {idx : String → ℕ}
    {c : ℝ} {lamC S_pc E_pc fPC f54 f55 : ℕ} {spacePC : ℕ → ℕ → ℕ → ℕ}
    (hP : KSSSPParams c lamC S_pc E_pc spacePC)
    (hksssp : (kssspMod lamC S_pc E_pc fPC f54 f55).Placed p idx)
    (harr : arrayMod.Placed p idx)
    (hbits : bitsMod.Placed p idx)
    (hadj : adjMod.Placed p idx)
    (hsint : signedIntMod.Placed p idx)
    (hwops : weightOpsMod.Placed p idx)
    (hfilt : filterMod.Placed p idx)
    (hscc : sccMod.Placed p idx)
    (hsccRun : p.HasAt (idx "sccRunner") (runner sccWramProg sccWordConst (idx "sccRunner")))
    (hPC : MeetsO w p fPC (pathCoverSpec w c spacePC)
      fun x _ => pathCoverCost x.1 x.2.2.1)
    (h54 : MeetsO w p f54 (lemma54Spec w)
      fun x _ => nonnegSSSPCost x.1)
    (h55 : MeetsO w p f55 (lemma55Spec w)
      fun x _ => lemma55Cost x.1 x.2.2.1) :
    MeetsO w p (idx "restrictedSSSP")
      (restrictedSSSPSpec w (restrictedSSSPSpace S_pc E_pc))
      fun x _ => restrictedSSSPCost x.1 := by
  have htop : (kssspTopMod lamC S_pc E_pc).Placed p idx :=
    fun n b h => hksssp n b (by simp [kssspMod, h])
  have hmain_proc := htop.get (n := "restrictedSSSP")
    (b := fun idx => restrictedSSSPProg
      (idx "kSSSPComputeLam") (idx "kSSSPRec") (idx "buildSPT") (idx "kSSSPComputeSpace"))
    (by simp [kssspTopMod])
  by_cases hw : 1 < 2 ^ w
  · -- Standard case `1 < 2 ^ w`: wire all modules and callees together
    have hrestMod : restoreWeightsMod.Placed p idx :=
      fun n b h => hksssp n b (by simp [kssspMod, h])
    have hgcMod : buildGCMod.Placed p idx :=
      fun n b h => hksssp n b (by simp [kssspMod, h])
    have hlayMod : buildLayeredMod.Placed p idx :=
      fun n b h => hksssp n b (by simp [kssspMod, h])
    have hpotMod : potCombineMod.Placed p idx :=
      fun n b h => hksssp n b (by simp [kssspMod, h])
    have hsptMod : buildSPTMod.Placed p idx :=
      fun n b h => hksssp n b (by simp [kssspMod, h])
    have honeMod : (oneLevelMod fPC f54).Placed p idx :=
      fun n b h => hksssp n b (by simp [kssspMod, h])
    have hrecMod : (kssspRecMod f55).Placed p idx :=
      fun n b h => hksssp n b (by simp [kssspMod, h])
    obtain ⟨K_PC, hPC_m⟩ := hPC
    obtain ⟨K_54, h54_m⟩ := h54
    obtain ⟨K_55, h55_m⟩ := h55
    obtain ⟨K_clog, hclog_m⟩ := (bitsMod_meetsO (w := w) hbits).2.2
    -- Standard & Wram callees
    have hcopy_m := copy_meets (w := w) (arrayMod_get harr (n := "copy") (s := copy) (by simp [arrayMod]))
    have hpre_m := prefixSums_meets (w := w)
      (arrayMod_get harr (n := "prefixSums") (s := prefixSums) (by simp [arrayMod]))
    have hadj_m := adjBuild_meets (w := w)
      (hadj.get (n := "adjBuild")
        (b := fun idx => adjBuild (idx "adjCount") (idx "prefixSums") (idx "adjFill"))
        (by simp [adjMod]))
      (adjCount_meets (w := w) hw
        (hadj.get (n := "adjCount") (b := fun _ => adjCount) (by simp [adjMod])))
      hpre_m
      (adjFill_meets (w := w) hw
        (hadj.get (n := "adjFill") (b := fun _ => adjFill) (by simp [adjMod])))
    have hzAdd_m := zAdd_meets (w := w)
      (hsint.get (n := "zAdd") (b := fun _ => zAdd) (by simp [signedIntMod]))
    have hzSub_m := zSub_meets (w := w)
      (hsint.get (n := "zSub") (b := fun _ => zSub) (by simp [signedIntMod]))
    have hzLt_m := zLt_meets (w := w)
      (hsint.get (n := "zLt") (b := fun _ => zLt) (by simp [signedIntMod]))
    have hposPart_m := graphPosPartNat_meets (w := w)
      (hwops.get (n := "graphPosPartNat") (b := fun _ => graphPosPartNat) (by simp [weightOpsMod]))
    have hgraphAdj_m := graphAdjust_meets (w := w)
      (hwops.get (n := "graphAdjust") (b := fun idx => graphAdjust (idx "graphAdjustVertex"))
        (by simp [weightOpsMod]))
      (graphAdjustVertex_meets (w := w)
        (hwops.get (n := "graphAdjustVertex")
          (b := fun idx => graphAdjustVertex (idx "zAdd") (idx "zSub")) (by simp [weightOpsMod]))
        hzAdd_m hzSub_m)
    have hdelInter_m := graphDelInterSCC_meets (w := w)
      (hfilt.get (n := "graphFilterVP")
        (b := fun idx => graphFilterVP (idx "fillMaskVertexPair") (idx "wadjCompact"))
        (by simp [filterMod]))
      (fillMaskVertexPair_meets (w := w) hw
        (hfilt.get (n := "fillMaskVertexPair")
          (b := fun idx => fillMaskVertexPair (idx "fillMaskVertexPairInner"))
          (by simp [filterMod]))
        (fillMaskVertexPairInner_meets (w := w) hw
          (hfilt.get (n := "fillMaskVertexPairInner") (b := fun _ => fillMaskVertexPairInner)
            (by simp [filterMod]))))
      (wadjCompact_meets (w := w) hw
        (hfilt.get (n := "wadjCompact") (b := fun idx => wadjCompact (idx "wadjCompactVertex"))
          (by simp [filterMod]))
        (wadjCompactVertex_meets (w := w) hw
          (hfilt.get (n := "wadjCompactVertex") (b := fun _ => wadjCompactVertex)
            (by simp [filterMod]))))
    have hscc_m := computeSCC_meets_free (w := w)
      (hscc.get (n := "computeSCC") (b := fun idx => computeSCC (idx "copy") (idx "sccRunner"))
        (by simp [sccMod]))
      hcopy_m hsccRun
    -- Internal KSSSP.Prog procedures
    have hrestore_m := buildRestoreWeights_meets (w := w)
      (hrestMod.get (n := "buildRestoreWeights")
        (b := fun idx => buildRestoreWeights (idx "makeProjPairs") (idx "adjBuild")
          (idx "restoreWeightsLoop"))
        (by simp [restoreWeightsMod]))
      (makeProjPairs_meets (w := w) hw
        (hrestMod.get (n := "makeProjPairs")
          (b := fun idx => makeProjPairs (idx "makeProjPairsVertex"))
          (by simp [restoreWeightsMod]))
        (makeProjPairsVertex_meets (w := w) hw
          (hrestMod.get (n := "makeProjPairsVertex") (b := fun _ => makeProjPairsVertex)
            (by simp [restoreWeightsMod]))))
      hadj_m
      (restoreWeightsLoop_meets (w := w) hw
        (hrestMod.get (n := "restoreWeightsLoop")
          (b := fun idx => restoreWeightsLoop (idx "restoreMarkOut") (idx "restoreFillBucket"))
          (by simp [restoreWeightsMod]))
        (restoreMarkOut_meets (w := w) hw
          (hrestMod.get (n := "restoreMarkOut") (b := fun _ => restoreMarkOut)
            (by simp [restoreWeightsMod])))
        (restoreFillBucket_meets (w := w) hw
          (hrestMod.get (n := "restoreFillBucket") (b := fun _ => restoreFillBucket)
            (by simp [restoreWeightsMod]))))
    have hbuildGC_m := buildGC_meets (w := w)
      (hgcMod.get (n := "buildGC")
        (b := fun idx => buildGC (idx "computeSCC") (idx "graphFilterVP") (idx "graphAddSource"))
        (by simp [buildGCMod]))
      hscc_m hdelInter_m
      (graphAddSource_meets (w := w)
        (hgcMod.get (n := "graphAddSource") (b := fun idx => graphAddSource (idx "copy"))
          (by simp [buildGCMod]))
        hcopy_m)
    have hbuildLay_m := buildLayeredGraph_meets (w := w)
      (hlayMod.get (n := "buildLayeredGraph")
        (b := fun idx => buildLayeredGraph
          (idx "countLayeredMeta") (idx "isNotLast") (idx "fillLayeredLayer") (idx "fillLayeredSrc"))
        (by simp [buildLayeredMod]))
      (countLayeredMeta_meets (w := w)
        (hlayMod.get (n := "countLayeredMeta") (b := fun _ => countLayeredMeta)
          (by simp [buildLayeredMod])))
      (isNotLast_meets (w := w)
        (hlayMod.get (n := "isNotLast") (b := fun _ => isNotLast)
          (by simp [buildLayeredMod])))
      (fillLayeredLayer_meets (w := w)
        (hlayMod.get (n := "fillLayeredLayer")
          (b := fun idx => fillLayeredLayer (idx "copyIntraVertex") (idx "copyInterVertex"))
          (by simp [buildLayeredMod]))
        (copyIntraVertex_meets (w := w)
          (hlayMod.get (n := "copyIntraVertex")
            (b := fun idx => copyIntraVertex (idx "copyIntraEdges"))
            (by simp [buildLayeredMod]))
          (copyIntraEdges_meets (w := w)
            (hlayMod.get (n := "copyIntraEdges") (b := fun _ => copyIntraEdges)
              (by simp [buildLayeredMod]))))
        (copyInterVertex_meets (w := w)
          (hlayMod.get (n := "copyInterVertex")
            (b := fun idx => copyInterVertex (idx "copyInterEdges"))
            (by simp [buildLayeredMod]))
          (copyInterEdges_meets (w := w)
            (hlayMod.get (n := "copyInterEdges") (b := fun _ => copyInterEdges)
              (by simp [buildLayeredMod])))))
      (fillLayeredSrc_meets (w := w)
        (hlayMod.get (n := "fillLayeredSrc")
          (b := fun idx => fillLayeredSrc (idx "fillLayeredSrcLayer"))
          (by simp [buildLayeredMod]))
        (fillLayeredSrcLayer_meets (w := w)
          (hlayMod.get (n := "fillLayeredSrcLayer") (b := fun _ => fillLayeredSrcLayer)
            (by simp [buildLayeredMod]))))
    have hphi_m := buildLayeredPhi_meets (w := w)
      (hpotMod.get (n := "buildLayeredPhi")
        (b := fun idx => buildLayeredPhi (idx "copyPhiLayer"))
        (by simp [potCombineMod]))
      (copyPhiLayer_meets (w := w)
        (hpotMod.get (n := "copyPhiLayer") (b := fun _ => copyPhiLayer)
          (by simp [potCombineMod])))
    have hcomb_m := combineLayeredDists_meets (w := w)
      (hpotMod.get (n := "combineLayeredDists")
        (b := fun idx => combineLayeredDists (idx "combineLayeredLayer"))
        (by simp [potCombineMod]))
      (combineLayeredLayer_meets (w := w)
        (hpotMod.get (n := "combineLayeredLayer")
          (b := fun idx => combineLayeredLayer (idx "zAdd") (idx "zLt"))
          (by simp [potCombineMod]))
        hzAdd_m hzLt_m)
    have hspt_m := buildSPT_meets (w := w)
      (hsptMod.get (n := "buildSPT") (b := fun idx => buildSPT (idx "buildSPTVertex"))
        (by simp [buildSPTMod]))
      (buildSPTVertex_meets (w := w)
        (hsptMod.get (n := "buildSPTVertex") (b := fun idx => buildSPTVertex (idx "zAdd"))
          (by simp [buildSPTMod]))
        hzAdd_m)
    have hst1_m := kSSSPStage1_meets hP
      (honeMod.get (n := "kSSSPStage1")
        (b := fun idx => kSSSPStage1
          (idx "graphPosPartNat") fPC (idx "buildRestoreWeights") (idx "buildGC"))
        (by simp [oneLevelMod]))
      hposPart_m hPC_m hrestore_m hbuildGC_m
    have hst2a_m := kSSSPStage2a_meets hP
      (honeMod.get (n := "kSSSPStage2a")
        (b := fun idx => kSSSPStage2a
          (idx "buildLayeredGraph") (idx "buildLayeredPhi") (idx "graphAdjust"))
        (by simp [oneLevelMod]))
      hbuildLay_m hphi_m hgraphAdj_m
    have hst2_m := kSSSPStage2_meets hP
      (honeMod.get (n := "kSSSPStage2")
        (b := fun idx => kSSSPStage2
          (idx "kSSSPStage2a") f54 (idx "combineLayeredDists"))
        (by simp [oneLevelMod]))
      hst2a_m h54_m hcomb_m
    have hrec_m := kSSSPRec_meets hP
      (hrecMod.get (n := "kSSSPRec")
        (b := fun idx => kSSSPRec (idx "kSSSPRec") f55 (idx "kSSSPStage1") (idx "kSSSPStage2"))
        (by simp [kssspRecMod]))
      h55_m hst1_m hst2_m
    have hlam_m := computeLam_meets
      (htop.get (n := "kSSSPComputeLam") (b := fun idx => computeLam lamC (idx "clog2"))
        (by simp [kssspTopMod]))
      hclog_m
    have hsp_m := computeSpace_meets (w := w)
      (htop.get (n := "kSSSPComputeSpace")
        (b := fun _ => computeSpace (S_pc + 1000) (kssspSpaceExp E_pc + 1))
        (by simp [kssspTopMod]))
    exact ⟨_, restrictedSSSPProg_meets hP hmain_proc hlam_m hrec_m hspt_m hsp_m⟩
  · -- Degenerate case `2 ^ w ≤ 1`: `WordFits restrictedSSSPFit H w` is impossible
    refine ⟨0, ?_⟩
    have hvac : Meets w p (idx "restrictedSSSP")
        ((restrictedSSSPSpec w (restrictedSSSPSpace S_pc E_pc)).withCost fun x _ =>
          0 * restrictedSSSPCost x.1) := by
      sep_enter ⟨H, s, r⟩ with hH hPR hfit hspFit
      exfalso
      have h2w : 2 ^ restrictedSSSPFit ≤ (H.maxWeight + 2) ^ restrictedSSSPFit :=
        Nat.pow_le_pow_left (by omega) _
      have h2 : 2 < 2 ^ w :=
        two_lt_two_pow_of_wordFits (lt_of_le_of_lt (Nat.mul_le_mul_left _ h2w) hfit)
      omega
    exact hvac

/-! ## Non-vacuity of `KSSSPParams` -/

/-- For every non-negative path-cover blowup constant `c ≤ 2 ^ 90` and polynomial path-cover space
bound `spacePC n m lam ≤ S_pc * (n + m + lam + 2) ^ E_pc`, there exists `lamC` satisfying
`KSSSPParams c lamC S_pc E_pc spacePC`. -/
theorem kssspParams_of_const {c : ℝ} {S_pc E_pc : ℕ} {spacePC : ℕ → ℕ → ℕ → ℕ}
    (hc0 : 0 ≤ c) (hc_hi : c ≤ (2 ^ 90 : ℝ))
    (hsp : ∀ n m lam, spacePC n m lam ≤ S_pc * (n + m + lam + 2) ^ E_pc) :
    ∃ lamC : ℕ, KSSSPParams c lamC S_pc E_pc spacePC := by
  refine ⟨2 ^ 200, hc0, ?_, ?_, le_rfl, hsp⟩
  · have h1 : 10000 * 10 ^ 4 ≤ 2 ^ 27 := by decide
    exact le_trans h1 (Nat.pow_le_pow_right (by omega) (by omega))
  · have h100 : (100 : ℝ) ≤ (2 ^ 7 : ℝ) := by norm_num
    have hprod : c * 100 ≤ (2 ^ 97 : ℝ) := by
      calc c * 100 ≤ (2 ^ 90 : ℝ) * (2 ^ 7 : ℝ) :=
            mul_le_mul hc_hi h100 (by norm_num) (by positivity)
        _ = (2 ^ 97 : ℝ) := by rw [← pow_add]
    have hsq : (c * 100) ^ 2 ≤ (2 ^ 194 : ℝ) := by
      calc (c * 100) ^ 2 ≤ ((2 ^ 97 : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hprod 2
        _ = (2 ^ 194 : ℝ) := by rw [← pow_mul]
    have hle : (2 ^ 194 : ℝ) ≤ (2 ^ 200 : ℝ) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hcast : ((2 ^ 200 : ℕ) : ℝ) = (2 : ℝ) ^ 200 := by rw [Nat.cast_pow, Nat.cast_ofNat]
    rw [hcast]
    exact le_trans hsq hle

/-- Explicit concrete witness showing `KSSSPParams` is satisfiable. -/
theorem kssspParams_satisfiable :
    ∃ c lamC S_pc E_pc spacePC, KSSSPParams c lamC S_pc E_pc spacePC := by
  obtain ⟨lamC, hP⟩ := kssspParams_of_const (c := 100) (S_pc := 1) (E_pc := 1)
    (spacePC := fun n m lam => n + m + lam)
    (by norm_num)
    (by
      have h1 : (100 : ℝ) ≤ (2 ^ 7 : ℝ) := by norm_num
      exact le_trans h1 (pow_le_pow_right₀ (by norm_num) (by omega)))
    (fun n m lam => by simp)
  exact ⟨100, lamC, 1, 1, fun n m lam => n + m + lam, hP⟩

end NegSSSP.KSSSP
