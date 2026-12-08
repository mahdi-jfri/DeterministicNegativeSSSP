module

public import WordRAM.Sep.Tactic
public import WordRAM.Sep.CostSpec
public import WordRAM.Std.Array
public import WordRAM.Syntax
public import WordRAM.Module
public import NegSSSP.Wram.SignedInt
public import NegSSSP.Wram.GraphLayout
public import NegSSSP.Wram.SCC
public import NegSSSP.Wram.WeightOps
public import NegSSSP.FewNeg.Lemma54
public import NegSSSP.Wram.SCCLocal
public import NegSSSP.FewNeg.Prog.SpaceHelpers
public import NegSSSP.FewNeg.Prog.Lemma54Parts
public import NegSSSP.FewNeg.Prog.CheckScc
public import NegSSSP.Spec.Programs

/-!
# Word-RAM program for Lemma 5.4

This file implements the deterministic word-RAM program for Lemma 5.4 (Section 5.1, Appendix A of
B. Haeupler, Y. Jiang and T. Saranurak, *Deterministic Negative-Weight Shortest Paths in Nearly
Linear Time via Path Covers*, arXiv:2511.08551v1) and proves that it meets `lemma54Spec` with cost
`nonnegSSSPCost` (`O((n + m + 1) ⌈log₂ (n + 2)⌉)`), taking Dijkstra's algorithm (`nonnegSSSPSpec`)
as a hypothesis.

Following Appendix A and `NegSSSP/FewNeg/Lemma54.lean`:
1. `lemma54Prep` runs `computeSCC` to obtain a topological SCC numbering `comp`, checks via
   `checkSccNonneg` whether every intra-SCC edge has nonnegative weight, and if so computes
   `W = G.maxWeight` via `maxAbsWeight`, builds the encoded potential
   `φ(v) = -W · comp(v)` (`lemma54Potential`) via `buildSccPotential`, and reweights `G` into
   nonnegative weights `wTargetsNat (G.adjust φ)` via `graphAdjustNatBuf`.
2. `lemma54` calls `lemma54Prep`; if the intra-SCC nonnegativity check passes, it invokes
   Dijkstra's algorithm (`fDij`) from `s` on `G_φ` and recovers `dist_G(s, ·)` via Johnson's
   Lemma 3.1 (`unadjustDists`, `isDistList_unadjustDistList`), otherwise it leaves the zeroed
   `+∞` output array at `h` untouched (which satisfies `IsDistShape G`). Finally it returns
   `h + lemma54Space G.n G.m` via `addLemma54Space`.

All procedures are packaged in `lemma54Mod : Module String` (calling `"computeSCC"` of `sccMod`,
`"graphAdjustNatBuf"` of `weightOpsMod`, `signedIntMod`, and `"nonnegSSSP"` for Dijkstra).
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std
open NegSSSP.Wram NegSSSP.Spec

namespace NegSSSP.FewNeg

/-! ### Phase 1: `lemma54Prep` (SCCs, intra-SCC check, `W`, `φ`, and nonnegative reweighting `G_φ`) -/

/-- Phase 1 of Lemma 5.4: compute topological SCCs `comp` at `h + n`, check whether every
intra-SCC edge has nonnegative weight (`ok ∈ {0, 1}`), and if `ok = 1` compute `W = G.maxWeight`,
encoded potential `φ` at `h + 2 * n`, and nonnegative adjusted weights
`wTargetsNat (G.adjust φ)` at `h + 3 * n + m`. Uses `sccSpace n m` scratch cells at
`h + 19 * n + 2 * m + 16`. Returns `ok`. -/
wram_def lemma54Prep (sccP chkP maxWP potP adjNatP : ℕ) (o, b, wt, n, m, h) {
  cAddr := h + n
  pAddr := cAddr + n
  wtTmp := pAddr + n
  wtNat := wtTmp + m
  hScc := wtNat + m + 16 * n + 16
  x := sccP(o, b, n, m, cAddr, hScc)
  ok := chkP(o, b, wt, cAddr, n)
  if ok {
    W := maxWP(wt, m)
    x := potP(cAddr, pAddr, n, W)
    x := adjNatP(o, b, wt, pAddr, wtTmp, wtNat, n, m)
  }
  return ok
}

def lemma54PrepSpec (w : ℕ) : Spec Graph where
  pre G args := ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (h : ℕ),
    ⌜args = [o, b, wt, G.n, G.m, h] ∧ G.IsValid ∧
      WordFits lemma54Fit G w ∧ h + lemma54Space G.n G.m < 2 ^ w⌝ *
      wadj o b wt G *
      Assn.list (h + G.n) (List.replicate (2 * G.n + 2 * G.m) 0) *
      Assn.free (h + 19 * G.n + 2 * G.m + 16) (sccSpace G.n G.m)
  post G args v := ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (h : ℕ) (comp : List ℕ),
    ⌜args = [o, b, wt, G.n, G.m, h] ∧ NegSSSP.Wram.IsTopoSCC G comp ∧
      (v = 0 ∨ v = 1) ∧
      (v = 1 ↔ ∀ e ∈ G.edges, e.2.1 ∈ G.scc e.1 → 0 ≤ e.2.2)⌝ *
      wadj o b wt G *
      (if v = 1 then
        Assn.list (h + 2 * G.n) (encPhi G.n (lemma54Potential G fun u => comp.getD u 0)) *
        Assn.list (h + 3 * G.n + G.m)
          (wTargetsNat (G.adjust (lemma54Potential G fun u => comp.getD u 0)))
      else 1) *
      Assn.gc

/-- Cost constant for `lemma54Prep`. -/
noncomputable def lemma54PrepConst : ℕ := computeSCCConst + 500

theorem lemma54Prep_meets {w : ℕ} {p : Program} {f sccP chkP maxWP potP adjNatP : ℕ}
    (hp : p.procs[f]? = some (lemma54Prep sccP chkP maxWP potP adjNatP))
    (hsccP : Meets w p sccP ((computeSCCFreeSpec w).withCost fun x _ =>
      computeSCCConst * (x.1.n + x.1.m + 1)))
    (hchkP : Meets w p chkP ((checkSccNonnegSpec w).withCost fun x _ =>
      60 * x.1.m + 75 * x.1.n + 35))
    (hmaxW : Meets w p maxWP ((maxAbsWeightSpec w).withCost fun G _ => 55 * G.m + 20))
    (hpot : Meets w p potP ((buildSccPotentialSpec w).withCost fun x _ => 65 * x.1.n + 20))
    (hadjN : Meets w p adjNatP ((graphAdjustNatSpec w).withCost fun x _ =>
      170 * x.1.m + 65 * x.1.n + 70)) :
    Meets w p f ((lemma54PrepSpec w).withCost fun G _ => lemma54PrepConst * (G.n + G.m + 1)) := by
  sep_enter G with hG hfit hsp
  have hEV : EdgesValid G := hG.1
  have hw2 : 2 < 2 ^ w := wordFits_two_lt (by unfold lemma54Fit; omega) hfit
  have hpot_fit : 2 * (G.maxWeight * G.n) < 2 ^ w := lemma54_pot_fit hfit
  have hsp_scc : h + 19 * G.n + 2 * G.m + 16 + sccSpace G.n G.m < 2 ^ w := by
    unfold lemma54Space at hsp; omega
  have hsplit_len : 2 * G.n + 2 * G.m = G.n + (G.n + (G.m + G.m)) := by omega
  sep_apply (congrArg (fun k => Assn.list (h + G.n) (List.replicate k 0)) hsplit_len)
  sep_apply list_replicate_split (h + G.n) G.n (G.n + (G.m + G.m))
  sep_apply list_replicate_split (h + G.n + G.n) G.n (G.m + G.m)
  sep_apply list_replicate_split (h + G.n + G.n + G.n) G.m G.m
  have hwadj : wadj o b wt G = Assn.adj o b G.n (outAdj G) * Assn.list wt (wTargets G) := rfl
  sep_apply hwadj
  sep_step; sep_step; sep_step; sep_step; sep_step
  subst hpAddr; subst hwtTmp; subst hwtNat; subst hhScc
  have hscc_eq : h + G.n + G.n + G.n + G.m + G.m + 16 * G.n + 16 = h + 19 * G.n + 2 * G.m + 16 := by
    omega
  sep_step from (G, List.replicate G.n 0) with _ _ htopoW
  have hclen : comp.length = G.n := htopoW.1
  have hbound : ∀ v < G.n, comp.getD v 0 ≤ G.n := fun v hv => le_of_lt (htopoW.2.1 v hv)
  have htopo : G.IsTopoSCC (fun v => comp.getD v 0) := htopoW.2.2
  sep_apply hwadj.symm
  sep_step from (G, comp)
  have hok01 : sccPrefixOkB G comp G.n = 0 ∨ sccPrefixOkB G comp G.n = 1 :=
    sccPrefixOkB_zero_or_one G comp G.n
  have hok_iff : sccPrefixOkB G comp G.n = 1 ↔
      ∀ e ∈ G.edges, e.2.1 ∈ G.scc e.1 → 0 ≤ e.2.2 :=
    sccPrefixOkB_eq_one_iff hG htopoW
  sep_step
  · have hok1 : ok = 1 := by omega
    have hscc : ∀ e ∈ G.edges, e.2.1 ∈ G.scc e.1 → 0 ≤ e.2.2 := hok_iff.mp (hok.symm.trans hok1)
    sep_apply hwadj
    sep_step
    sep_step from G
    sep_step
    sep_step from (G, comp)
    sep_apply hwadj.symm
    have hnn : (G.adjust (lemma54Potential G fun v => comp.getD v 0)).IsNonneg :=
      lemma54Potential_adjust_isNonneg hG hscc htopo
    have hadj_fits : AdjustFits w G (lemma54Potential G fun v => comp.getD v 0) :=
      lemma54_adjustFits hG hscc htopo hbound hfit
    sep_step from (G, lemma54Potential G fun v => comp.getD v 0)
    sep_run
    · simp only [hok1, ↓reduceIte]
      sep_entail
      · unfold lemma54PrepConst
        have hmul : (computeSCCConst + 500) * (G.n + G.m + 1) =
            computeSCCConst * (G.n + G.m + 1) + 500 * (G.n + G.m + 1) := by ring
        have hnat : computeSCCConst * (G.n + G.m + 1) + (60 * G.m + 75 * G.n + 35) +
            (55 * G.m + 20) + (65 * G.n + 20) + (170 * G.m + 65 * G.n + 70) + 150 ≤
            (computeSCCConst + 500) * (G.n + G.m + 1) := by
          rw [hmul]; omega
        have hz := Int.ofNat_le.mpr hnat
        push_cast at hz ⊢
        linarith
      · exact Or.inr trivial
      · exact ⟨fun _ => hscc, fun _ => trivial⟩
  · have hok0 : ok = 0 := hcond
    sep_run
    · simp only [hok0, Nat.zero_ne_one, ↓reduceIte]
      sep_entail
      · unfold lemma54PrepConst
        have hmul : (computeSCCConst + 500) * (G.n + G.m + 1) =
            computeSCCConst * (G.n + G.m + 1) + 500 * (G.n + G.m + 1) := by ring
        have hnat : computeSCCConst * (G.n + G.m + 1) + (60 * G.m + 75 * G.n + 35) + 150 ≤
            (computeSCCConst + 500) * (G.n + G.m + 1) := by
          rw [hmul]; omega
        have hz := Int.ofNat_le.mpr hnat
        push_cast at hz ⊢
        linarith
      · exact Or.inl trivial
      · exact ⟨False.elim, fun hscc => absurd (hok_iff.mpr hscc) (by omega)⟩
      · exact htopoW

/-! ### Phase 2: `lemma54` (full Lemma 5.4 procedure) -/

/-- **Lemma 5.4** (Section 5.1, Appendix A): computes `dist_G(s, ·)` as `DistWord`s at `h` when
every intra-SCC edge has nonnegative weight (and otherwise leaves zeros, satisfying `IsDistShape G`),
and returns `h + lemma54Space G.n G.m`. Calls `lemma54Prep`, Dijkstra (`dijP`), `unadjustDists`,
and `addLemma54Space`. -/
wram_def lemma54 (prepP dijP unadjP sp54P : ℕ) (o, b, wt, n, m, s, h) {
  ok := prepP(o, b, wt, n, m, h)
  if ok {
    pAddr := h + n + n
    wtNat := pAddr + n + m
    hDij := wtNat + m
    x := dijP(o, b, wtNat, n, m, s, hDij)
    x := unadjP(hDij, pAddr, h, n, s)
  }
  v := sp54P(h, n, m)
  return v
}

theorem one_le_lg (n : ℕ) : 1 ≤ lg n := by
  unfold lg
  have h1 : 1 < n + 2 := by omega
  have hpos : 0 < Nat.clog 2 (n + 2) := (Nat.clog_pos (by norm_num) h1)
  omega

/-- Helper splitting `Assn.free h (lemma54Space n m)` into the regions used by `lemma54`. -/
private theorem lemma54_free_split (h n m : ℕ) :
    Assn.free h (lemma54Space n m) ≤
      Assn.list h (List.replicate n 0) *
      Assn.list (h + n) (List.replicate (2 * n + 2 * m) 0) *
      Assn.free (h + 3 * n + 2 * m) (nonnegSSSPSpace n) *
      Assn.free (h + 19 * n + 2 * m + 16) (sccSpace n m) * Assn.gc := by
  have htot : lemma54Space n m =
      n + (2 * n + 2 * m) + nonnegSSSPSpace n + sccSpace n m + (45 * n + 62 * m + 48) := by
    unfold lemma54Space nonnegSSSPSpace; omega
  rw [htot, Assn.free_add', Assn.free_add', Assn.free_add', Assn.free_add]
  have h2 : Assn.free (h + n) (2 * n + 2 * m) =
      Assn.list (h + n) (List.replicate (2 * n + 2 * m) 0) := rfl
  have h3 : h + (n + (2 * n + 2 * m)) = h + 3 * n + 2 * m := by omega
  have h4 : h + (n + (2 * n + 2 * m) + nonnegSSSPSpace n) = h + 19 * n + 2 * m + 16 := by
    unfold nonnegSSSPSpace; omega
  rw [h2, h3, h4]
  sep_entail

private theorem free_eq_free_mul_tank_zero (a n : ℕ) :
    Assn.free a n = Assn.free a n * Assn.tank (a + n) 0 := by
  rw [Assn.tank, Assn.free_zero, Nat.cast_zero, Assn.credits_zero, one_mul, mul_one]

/-- Explicit-constant version of `lemma54_meetsO` (uniform in the word size `w`). -/
theorem lemma54_meets {w : ℕ} {p : Program} {f prepP dijP unadjP sp54P Kdij : ℕ}
    (hp : p.procs[f]? = some (lemma54 prepP dijP unadjP sp54P))
    (hprep : Meets w p prepP ((lemma54PrepSpec w).withCost fun G _ =>
      lemma54PrepConst * (G.n + G.m + 1)))
    (hdijM : Meets w p dijP ((nonnegSSSPSpec w).withCost fun x _ => Kdij * nonnegSSSPCost x.1))
    (hunadj : Meets w p unadjP ((unadjustDistsSpec w).withCost fun x _ => 135 * x.1.n + 30))
    (hsp54 : Meets w p sp54P ((addLemma54SpaceSpec w).withCost fun _ _ =>
      25 * sccWordConst + 60)) :
    Meets w p f ((lemma54Spec w).withCost fun x _ =>
      (lemma54PrepConst + Kdij + 25 * sccWordConst + 300) * nonnegSSSPCost x.1) := by
  sep_enter ⟨G, s, r⟩ with hG hs hfit hsp
  sep_apply lemma54_free_split h G.n G.m
  sep_step from G with htopoW hok01 hok_iff
  have hlg : 1 ≤ lg G.n := one_le_lg G.n
  have hnm_le : G.n + G.m + 1 ≤ nonnegSSSPCost G := by
    unfold nonnegSSSPCost
    exact Nat.le_mul_of_pos_right _ (by omega)
  have h1_le : 1 ≤ nonnegSSSPCost G := by omega
  sep_step
  · have hok1 : ok = 1 := by omega
    have hscc : ∀ e ∈ G.edges, e.2.1 ∈ G.scc e.1 → 0 ≤ e.2.2 := hok_iff.mp hok1
    set compFn : ℕ → ℕ := fun u => comp.getD u 0
    set φ : ℕ → ℤ := lemma54Potential G compFn
    set Gφ : Graph := G.adjust φ
    have htopo : G.IsTopoSCC compFn := htopoW.2.2
    have hbound : ∀ v < G.n, compFn v ≤ G.n := fun v hv => le_of_lt (htopoW.2.1 v hv)
    have hGφ_valid : Gφ.IsValid := lemma54_adjust_isValid hG φ
    have hGφ_nn : Gφ.IsNonneg := lemma54Potential_adjust_isNonneg hG hscc htopo
    have hGφ_n : Gφ.n = G.n := lemma54_adjust_n G φ
    have hGφ_m : Gφ.m = G.m := lemma54_adjust_m G φ
    have hGφ_fit : WordFits nonnegSSSPFit Gφ w := lemma54_wordFits_adjust hG hscc htopo hbound hfit
    have hGφ_mw : Gφ.maxWeight ≤ G.maxWeight * (G.n + 1) :=
      lemma54_adjust_maxWeight_le hG hscc htopo hbound
    have hGφ_cost : nonnegSSSPCost Gφ = nonnegSSSPCost G := by
      simp only [nonnegSSSPCost, hGφ_n, hGφ_m]
    have hsp_dij : h + G.n + G.n + G.n + G.m + G.m + nonnegSSSPSpace Gφ.n < 2 ^ w := by
      rw [hGφ_n]; unfold lemma54Space at hsp; unfold nonnegSSSPSpace; omega
    have hif_true :
        (if ok = 1 then Assn.list (h + 2 * G.n) (encPhi G.n φ) *
          Assn.list (h + 3 * G.n + G.m) (wTargetsNat Gφ) else 1) =
        Assn.list (h + 2 * G.n) (encPhi G.n φ) *
          Assn.list (h + 3 * G.n + G.m) (wTargetsNat Gφ) := by
      simp [hok1]
    sep_apply hif_true
    have hwadj_swap :
        wadj o b wt G * Assn.list (h + 3 * G.n + G.m) (wTargetsNat Gφ) =
        wadjNat o b (h + 3 * G.n + G.m) Gφ * Assn.list wt (wTargets G) := by
      unfold wadj wadjNat
      rw [hGφ_n, show outAdj Gφ = outAdj G from outAdj_adjust G φ]
      simp only [mul_assoc, mul_left_comm, mul_comm]
    sep_apply hwadj_swap
    sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
    subst hpAddr; subst hwtNat; subst hhDij
    have hfree_dij : Assn.free (h + 3 * G.n + 2 * G.m) (nonnegSSSPSpace G.n) =
        Assn.free (h + G.n + G.n + G.n + G.m + G.m) (nonnegSSSPSpace Gφ.n) *
          Assn.tank (h + G.n + G.n + G.n + G.m + G.m + nonnegSSSPSpace Gφ.n) 0 := by
      rw [hGφ_n, show h + 3 * G.n + 2 * G.m = h + G.n + G.n + G.n + G.m + G.m by omega]
      exact free_eq_free_mul_tank_zero _ _
    sep_apply hfree_dij
    sep_step
    sep_step from (Gφ, s, 0) with _ _ hdsPhi hparPhi
    sep_apply hwadj_swap.symm
    have hphi_abs : ∀ v < G.n, (φ v).natAbs ≤ G.maxWeight * G.n := fun v hv =>
      lemma54Potential_natAbs_le (hbound v hv)
    sep_step from (G, φ, s, ds)
    sep_step from (h, G.n, G.m)
    have hdist := isDistList_unadjustDistList hG hscc htopo hdsPhi
    sep_run
    · rw [hGφ_cost]
      have htot :
          lemma54PrepConst * (G.n + G.m + 1) + Kdij * nonnegSSSPCost G +
            (135 * G.n + 30) + (25 * sccWordConst + 60) + 150 ≤
          (lemma54PrepConst + Kdij + 25 * sccWordConst + 300) * nonnegSSSPCost G := by
        have hprep_le : lemma54PrepConst * (G.n + G.m + 1) ≤ lemma54PrepConst * nonnegSSSPCost G :=
          Nat.mul_le_mul_left _ hnm_le
        have hsc_le : 25 * sccWordConst ≤ 25 * sccWordConst * nonnegSSSPCost G :=
          Nat.le_mul_of_pos_right _ (by omega)
        have h300 : 135 * G.n + 240 ≤ 300 * nonnegSSSPCost G := by omega
        have hexp : (lemma54PrepConst + Kdij + 25 * sccWordConst + 300) * nonnegSSSPCost G =
            lemma54PrepConst * nonnegSSSPCost G + Kdij * nonnegSSSPCost G +
            25 * sccWordConst * nonnegSSSPCost G + 300 * nonnegSSSPCost G := by ring
        omega
      have hz := Int.ofNat_le.mpr htot
      push_cast at hz ⊢
      omega
    · exact isDistShape_of_isDistList_no_negCycle (lemma54_no_negCycle hG hscc htopo) hdist
    · intro _; exact hdist
  · have hok0 : ok = 0 := hcond
    have hif_false :
        (if ok = 1 then Assn.list (h + 2 * G.n) (encPhi G.n (lemma54Potential G fun u => comp.getD u 0)) *
          Assn.list (h + 3 * G.n + G.m)
            (wTargetsNat (G.adjust (lemma54Potential G fun u => comp.getD u 0))) else 1) = 1 := by
      simp [hok0]
    sep_apply hif_false
    sep_step
    sep_step from (h, G.n, G.m)
    sep_run
    · have htot :
          lemma54PrepConst * (G.n + G.m + 1) + (25 * sccWordConst + 60) + 150 ≤
          (lemma54PrepConst + Kdij + 25 * sccWordConst + 300) * nonnegSSSPCost G := by
        have hprep_le : lemma54PrepConst * (G.n + G.m + 1) ≤ lemma54PrepConst * nonnegSSSPCost G :=
          Nat.mul_le_mul_left _ hnm_le
        have hsc_le : 25 * sccWordConst ≤ 25 * sccWordConst * nonnegSSSPCost G :=
          Nat.le_mul_of_pos_right _ (by omega)
        have h300 : 210 ≤ 300 * nonnegSSSPCost G := by omega
        have hexp : (lemma54PrepConst + Kdij + 25 * sccWordConst + 300) * nonnegSSSPCost G =
            lemma54PrepConst * nonnegSSSPCost G + Kdij * nonnegSSSPCost G +
            25 * sccWordConst * nonnegSSSPCost G + 300 * nonnegSSSPCost G := by ring
        omega
      have hz := Int.ofNat_le.mpr htot
      push_cast at hz ⊢
      omega
    · intro hscc; exact absurd (hok_iff.mpr hscc) (by omega)

/-- **Lemma 5.4** (Section 5.1, Appendix A): `lemma54` meets `lemma54Spec` with cost
`nonnegSSSPCost`, given Dijkstra's algorithm (`nonnegSSSPSpec`) as a hypothesis. -/
theorem lemma54_meetsO {w : ℕ} {p : Program} {f prepP dijP unadjP sp54P : ℕ}
    (hp : p.procs[f]? = some (lemma54 prepP dijP unadjP sp54P))
    (hprep : Meets w p prepP ((lemma54PrepSpec w).withCost fun G _ =>
      lemma54PrepConst * (G.n + G.m + 1)))
    (hdij : MeetsO w p dijP (nonnegSSSPSpec w) fun x _ => nonnegSSSPCost x.1)
    (hunadj : Meets w p unadjP ((unadjustDistsSpec w).withCost fun x _ => 135 * x.1.n + 30))
    (hsp54 : Meets w p sp54P ((addLemma54SpaceSpec w).withCost fun _ _ =>
      25 * sccWordConst + 60)) :
    MeetsO w p f (lemma54Spec w) fun x _ => nonnegSSSPCost x.1 := by
  obtain ⟨Kdij, hdijM⟩ := hdij
  exact ⟨_, lemma54_meets hp hprep hdijM hunadj hsp54⟩

/-! ### Module -/

/-- The Lemma 5.4 module. Depends on `sccMod` (`"computeSCC"`), `weightOpsMod`
(`"graphAdjustNatBuf"`), `signedIntMod` (`"zAbs"`, `"zNegNat"`, `"zAdd"`, `"zSub"`), and a
Dijkstra procedure at `"dijNonnegSSSP"`. -/
noncomputable def lemma54Mod : Module String := ⟨[
  ("powSccConst", fun _ => powConst sccWordConst),
  ("addLemma54Space", fun idx => addLemma54Space (idx "powSccConst")),
  ("checkSccNonnegVertex", fun _ => checkSccNonnegVertex),
  ("checkSccNonneg", fun idx => checkSccNonneg (idx "checkSccNonnegVertex")),
  ("maxAbsWeight", fun idx => maxAbsWeight (idx "zAbs")),
  ("buildSccPotential", fun idx => buildSccPotential (idx "zNegNat")),
  ("unadjustDists", fun idx => unadjustDists (idx "zAdd") (idx "zSub")),
  ("lemma54Prep", fun idx =>
    lemma54Prep (idx "computeSCC") (idx "checkSccNonneg") (idx "maxAbsWeight")
      (idx "buildSccPotential") (idx "graphAdjustNatBuf")),
  ("lemma54", fun idx =>
    lemma54 (idx "lemma54Prep") (idx "dijNonnegSSSP")
      (idx "unadjustDists") (idx "addLemma54Space"))
]⟩

theorem lemma54Mod_noRand : lemma54Mod.NoRand := by wram_no_rand

/-- Explicit-constant version of `lemma54Mod_meets` (uniform in the word size `w`). -/
theorem lemma54Mod_meets_const {w : ℕ} {p : Program} {idx : String → ℕ} {Kdij : ℕ}
    (h54 : lemma54Mod.Placed p idx)
    (hscc : sccMod.Placed p idx)
    (hrun : p.HasAt (idx "sccRunner") (runner sccWramProg sccWordConst (idx "sccRunner")))
    (ha : arrayMod.Placed p idx)
    (hwo : weightOpsMod.Placed p idx)
    (hs : signedIntMod.Placed p idx)
    (hdij : Meets w p (idx "dijNonnegSSSP")
      ((nonnegSSSPSpec w).withCost fun x _ => Kdij * nonnegSSSPCost x.1)) :
    Meets w p (idx "lemma54") ((lemma54Spec w).withCost fun x _ =>
      (lemma54PrepConst + Kdij + 25 * sccWordConst + 300) * nonnegSSSPCost x.1) := by
  have hpow := h54.get (n := "powSccConst") (b := fun _ => powConst sccWordConst)
    (by simp [lemma54Mod])
  have hsp := h54.get (n := "addLemma54Space")
    (b := fun idx => addLemma54Space (idx "powSccConst")) (by simp [lemma54Mod])
  have hchkv := h54.get (n := "checkSccNonnegVertex")
    (b := fun _ => checkSccNonnegVertex) (by simp [lemma54Mod])
  have hchk := h54.get (n := "checkSccNonneg")
    (b := fun idx => checkSccNonneg (idx "checkSccNonnegVertex")) (by simp [lemma54Mod])
  have hmw := h54.get (n := "maxAbsWeight")
    (b := fun idx => maxAbsWeight (idx "zAbs")) (by simp [lemma54Mod])
  have hpot := h54.get (n := "buildSccPotential")
    (b := fun idx => buildSccPotential (idx "zNegNat")) (by simp [lemma54Mod])
  have hun := h54.get (n := "unadjustDists")
    (b := fun idx => unadjustDists (idx "zAdd") (idx "zSub")) (by simp [lemma54Mod])
  have hprep := h54.get (n := "lemma54Prep")
    (b := fun idx => lemma54Prep (idx "computeSCC") (idx "checkSccNonneg") (idx "maxAbsWeight")
      (idx "buildSccPotential") (idx "graphAdjustNatBuf")) (by simp [lemma54Mod])
  have hl54 := h54.get (n := "lemma54")
    (b := fun idx => lemma54 (idx "lemma54Prep") (idx "dijNonnegSSSP")
      (idx "unadjustDists") (idx "addLemma54Space")) (by simp [lemma54Mod])
  have hcscc := hscc.get (n := "computeSCC")
    (b := fun idx => computeSCC (idx "copy") (idx "sccRunner")) (by simp [sccMod])
  have hcopy := arrayMod_get ha (n := "copy") (s := copy) (by simp [arrayMod])
  have hzAbs := hs.get (n := "zAbs") (b := fun _ => zAbs) (by simp [signedIntMod])
  have hzNN := hs.get (n := "zNegNat") (b := fun _ => zNegNat) (by simp [signedIntMod])
  have hzAdd := hs.get (n := "zAdd") (b := fun _ => zAdd) (by simp [signedIntMod])
  have hzSub := hs.get (n := "zSub") (b := fun _ => zSub) (by simp [signedIntMod])
  have hvp := hwo.get (n := "graphAdjustVertex")
    (b := fun idx => graphAdjustVertex (idx "zAdd") (idx "zSub")) (by simp [weightOpsMod])
  have hadj := hwo.get (n := "graphAdjust")
    (b := fun idx => graphAdjust (idx "graphAdjustVertex")) (by simp [weightOpsMod])
  have htn := hwo.get (n := "wadjToNat") (b := fun _ => wadjToNat) (by simp [weightOpsMod])
  have han := hwo.get (n := "graphAdjustNatBuf")
    (b := fun idx => graphAdjustNatBuf (idx "graphAdjust") (idx "wadjToNat"))
    (by simp [weightOpsMod])
  have hprepM := lemma54Prep_meets (w := w) hprep
    (computeSCC_meets_free hcscc (copy_meets hcopy) hrun)
    (checkSccNonneg_meets hchk (checkSccNonnegVertex_meets hchkv))
    (maxAbsWeight_meets hmw (zAbs_meets hzAbs))
    (buildSccPotential_meets hpot (zNegNat_meets hzNN))
    (graphAdjustNatBuf_meets han
      (graphAdjust_meets hadj (graphAdjustVertex_meets hvp (zAdd_meets hzAdd) (zSub_meets hzSub)))
      (wadjToNat_meets htn))
  exact lemma54_meets hl54 hprepM hdij
    (unadjustDists_meets hun (zAdd_meets hzAdd) (zSub_meets hzSub))
    (addLemma54Space_meets hsp (powConst_meets hpow))

/-- In every program placing `lemma54Mod`, `sccMod`, `sccRunnerMod` (as `HasAt`), `arrayMod`,
`weightOpsMod`, `signedIntMod`, and a Dijkstra procedure meeting `nonnegSSSPSpec` at
`idx "dijNonnegSSSP"`, `"lemma54"` meets `lemma54Spec` with cost `nonnegSSSPCost`. -/
theorem lemma54Mod_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (h54 : lemma54Mod.Placed p idx)
    (hscc : sccMod.Placed p idx)
    (hrun : p.HasAt (idx "sccRunner") (runner sccWramProg sccWordConst (idx "sccRunner")))
    (ha : arrayMod.Placed p idx)
    (hwo : weightOpsMod.Placed p idx)
    (hs : signedIntMod.Placed p idx)
    (hdij : MeetsO w p (idx "dijNonnegSSSP") (nonnegSSSPSpec w) fun x _ => nonnegSSSPCost x.1) :
    MeetsO w p (idx "lemma54") (lemma54Spec w) fun x _ => nonnegSSSPCost x.1 := by
  obtain ⟨Kdij, hdijM⟩ := hdij
  exact ⟨_, lemma54Mod_meets_const h54 hscc hrun ha hwo hs hdijM⟩

end NegSSSP.FewNeg
