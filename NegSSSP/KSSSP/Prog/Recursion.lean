module

public import NegSSSP.KSSSP.Prog.OneLevel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Recursive core of `kSSSP` (`kSSSPRec`)

This file implements and verifies `kSSSPRec`, the recursive procedure of Section 5.1 of the paper:

* Base case (`k < 2 * lam`): invokes `f55P` (`lemma55Spec w`, Lemma 5.5) directly on `(H, s, k)`.
* Recursive case (`2 * lam ≤ k`): invokes `kSSSPStage1`, recurses on `(G^C, G'.n, k / 2)`, and
  invokes `kSSSPStage2` to recover `ds` at `h`.

Verified via `meets_of_below` on the measure `fun inp _ => inp.k`, consuming at most
`(kSSSPDepth lam k + 1) * levelSpace S_pc E_pc N` words of free memory (no credits from memory)
and costing at most
`(kSSSPDepth lam k + 1) * (recLevelCostConst K_PC K_54 K_55 lamC * (N + M + 1) * (lg N)^7)`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std NegSSSP.Wram NegSSSP.Spec

namespace NegSSSP.KSSSP

/-- Logical input of `kSSSPRec`. -/
structure RecInput where
  H : Graph
  s : ℕ
  k : ℕ
  N : ℕ
  M : ℕ

/-- Per-level cost constant for `kSSSPRec`. -/
noncomputable def recLevelCostConst (K_PC K_54 K_55 lamC : ℕ) : ℕ :=
  2 * levelCostConst K_PC K_54 K_55 lamC + 500

/-- Recursive procedure `kSSSP(H, s, k)` on the word RAM.
Writes `ds` (`IsDistList H s ds`) at `h` and returns the new heap pointer `hEnd`. -/
wram_def kSSSPRec (self f55P stage1P stage2P : ℕ) (o, b, wt, n, m, s, k, lam, h) {
  x := lam + lam
  if k < x {
    hEnd := f55P(o, b, wt, n, m, s, k, h)
    return hEnd
  } else {
    st1Hdr := h + n
    h1 := stage1P(o, b, wt, n, m, k, lam, st1Hdr, h + n + 11)
    n' := mem[st1Hdr]
    mC := mem[st1Hdr + 7]
    oC := mem[st1Hdr + 8]
    bC := mem[st1Hdr + 9]
    wtC := mem[st1Hdr + 10]
    h2 := self(oC, bC, wtC, n' + 1, mC, n', k / 2, lam, h1)
    h3 := stage2P(o, b, wt, s, x, h, h1, st1Hdr, h2)
    return h3
  }
}

/-- Specification of `kSSSPRec`. Consumes at most `(kSSSPDepth lam k + 1) * levelSpace S_pc E_pc N`
words of free memory from `h`, preserves the exact unused free tail, and writes `ds` satisfying
`IsDistBounded (recDistBound inp.N) inp.H.n ds` always and `IsDistList inp.H inp.s ds` when
`GoodInput inp.H inp.s inp.k`. -/
def kSSSPRecSpec (w : ℕ) (lamC S_pc E_pc : ℕ) : Spec RecInput where
  pre inp args :=
    let lam := lamC * lg inp.N ^ 6
    let totalSp := (kSSSPDepth lam inp.k + 1) * levelSpace S_pc E_pc inp.N
    ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (hPtr : ℕ),
      ⌜args = [o, b, wt, inp.H.n, inp.H.m, inp.s, inp.k, lam, hPtr] ∧
        LevelInv lamC inp.N inp.M w inp.H inp.s inp.k ∧
        hPtr + totalSp < 2 ^ w⌝ *
        wadj o b wt inp.H * Assn.free hPtr totalSp
  post inp args v :=
    let lam := lamC * lg inp.N ^ 6
    let totalSp := (kSSSPDepth lam inp.k + 1) * levelSpace S_pc E_pc inp.N
    ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (hPtr : ℕ) (ds : List ℕ),
      ⌜args = [o, b, wt, inp.H.n, inp.H.m, inp.s, inp.k, lam, hPtr] ∧
        hPtr ≤ v ∧ v ≤ hPtr + totalSp ∧
        IsDistBounded (recDistBound inp.N) inp.H.n ds ∧
        (GoodInput inp.H inp.s inp.k → IsDistList inp.H inp.s ds)⌝ *
        wadj o b wt inp.H * Assn.list hPtr ds * Assn.gc *
        Assn.free v (hPtr + totalSp - v)

private theorem levelCostConst_add_le (K_PC K_54 K_55 lamC : ℕ) :
    levelCostConst K_PC 0 0 lamC + levelCostConst 0 K_54 0 lamC + 500 ≤
      recLevelCostConst K_PC K_54 K_55 lamC := by
  unfold recLevelCostConst levelCostConst
  have h1 : (5000 * K_PC + 16000 * 0 + 2000 * 0 + 3000000) * lamC ≤
      (5000 * K_PC + 16000 * K_54 + 2000 * K_55 + 3000000) * lamC :=
    Nat.mul_le_mul_right lamC (by omega)
  have h2 : (5000 * 0 + 16000 * K_54 + 2000 * 0 + 3000000) * lamC ≤
      (5000 * K_PC + 16000 * K_54 + 2000 * K_55 + 3000000) * lamC :=
    Nat.mul_le_mul_right lamC (by omega)
  omega

private theorem rec_step_credit_aux {c1 c2 cLvl d NM1L7 : ℕ}
    (h1 : 1 ≤ NM1L7)
    (hc : c1 + c2 + 500 ≤ cLvl) :
    c1 * NM1L7 + (d + 1) * (cLvl * NM1L7) + c2 * NM1L7 + 500 ≤
      (d + 2) * (cLvl * NM1L7) := by
  have h500 : 500 ≤ 500 * NM1L7 := Nat.le_mul_of_pos_right 500 h1
  have hsum : (c1 + c2 + 500) * NM1L7 ≤ cLvl * NM1L7 := Nat.mul_le_mul_right NM1L7 hc
  have h1' : (c1 + c2 + 500) * NM1L7 = c1 * NM1L7 + c2 * NM1L7 + 500 * NM1L7 := by ring
  have h2' : (d + 2) * (cLvl * NM1L7) = (d + 1) * (cLvl * NM1L7) + cLvl * NM1L7 := by ring
  omega

private theorem rec_free_split_aux {h h1 h2 lvlSp recSp sp2 hn : ℕ}
    (hhn : hn + 11 ≤ lvlSp)
    (hh1_lo : h + hn + 11 ≤ h1)
    (hh1_sp2 : h1 + sp2 ≤ h + hn + 11 + (lvlSp - (hn + 11)))
    (hh2_lo : h1 ≤ h2)
    (hh2_hi : h2 ≤ h1 + recSp) :
    h1 + recSp - h2 + (h + hn + 11 + (lvlSp - (hn + 11)) - h1) =
      sp2 + (h + (lvlSp + recSp) - (h2 + sp2)) ∧
    h2 + sp2 ≤ h + (lvlSp + recSp) ∧
    h ≤ h2 + sp2 := by
  omega

theorem kSSSPRec_meets {w : ℕ} {p : Program} {f f55P stage1P stage2P : ℕ}
    {c : ℝ} {lamC S_pc E_pc K_PC K_54 K_55 : ℕ} {spacePC : ℕ → ℕ → ℕ → ℕ}
    (hP : KSSSPParams c lamC S_pc E_pc spacePC)
    (hp : p.procs[f]? = some (kSSSPRec f f55P stage1P stage2P))
    (h55 : Meets w p f55P ((lemma55Spec w).withCost fun x _ =>
      K_55 * lemma55Cost x.1 x.2.2.1))
    (hst1 : Meets w p stage1P ((kSSSPStage1Spec w c lamC S_pc E_pc).withCost fun inp _ =>
      levelCostConst K_PC 0 0 lamC * (inp.N + inp.M + 1) * lg inp.N ^ 7))
    (hst2 : Meets w p stage2P ((kSSSPStage2Spec w c lamC).withCost fun inp _ =>
      levelCostConst 0 K_54 0 lamC * (inp.N + inp.M + 1) * lg inp.N ^ 7)) :
    Meets w p f ((kSSSPRecSpec w lamC S_pc E_pc).withCost fun inp _ =>
      (kSSSPDepth (lamC * lg inp.N ^ 6) inp.k + 1) *
        (recLevelCostConst K_PC K_54 K_55 lamC * (inp.N + inp.M + 1) * lg inp.N ^ 7)) := by
  refine meets_of_below (fun inp _ => inp.k) hp fun B ih => ?_
  sep_enter inp with hB hI htotFit
  set H := inp.H
  set s := inp.s
  set k := inp.k
  set N := inp.N
  set M := inp.M
  set lam := lamC * lg N ^ 6
  set lvlSp := levelSpace S_pc E_pc N
  set totalSp := (kSSSPDepth lam k + 1) * lvlSp
  have h2lam_lt : 2 * lam < 2 ^ w := two_mul_lam_lt_two_pow hP hI.wordFits_top
  have h2w : 2 < 2 ^ w := two_lt_two_pow_of_wordFits hI.wordFits_top
  have hL1 : 1 ≤ lg N := clog2_add_two_pos N
  have hNM1L7_pos : 1 ≤ (N + M + 1) * lg N ^ 7 :=
    Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  -- `x := lam + lam`
  sep_step
  have hlam2 : lam + lam = 2 * lam := by omega
  sep_step
  · -- Base case: `k < 2 * lam`
    have hcond2 : k < 2 * lam := by omega
    have hdepth0 : kSSSPDepth lam k = 0 := by
      rw [kSSSPDepth]; simp [hcond2]
    have htot_eq : totalSp = lvlSp := by dsimp only [totalSp]; rw [hdepth0]; omega
    have hbase_sp : lemma55Space H.n H.m k ≤ lvlSp := hI.base_space_le hP
    have hsp_split : totalSp = lemma55Space H.n H.m k + (totalSp - lemma55Space H.n H.m k) := by
      omega
    sep_apply (congrArg (Assn.free hPtr) hsp_split)
    sep_apply Assn.free_add' hPtr (lemma55Space H.n H.m k) (totalSp - lemma55Space H.n H.m k)
    sep_apply free_eq_free_mul_tank_zero hPtr (lemma55Space H.n H.m k)
    have hHval : H.IsValid := hI.valid
    have hs_lt : s < H.n := hI.preRestr.2.1
    have hk_le : k ≤ H.n := hI.k_le_Hn
    have hwf55 : WordFits lemma55Fit H w := hI.wordFits_lemma55 hP
    have h55_fit : hPtr + lemma55Space H.n H.m k < 2 ^ w := by omega
    sep_step from (H, s, k, 0) with hshape hds_cond
    sep_apply tank_zero_eq_one hEnd
    have hfree_eq : Assn.free (hPtr + lemma55Space H.n H.m k) (totalSp - lemma55Space H.n H.m k) =
        Assn.free hEnd (hPtr + totalSp - hEnd) := by
      rw [hhEnd, Nat.add_sub_add_left]
    sep_apply hfree_eq
    have hds_bnd : IsDistBounded (recDistBound N) H.n ds :=
      (isDistBounded_of_isDistShape hshape).mono (hI.base_distBound_le hP)
    have hds_good : GoodInput H s k → IsDistList H s ds :=
      fun hG => hds_cond hG.1.no_negCycle hG.2
    sep_run
    · -- Credit bound in base case
      have hbc := hI.base_cost_le (K_PC := K_PC) (K_54 := K_54) (K_55 := K_55) hP hcond2
      have hC_le : levelCostConst K_PC K_54 K_55 lamC ≤ recLevelCostConst K_PC K_54 K_55 lamC := by
        unfold recLevelCostConst; omega
      have hmul : levelCostConst K_PC K_54 K_55 lamC * (N + M + 1) * lg N ^ 7 ≤
          (kSSSPDepth lam k + 1) * (recLevelCostConst K_PC K_54 K_55 lamC * (N + M + 1) * lg N ^ 7) := by
        rw [hdepth0, Nat.zero_add, Nat.one_mul]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hC_le)
      have hnat : K_55 * lemma55Cost H k + 200 ≤
          (kSSSPDepth lam k + 1) * (recLevelCostConst K_PC K_54 K_55 lamC * (N + M + 1) * lg N ^ 7) :=
        le_trans hbc hmul
      have hz : ((K_55 * lemma55Cost H k + 200 : ℕ) : ℤ) ≤
          (((kSSSPDepth lam k + 1) *
            (recLevelCostConst K_PC K_54 K_55 lamC * (N + M + 1) * lg N ^ 7) : ℕ) : ℤ) :=
        Int.ofNat_le.mpr hnat
      push_cast at hz ⊢
      linarith
    · rw [hhEnd]; change hPtr + lemma55Space H.n H.m k ≤ hPtr + totalSp; rw [htot_eq]; omega
  · -- Recursive case: `2 * lam ≤ k`
    have hrec : 2 * lam ≤ k := by omega
    obtain ⟨_, _, _, hlam1, _, _, _⟩ := hI.rec_preconds hP hrec
    have hdepth_step : kSSSPDepth lam k = 1 + kSSSPDepth lam (k / 2) := by
      conv_lhs => rw [kSSSPDepth]
      have hnot : ¬ (k < 2 * lam ∨ lam = 0) := by omega
      simp [hnot]
    set dRec := kSSSPDepth lam (k / 2)
    set recSp := (dRec + 1) * lvlSp
    have htot_split : totalSp = lvlSp + recSp := by
      dsimp only [totalSp, recSp]; rw [hdepth_step]; ring
    have hHn11_le : H.n + 11 ≤ lvlSp := by
      have hHn_cube := (hI.hn_hm_le_cube hP).1
      have hE4 : 4 ≤ kssspSpaceExp E_pc := le_max_left _ _
      have hpow4 : (N + 2) ^ 4 ≤ (N + 2) ^ kssspSpaceExp E_pc := Nat.pow_le_pow_right (by omega) hE4
      have hpow34 : (N + 2) ^ 3 ≤ (N + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
      have h1 : 1 ≤ (N + 2) ^ 4 := Nat.one_le_pow 4 _ (by omega)
      have htot : (S_pc + 1000) * (N + 2) ^ kssspSpaceExp E_pc =
          S_pc * (N + 2) ^ kssspSpaceExp E_pc + 1000 * (N + 2) ^ kssspSpaceExp E_pc :=
        Nat.add_mul ..
      dsimp only [lvlSp]; unfold levelSpace; rw [htot]; omega
    set spAvail := lvlSp - (H.n + 11)
    have hsp_take : totalSp = H.n + (11 + (spAvail + recSp)) := by
      dsimp only [spAvail]; omega
    sep_apply (congrArg (Assn.free hPtr) hsp_take)
    sep_apply Assn.free_add hPtr H.n (11 + (spAvail + recSp))
    sep_apply Assn.free_add (hPtr + H.n) 11 (spAvail + recSp)
    sep_apply Assn.free_add' (hPtr + H.n + 11) spAvail recSp
    -- `st1Hdr := hPtr + n`
    have hst1Hdr_lt : hPtr + H.n + 11 < 2 ^ w := by omega
    sep_step
    rw [hst1Hdr]
    -- Step 1: `h1 := stage1P(o, b, wt, n, m, k, lam, hPtr + n, hPtr + n + 11)`
    have hst1_fit : hPtr + H.n + 11 + spAvail < 2 ^ w := by dsimp only [spAvail]; omega
    sep_step from (⟨H, s, k, N, M⟩ : Stage1Input)
      with hh1_lo hh1_sp2 hπlen hreplen hpcOut htopo
    set π : ℕ → ℕ := fun u' => πs.getD u' 0
    set repf : ℕ → ℕ := fun u => reps.getD u 0
    set G' := restoreWeights H G'₀ π
    set GC := sccGraph G' fun u => comp.getD u 0
    set G'' := layeredGraph H G' π repf s (2 * lam)
    have hG'_n : G'.n = G'₀.n := restoreWeights_n H G'₀ π
    have hGC_inv : LevelInv lamC N M w GC G'.n (k / 2) :=
      recStep_levelInv hP hI hrec hpcOut htopo
    -- Read `n'`, `mC`, `oC`, `bC`, `wtC` from `st1Hdr` (`hPtr + H.n`)
    sep_step
    sep_step
    sep_step
    sep_step
    sep_step
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hn' hmC hoC_1 hbC_1 hwtC_1
    rw [hn', hoC_1, hbC_1, hwtC_1]
    -- Merge and re-split free memory at `h1` into `recSp` + remainder
    have hfree_rec :
        Assn.free h1 (hPtr + H.n + 11 + spAvail - h1) *
          Assn.free (hPtr + H.n + 11 + spAvail) recSp =
        Assn.free h1 recSp *
          Assn.free (h1 + recSp) (hPtr + H.n + 11 + spAvail - h1) := by
      have ha : h1 + (hPtr + H.n + 11 + spAvail - h1) = hPtr + H.n + 11 + spAvail := by omega
      calc Assn.free h1 (hPtr + H.n + 11 + spAvail - h1) *
              Assn.free (hPtr + H.n + 11 + spAvail) recSp
          = Assn.free h1 (hPtr + H.n + 11 + spAvail - h1) *
              Assn.free (h1 + (hPtr + H.n + 11 + spAvail - h1)) recSp := by rw [ha]
        _ = Assn.free h1 ((hPtr + H.n + 11 + spAvail - h1) + recSp) := (Assn.free_add' ..).symm
        _ = Assn.free h1 (recSp + (hPtr + H.n + 11 + spAvail - h1)) := by
              rw [Nat.add_comm]
        _ = Assn.free h1 recSp *
              Assn.free (h1 + recSp) (hPtr + H.n + 11 + spAvail - h1) := Assn.free_add' ..
    sep_apply hfree_rec
    -- Step 2: recursive call `h2 := self(oC, bC, wtC, G'.n + 1, mC, G'.n, k / 2, lam, h1)`
    have hG'n1_lt : G'.n + 1 < 2 ^ w := by
      have hG'n_cube := (recStep_sizes hP hI hrec hpcOut).2.2.2.2.1
      change G'.n + 2 ≤ (N + 2) ^ 3 at hG'n_cube
      have h3 := pow_le_wordFits (e := 3) (by omega) hI.wordFits_top
      omega
    have hk2_lt_B : k / 2 < B := by omega
    have hrec_fit : h1 + recSp < 2 ^ w := by
      have h1_le : h1 ≤ hPtr + H.n + 11 + spAvail := by omega
      dsimp only [spAvail] at h1_le; omega
    sep_step from (⟨GC, G'.n, k / 2, N, M⟩ : RecInput)
      with _ _ hh2_lo hh2_hi hds'_bnd hds'_cond
    -- Merge and re-split remaining free memory at `h2` into `sp2` + final tail
    set sp2 := stage2Space G'.n G''.n G''.m (2 * lam)
    have htk := rec_free_split_aux (h := hPtr) (h1 := h1) (h2 := h2) (lvlSp := lvlSp)
      (recSp := recSp) (sp2 := sp2) (hn := H.n)
      hHn11_le hh1_lo hh1_sp2 hh2_lo hh2_hi
    have hfree_st2 :
        Assn.free h2 (h1 + recSp - h2) *
          Assn.free (h1 + recSp) (hPtr + H.n + 11 + spAvail - h1) =
        Assn.free h2 sp2 *
          Assn.free (h2 + sp2) (hPtr + totalSp - (h2 + sp2)) := by
      have ha : h2 + (h1 + recSp - h2) = h1 + recSp := by omega
      calc Assn.free h2 (h1 + recSp - h2) *
              Assn.free (h1 + recSp) (hPtr + H.n + 11 + spAvail - h1)
          = Assn.free h2 (h1 + recSp - h2) *
              Assn.free (h2 + (h1 + recSp - h2)) (hPtr + H.n + 11 + spAvail - h1) := by rw [ha]
        _ = Assn.free h2 (h1 + recSp - h2 + (hPtr + H.n + 11 + spAvail - h1)) :=
              (Assn.free_add' ..).symm
        _ = Assn.free h2 (sp2 + (hPtr + totalSp - (h2 + sp2))) := by rw [htot_split, htk.1]
        _ = Assn.free h2 sp2 * Assn.free (h2 + sp2) (hPtr + totalSp - (h2 + sp2)) :=
              Assn.free_add' ..
    sep_apply hfree_st2
    -- Step 3: `h3 := stage2P(o, b, wt, s, 2 * lam, hPtr, h1, hPtr + n, h2)`
    have hst2_fit : h2 + sp2 < 2 ^ w := by rw [← htot_split] at htk; omega
    have hds'_len : ds.length = GC.n := hds'_bnd.1
    have hds'_good : GoodInput H s k → IsDistList GC G'.n ds :=
      fun hG => hds'_cond (recStep_goodInput hP hI hrec hpcOut htopo hG)
    sep_step from (⟨H, G'₀, πs, reps, comp, ds, s, k, N, M⟩ : Stage2Input)
      with _ hds_bnd hds_good
    have hh3_eq : h3 = h2 + sp2 := hh3
    sep_apply (congrArg (fun a => Assn.free a (hPtr + totalSp - a)) hh3_eq.symm)
    sep_run
    · -- Credit bound in recursive case
      have hC := levelCostConst_add_le K_PC K_54 K_55 lamC
      have hstep := rec_step_credit_aux (d := dRec) hNM1L7_pos hC
      have hnat :
          levelCostConst K_PC 0 0 lamC * (N + M + 1) * lg N ^ 7 +
          (dRec + 1) * (recLevelCostConst K_PC K_54 K_55 lamC * (N + M + 1) * lg N ^ 7) +
          levelCostConst 0 K_54 0 lamC * (N + M + 1) * lg N ^ 7 + 500 ≤
          (kSSSPDepth lam k + 1) *
            (recLevelCostConst K_PC K_54 K_55 lamC * (N + M + 1) * lg N ^ 7) := by
        rw [hdepth_step]
        have h1 : (1 + dRec + 1) = dRec + 2 := by omega
        rw [h1]
        simpa only [Nat.mul_assoc] using hstep
      have hz :
          ((levelCostConst K_PC 0 0 lamC * (N + M + 1) * lg N ^ 7 +
            (dRec + 1) * (recLevelCostConst K_PC K_54 K_55 lamC * (N + M + 1) * lg N ^ 7) +
            levelCostConst 0 K_54 0 lamC * (N + M + 1) * lg N ^ 7 + 500 : ℕ) : ℤ) ≤
          (((kSSSPDepth lam k + 1) *
            (recLevelCostConst K_PC K_54 K_55 lamC * (N + M + 1) * lg N ^ 7) : ℕ) : ℤ) :=
        Int.ofNat_le.mpr hnat
      push_cast at hz ⊢
      linarith
    · rw [hh3_eq]; change h2 + sp2 ≤ hPtr + totalSp; rw [htot_split]; exact htk.2.1

/-- Module for the recursive core `kSSSPRec`. Depends on `f55`, `kSSSPStage1`, and `kSSSPStage2`. -/
def kssspRecMod (f55 : ℕ) : Module String := ⟨[
  ("kSSSPRec", fun idx => kSSSPRec (idx "kSSSPRec") f55 (idx "kSSSPStage1") (idx "kSSSPStage2"))
]⟩

theorem kssspRecMod_noRand (f55 : ℕ) : (kssspRecMod f55).NoRand := by wram_no_rand

end NegSSSP.KSSSP
