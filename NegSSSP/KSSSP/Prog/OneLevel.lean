module

public import NegSSSP.KSSSP.Prog.Bounds
public import NegSSSP.KSSSP.DistBounds
public import NegSSSP.Wram.WeightOps
import Mathlib.Tactic.Linarith

/-!
# Single recursion level of `kSSSP` (`kSSSPStage1` and `kSSSPStage2`)

This file implements and verifies the two halves of a recursive step of `kSSSP(H, s, k)`
(Section 5.1 of the paper):

1. `kSSSPStage1`: builds the nonnegative weight array of `H.posPart`, calls `fPC` (Theorem 4.5)
   to get `(G'₀, π, rep)`, restores signed weights of `H` via `buildRestoreWeights` to get `G'`,
   and builds the SCC-contracted graph `G^C` via `buildGC`. Stores the 11-word metadata header
   `[G'.n, G'.m, o', b', wt', pi, rep, GC.m, oC, bC, wtC]` at `st1Hdr`.
2. `kSSSPStage2`: given the recursive distances `ds'` from `G'.n` in `G^C`, builds the layered
   graph `G''` via `buildLayeredGraph`, builds the layered potential `φ` via `buildLayeredPhi`,
   adjusts `G''` to `G''_φ` via `graphAdjust`, calls `f54` (Lemma 5.4) on `G''_φ`, and combines
   distances across all `x = 2 * lam` layers into `dsOut` via `combineLayeredDists`. By
   Lemmas 5.10 and 5.11, `dsOut` satisfies `IsDistList H s ds`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std NegSSSP.Wram NegSSSP.Spec

namespace NegSSSP.KSSSP

/-! ## Shared helpers -/

/-- Space consumed by `kSSSPStage2` (from `h4` to `h5`). -/
noncomputable def stage2Space (n' n'' m'' x : ℕ) : ℕ :=
  4 + layeredSpace n' m'' x + n'' + m'' + lemma54Space n'' m''

private theorem list_replicate_split_lvl (a m k : ℕ) :
    Assn.list a (List.replicate (m + k) 0) =
      Assn.list a (List.replicate m 0) * Assn.list (a + m) (List.replicate k 0) := by
  rw [List.replicate_add, Assn.list_append, List.length_replicate]

private theorem stage1_credit_aux {a b c d e f g h i T : ℕ}
    (hcost : a + b + c + d + e + f + g + h + i + 1000 ≤ T) :
    a + b + c + d + 250 ≤ T := by omega

private theorem stage2_credit_aux {a b c d e f g h i T : ℕ}
    (hcost : a + b + c + d + e + f + g + h + i + 1000 ≤ T) :
    e + f + g + h + i + 250 ≤ T := by omega

private theorem stage2_combine_isDistList {H G'₀ : Graph} {πs reps : List ℕ}
    {s k lam : ℕ} {d_s' : ℕ → EReal} {outD : List ℕ}
    (hH : H.IsValid) (hR : H.IsRestricted s) (hlam1 : 1 ≤ lam)
    (hG'₀ : G'₀.IsValid)
    (hcov : H.posPart.IsRepPathCover G'₀ (fun u' => πs.getD u' 0) (fun u => reps.getD u 0)
      ((k / (2 * lam) : ℕ) : ℝ) (lam : ℝ))
    (hneg : ∀ v p, H.IsShortestPath s v p → H.negCount p ≤ k)
    (houtLen : outD.length = H.n)
    (houtDist : ∀ u < H.n,
      let π := fun u' => πs.getD u' 0
      let repf := fun u => reps.getD u 0
      let G' := restoreWeights H G'₀ π
      let G'' := layeredGraph H G' π repf s (2 * lam)
      let φ := layeredPotential G' (2 * lam) d_s'
      DistWord (combineDists G' π (2 * lam) (fun v => (G''.adjust φ).dist ((2 * lam) * G'.n) v) φ u)
        (outD.getD u 0)) :
    IsDistList H s outD := by
  refine ⟨houtLen, fun u hu => ?_⟩
  let out : PathCoverOut := ⟨G'₀, fun u' => πs.getD u' 0, fun u => reps.getD u 0⟩
  have hk_part : k < (2 * lam) * (k / (2 * lam) + 1) := by
    have h1 := Nat.lt_mul_div_succ k (show 0 < 2 * lam by omega)
    simpa [Nat.mul_comm] using h1
  have hcomb_eq :
      combineDists (restoreWeights H G'₀ out.π) out.π (2 * lam)
        (fun v => ((layeredGraph H (restoreWeights H G'₀ out.π) out.π out.rep s (2 * lam)).adjust
          (layeredPotential (restoreWeights H G'₀ out.π) (2 * lam) d_s')).dist
          ((2 * lam) * (restoreWeights H G'₀ out.π).n) v)
        (layeredPotential (restoreWeights H G'₀ out.π) (2 * lam) d_s') u = H.dist s u := by
    apply le_antisymm
    · exact lemma_5_11 (out := out) hH hR hlam1 hG'₀ hcov hk_part hneg d_s' hu
    · exact lemma_5_10 (out := out) hH hG'₀ hcov d_s'
  rw [← hcomb_eq]
  exact houtDist u hu

private theorem stage1_space_aux {h h3 sp1 spRest spGC sp2 hn spLvl : ℕ}
    (hh3 : h3 ≤ h + sp1 + spRest + 4 + spGC)
    (hall : hn + 11 + sp1 + spRest + 4 + spGC + sp2 ≤ spLvl) :
    h3 + sp2 ≤ h + (spLvl - (hn + 11)) := by omega

/-! ## Part 1: `kSSSPStage1` -/

/-- Logical input of `kSSSPStage1`. -/
structure Stage1Input where
  H : Graph
  s : ℕ
  k : ℕ
  N : ℕ
  M : ℕ

/-- Stage 1 of a recursive `kSSSP` level: computes `H.posPart`, calls the path cover `fPC`,
restores signed weights to build `G'`, builds `G^C`, and records `[n', m', o', b', wt', pi, rep,
mC, oC, bC, wtC]` in `st1Hdr[0..10]`. -/
wram_def kSSSPStage1 (posPartP fPC restoreP buildGCP : ℕ)
    (o, b, wt, n, m, k, lam, st1Hdr, h) {
  ign := posPartP(wt, h, m)
  d := k / (lam + lam)
  h1 := fPC(o, b, h, n, m, d, lam, h + m)
  n' := mem[h + m]
  m' := mem[h + m + 1]
  o' := mem[h + m + 2]
  b' := mem[h + m + 3]
  pi := mem[h + m + 5]
  rep := mem[h + m + 6]
  h2 := restoreP(o, b, wt, o', b', pi, n, n', m', h1)
  h3 := buildGCP(o', b', h1, n', m', h2, h2 + 4)
  mC := mem[h2]
  oC := mem[h2 + 1]
  bC := mem[h2 + 2]
  wtC := mem[h2 + 3]
  mem[st1Hdr] := n'
  mem[st1Hdr + 1] := m'
  mem[st1Hdr + 2] := o'
  mem[st1Hdr + 3] := b'
  mem[st1Hdr + 4] := h1
  mem[st1Hdr + 5] := pi
  mem[st1Hdr + 6] := rep
  mem[st1Hdr + 7] := mC
  mem[st1Hdr + 8] := oC
  mem[st1Hdr + 9] := bC
  mem[st1Hdr + 10] := wtC
  return h3
}

/-- Specification of `kSSSPStage1`. Owns `Assn.free h spAvail` (no credits) and preserves the exact
unused free tail `Assn.free v (h + spAvail - v)`, guaranteeing enough space remains for `stage2Space`
at the end of the level. -/
def kSSSPStage1Spec (w : ℕ) (c : ℝ) (lamC S_pc E_pc : ℕ) : Spec Stage1Input where
  pre inp args :=
    let lam := lamC * lg inp.N ^ 6
    let spAvail := levelSpace S_pc E_pc inp.N - (inp.H.n + 11)
    ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (st1Hdr : ℕ) (h : ℕ),
      ⌜args = [o, b, wt, inp.H.n, inp.H.m, inp.k, lam, st1Hdr, h] ∧
        LevelInv lamC inp.N inp.M w inp.H inp.s inp.k ∧
        2 * lam ≤ inp.k ∧
        st1Hdr + 11 < 2 ^ w ∧
        h + spAvail < 2 ^ w⌝ *
        wadj o b wt inp.H * Assn.list st1Hdr (List.replicate 11 0) *
        Assn.free h spAvail
  post inp args v :=
    let lam := lamC * lg inp.N ^ 6
    let spAvail := levelSpace S_pc E_pc inp.N - (inp.H.n + 11)
    ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (st1Hdr : ℕ) (h : ℕ)
      (G'₀ : Graph) (πs : List ℕ) (reps : List ℕ) (comp : List ℕ)
      (o' : ℕ) (b' : ℕ) (wt' : ℕ) (pi : ℕ) (rep : ℕ) (oC : ℕ) (bC : ℕ) (wtC : ℕ),
      let π := fun u' => πs.getD u' 0
      let repf := fun u => reps.getD u 0
      let G' := restoreWeights inp.H G'₀ π
      let GC := sccGraph G' fun u => comp.getD u 0
      let G'' := layeredGraph inp.H G' π repf inp.s (2 * lam)
      ⌜args = [o, b, wt, inp.H.n, inp.H.m, inp.k, lam, st1Hdr, h] ∧
        h ≤ v ∧ v + stage2Space G'.n G''.n G''.m (2 * lam) ≤ h + spAvail ∧
        πs.length = G'₀.n ∧ reps.length = inp.H.n ∧
        IsPathCoverOutput c inp.H.posPart G'₀ π repf (inp.k / (2 * lam)) lam ∧
        IsTopoSCC G' comp⌝ *
        wadj o b wt inp.H *
        Assn.list st1Hdr [G'.n, G'.m, o', b', wt', pi, rep, GC.m, oC, bC, wtC] *
        wadj o' b' wt' G' * Assn.list pi πs * Assn.list rep reps *
        wadj oC bC wtC GC * Assn.gc *
        Assn.free v (h + spAvail - v)

theorem kSSSPStage1_meets {w : ℕ} {p : Program} {f posPartP fPC restoreP buildGCP : ℕ}
    {c : ℝ} {lamC S_pc E_pc K_PC : ℕ} {spacePC : ℕ → ℕ → ℕ → ℕ}
    (hP : KSSSPParams c lamC S_pc E_pc spacePC)
    (hp : p.procs[f]? = some (kSSSPStage1 posPartP fPC restoreP buildGCP))
    (hpos : Meets w p posPartP ((graphPosPartNatSpec w).withCost fun G _ => 40 * G.m + 15))
    (hpcM : Meets w p fPC ((pathCoverSpec w c spacePC).withCost fun x _ =>
      K_PC * pathCoverCost x.1 x.2.2.1))
    (hrest : Meets w p restoreP ((buildRestoreWeightsSpec w).withCost fun x _ =>
      300 * (x.1.n + x.1.m + x.2.1.n + x.2.1.m + 1)))
    (hgc : Meets w p buildGCP ((buildGCSpec w).withCost fun x _ =>
      buildGCConst * (x.1.n + x.1.m + 1))) :
    Meets w p f ((kSSSPStage1Spec w c lamC S_pc E_pc).withCost fun inp _ =>
      levelCostConst K_PC 0 0 lamC * (inp.N + inp.M + 1) * lg inp.N ^ 7) := by
  sep_enter inp with hI hrec hhdrFit hspFit
  set H := inp.H
  set s := inp.s
  set k := inp.k
  set N := inp.N
  set M := inp.M
  set lam := lamC * lg N ^ 6
  set spAvail := levelSpace S_pc E_pc N - (H.n + 11)
  obtain ⟨hN_big, hHn2, hd1, hlam1, hpc1, hpc2, hwfPC⟩ := hI.rec_preconds hP hrec
  have h2w : 2 < 2 ^ w := two_lt_two_pow_of_wordFits hI.wordFits_top
  have hHval : H.IsValid := hI.valid
  have hEvH : EdgesValid H := hI.valid.1
  have hposVal : H.posPart.IsValid := hI.valid.posPart
  have hposNN : H.posPart.IsNonneg := by
    intro e he; simp only [Graph.posPart, List.mem_map] at he
    obtain ⟨e', _, rfl⟩ := he; exact le_max_left 0 e'.2.2
  have h2lam_lt : 2 * lam < 2 ^ w := two_mul_lam_lt_two_pow hP hI.wordFits_top
  have hpn : H.posPart.n = H.n := rfl
  have hpm : H.posPart.m = H.m := by simp [Graph.posPart, Graph.m]
  -- Space bound for `H.n + 11 + H.m + spacePC H.n H.m lam ≤ levelSpace`
  have hHn_cube := (hI.hn_hm_le_cube hP).1
  have hHm_cube := (hI.hn_hm_le_cube hP).2.1
  have hE4 : 4 ≤ kssspSpaceExp E_pc := le_max_left _ _
  have hEpc : 4 * E_pc ≤ kssspSpaceExp E_pc := le_trans (le_max_left _ _) (le_max_right _ _)
  have hpow4 : (N + 2) ^ 4 ≤ (N + 2) ^ kssspSpaceExp E_pc := Nat.pow_le_pow_right (by omega) hE4
  have hpow34 : (N + 2) ^ 3 ≤ (N + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
  have hspPC_le : spacePC H.n H.m lam ≤ S_pc * (N + 2) ^ kssspSpaceExp E_pc := by
    have hlam_cube : lam ≤ (N + 2) ^ 3 := by
      have h1 : lam ≤ N := by have := hI.k_le_N; omega
      have h2 : N + 2 ≤ (N + 2) ^ 3 := le_self_pow₀ (by omega) (by omega)
      omega
    have harg : H.n + H.m + lam + 2 ≤ (N + 2) ^ 4 := by
      calc H.n + H.m + lam + 2 ≤ 3 * (N + 2) ^ 3 := by omega
        _ ≤ (N + 2) * (N + 2) ^ 3 := Nat.mul_le_mul_right _ (by omega)
        _ = (N + 2) ^ 4 := by ring
    calc spacePC H.n H.m lam
        ≤ S_pc * (H.n + H.m + lam + 2) ^ E_pc := hP.hspacePC H.n H.m lam
      _ ≤ S_pc * ((N + 2) ^ 4) ^ E_pc := Nat.mul_le_mul_left S_pc (Nat.pow_le_pow_left harg E_pc)
      _ = S_pc * (N + 2) ^ (4 * E_pc) := by rw [← Nat.pow_mul]
      _ ≤ S_pc * (N + 2) ^ kssspSpaceExp E_pc :=
            Nat.mul_le_mul_left S_pc (Nat.pow_le_pow_right (by omega) hEpc)
  have hm_pc_le : H.m + spacePC H.n H.m lam ≤ spAvail := by
    have h1 : 1 ≤ (N + 2) ^ 4 := Nat.one_le_pow 4 _ (by omega)
    have htot : (S_pc + 1000) * (N + 2) ^ kssspSpaceExp E_pc =
        S_pc * (N + 2) ^ kssspSpaceExp E_pc + 1000 * (N + 2) ^ kssspSpaceExp E_pc :=
      Nat.add_mul ..
    dsimp only [spAvail]; unfold levelSpace; rw [htot]; omega
  -- Split `H.m` cells from `Assn.free` for `wtPos := h`, then `spacePC` for `fPC`, then remainder
  have hsp_m : spAvail = H.m + (spacePC H.n H.m lam + (spAvail - (H.m + spacePC H.n H.m lam))) := by
    omega
  sep_apply (congrArg (Assn.free h) hsp_m)
  sep_apply Assn.free_add h H.m (spacePC H.n H.m lam + (spAvail - (H.m + spacePC H.n H.m lam)))
  sep_apply Assn.free_add' (h + H.m) (spacePC H.n H.m lam) (spAvail - (H.m + spacePC H.n H.m lam))
  -- Step 1: `posPartP(wt, h, m)`
  have hwadjH : wadj o b wt H = Assn.adj o b H.n (outAdj H) * Assn.list wt (wTargets H) := rfl
  sep_apply hwadjH
  sep_step from H
  -- Combine `Assn.adj o b H.n (outAdj H) * Assn.list h (wTargetsNat H.posPart)` into `wadjNat`
  have hwadjPos : Assn.adj o b H.n (outAdj H) * Assn.list h (wTargetsNat H.posPart) =
      wadjNat o b h H.posPart := by
    unfold wadjNat; rw [outAdj_posPart]; rfl
  sep_apply hwadjPos
  -- Step 2: `d := k / (lam + lam)` and `h1 := fPC(o, b, h, n, m, d, lam, h + m)`
  have hlam2 : lam + lam = 2 * lam := by omega
  sep_step
  have hpc_fit : h + H.m + spacePC H.posPart.n H.posPart.m lam < 2 ^ w := by
    rw [hpn, hpm]; omega
  have hfree_pc : Assn.free (h + H.m) (spacePC H.n H.m lam) =
      Assn.free (h + H.m) (spacePC H.posPart.n H.posPart.m lam) *
        Assn.tank (h + H.m + spacePC H.posPart.n H.posPart.m lam) 0 := by
    rw [hpn, hpm]; exact free_eq_free_mul_tank_zero _ _
  sep_apply hfree_pc
  sep_step from (H.posPart, k / (2 * lam), lam, 0)
    with _ _ _ hπlen hreplen hpcOut
  -- Restore `wadj o b wt H` from `wadjNat o b h H.posPart`
  sep_apply hwadjPos.symm
  sep_apply hwadjH.symm
  -- Read the 7-word path-cover header at `h + H.m`
  have hh_m_lt : h + H.m + 6 < 2 ^ w := by
    have h1 : 1 ≤ (N + 2) ^ 4 := Nat.one_le_pow 4 _ (by omega)
    have htot : (S_pc + 1000) * (N + 2) ^ kssspSpaceExp E_pc =
        S_pc * (N + 2) ^ kssspSpaceExp E_pc + 1000 * (N + 2) ^ kssspSpaceExp E_pc :=
      Nat.add_mul ..
    dsimp only [spAvail] at hspFit
    unfold levelSpace at hspFit
    rw [htot] at hspFit
    omega
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hn' hm' ho'_1 hb'_1 hpi hrep
  subst hn' ho'_1 hb'_1 hpi hrep
  -- Now we have `G'`, `π`, `repf`, `G'rest`, `G''`, and full space bound from `recStep_space`!
  set π : ℕ → ℕ := fun u' => πs.getD u' 0
  set repf : ℕ → ℕ := fun u => reps.getD u 0
  set G'rest := restoreWeights H G' π
  set G'' := layeredGraph H G'rest π repf s (2 * lam)
  have hG'rest_n : G'rest.n = G'.n := restoreWeights_n H G' π
  have hG'rest_m : G'rest.m = G'.m := restoreWeights_m H G' π
  have hsp_all := recStep_space hP hI hrec hpcOut
  change H.n + 11 + H.m + spacePC H.n H.m lam + restoreSpace H.n G'rest.m + 4 +
      buildGCSpace G'rest.n G'rest.m + 4 + layeredSpace G'rest.n G''.m (2 * lam) +
      G''.n + G''.m + lemma54Space G''.n G''.m ≤ levelSpace S_pc E_pc N at hsp_all
  rw [hG'rest_n, hG'rest_m] at hsp_all
  -- Split free slice at `h + H.m + spacePC H.n H.m lam` for `restoreP` + `hdrGC (4)` + `buildGCP` + rest
  have hG'val : G'.IsValid := hpcOut.1
  have hproj : H.posPart.IsProjection G' (fun x => πs.getD x 0) := hpcOut.2.1.1.1
  set h1v := h + H.m + spacePC H.n H.m lam
  have hh1_pos : h + H.m + spacePC H.posPart.n H.posPart.m lam = h1v := by rw [hpn, hpm]
  set remAfterGC := spAvail - (H.m + spacePC H.n H.m lam + restoreSpace H.n G'.m + 4 + buildGCSpace G'.n G'.m)
  have hsp_split2 : spAvail - (H.m + spacePC H.n H.m lam) =
      restoreSpace H.n G'.m + (4 + (buildGCSpace G'.n G'.m + remAfterGC)) := by
    dsimp only [spAvail, remAfterGC]; omega
  sep_apply (congrArg (Assn.free h1v) hsp_split2)
  sep_apply Assn.free_add' h1v (restoreSpace H.n G'.m) (4 + (buildGCSpace G'.n G'.m + remAfterGC))
  -- Unfold `wadjNat o'_1 b'_1 wt' G'` to extract `Assn.adj o'_1 b'_1 G'.n (outAdj G')`
  have hwadjG' : wadjNat o'_1 b'_1 wt' G' =
      Assn.adj o'_1 b'_1 G'.n (outAdj G') * Assn.list wt' (wTargetsNat G') := rfl
  sep_apply hwadjG'
  -- Step 3: `h2 := restoreP(o, b, wt, o', b', pi, n, n', m', h1)`
  have hrest_fit : h1v + restoreSpace H.n G'.m < 2 ^ w := by
    dsimp only [h1v, spAvail] at *; omega
  have hh1_eq : h1 = h1v := by rw [hh1, hh1_pos]
  rw [hh1_eq]
  sep_step from (H, G', πs)
  subst hh2
  -- Reserve 4 words at `h2 := h1v + restoreSpace H.n G'.m` for `hdrGC`
  set h2 := h1v + restoreSpace H.n G'.m
  sep_apply Assn.free_add h2 4 (buildGCSpace G'.n G'.m + remAfterGC)
  sep_apply Assn.free_add' (h2 + 4) (buildGCSpace G'.n G'.m) remAfterGC
  -- Step 4: `h3 := buildGCP(o', b', h1, n', m', h2, h2 + 4)`
  have hG'rest_val : G'rest.IsValid := restoreWeights_isValid hpcOut.1
  have hEvG'rest : EdgesValid G'rest := hG'rest_val.1
  have hgc_fit : h2 + 4 + buildGCSpace G'rest.n G'rest.m < 2 ^ w := by
    rw [hG'rest_n, hG'rest_m]; dsimp only [h2, h1v, spAvail] at *; omega
  have hfree_gc : Assn.free (h2 + 4) (buildGCSpace G'.n G'.m) =
      Assn.free (h2 + 4) (buildGCSpace G'rest.n G'rest.m) := by
    rw [hG'rest_n, hG'rest_m]
  sep_apply hfree_gc
  sep_step from (G'rest, List.replicate 4 0) with _ _ hh3_lo hh3_hi htopo
  -- Read `[mC, oC, bC, wtC]` from `h2[0..3]` and write all 11 entries to `st1Hdr[0..10]`
  have hh2_lt : h2 + 3 < 2 ^ w := by dsimp only [h2, h1v, spAvail] at *; omega
  sep_step
  sep_step
  sep_step
  sep_step
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hmC hoC_1 hbC_1 hwtC_1
  rw [hmC, hoC_1, hbC_1, hwtC_1]
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  have hset11 :
      ((((((((((((List.replicate 11 0).set 0 G'.n).set 1 m').set 2 o'_1).set 3 b'_1).set
        4 h1v).set 5 pi).set 6 rep).set 7 (sccGraph G'rest fun u => comp.getD u 0).m).set
        8 oC).set 9 bC).set 10 wtC) =
      [G'rest.n, G'rest.m, o'_1, b'_1, h1v, pi, rep,
        (sccGraph G'rest fun u => comp.getD u 0).m, oC, bC, wtC] := by
    rw [hm', ← hG'rest_n, ← hG'rest_m]; rfl
  sep_apply (congrArg (Assn.list st1Hdr) hset11)
  -- Free-slice cleanup: combine `(h2 + 4 + buildGCSpace - h3)` with `remAfterGC` to get `h + spAvail - h3`
  have hfree_fin :
      Assn.free h3 (h2 + 4 + buildGCSpace G'rest.n G'rest.m - h3) *
        Assn.free (h2 + 4 + buildGCSpace G'.n G'.m) remAfterGC =
      Assn.free h3 (h + spAvail - h3) := by
    have ha : h3 + (h2 + 4 + buildGCSpace G'rest.n G'rest.m - h3) = h2 + 4 + buildGCSpace G'.n G'.m := by
      rw [hG'rest_n, hG'rest_m] at *; omega
    rw [← ha, ← Assn.free_add']
    congr 1
    rw [hG'rest_n, hG'rest_m] at *
    dsimp only [h2, h1v, remAfterGC, spAvail] at *
    omega
  sep_apply hfree_fin
  sep_run
  · -- Credit bound from `recStep_cost`
    have hcost := recStep_cost (K_PC := K_PC) (K_54 := 0) (K_55 := 0) (φ := fun _ => 0)
      hP hI hrec hpcOut
    change (40 * H.m + 15) + K_PC * pathCoverCost H.posPart lam +
        300 * (H.n + H.m + G'rest.n + G'rest.m + 1) + buildGCConst * (G'rest.n + G'rest.m + 1) +
        400 * (G''.n + G''.m + 2 * lam + 1) + ((60 * G'rest.n + 90) * (2 * lam) + 30) +
        (135 * G''.m + 60 * G''.n + 30) + 0 * nonnegSSSPCost (G''.adjust fun _ => 0) +
        ((160 * G'rest.n + 60) * (2 * lam) + 30) + 1000 ≤
        levelCostConst K_PC 0 0 lamC * (N + M + 1) * lg N ^ 7 at hcost
    rw [hG'rest_n, hG'rest_m] at hcost
    have hnat := stage1_credit_aux hcost
    have hz : ((40 * H.m + 15 + K_PC * pathCoverCost H.posPart lam +
        300 * (H.n + H.m + G'.n + G'.m + 1) + buildGCConst * (G'.n + G'.m + 1) + 250 : ℕ) : ℤ) ≤
        ((levelCostConst K_PC 0 0 lamC * (N + M + 1) * lg N ^ 7 : ℕ) : ℤ) :=
      Int.ofNat_le.mpr hnat
    rw [hG'rest_n, hG'rest_m]
    push_cast at hz ⊢
    linarith
  · have hgoal_eq : h3 + stage2Space G'rest.n G''.n G''.m (2 * lam) ≤ h + spAvail := by
      unfold stage2Space
      rw [hG'rest_n]
      rw [hG'rest_n, hG'rest_m] at hh3_hi
      have hh3' : h3 ≤ h + (H.m + spacePC H.n H.m lam) + restoreSpace H.n G'.m + 4 +
          buildGCSpace G'.n G'.m := by
        dsimp only [h2, h1v] at hh3_hi
        simpa only [Nat.add_assoc] using hh3_hi
      have hall' : H.n + 11 + (H.m + spacePC H.n H.m lam) + restoreSpace H.n G'.m + 4 +
          buildGCSpace G'.n G'.m +
          (4 + layeredSpace G'.n G''.m (2 * lam) + G''.n + G''.m + lemma54Space G''.n G''.m) ≤
          levelSpace S_pc E_pc N := by
        simpa only [Nat.add_assoc] using hsp_all
      exact stage1_space_aux hh3' hall'
    exact hgoal_eq
  · rw [hreplen, hpn]

/-! ## Part 2: `kSSSPStage2` -/

/-- Logical input of `kSSSPStage2`. -/
structure Stage2Input where
  H : Graph
  G'₀ : Graph
  πs : List ℕ
  reps : List ℕ
  comp : List ℕ
  ds' : List ℕ
  s : ℕ
  k : ℕ
  N : ℕ
  M : ℕ

/-- First half of Stage 2: builds `G''`, computes `φ` at `h1`, and adjusts `G''` to `G''_φ` with
weights at `h1 + G''.n`. Returns `h1 = h + 4 + layeredSpace G'.n G''.m x`. -/
wram_def kSSSPStage2a (buildLayP buildPhiP adjP : ℕ)
    (o, b, wt, s, x, ds', st1Hdr, h) {
  n' := mem[st1Hdr]
  m' := mem[st1Hdr + 1]
  o' := mem[st1Hdr + 2]
  b' := mem[st1Hdr + 3]
  wt' := mem[st1Hdr + 4]
  pi := mem[st1Hdr + 5]
  rep := mem[st1Hdr + 6]
  h1 := buildLayP(o, b, wt, o', b', wt', pi, rep, n', m', s, x, h, h + 4)
  m'' := mem[h]
  o'' := mem[h + 1]
  b'' := mem[h + 2]
  wt'' := mem[h + 3]
  n'' := x * n' + 1
  ign := buildPhiP(ds', n', x, h1)
  ign := adjP(o'', b'', wt'', h1, h1 + n'', n'')
  return h1
}

def kSSSPStage2aSpec (w : ℕ) (c : ℝ) (lamC : ℕ) : Spec Stage2Input where
  pre inp args :=
    let lam := lamC * lg inp.N ^ 6
    let x := 2 * lam
    let π := fun u' => inp.πs.getD u' 0
    let repf := fun u => inp.reps.getD u 0
    let G' := restoreWeights inp.H inp.G'₀ π
    let GC := sccGraph G' fun u => inp.comp.getD u 0
    let G'' := layeredGraph inp.H G' π repf inp.s x
    ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (ds'Ptr : ℕ) (st1Hdr : ℕ) (h : ℕ)
      (o' : ℕ) (b' : ℕ) (wt' : ℕ) (pi : ℕ) (rep : ℕ) (mC : ℕ) (oC : ℕ) (bC : ℕ) (wtC : ℕ),
      ⌜args = [o, b, wt, inp.s, x, ds'Ptr, st1Hdr, h] ∧
        LevelInv lamC inp.N inp.M w inp.H inp.s inp.k ∧
        x ≤ inp.k ∧
        inp.πs.length = inp.G'₀.n ∧ inp.reps.length = inp.H.n ∧
        IsPathCoverOutput c inp.H.posPart inp.G'₀ π repf (inp.k / x) lam ∧
        IsTopoSCC G' inp.comp ∧
        inp.ds'.length = GC.n ∧
        st1Hdr + 11 < 2 ^ w ∧
        h + stage2Space G'.n G''.n G''.m x < 2 ^ w⌝ *
        wadj o b wt inp.H *
        Assn.list ds'Ptr inp.ds' *
        Assn.list st1Hdr [G'.n, G'.m, o', b', wt', pi, rep, mC, oC, bC, wtC] *
        wadj o' b' wt' G' * Assn.list pi inp.πs * Assn.list rep inp.reps *
        Assn.free h (stage2Space G'.n G''.n G''.m x)
  post inp args v :=
    let lam := lamC * lg inp.N ^ 6
    let x := 2 * lam
    let π := fun u' => inp.πs.getD u' 0
    let repf := fun u => inp.reps.getD u 0
    let G' := restoreWeights inp.H inp.G'₀ π
    let G'' := layeredGraph inp.H G' π repf inp.s x
    let φ := clampedLayeredPotential G' x inp.ds'
    ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (ds'Ptr : ℕ) (st1Hdr : ℕ) (h : ℕ)
      (o' : ℕ) (b' : ℕ) (wt' : ℕ) (pi : ℕ) (rep : ℕ) (mC : ℕ) (oC : ℕ) (bC : ℕ) (wtC : ℕ),
      let o'' := h + 4
      let b'' := h + 4 + x * G'.n + 2
      let wt'' := h + 4 + x * G'.n + 2 + G''.m
      ⌜args = [o, b, wt, inp.s, x, ds'Ptr, st1Hdr, h] ∧
        v = h + 4 + layeredSpace G'.n G''.m x⌝ *
        wadj o b wt inp.H *
        Assn.list st1Hdr [G'.n, G'.m, o', b', wt', pi, rep, mC, oC, bC, wtC] *
        Assn.list pi inp.πs *
        Assn.list h [G''.m, o'', b'', wt''] *
        wadj o'' b'' (v + G''.n) (G''.adjust φ) *
        Assn.list v (encPhi G''.n φ) *
        Assn.gc *
        Assn.free (v + G''.n + G''.m) (lemma54Space G''.n G''.m)

theorem kSSSPStage2a_meets {w : ℕ} {p : Program} {f buildLayP buildPhiP adjP : ℕ}
    {c : ℝ} {lamC S_pc E_pc : ℕ} {spacePC : ℕ → ℕ → ℕ → ℕ}
    (hP : KSSSPParams c lamC S_pc E_pc spacePC)
    (hp : p.procs[f]? = some (kSSSPStage2a buildLayP buildPhiP adjP))
    (hlay : Meets w p buildLayP ((buildLayeredGraphSpec w).withCost fun x _ =>
      let π := fun u' => x.2.2.1.getD u' 0
      let repf := fun u => x.2.2.2.1.getD u 0
      let G'' := layeredGraph x.1 x.2.1 π repf x.2.2.2.2.1 x.2.2.2.2.2.1
      400 * (G''.n + G''.m + x.2.2.2.2.2.1 + 1)))
    (hphi : Meets w p buildPhiP ((buildLayeredPhiSpec w).withCost fun x _ =>
      (60 * x.1.n + 90) * x.2.2 + 30))
    (hadj : Meets w p adjP ((graphAdjustSpec w).withCost fun x _ =>
      135 * x.1.m + 60 * x.1.n + 30)) :
    Meets w p f ((kSSSPStage2aSpec w c lamC).withCost fun inp _ =>
      let lam := lamC * lg inp.N ^ 6
      let x := 2 * lam
      let π := fun u' => inp.πs.getD u' 0
      let repf := fun u => inp.reps.getD u 0
      let G' := restoreWeights inp.H inp.G'₀ π
      let G'' := layeredGraph inp.H G' π repf inp.s x
      400 * (G''.n + G''.m + x + 1) + ((60 * G'.n + 90) * x + 30) +
        (135 * G''.m + 60 * G''.n + 30) + 120) := by
  sep_enter inp with hI hrec hπlen hreplen hpcOut htopo hds'Len hhdrFit hspFit
  set H := inp.H
  set G'₀ := inp.G'₀
  set πs := inp.πs
  set reps := inp.reps
  set comp := inp.comp
  set ds' := inp.ds'
  set s := inp.s
  set k := inp.k
  set N := inp.N
  set M := inp.M
  set lam := lamC * lg N ^ 6
  set x := 2 * lam
  set π : ℕ → ℕ := fun u' => πs.getD u' 0
  set repf : ℕ → ℕ := fun u => reps.getD u 0
  set G' := restoreWeights H G'₀ π
  set G'' := layeredGraph H G' π repf s x
  set φ := clampedLayeredPotential G' x ds'
  have hG'_n : G'.n = G'₀.n := restoreWeights_n H G'₀ π
  have hG'_val : G'.IsValid := restoreWeights_isValid hpcOut.1
  have hG''_n_raw : G''.n = x * G'.n + 1 := rfl
  have hG''_val_raw : G''.IsValid := layeredGraph_isValid hI.valid hG'_val hpcOut.2.1.2.1
  obtain ⟨_, _, _, hlam1, _, _, _⟩ := hI.rec_preconds hP hrec
  have hφ_le : ∀ v, (φ v).natAbs ≤ G'₀.n := fun v => by
    rw [← hG'_n]; exact clampedLayeredPotential_natAbs_le G' x ds' v
  obtain ⟨_, hlim_lt, _, hadjFits_raw, _⟩ := recStep_layered_fits hP hI hrec hpcOut hφ_le
  have h2w : 2 < 2 ^ w := two_lt_two_pow_of_wordFits hI.wordFits_top
  have hx_lt : x < 2 ^ w := two_mul_lam_lt_two_pow hP hI.wordFits_top
  have hHn_cube := (hI.hn_hm_le_cube hP).1
  have hHm_cube := (hI.hn_hm_le_cube hP).2.1
  have hs_lt : s < 2 ^ w := by
    have := hI.preRestr.2.1
    have := pow_le_wordFits (e := 3) (by omega) hI.wordFits_top
    omega
  have hHm_lt : H.m < 2 ^ w := by
    have := pow_le_wordFits (e := 3) (by omega) hI.wordFits_top
    omega
  obtain ⟨G2, hG2_eq⟩ : ∃ G2 : Graph, G2 = G'' := ⟨G'', rfl⟩
  obtain ⟨φ2, hφ2_eq⟩ : ∃ φ2 : ℕ → ℤ, φ2 = φ := ⟨φ, rfl⟩
  have hG2_n : G2.n = x * G'.n + 1 := by rw [hG2_eq]; exact hG''_n_raw
  have hG2_val : G2.IsValid := by rw [hG2_eq]; exact hG''_val_raw
  have hadjFits : AdjustFits w G2 φ2 := by rw [hG2_eq, hφ2_eq]; exact hadjFits_raw
  have hspFit2 : h + stage2Space G'.n G2.n G2.m x < 2 ^ w := by rw [hG2_eq]; exact hspFit
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hn' hm' ho'_1 hb'_1 hwt'_1 hpi_1 hrep_1
  rw [hn', hm', ho'_1, hb'_1, hwt'_1, hpi_1, hrep_1]
  have hsp_split : stage2Space G'.n G''.n G''.m x =
      4 + (layeredSpace G'.n G2.m x + (G2.n + (G2.m + lemma54Space G2.n G2.m))) := by
    rw [← hG2_eq]; unfold stage2Space; omega
  sep_apply (congrArg (Assn.free h) hsp_split)
  sep_apply Assn.free_add h 4
    (layeredSpace G'.n G2.m x + (G2.n + (G2.m + lemma54Space G2.n G2.m)))
  sep_apply Assn.free_add' (h + 4) (layeredSpace G'.n G2.m x)
    (G2.n + (G2.m + lemma54Space G2.n G2.m))
  have hEvH : EdgesValid H := hI.valid.1
  have hEvG' : EdgesValid G' := hG'_val.1
  have hEvG2 : EdgesValid G2 := hG2_val.1
  have hπ_lt : ∀ u' < G'.n, π u' < H.n := by
    intro u' hu'; rw [hG'_n] at hu'; exact hpcOut.2.1.1.1.1 u' hu'
  have hrep_lt : ∀ v < H.n, repf v < G'.n := by
    intro v hv; rw [hG'_n]; exact (hpcOut.2.1.2.1 v hv).1
  have hlay_fit : h + 4 + layeredSpace G'.n
      (layeredGraph H G' (fun u' => πs.getD u' 0) (fun u => reps.getD u 0) s x).m x < 2 ^ w := by
    change h + 4 + layeredSpace G'.n G''.m x < 2 ^ w
    rw [← hG2_eq]; unfold stage2Space at hspFit2; omega
  have hfree_lay : Assn.free (h + 4) (layeredSpace G'.n G2.m x) =
      Assn.free (h + 4) (layeredSpace G'.n
        (layeredGraph H G' (fun u' => πs.getD u' 0) (fun u => reps.getD u 0) s x).m x) := by
    change Assn.free (h + 4) (layeredSpace G'.n G2.m x) =
      Assn.free (h + 4) (layeredSpace G'.n G''.m x)
    rw [hG2_eq]
  sep_apply hfree_lay
  sep_step from (H, G', πs, reps, s, x, List.replicate 4 0)
  have hG2_symm : layeredGraph H G' (fun u' => πs.getD u' 0) (fun u => reps.getD u 0) s x = G2 :=
    hG2_eq.symm
  have hh1_G2 : h1 = h + 4 + layeredSpace G'.n G2.m x := by rw [hh1, hG2_symm]
  have hhdr_G2 : Assn.list h
      [(layeredGraph H G' (fun u' => πs.getD u' 0) (fun u => reps.getD u 0) s x).m,
        h + 4, h + 4 + x * G'.n + 2,
        h + 4 + x * G'.n + 2 +
          (layeredGraph H G' (fun u' => πs.getD u' 0) (fun u => reps.getD u 0) s x).m] =
      Assn.list h [G2.m, h + 4, h + 4 + x * G'.n + 2, h + 4 + x * G'.n + 2 + G2.m] := by
    rw [hG2_symm]
  have hwadj_G2 : wadj (h + 4) (h + 4 + x * G'.n + 2)
      (h + 4 + x * G'.n + 2 +
        (layeredGraph H G' (fun u' => πs.getD u' 0) (fun u => reps.getD u 0) s x).m)
      (layeredGraph H G' (fun u' => πs.getD u' 0) (fun u => reps.getD u 0) s x) =
      wadj (h + 4) (h + 4 + x * G'.n + 2) (h + 4 + x * G'.n + 2 + G2.m) G2 := by
    rw [hG2_symm]
  have hfree_G2 : Assn.free (h + 4 + layeredSpace G'.n G2.m x)
      (G2.n + (G2.m + lemma54Space G2.n G2.m)) =
      Assn.free h1 (G2.n + (G2.m + lemma54Space G2.n G2.m)) := by
    rw [← hh1_G2]
  sep_apply hhdr_G2
  sep_apply hwadj_G2
  sep_apply hfree_G2
  have hh_lt : h + 3 < 2 ^ w := by unfold stage2Space at hspFit2; omega
  sep_step
  sep_step
  sep_step
  sep_step
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hm'' ho'' hb'' hwt''
  rw [ho'', hb'', hwt'']
  have hxn'_lt : x * G'.n + 1 < 2 ^ w := by
    rw [← hG2_n]; unfold stage2Space at hspFit2; omega
  sep_step
  have hn''_G2 : n'' = G2.n := by rw [hn'', hG2_n]
  rw [hn''_G2]
  sep_apply Assn.free_add h1 G2.n (G2.m + lemma54Space G2.n G2.m)
  sep_apply Assn.free_add (h1 + G2.n) G2.m (lemma54Space G2.n G2.m)
  have hds'Ge : G'.n ≤ ds'.length := by
    have : (sccGraph G' fun u => comp.getD u 0).n = G'.n + 1 := rfl
    omega
  have hphi_fit : h1 + (x * G'.n + 1) < 2 ^ w := by
    rw [hh1_G2, ← hG2_n]; unfold stage2Space at hspFit2; omega
  have hphi_rep : Assn.list h1 (List.replicate G2.n 0) =
      Assn.list h1 (List.replicate (x * G'.n + 1) 0) := by rw [hG2_n]
  sep_apply hphi_rep
  sep_step from (G', ds', x)
  have hphi_to_G2 : Assn.list h1 (encPhi (x * G'.n + 1) (clampedLayeredPotential G' x ds')) =
      Assn.list h1 (encPhi G2.n φ2) := by
    rw [← hG2_n]; exact congrArg (Assn.list h1) (congrArg (encPhi G2.n) hφ2_eq.symm)
  sep_apply hphi_to_G2
  sep_step from (G2, φ2)
  have hwadjG2 : wadj (h + 4) (h + 4 + x * G'.n + 2) (h + 4 + x * G'.n + 2 + G2.m) G2 =
      Assn.adj (h + 4) (h + 4 + x * G'.n + 2) G2.n (outAdj G2) *
      Assn.list (h + 4 + x * G'.n + 2 + G2.m) (wTargets G2) := rfl
  sep_apply hwadjG2
  have hwadjAdj : Assn.adj (h + 4) (h + 4 + x * G'.n + 2) G2.n (outAdj G2) *
      Assn.list (h1 + G2.n) (wTargets (G2.adjust φ2)) =
      wadj (h + 4) (h + 4 + x * G'.n + 2) (h1 + G2.n) (G2.adjust φ2) := by
    unfold wadj; rw [outAdj_adjust]; rfl
  sep_apply hwadjAdj
  -- Restore `G''` and `φ` in the 4 postcondition atoms
  sep_apply (congrArg (fun g => Assn.list h [g.m, h + 4, h + 4 + x * G'.n + 2,
      h + 4 + x * G'.n + 2 + g.m]) hG2_eq)
  have hwadj_back : wadj (h + 4) (h + 4 + x * G'.n + 2) (h1 + G2.n) (G2.adjust φ2) =
      wadj (h + 4) (h + 4 + x * G'.n + 2) (h1 + G''.n) (G''.adjust φ) := by
    rw [hG2_eq, hφ2_eq]
  have hphi_back : Assn.list h1 (encPhi G2.n φ2) = Assn.list h1 (encPhi G''.n φ) := by
    rw [hG2_eq, hφ2_eq]
  have hfree_back : Assn.free (h1 + G2.n + G2.m) (lemma54Space G2.n G2.m) =
      Assn.free (h1 + G''.n + G''.m) (lemma54Space G''.n G''.m) := by
    rw [hG2_eq]
  sep_apply hwadj_back
  sep_apply hphi_back
  sep_apply hfree_back
  sep_run
  have hlay_n : (layeredGraph H G' (fun u' => πs.getD u' 0) (fun u => reps.getD u 0) s x).n = G2.n := by
    rw [hG2_symm]
  have hlay_m : (layeredGraph H G' (fun u' => πs.getD u' 0) (fun u => reps.getD u 0) s x).m = G2.m := by
    rw [hG2_symm]
  rw [hlay_n, hlay_m]
  have hz : ((400 * (G2.n + G2.m + x + 1) + ((60 * G'.n + 90) * x + 30) +
      (135 * G2.m + 60 * G2.n + 30) + 120 : ℕ) : ℤ) =
      ((400 * (G2.n + G2.m + x + 1) : ℕ) : ℤ) +
      (((60 * G'.n + 90) * x + 30 : ℕ) : ℤ) +
      ((135 * G2.m + 60 * G2.n + 30 : ℕ) : ℤ) + 120 := by
    simp only [Nat.cast_add, Nat.cast_ofNat]
  rw [hz]
  omega

/-- Stage 2 of a recursive `kSSSP` level: runs `kSSSPStage2a`, calls `f54` (Lemma 5.4) on `G''_φ`,
and combines layer distances into `dsOut`. -/
wram_def kSSSPStage2 (stage2aP f54P combP : ℕ)
    (o, b, wt, s, x, dsOut, ds', st1Hdr, h) {
  h1 := stage2aP(o, b, wt, s, x, ds', st1Hdr, h)
  n' := mem[st1Hdr]
  pi := mem[st1Hdr + 5]
  m'' := mem[h]
  o'' := mem[h + 1]
  b'' := mem[h + 2]
  n'' := x * n' + 1
  h2 := f54P(o'', b'', h1 + n'', n'', m'', x * n', h1 + n'' + m'')
  ign := combP(h1 + n'' + m'', h1, pi, n', x, dsOut)
  return h2
}

/-- Specification of `kSSSPStage2`. Consumes `stage2Space G'.n G''.n G''.m (2 * lam)` words
of free memory and writes `ds` satisfying `IsDistBounded (recDistBound inp.N) inp.H.n ds` always,
and `IsDistList inp.H inp.s ds` when `GoodInput inp.H inp.s inp.k`. -/
def kSSSPStage2Spec (w : ℕ) (c : ℝ) (lamC : ℕ) : Spec Stage2Input where
  pre inp args :=
    let lam := lamC * lg inp.N ^ 6
    let x := 2 * lam
    let π := fun u' => inp.πs.getD u' 0
    let repf := fun u => inp.reps.getD u 0
    let G' := restoreWeights inp.H inp.G'₀ π
    let GC := sccGraph G' fun u => inp.comp.getD u 0
    let G'' := layeredGraph inp.H G' π repf inp.s x
    ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (dsOut : ℕ) (ds'Ptr : ℕ) (st1Hdr : ℕ) (h : ℕ)
      (o' : ℕ) (b' : ℕ) (wt' : ℕ) (pi : ℕ) (rep : ℕ) (mC : ℕ) (oC : ℕ) (bC : ℕ) (wtC : ℕ),
      ⌜args = [o, b, wt, inp.s, x, dsOut, ds'Ptr, st1Hdr, h] ∧
        LevelInv lamC inp.N inp.M w inp.H inp.s inp.k ∧
        x ≤ inp.k ∧
        inp.πs.length = inp.G'₀.n ∧ inp.reps.length = inp.H.n ∧
        IsPathCoverOutput c inp.H.posPart inp.G'₀ π repf (inp.k / x) lam ∧
        IsTopoSCC G' inp.comp ∧
        inp.ds'.length = GC.n ∧
        (GoodInput inp.H inp.s inp.k → IsDistList GC G'.n inp.ds') ∧
        st1Hdr + 11 < 2 ^ w ∧
        h + stage2Space G'.n G''.n G''.m x < 2 ^ w⌝ *
        wadj o b wt inp.H *
        Assn.list dsOut (List.replicate inp.H.n 0) *
        Assn.list ds'Ptr inp.ds' *
        Assn.list st1Hdr [G'.n, G'.m, o', b', wt', pi, rep, mC, oC, bC, wtC] *
        wadj o' b' wt' G' * Assn.list pi inp.πs * Assn.list rep inp.reps *
        Assn.free h (stage2Space G'.n G''.n G''.m x)
  post inp args v :=
    let lam := lamC * lg inp.N ^ 6
    let x := 2 * lam
    let π := fun u' => inp.πs.getD u' 0
    let repf := fun u => inp.reps.getD u 0
    let G' := restoreWeights inp.H inp.G'₀ π
    let G'' := layeredGraph inp.H G' π repf inp.s x
    ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (dsOut : ℕ) (ds'Ptr : ℕ) (st1Hdr : ℕ) (h : ℕ)
      (ds : List ℕ),
      ⌜args = [o, b, wt, inp.s, x, dsOut, ds'Ptr, st1Hdr, h] ∧
        v = h + stage2Space G'.n G''.n G''.m x ∧
        IsDistBounded (recDistBound inp.N) inp.H.n ds ∧
        (GoodInput inp.H inp.s inp.k → IsDistList inp.H inp.s ds)⌝ *
        wadj o b wt inp.H * Assn.list dsOut ds * Assn.gc

private theorem stage2_final_credit_aux {Gn Gm x G'n K54 c54 cTot : ℕ}
    (hnat : 400 * (Gn + Gm + x + 1) + ((60 * G'n + 90) * x + 30) +
        (135 * Gm + 60 * Gn + 30) + K54 * c54 + ((160 * G'n + 60) * x + 30) + 250 ≤ cTot)
    {k1 k2 k3 : ℤ}
    (hk : k1 + k2 + k3 ≤ 130) :
    0 ≤ (cTot : ℤ) -
      ((400 * (Gn + Gm + x + 1) + ((60 * G'n + 90) * x + 30) +
        (135 * Gm + 60 * Gn + 30) + 120 : ℕ) : ℤ) - k1 -
      ((K54 * c54 : ℕ) : ℤ) - k2 -
      (((160 * G'n + 60) * x + 30 : ℕ) : ℤ) - k3 := by
  have hz : ((400 * (Gn + Gm + x + 1) + ((60 * G'n + 90) * x + 30) +
      (135 * Gm + 60 * Gn + 30) + K54 * c54 + ((160 * G'n + 60) * x + 30) + 250 : ℕ) : ℤ) ≤
      (cTot : ℤ) := Int.ofNat_le.mpr hnat
  simp only [Nat.cast_add, Nat.cast_ofNat] at hz ⊢
  omega

theorem kSSSPStage2_meets {w : ℕ} {p : Program}
    {f stage2aP f54P combP : ℕ}
    {c : ℝ} {lamC S_pc E_pc K_54 : ℕ} {spacePC : ℕ → ℕ → ℕ → ℕ}
    (hP : KSSSPParams c lamC S_pc E_pc spacePC)
    (hp : p.procs[f]? = some (kSSSPStage2 stage2aP f54P combP))
    (h2a : Meets w p stage2aP ((kSSSPStage2aSpec w c lamC).withCost fun inp _ =>
      let lam := lamC * lg inp.N ^ 6
      let x := 2 * lam
      let π := fun u' => inp.πs.getD u' 0
      let repf := fun u => inp.reps.getD u 0
      let G' := restoreWeights inp.H inp.G'₀ π
      let G'' := layeredGraph inp.H G' π repf inp.s x
      400 * (G''.n + G''.m + x + 1) + ((60 * G'.n + 90) * x + 30) +
        (135 * G''.m + 60 * G''.n + 30) + 120))
    (h54 : Meets w p f54P ((lemma54Spec w).withCost fun x _ =>
      K_54 * nonnegSSSPCost x.1))
    (hcomb : Meets w p combP ((combineLayeredDistsSpec w).withCost fun x _ =>
      (160 * x.1.n + 60) * x.2.2.2.2.2.1 + 30)) :
    Meets w p f ((kSSSPStage2Spec w c lamC).withCost fun inp _ =>
      levelCostConst 0 K_54 0 lamC * (inp.N + inp.M + 1) * lg inp.N ^ 7) := by
  sep_enter inp with hI hrec hπlen hreplen hpcOut htopo hds'Len hds'_cond hhdrFit hspFit
  set H := inp.H
  set G'₀ := inp.G'₀
  set πs := inp.πs
  set reps := inp.reps
  set comp := inp.comp
  set ds' := inp.ds'
  set s := inp.s
  set k := inp.k
  set N := inp.N
  set M := inp.M
  set lam := lamC * lg N ^ 6
  set x := 2 * lam
  set π : ℕ → ℕ := fun u' => πs.getD u' 0
  set repf : ℕ → ℕ := fun u => reps.getD u 0
  set G' := restoreWeights H G'₀ π
  set GC := sccGraph G' fun u => comp.getD u 0
  set G'' := layeredGraph H G' π repf s x
  set φ := clampedLayeredPotential G' x ds'
  have hG'_n : G'.n = G'₀.n := restoreWeights_n H G'₀ π
  have hG''_n_raw : G''.n = x * G'.n + 1 := rfl
  obtain ⟨_, _, _, hlam1, _, _, _⟩ := hI.rec_preconds hP hrec
  have hφ_le : ∀ v, (φ v).natAbs ≤ G'₀.n := fun v => by
    rw [← hG'_n]; exact clampedLayeredPotential_natAbs_le G' x ds' v
  obtain ⟨hG''φ_val_raw, _, hwf54_raw, _, hcombFits_raw⟩ :=
    recStep_layered_fits hP hI hrec hpcOut hφ_le
  have hcost_raw := recStep_cost (K_PC := 0) (K_54 := K_54) (K_55 := 0) (φ := φ)
    hP hI hrec hpcOut
  have h2w : 2 < 2 ^ w := two_lt_two_pow_of_wordFits hI.wordFits_top
  have hx_lt : x < 2 ^ w := two_mul_lam_lt_two_pow hP hI.wordFits_top
  -- Step 1: `h1 := stage2aP(o, b, wt, s, x, ds', st1Hdr, h)`
  sep_step from inp
  -- Abstract `G''` and `φ` as opaque variables
  obtain ⟨G2, hG2_eq⟩ : ∃ G2 : Graph, G2 = G'' := ⟨G'', rfl⟩
  obtain ⟨φ2, hφ2_eq⟩ : ∃ φ2 : ℕ → ℤ, φ2 = φ := ⟨φ, rfl⟩
  have hG2_n : G2.n = x * G'.n + 1 := by rw [hG2_eq]; exact hG''_n_raw
  have hG2φ_val : (G2.adjust φ2).IsValid := by rw [hG2_eq, hφ2_eq]; exact hG''φ_val_raw
  have hwf54 : WordFits lemma54Fit (G2.adjust φ2) w := by rw [hG2_eq, hφ2_eq]; exact hwf54_raw
  have hcombFits : ∀ v < x * G'.n, ∀ z : ℤ,
      z.natAbs ≤ ((G2.adjust φ2).n + 1) ^ 2 * ((G2.adjust φ2).maxWeight + 1) →
      z.natAbs + (φ2 v).natAbs ≤ recDistBound N ∧ encInt (z + φ2 v) + 1 < 2 ^ w := by
    rw [hG2_eq, hφ2_eq]; exact hcombFits_raw
  have hspFit2 : h + stage2Space G'.n G2.n G2.m x < 2 ^ w := by rw [hG2_eq]; exact hspFit
  have hh1_G2 : h1 = h + 4 + layeredSpace G'.n G2.m x := by
    change h1 = h + 4 + layeredSpace G'.n G''.m x at hh1; rw [hh1, hG2_eq]
  -- Rewrite the 4 heap atoms from `stage2aP` to opaque `G2` and `φ2`
  sep_apply (congrArg (fun g => Assn.list h [g.m, h + 4, h + 4 + x * G'.n + 2,
      h + 4 + x * G'.n + 2 + g.m]) hG2_eq.symm)
  have hh1_raw : h + 4 + layeredSpace G'.n G''.m x = h1 := hh1.symm
  have hwadj_to2 :
      wadj (h + 4) (h + 4 + x * G'.n + 2) (h + 4 + layeredSpace G'.n G''.m x + G''.n) (G''.adjust φ) =
      wadj (h + 4) (h + 4 + x * G'.n + 2) (h1 + G2.n) (G2.adjust φ2) := by
    rw [hh1_raw, ← hG2_eq, ← hφ2_eq]
  have hphi_to2 :
      Assn.list (h + 4 + layeredSpace G'.n G''.m x) (encPhi G''.n φ) =
      Assn.list h1 (encPhi G2.n φ2) := by
    rw [hh1_raw, ← hG2_eq, ← hφ2_eq]
  have hfree_to2 :
      Assn.free (h + 4 + layeredSpace G'.n G''.m x + G''.n + G''.m) (lemma54Space G''.n G''.m) =
      Assn.free (h1 + G2.n + G2.m) (lemma54Space G2.n G2.m) := by
    rw [hh1_raw, ← hG2_eq]
  sep_apply hwadj_to2
  sep_apply hphi_to2
  sep_apply hfree_to2
  -- Read `n'`, `pi`, `m''`, `o''`, `b''` and compute `n'' := x * n' + 1`
  have hh_lt : h + 3 < 2 ^ w := by unfold stage2Space at hspFit2; omega
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hn' hpi_2 hm'' ho'' hb''
  change n' = G'.n at hn'
  rw [hn', hpi_2, ho'', hb'']
  have hxn'_lt : x * G'.n + 1 < 2 ^ w := by
    rw [← hG2_n]; unfold stage2Space at hspFit2; omega
  sep_step
  have hn''_G2 : n'' = G2.n := by rw [hn'', hG2_n]
  rw [hn''_G2]
  -- Step 2: `h2 := f54P(o'', b'', h1 + n'', n'', m'', x * n', h1 + n'' + m'')`
  have hG2φ_n : (G2.adjust φ2).n = G2.n := rfl
  have hG2φ_m : (G2.adjust φ2).m = G2.m := by simp [Graph.adjust, Graph.m]
  have hsrc_lt : x * G'.n < (G2.adjust φ2).n := by rw [hG2φ_n, hG2_n]; omega
  have h54_fit : h1 + G2.n + m'' + lemma54Space (G2.adjust φ2).n (G2.adjust φ2).m < 2 ^ w := by
    rw [hh1_G2, hm'', hG2φ_n, hG2φ_m]; unfold stage2Space at hspFit2; omega
  have hfree_54 : Assn.free (h1 + G2.n + G2.m) (lemma54Space G2.n G2.m) =
      Assn.free (h1 + G2.n + m'') (lemma54Space (G2.adjust φ2).n (G2.adjust φ2).m) *
        Assn.tank (h1 + G2.n + m'' + lemma54Space (G2.adjust φ2).n (G2.adjust φ2).m) 0 := by
    rw [hm'', hG2φ_n, hG2φ_m]; exact free_eq_free_mul_tank_zero _ _
  sep_apply hfree_54
  sep_step from (G2.adjust φ2, x * G'.n, 0) with _ _ hds''_shape hds''_cond
  -- Step 3: `combP(h1 + n'' + m'', h1, pi, n', x, dsOut)`
  have hπ_lt : ∀ u' < G'.n, π u' < H.n := by
    intro u' hu'; rw [hG'_n] at hu'; exact hpcOut.2.1.1.1.1 u' hu'
  have hds''_len : x * G'.n + 1 = ds.length := by rw [hds''_shape.1, hG2φ_n, hG2_n]
  let f''_prog : ℕ → EReal := fun v => decDistEReal (ds.getD v 0)
  have hds''_dist : ∀ v < ds.length, DistWord (f''_prog v) (ds.getD v 0) :=
    fun v _ => distWord_decDistEReal (ds.getD v 0)
  have hcomb_addFit : ∀ v < x * G'.n, ∀ z : ℤ, f''_prog v = ((z : ℝ) : EReal) →
      encInt (z + φ2 v) + 1 < 2 ^ w := by
    intro v hv z hz
    have hv_G2 : v < (G2.adjust φ2).n := by rw [hG2φ_n, hG2_n]; omega
    have hz_bd := decDistEReal_natAbs_le (isDistBounded_of_isDistShape hds''_shape) hv_G2 hz
    exact (hcombFits v hv z hz_bd).2
  have hphi_len : Assn.list h1 (encPhi G2.n φ2) = Assn.list h1 (encPhi ds.length φ2) := by
    rw [hG2_n, hds''_len]
  sep_apply hphi_len
  sep_step from (G', ds, f''_prog, φ2, πs, x, H.n)
    with houtLen houtDist
  have hbound_out : IsDistBounded (recDistBound N) H.n outD := by
    refine combineDists_isDistBounded (G' := G') (π := π) (x := x) (f'' := f''_prog) (φ := φ2)
      ?_ ?_ houtLen houtDist
    · intro v _
      unfold f''_prog decDistEReal
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr ⟨decInt (ds.getD v 0 - 1), rfl⟩
    · intro v hv z hz
      have hv_G2 : v < (G2.adjust φ2).n := by rw [hG2φ_n, hG2_n]; omega
      have hz_bd := decDistEReal_natAbs_le (isDistBounded_of_isDistShape hds''_shape) hv_G2 hz
      exact (hcombFits v hv z hz_bd).1
  have hdist_cond : GoodInput H s k → IsDistList H s outD := by
    intro hgood
    have hds'_exact : IsDistList GC G'.n ds' := hds'_cond hgood
    have hGC_good : GoodInput GC G'.n (k / 2) := recStep_goodInput hP hI hrec hpcOut htopo hgood
    have hGC_val : GC.IsValid := sccGraph_isValid (restoreWeights_isValid hpcOut.1) _
    have hφ_exact : φ2 = layeredPotential G' x (GC.dist G'.n) := by
      rw [hφ2_eq]; exact clampedLayeredPotential_eq_of_restricted hGC_val hGC_good.1 rfl hds'_exact
    have hscc_nn : ∀ e ∈ (G2.adjust φ2).edges, e.2.1 ∈ (G2.adjust φ2).scc e.1 → 0 ≤ e.2.2 := by
      rw [hG2_eq, hφ_exact]
      exact recStep_scc_nonneg hI hpcOut htopo hgood.1
    have hds''_exact : IsDistList (G2.adjust φ2) (x * G'.n) ds := hds''_cond hscc_nn
    refine stage2_combine_isDistList (d_s' := GC.dist G'.n) hI.valid hgood.1 hlam1 hpcOut.1
      hpcOut.2.1 hgood.2 houtLen (fun u hu => ?_)
    have hcomb_eq :
        combineDists G' π x f''_prog φ2 u =
        combineDists G' π x
          (fun v => (G''.adjust (layeredPotential G' x (GC.dist G'.n))).dist (x * G'.n) v)
          (layeredPotential G' x (GC.dist G'.n)) u := by
      unfold combineDists
      refine iInf_congr fun i => iInf_congr fun hi => iInf_congr fun u' =>
        iInf_congr fun hu' => iInf_congr fun _ => ?_
      have hv_lt : i * G'.n + u' < (G2.adjust φ2).n := by
        rw [hG2φ_n, hG2_n]
        have h1 : (i + 1) * G'.n ≤ x * G'.n := Nat.mul_le_mul_right G'.n (by omega)
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
      have hf_eq : f''_prog (i * G'.n + u') = (G2.adjust φ2).dist (x * G'.n) (i * G'.n + u') :=
        decDistEReal_eq_of_isDistList hds''_exact hv_lt
      rw [hf_eq, hG2_eq, hφ_exact]
    change DistWord (combineDists G' π x
      (fun v => (G''.adjust (layeredPotential G' x (GC.dist G'.n))).dist (x * G'.n) v)
      (layeredPotential G' x (GC.dist G'.n)) u) (outD.getD u 0)
    rw [← hcomb_eq]
    exact houtDist u hu
  sep_run
  · -- Credit bound from `recStep_cost`
    change (40 * H.m + 15) + 0 * pathCoverCost H.posPart lam +
        300 * (H.n + H.m + G'.n + G'.m + 1) + buildGCConst * (G'.n + G'.m + 1) +
        400 * (G''.n + G''.m + x + 1) + ((60 * G'.n + 90) * x + 30) +
        (135 * G''.m + 60 * G''.n + 30) + K_54 * nonnegSSSPCost (G''.adjust φ) +
        ((160 * G'.n + 60) * x + 30) + 1000 ≤
        levelCostConst 0 K_54 0 lamC * (N + M + 1) * lg N ^ 7 at hcost_raw
    rw [← hG2_eq, ← hφ2_eq] at hcost_raw
    have hnat := stage2_credit_aux hcost_raw
    have hG2_symm : layeredGraph H G' (fun u' => πs.getD u' 0) (fun u => reps.getD u 0) s x = G2 :=
      hG2_eq.symm
    have hlay_n : (layeredGraph H G' (fun u' => πs.getD u' 0) (fun u => reps.getD u 0) s x).n = G2.n := by
      rw [hG2_symm]
    have hlay_m : (layeredGraph H G' (fun u' => πs.getD u' 0) (fun u => reps.getD u 0) s x).m = G2.m := by
      rw [hG2_symm]
    rw [hlay_n, hlay_m]
    exact stage2_final_credit_aux hnat (by decide)
  · change h2 = h + stage2Space G'.n G''.n G''.m x
    rw [← hG2_eq]; unfold stage2Space; rw [hh2, hh1_G2, hm'', hG2φ_n, hG2φ_m]; ring

/-! ## Module for `OneLevel` -/

/-- Module for the two stages of one recursion level of `kSSSP`.
Depends on `graphPosPartNat`, `fPC`, `buildRestoreWeights`, `buildGC`, `buildLayeredGraph`,
`buildLayeredPhi`, `graphAdjust`, `f54`, and `combineLayeredDists`. -/
def oneLevelMod (fPC f54 : ℕ) : Module String := ⟨[
  ("kSSSPStage1", fun idx => kSSSPStage1
    (idx "graphPosPartNat") fPC (idx "buildRestoreWeights") (idx "buildGC")),
  ("kSSSPStage2a", fun idx => kSSSPStage2a
    (idx "buildLayeredGraph") (idx "buildLayeredPhi") (idx "graphAdjust")),
  ("kSSSPStage2", fun idx => kSSSPStage2
    (idx "kSSSPStage2a") f54 (idx "combineLayeredDists"))
]⟩

theorem oneLevelMod_noRand (fPC f54 : ℕ) : (oneLevelMod fPC f54).NoRand := by wram_no_rand

end NegSSSP.KSSSP
