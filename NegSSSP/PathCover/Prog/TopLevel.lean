module

public import NegSSSP.PathCover.Prog.Recurse
public import NegSSSP.Wram.Reverse
public import NegSSSP.Wram.InputBuild
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Top-level word-RAM program for `PathCover` (Theorem 4.5)

This file assembles the complete deterministic word-RAM program `pathCoverProg` implementing
Theorem 4.5 (`NegSSSP.Spec.pathCoverSpec w 100 pathCoverSpace`) with cost
`NegSSSP.Spec.pathCoverCost` (`(n + m + 1) (⌊√λ⌋ + 1) ⌈log₂(n + 2)⌉²`).

Main exports:
* `pathCoverSpace`: space function `(n, m, lam) ↦ 3 n² + 28 n + 86 m + 65 + 7040 (n + m + 1) (lam + 1) lg n`.
* `pcClog2`, `pcWriteCtx1`, `pcWriteCtx2`, `pcBuildCtx`, `pcTopRun`, `pcTopFinish`, `pathCoverProg`.
* `pcTopCoreMod`: module of the top-level procedures.
* `pathCoverOnlyMod`: all `PathCover`-specific procedures (excluding shared `arrayMod`, `adjMod`,
  `inputBuildMod`, `reverseMod`, `dijMod`), for callers that already link the shared modules.
* `pathCoverMod`: one self-contained deterministic module (`pathCoverMod_noRand`,
  `pathCoverMod_names_nodup`) containing `pathCoverProg` and every procedure it calls.
* `pathCoverMod_meetsO` / `pathCoverOnlyMod_meetsO`: unconditional proof that `"pathCoverProg"`
  meets `NegSSSP.Spec.pathCoverSpec w 100 pathCoverSpace` with cost `NegSSSP.Spec.pathCoverCost`.
* `pathCoverLinked_deterministic` and `pathCoverLinked_meetsO`: standalone linked program
  `WordRAM.link [pathCoverMod]` is deterministic and satisfies `pathCoverSpec` with cost
  `pathCoverCost`.
-/

namespace NegSSSP.PathCover

open WordRAM WordRAM.Sep WordRAM.Std NegSSSP.Graph NegSSSP.Wram NegSSSP.Dijkstra NegSSSP.Spec

@[expose] public section

/-! ## Memory layout and space function -/

/-- Arena vertex capacity: `n + 8 m` (bounds `P.graph.n ≤ n + 4 · 2 m`). -/
def pcNCap (n m : ℕ) : ℕ := n + 8 * m

/-- Arena edge capacity: `7 m` (bounds `P.graph.m ≤ 2 m ≤ 7 m`). -/
def pcMCap (m : ℕ) : ℕ := 7 * m

/-- Output CSR buffer size reserved for `buildWAdj` on `(G'.n ≤ nCap, G'.m ≤ mCap)`. -/
def pcOutBufSize (n m : ℕ) : ℕ := pcNCap n m + 1 + 5 * pcMCap m

/-- Fixed-overhead heap words before the recursive bump tank. -/
def pcFixedSpace (n m : ℕ) : ℕ := 3 * n * n + 28 * n + 86 * m + 65

/-- Bump-tank capacity reserved for `pcRec`, also ensuring `(lam + 9 clog₂ n) (2 m) + 1 < 2^w`. -/
def pcTankRem (n m lam : ℕ) : ℕ := 7040 * (n + m + 1) * (lam + 1) * lg n

/-- Total heap space consumed by `pathCoverProg` from `Assn.tank h (pathCoverSpace n m lam + r)`. -/
def pathCoverSpace (n m lam : ℕ) : ℕ := pcFixedSpace n m + pcTankRem n m lam

/-- Deterministic `PcCtx` layout carved at fixed offsets from heap pointer `h`. -/
def pcTopCtx (oG bG wtG h n m : ℕ) : PcCtx :=
  let hRev := h + 7
  let hOut := hRev + graphReverseSpace n m
  let ctx := hOut + pcOutBufSize n m
  let state := ctx + 27
  let ssBase := state + 3
  let st1 := ssBase + 3 * n
  let st2 := st1 + dijStateSize n
  let md := st2 + dijStateSize n
  let tmpMark := md + 6
  let tmpMark2 := tmpMark + n
  let parOut := tmpMark2 + n
  let parIn := parOut + n
  let piArr := parIn + n
  let nextArr := piArr + pcNCap n m
  let headArr := nextArr + pcNCap n m
  let tailArr := headArr + n
  let repArr := tailArr + n
  let edgeU := repArr + n
  let edgeV := edgeU + pcMCap m
  let edgeW := edgeV + pcMCap m
  { ctx := ctx
    oG := oG, bG := bG, wtG := wtG
    oRev := hRev + 3 * m
    bRev := hRev + n + 1 + 4 * m
    wtRev := hRev + n + 1 + 5 * m
    st1 := st1, st2 := st2, md := md
    tmpMark := tmpMark, tmpMark2 := tmpMark2, parOut := parOut, parIn := parIn
    piArr := piArr, nextArr := nextArr, headArr := headArr, tailArr := tailArr, repArr := repArr
    edgeU := edgeU, edgeV := edgeV, edgeW := edgeW }

/-- Address of the 3-word arena state `[n', m', tankPtr]`. -/
def pcStatePtr (h n m : ℕ) : ℕ := h + 2 * n + 49 * m + 36

/-- Address of the `3 n`-word top-level sparse set. -/
def pcSSBase (h n m : ℕ) : ℕ := h + 2 * n + 49 * m + 39

/-- Address of the `3 n²`-word recursion frame buffer. -/
def pcFramePtr (h n m : ℕ) : ℕ := h + 28 * n + 86 * m + 65

/-- Initial bump-tank pointer `tankPtr0`. -/
def pcTankPtr0 (h n m : ℕ) : ℕ := h + pcFixedSpace n m

end

/-! ## Arithmetic, word-fit, and model-bound helper lemmas -/

private theorem lg_pos (n : ℕ) : 1 ≤ lg n := by
  have := log2_add_one_le_lg n; omega

private theorem clog_le_lg (n : ℕ) : Nat.clog 2 n ≤ lg n :=
  Nat.clog_mono_right 2 (by omega)

private theorem logb2_le_lg (n : ℕ) : Real.logb 2 ((n : ℝ) + 2) ≤ (lg n : ℝ) := by
  have hpow : n + 2 ≤ 2 ^ lg n := Nat.le_pow_clog (by omega : 1 < 2) (n + 2)
  have hpowR : ((n : ℝ) + 2) ≤ (2 : ℝ) ^ (lg n) := by exact_mod_cast hpow
  have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  calc Real.logb 2 ((n : ℝ) + 2)
      ≤ Real.logb 2 ((2 : ℝ) ^ (lg n)) :=
        Real.logb_le_logb_of_le (by norm_num) hpos hpowR
    _ = (lg n : ℝ) := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; ring

private theorem sqrt_le_natSqrt_add_one (lam : ℕ) :
    Real.sqrt (lam : ℝ) ≤ (Nat.sqrt lam : ℝ) + 1 := by
  have hlt : lam < (Nat.sqrt lam + 1) * (Nat.sqrt lam + 1) := Nat.lt_succ_sqrt lam
  have hle : (lam : ℝ) ≤ ((Nat.sqrt lam : ℝ) + 1) ^ 2 := by
    have hR : (lam : ℝ) < ((Nat.sqrt lam : ℝ) + 1) * ((Nat.sqrt lam : ℝ) + 1) := by
      exact_mod_cast hlt
    nlinarith
  have hnn : (0 : ℝ) ≤ (Nat.sqrt lam : ℝ) + 1 := by positivity
  exact (Real.sqrt_le_left hnn).2 hle

private theorem wordFits_pc_bounds {G : Graph} {d lam h w : ℕ}
    (hv : G.IsValid)
    (hlam : 10000 * Real.logb 2 ((G.n : ℝ) + 2) ^ 4 ≤ (lam : ℝ))
    (hwf : WordFits pathCoverFit G w)
    (hfit : h + pathCoverSpace G.n G.m lam < 2 ^ w) :
    1 < 2 ^ w ∧
    2 * (G.n + 2) < 2 ^ w ∧
    (2 * G.m) * (2 * G.m) < 2 ^ w ∧
    G.n * G.maxWeight + 2 * clampD G d + 2 < 2 ^ w ∧
    (lam + 9 * Nat.clog 2 G.n) * (2 * G.m) + 1 < 2 ^ w ∧
    2 * G.m + 1 < 2 ^ w := by
  unfold WordFits pathCoverFit at hwf
  have hm_sq : G.m ≤ G.n * G.n := by
    have := m_le_n_sq hv; simpa [sq] using this
  have hW2 : 2 ≤ G.maxWeight + 2 := by omega
  have hW5 : 32 ≤ (G.maxWeight + 2) ^ 5 := by
    calc 32 = 2 ^ 5 := by norm_num
      _ ≤ (G.maxWeight + 2) ^ 5 := Nat.pow_le_pow_left hW2 5
  have hn2 : 2 ≤ G.n + 2 := by omega
  have hn5 : 32 ≤ (G.n + 2) ^ 5 := by
    calc 32 = 2 ^ 5 := by norm_num
      _ ≤ (G.n + 2) ^ 5 := Nat.pow_le_pow_left hn2 5
  have h1 : 1 < 2 ^ w := by nlinarith
  have h2n : 2 * (G.n + 2) < 2 ^ w := by
    have hle : G.n + 2 ≤ (G.n + 2) ^ 5 := Nat.le_self_pow (by omega) _
    nlinarith
  have h2m_sq : (2 * G.m) * (2 * G.m) < 2 ^ w := by
    have h2m_le : 2 * G.m ≤ 2 * (G.n * G.n) := Nat.mul_le_mul_left 2 hm_sq
    have hsq : (2 * G.m) * (2 * G.m) ≤ (2 * (G.n * G.n)) * (2 * (G.n * G.n)) :=
      Nat.mul_le_mul h2m_le h2m_le
    have hn4 : (2 * (G.n * G.n)) * (2 * (G.n * G.n)) ≤ 4 * (G.n + 2) ^ 5 := by
      have hpow : G.n ^ 4 ≤ (G.n + 2) ^ 5 :=
        le_trans (Nat.pow_le_pow_left (by omega) 4) (Nat.pow_le_pow_right (by omega) (by omega))
      have heq : (2 * (G.n * G.n)) * (2 * (G.n * G.n)) = 4 * G.n ^ 4 := by ring
      omega
    have h5 : 4 * (G.n + 2) ^ 5 < (G.n + 2) ^ 5 * (G.maxWeight + 2) ^ 5 := by
      calc 4 * (G.n + 2) ^ 5 < 32 * (G.n + 2) ^ 5 := by omega
        _ = (G.n + 2) ^ 5 * 32 := by ring
        _ ≤ (G.n + 2) ^ 5 * (G.maxWeight + 2) ^ 5 := Nat.mul_le_mul_left _ hW5
    omega
  have hd_le : clampD G d ≤ G.n * G.maxWeight + 1 := Nat.min_le_right _ _
  have hrad : G.n * G.maxWeight + 2 * clampD G d + 2 < 2 ^ w := by
    have hnW : G.n * G.maxWeight ≤ (G.n + 2) * (G.maxWeight + 2) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h1' : (G.n + 2) * 16 ≤ (G.n + 2) ^ 5 := by
      have h4 : 16 ≤ (G.n + 2) ^ 4 := by
        calc 16 = 2 ^ 4 := by norm_num
          _ ≤ (G.n + 2) ^ 4 := Nat.pow_le_pow_left hn2 4
      calc (G.n + 2) * 16 ≤ (G.n + 2) * (G.n + 2) ^ 4 := Nat.mul_le_mul_left _ h4
        _ = (G.n + 2) ^ 5 := by ring
    have h2' : (G.maxWeight + 2) * 16 ≤ (G.maxWeight + 2) ^ 5 := by
      have h4 : 16 ≤ (G.maxWeight + 2) ^ 4 := by
        calc 16 = 2 ^ 4 := by norm_num
          _ ≤ (G.maxWeight + 2) ^ 4 := Nat.pow_le_pow_left hW2 4
      calc (G.maxWeight + 2) * 16 ≤ (G.maxWeight + 2) * (G.maxWeight + 2) ^ 4 := Nat.mul_le_mul_left _ h4
        _ = (G.maxWeight + 2) ^ 5 := by ring
    have hmul : 256 * ((G.n + 2) * (G.maxWeight + 2)) ≤ (G.n + 2) ^ 5 * (G.maxWeight + 2) ^ 5 := by
      calc 256 * ((G.n + 2) * (G.maxWeight + 2))
          = ((G.n + 2) * 16) * ((G.maxWeight + 2) * 16) := by ring
        _ ≤ (G.n + 2) ^ 5 * (G.maxWeight + 2) ^ 5 := Nat.mul_le_mul h1' h2'
    have hge4 : 4 ≤ (G.n + 2) * (G.maxWeight + 2) := Nat.mul_le_mul hn2 hW2
    omega
  have hbm : (lam + 9 * Nat.clog 2 G.n) * (2 * G.m) + 1 < 2 ^ w := by
    have hlg1 : 1 ≤ lg G.n := lg_pos G.n
    have hcl : Nat.clog 2 G.n ≤ lg G.n := clog_le_lg G.n
    have h1' : lam + 9 * Nat.clog 2 G.n ≤ 10 * (lam + 1) * lg G.n := by
      have hlam_le : lam ≤ (lam + 1) * lg G.n := le_trans (by omega) (Nat.le_mul_of_pos_right _ hlg1)
      have hcl_le : Nat.clog 2 G.n ≤ (lam + 1) * lg G.n :=
        le_trans hcl (Nat.le_mul_of_pos_left _ (by omega))
      have hexp : 10 * (lam + 1) * lg G.n = (lam + 1) * lg G.n + 9 * ((lam + 1) * lg G.n) := by ring
      omega
    have h2' : 2 * G.m ≤ 2 * (G.n + G.m + 1) := by omega
    have hmul : (lam + 9 * Nat.clog 2 G.n) * (2 * G.m) ≤
        20 * (G.n + G.m + 1) * (lam + 1) * lg G.n := by
      calc (lam + 9 * Nat.clog 2 G.n) * (2 * G.m)
          ≤ (10 * (lam + 1) * lg G.n) * (2 * (G.n + G.m + 1)) := Nat.mul_le_mul h1' h2'
        _ = 20 * (G.n + G.m + 1) * (lam + 1) * lg G.n := by ring
    have hsp : (lam + 9 * Nat.clog 2 G.n) * (2 * G.m) + 1 ≤ pathCoverSpace G.n G.m lam := by
      unfold pathCoverSpace pcTankRem pcFixedSpace
      have hpos : 1 ≤ (G.n + G.m + 1) * (lam + 1) * lg G.n :=
        Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hlg1
      have hmul7040 : 20 * (G.n + G.m + 1) * (lam + 1) * lg G.n + 1 ≤
          7040 * (G.n + G.m + 1) * (lam + 1) * lg G.n := by
        have hstep : 7040 * (G.n + G.m + 1) * (lam + 1) * lg G.n =
            20 * (G.n + G.m + 1) * (lam + 1) * lg G.n +
            7020 * ((G.n + G.m + 1) * (lam + 1) * lg G.n) := by ring
        omega
      omega
    omega
  have h2m1 : 2 * G.m + 1 < 2 ^ w := by
    have hlam10000 : 10000 ≤ lam := by exact_mod_cast (slack_n_of_add_two G.n hlam).1
    have hge1 : 1 ≤ lam + 9 * Nat.clog 2 G.n := by omega
    have hmul : 2 * G.m ≤ (lam + 9 * Nat.clog 2 G.n) * (2 * G.m) :=
      Nat.le_mul_of_pos_left (2 * G.m) hge1
    omega
  exact ⟨h1, h2n, h2m_sq, hrad, hbm, h2m1⟩

private theorem pcTop_model_bounds {G : Graph} {d lam K : ℕ}
    (hv : G.IsValid) (hnn : G.IsNonneg)
    (hlam : 10000 * Real.logb 2 ((G.n : ℝ) + 2) ^ 4 ≤ (lam : ℝ))
    (chs : List ℕ → PathCoverChoices G (clampD G d : ℝ) (lam : ℝ)) :
    let P := pathCoverAt G (clampD G d : ℝ) (lam : ℝ) chs [] (Finset.range G.n)
    P.graph.n ≤ pcNCap G.n G.m ∧
    P.graph.m ≤ pcMCap G.m ∧
    pcTankCharge G (clampD G d) lam chs (Finset.range G.n) ≤ pcTankRem G.n G.m lam ∧
    pcRecCharge K G (clampD G d) lam chs (Finset.range G.n) ≤ 110 * K * pathCoverCost G lam := by
  intro P
  have ⟨h10000, hlam_n⟩ := slack_n_of_add_two G.n hlam
  have hlam_pos : (0 : ℝ) < (lam : ℝ) := by linarith
  have hd_nn : (0 : ℝ) ≤ (clampD G d : ℝ) := Nat.cast_nonneg _
  have hsz := theorem_4_5_size_at hv hnn hd_nn hlam chs []
  -- 1. Vertex bound
  have hn_le : P.graph.n ≤ pcNCap G.n G.m := by
    have h1 := pathCoverAt_n_le hv hnn hd_nn hlam_pos hlam_n chs [] (Finset.Subset.refl _)
    rw [Finset.card_range, hv.degSum_range] at h1
    dsimp only [P]; unfold pcNCap; omega
  -- 2. Edge bound
  have hm_le : P.graph.m ≤ pcMCap G.m := by
    have h1 := hsz.1
    have hlog_sq_le : 100 * Real.logb 2 ((G.n : ℝ) + 2) ^ 2 ≤ Real.sqrt (lam : ℝ) := by
      have hsq : (100 * Real.logb 2 ((G.n : ℝ) + 2) ^ 2) ^ 2 ≤ (lam : ℝ) := by nlinarith
      exact (Real.le_sqrt (by positivity) (by linarith)).2 hsq
    have hsqrt_pos : (0 : ℝ) < Real.sqrt (lam : ℝ) := Real.sqrt_pos.2 hlam_pos
    have hdiv : 100 * Real.logb 2 ((G.n : ℝ) + 2) ^ 2 / Real.sqrt (lam : ℝ) ≤ 6 := by
      rw [div_le_iff₀ hsqrt_pos]
      have : 100 * Real.logb 2 ((G.n : ℝ) + 2) ^ 2 ≤ 6 * (100 * Real.logb 2 ((G.n : ℝ) + 2) ^ 2) := by
        nlinarith [sq_nonneg (Real.logb 2 ((G.n : ℝ) + 2))]
      linarith
    have hmR : (P.graph.m : ℝ) ≤ 7 * (G.m : ℝ) := by
      have hm_nn : (0 : ℝ) ≤ (G.m : ℝ) := Nat.cast_nonneg _
      nlinarith
    unfold pcMCap
    exact_mod_cast hmR
  -- Work bound in `ℕ`
  have hwork_le : pathCoverWorkAt G (clampD G d : ℝ) (lam : ℝ) chs [] (Finset.range G.n) ≤
      78 * (Nat.sqrt lam + 1) * G.m * lg G.n := by
    have hwR := hsz.2.2
    have hsq := sqrt_le_natSqrt_add_one lam
    have hlg := logb2_le_lg G.n
    have hlog_nn : (0 : ℝ) ≤ Real.logb 2 ((G.n : ℝ) + 2) :=
      Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) G.n])
    have hm_nn : (0 : ℝ) ≤ (G.m : ℝ) := Nat.cast_nonneg _
    have hsqrt_nn : (0 : ℝ) ≤ Real.sqrt (lam : ℝ) := Real.sqrt_nonneg _
    have h1 : 78 * Real.sqrt (lam : ℝ) * (G.m : ℝ) * Real.logb 2 ((G.n : ℝ) + 2) ≤
        78 * ((Nat.sqrt lam : ℝ) + 1) * (G.m : ℝ) * (lg G.n : ℝ) := by
      have ha : 78 * Real.sqrt (lam : ℝ) ≤ 78 * ((Nat.sqrt lam : ℝ) + 1) := by linarith
      have hb : 78 * Real.sqrt (lam : ℝ) * (G.m : ℝ) ≤ 78 * ((Nat.sqrt lam : ℝ) + 1) * (G.m : ℝ) :=
        mul_le_mul_of_nonneg_right ha hm_nn
      have hc : 78 * Real.sqrt (lam : ℝ) * (G.m : ℝ) * Real.logb 2 ((G.n : ℝ) + 2) ≤
          78 * ((Nat.sqrt lam : ℝ) + 1) * (G.m : ℝ) * Real.logb 2 ((G.n : ℝ) + 2) :=
        mul_le_mul_of_nonneg_right hb hlog_nn
      have hd' : 78 * ((Nat.sqrt lam : ℝ) + 1) * (G.m : ℝ) * Real.logb 2 ((G.n : ℝ) + 2) ≤
          78 * ((Nat.sqrt lam : ℝ) + 1) * (G.m : ℝ) * (lg G.n : ℝ) :=
        mul_le_mul_of_nonneg_left hlg (by positivity)
      linarith
    have hfin : (pathCoverWorkAt G (clampD G d : ℝ) (lam : ℝ) chs [] (Finset.range G.n) : ℝ) ≤
        ((78 * (Nat.sqrt lam + 1) * G.m * lg G.n : ℕ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast hfin
  have hcalls_le : pathCoverCallsAt G (clampD G d : ℝ) (lam : ℝ) chs [] (Finset.range G.n) ≤
      32 * (G.n + G.m + 1) :=
    pathCoverCallsAt_range_le hv hnn hd_nn hlam chs []
  have hlg1 : 1 ≤ lg G.n := lg_pos G.n
  have hwc_le : pathCoverWorkAt G (clampD G d : ℝ) (lam : ℝ) chs [] (Finset.range G.n) +
      pathCoverCallsAt G (clampD G d : ℝ) (lam : ℝ) chs [] (Finset.range G.n) ≤
      110 * (G.n + G.m + 1) * (Nat.sqrt lam + 1) * lg G.n := by
    have h1 : 78 * (Nat.sqrt lam + 1) * G.m * lg G.n ≤
        78 * (G.n + G.m + 1) * (Nat.sqrt lam + 1) * lg G.n := by
      have : G.m ≤ G.n + G.m + 1 := by omega
      have hmul := Nat.mul_le_mul_left (78 * (Nat.sqrt lam + 1)) this
      have hmul2 := Nat.mul_le_mul_right (lg G.n) hmul
      calc 78 * (Nat.sqrt lam + 1) * G.m * lg G.n
          ≤ 78 * (Nat.sqrt lam + 1) * (G.n + G.m + 1) * lg G.n := hmul2
        _ = 78 * (G.n + G.m + 1) * (Nat.sqrt lam + 1) * lg G.n := by ring
    have h2 : 32 * (G.n + G.m + 1) ≤ 32 * (G.n + G.m + 1) * (Nat.sqrt lam + 1) * lg G.n := by
      have hpos : 1 ≤ (Nat.sqrt lam + 1) * lg G.n := Nat.mul_pos (by omega) hlg1
      calc 32 * (G.n + G.m + 1) = 32 * (G.n + G.m + 1) * 1 := by ring
        _ ≤ 32 * (G.n + G.m + 1) * ((Nat.sqrt lam + 1) * lg G.n) := Nat.mul_le_mul_left _ hpos
        _ = 32 * (G.n + G.m + 1) * (Nat.sqrt lam + 1) * lg G.n := by ring
    have hexp : 110 * (G.n + G.m + 1) * (Nat.sqrt lam + 1) * lg G.n =
        78 * (G.n + G.m + 1) * (Nat.sqrt lam + 1) * lg G.n +
        32 * (G.n + G.m + 1) * (Nat.sqrt lam + 1) * lg G.n := by ring
    omega
  -- 3. Tank charge bound
  have htank_le : pcTankCharge G (clampD G d) lam chs (Finset.range G.n) ≤ pcTankRem G.n G.m lam := by
    unfold pcTankCharge pcTankRem
    have hscan_le : pathCoverScanWorkAt G (clampD G d : ℝ) (lam : ℝ) chs [] (Finset.range G.n) ≤
        pathCoverWorkAt G (clampD G d : ℝ) (lam : ℝ) chs [] (Finset.range G.n) := by
      unfold pathCoverWorkAt; omega
    have hsqrt_le : Nat.sqrt lam ≤ lam := Nat.sqrt_le_self lam
    calc 64 * (pathCoverScanWorkAt G (clampD G d : ℝ) (lam : ℝ) chs [] (Finset.range G.n) +
          pathCoverCallsAt G (clampD G d : ℝ) (lam : ℝ) chs [] (Finset.range G.n))
        ≤ 64 * (110 * (G.n + G.m + 1) * (Nat.sqrt lam + 1) * lg G.n) :=
          Nat.mul_le_mul_left 64 (by omega)
      _ = 7040 * (G.n + G.m + 1) * (Nat.sqrt lam + 1) * lg G.n := by ring
      _ ≤ 7040 * (G.n + G.m + 1) * (lam + 1) * lg G.n := by
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  -- 4. Credit charge bound
  have hrec_le : pcRecCharge K G (clampD G d) lam chs (Finset.range G.n) ≤ 110 * K * pathCoverCost G lam := by
    unfold pcRecCharge pathCoverCost
    have hlog := log2_add_one_le_lg G.n
    calc K * (Nat.log 2 G.n + 1) *
          (pathCoverWorkAt G (clampD G d : ℝ) (lam : ℝ) chs [] (Finset.range G.n) +
           pathCoverCallsAt G (clampD G d : ℝ) (lam : ℝ) chs [] (Finset.range G.n))
        ≤ (K * lg G.n) * (110 * (G.n + G.m + 1) * (Nat.sqrt lam + 1) * lg G.n) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left K hlog) hwc_le
      _ = 110 * K * ((G.n + G.m + 1) * (Nat.sqrt lam + 1) * lg G.n ^ 2) := by ring
  exact ⟨hn_le, hm_le, htank_le, hrec_le⟩

private theorem validBuckets_zero (n nCap : ℕ) :
    ValidBuckets n (List.replicate nCap 0) (List.replicate n 0) (List.replicate n 0) (fun _ => []) := by
  refine ⟨by simp, by simp, fun v hv => ⟨?_, List.nodup_nil⟩, fun _ _ _ _ _ _ hx => by simp at hx⟩
  rw [List.getD_eq_getElem _ 0 (by simp; exact hv), List.getElem_replicate]
  exact ⟨rfl, rfl⟩

private theorem indexedTails_castEdges_wadjNat {n' : ℕ} {newEdges : List (ℕ × ℕ × ℕ)} :
    let G' : Graph := ⟨n', castEdges newEdges⟩
    let us := newEdges.map (·.1)
    let vs := newEdges.map (·.2.1)
    let ws := newEdges.map (·.2.2)
    let idxAdj := adjOf (indexedTails us)
    offsets n' idxAdj = offsets G'.n (outAdj G') ∧
    (targets n' idxAdj).map (fun i => vs.getD i 0) = targets G'.n (outAdj G') ∧
    (targets n' idxAdj).map (fun i => ws.getD i 0) = wTargetsNat G' := by
  intro G' us vs ws idxAdj
  have h1 := indexedTails_graph_eq G'
  have h2 := indexedTails_graph_nat_eq G'
  have hu : G'.edges.map (fun e => e.1) = us := by
    simp only [G', castEdges, us, List.map_map]; rfl
  have hv : G'.edges.map (fun e => e.2.1) = vs := by
    simp only [G', castEdges, vs, List.map_map]; rfl
  have hw : G'.edges.map (fun e => e.2.2.toNat) = ws := by
    simp only [G', castEdges, ws, List.map_map]
    refine List.map_congr_left fun e _ => ?_
    simp
  rw [hu, hv] at h1
  rw [hu, hw] at h2
  exact ⟨h1.1, h1.2.1, h2⟩

private theorem pc_tank_add (h a b : ℕ) :
    Assn.tank h (a + b) = Assn.tank h a * Assn.tank (h + a) b := by
  unfold Assn.tank
  rw [Assn.free_add', Nat.cast_add, Assn.credits_add]
  ac_rfl

private theorem pc_tank_le_free (h a : ℕ) :
    Assn.tank h a ≤ Assn.free h a * Assn.gc :=
  Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc (Int.natCast_nonneg a))

private theorem pcTop_free_split (oG bG wtG h n m lam : ℕ) :
    let c := pcTopCtx oG bG wtG h n m
    Assn.free h (pathCoverSpace n m lam) =
      Assn.list h (List.replicate 7 0) *
      Assn.free (h + 7) (graphReverseSpace n m) *
      Assn.free (h + 7 + graphReverseSpace n m) (pcOutBufSize n m) *
      Assn.list c.ctx (List.replicate 27 0) *
      Assn.list (pcStatePtr h n m) (List.replicate 3 0) *
      Assn.list (pcSSBase h n m) (List.replicate (3 * n) 0) *
      pcScratch c n *
      Assn.list c.piArr (List.replicate (pcNCap n m) 0) *
      Assn.list c.nextArr (List.replicate (pcNCap n m) 0) *
      Assn.list c.headArr (List.replicate n 0) *
      Assn.list c.tailArr (List.replicate n 0) *
      Assn.list c.repArr (List.replicate n 0) *
      Assn.list c.edgeU (List.replicate (pcMCap m) 0) *
      Assn.list c.edgeV (List.replicate (pcMCap m) 0) *
      Assn.list c.edgeW (List.replicate (pcMCap m) 0) *
      Assn.list (pcFramePtr h n m) (List.replicate (n * (3 * n)) 0) *
      Assn.list (pcTankPtr0 h n m) (List.replicate (pcTankRem n m lam) 0) := by
  intro c
  set Lpre := 7 + graphReverseSpace n m + pcOutBufSize n m
  set Lrest := (pcFixedSpace n m - Lpre) + pcTankRem n m lam
  have hsp : pathCoverSpace n m lam = 7 + (graphReverseSpace n m + (pcOutBufSize n m + Lrest)) := by
    dsimp only [Lrest, Lpre]
    unfold pathCoverSpace pcFixedSpace graphReverseSpace pcOutBufSize pcNCap pcMCap
    omega
  have hLrest_eq : Lrest =
      27 + (3 + (3 * n + (dijStateSize n + (dijStateSize n + (6 + (n + (n + (n + (n +
        (pcNCap n m + (pcNCap n m + (n + (n + (n +
        (pcMCap m + (pcMCap m + (pcMCap m + (n * (3 * n) + pcTankRem n m lam)))))))))))))))))) := by
    have h3n2 : n * (3 * n) = 3 * n * n := by ring
    dsimp only [Lrest, Lpre]
    unfold pcFixedSpace graphReverseSpace pcOutBufSize pcNCap pcMCap dijStateSize
    omega
  have hbase : h + 7 + graphReverseSpace n m + pcOutBufSize n m = c.ctx := rfl
  unfold Assn.free pcScratch
  rw [hsp, hLrest_eq]
  repeat rw [list_replicate_split]
  rw [hbase]
  have ha1 : c.ctx + 27 = pcStatePtr h n m := by
    dsimp only [c, pcTopCtx]; unfold pcStatePtr graphReverseSpace pcOutBufSize pcNCap pcMCap; omega
  have ha2 : pcStatePtr h n m + 3 = pcSSBase h n m := by
    unfold pcStatePtr pcSSBase; omega
  have ha3 : pcSSBase h n m + 3 * n = c.st1 := by
    dsimp only [c, pcTopCtx]; unfold pcSSBase graphReverseSpace pcOutBufSize pcNCap pcMCap; omega
  have ha4 : c.st1 + dijStateSize n = c.st2 := rfl
  have ha5 : c.st2 + dijStateSize n = c.md := rfl
  have ha6 : c.md + 6 = c.tmpMark := rfl
  have ha7 : c.tmpMark + n = c.tmpMark2 := rfl
  have ha8 : c.tmpMark2 + n = c.parOut := rfl
  have ha9 : c.parOut + n = c.parIn := rfl
  have ha10 : c.parIn + n = c.piArr := rfl
  have ha11 : c.piArr + pcNCap n m = c.nextArr := rfl
  have ha12 : c.nextArr + pcNCap n m = c.headArr := rfl
  have ha13 : c.headArr + n = c.tailArr := rfl
  have ha14 : c.tailArr + n = c.repArr := rfl
  have ha15 : c.repArr + n = c.edgeU := rfl
  have ha16 : c.edgeU + pcMCap m = c.edgeV := rfl
  have ha17 : c.edgeV + pcMCap m = c.edgeW := rfl
  have ha18 : c.edgeW + pcMCap m = pcFramePtr h n m := by
    dsimp only [c, pcTopCtx]; unfold pcFramePtr graphReverseSpace pcOutBufSize pcNCap pcMCap dijStateSize; omega
  have ha19 : pcFramePtr h n m + n * (3 * n) = pcTankPtr0 h n m := by
    have h3n2 : n * (3 * n) = 3 * n * n := by ring
    unfold pcFramePtr pcTankPtr0 pcFixedSpace; omega
  rw [ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10, ha11, ha12, ha13, ha14, ha15, ha16,
    ha17, ha18, ha19]
  ac_rfl

/-- Polynomial space bound on `pathCoverSpace` for downstream callers (`KSSSP` / `Link`). -/
public theorem pathCoverSpace_poly_bound (n m lam : ℕ) :
    pathCoverSpace n m lam ≤ 8000 * (n + m + lam + 2) ^ 3 := by
  set B := n + m + lam + 2
  have hB2 : 2 ≤ B := by omega
  have hlg_le : lg n ≤ B := by
    have h1 : Nat.clog 2 (n + 2) ≤ n + 2 :=
      (Nat.clog_le_iff_le_pow (by norm_num)).mpr (le_of_lt Nat.lt_two_pow_self)
    unfold lg; omega
  have hfix : pcFixedSpace n m ≤ 100 * B ^ 2 := by
    have hB_def : B = n + m + lam + 2 := rfl
    unfold pcFixedSpace
    nlinarith
  have hfix3 : 100 * B ^ 2 ≤ 100 * B ^ 3 := by
    have : B ^ 2 ≤ B ^ 3 := by nlinarith
    omega
  have htk : pcTankRem n m lam ≤ 7040 * B ^ 3 := by
    unfold pcTankRem
    have h1 : n + m + 1 ≤ B := by omega
    have h2 : lam + 1 ≤ B := by omega
    have h3 : (n + m + 1) * (lam + 1) ≤ B * B := Nat.mul_le_mul h1 h2
    have h4 : (n + m + 1) * (lam + 1) * lg n ≤ B * B * B := Nat.mul_le_mul h3 hlg_le
    have hB3 : B * B * B = B ^ 3 := by ring
    have heq : 7040 * (n + m + 1) * (lam + 1) * lg n = 7040 * ((n + m + 1) * (lam + 1) * lg n) := by ring
    rw [heq]; rw [hB3] at h4
    exact Nat.mul_le_mul_left 7040 h4
  unfold pathCoverSpace
  omega

/-! ## Procedure 1: `pcClog2` (`Nat.clog 2 x`) -/

@[expose] public section

/-- Compute `Nat.clog 2 x` in `O(Nat.clog 2 x + 1)` steps (requires `2 * x < 2^w`). -/
wram_def pcClog2 (x) {
  k := 0
  p := 1
  while p < x {
    p := p + p
    k := k + 1
  }
  return k
}

def pcClog2Spec (w : ℕ) : Spec ℕ where
  pre := fun x args =>
    ⌜args = [x] ∧ 2 * x < 2 ^ w ∧ 1 < 2 ^ w⌝
  post := fun x args r =>
    ⌜args = [x] ∧ r = Nat.clog 2 x⌝

end

theorem pcClog2_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some pcClog2) :
    Meets w p f ((pcClog2Spec w).withCost fun x _ => 30 * Nat.clog 2 x + 30) := by
  sep_enter x with h2x hw1
  sep_step
  sep_step
  sep_while (fun k : ℕ =>
      ⟨[x, k, 2 ^ k], k ≤ Nat.clog 2 x ∧ (k = 0 ∨ 2 ^ (k - 1) < x),
       ((20 * (Nat.clog 2 x - k) + 10 : ℕ) : ℤ), []⟩)
    (fun k => Nat.clog 2 x - k) from 0 with k
  · -- Loop body: `2^k < x`
    have hlt_cl : k < Nat.clog 2 x :=
      (Nat.lt_clog_iff_pow_lt (by omega : 1 < 2)).2 hcond
    have h2k_lt : 2 ^ k + 2 ^ k < 2 ^ w := by omega
    have hpow_succ : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ]; ring
    have hk1_lt : k + 1 < 2 ^ w := by
      have : k + 1 < 2 ^ (k + 1) := Nat.lt_two_pow_self
      omega
    sep_run
    · exact Or.inr (by simpa using hcond)
  · -- Loop exit: `¬ (2^k < x)`, so `x ≤ 2^k`
    have hcl_le : Nat.clog 2 x ≤ k := (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).2 (by omega)
    have hk_eq : k = Nat.clog 2 x := by omega
    sep_run

/-! ## Procedures 2–4: context and state initialization (`pcWriteCtx*`, `pcBuildCtx`) -/

@[expose] public section

/-- Write `ctx[0..5]` (forward and reverse graph pointers). -/
wram_def pcWriteCtx1a (oG, bG, wtG, n, m, h) {
  hRev := h + 7
  oRev := hRev + 3 * m
  bRev := hRev + n + 1 + 4 * m
  wtRev := hRev + n + 1 + 5 * m
  ctx := h + 2 * n + 49 * m + 9
  mem[ctx] := oG
  mem[ctx + 1] := bG
  mem[ctx + 2] := wtG
  mem[ctx + 3] := oRev
  mem[ctx + 4] := bRev
  mem[ctx + 5] := wtRev
  return 0
}

/-- Write `ctx[6..11]` (`n, m, dEff, lam, aStop, bStop`). -/
wram_def pcWriteCtx1b (n, m, dEff, lam, bStop, h) {
  ctx := h + 2 * n + 49 * m + 9
  mem[ctx + 6] := n
  mem[ctx + 7] := m
  mem[ctx + 8] := dEff
  mem[ctx + 9] := lam
  mem[ctx + 10] := lam
  mem[ctx + 11] := bStop
  return 0
}

/-- Write `ctx[12..18]` (scratch array pointers). -/
wram_def pcWriteCtx2a (n, m, h) {
  ctx := h + 2 * n + 49 * m + 9
  st1 := ctx + 30 + 3 * n
  st2 := st1 + 7 * n + 10
  md := st2 + 7 * n + 10
  tmpMark := md + 6
  tmpMark2 := tmpMark + n
  parOut := tmpMark2 + n
  parIn := parOut + n
  mem[ctx + 12] := st1
  mem[ctx + 13] := st2
  mem[ctx + 14] := md
  mem[ctx + 15] := tmpMark
  mem[ctx + 16] := tmpMark2
  mem[ctx + 17] := parOut
  mem[ctx + 18] := parIn
  return 0
}

/-- Write `ctx[19..26]` (arena array pointers). -/
wram_def pcWriteCtx2b (n, m, h) {
  ctx := h + 2 * n + 49 * m + 9
  piArr := h + 23 * n + 49 * m + 65
  nCap := n + 8 * m
  nextArr := piArr + nCap
  headArr := nextArr + nCap
  tailArr := headArr + n
  repArr := tailArr + n
  edgeU := repArr + n
  mCap := 7 * m
  edgeV := edgeU + mCap
  edgeW := edgeV + mCap
  mem[ctx + 19] := piArr
  mem[ctx + 20] := nextArr
  mem[ctx + 21] := headArr
  mem[ctx + 22] := tailArr
  mem[ctx + 23] := repArr
  mem[ctx + 24] := edgeU
  mem[ctx + 25] := edgeV
  mem[ctx + 26] := edgeW
  return 0
}

/-- Wrapper writing `ctx[0..11]`. -/
wram_def pcWriteCtx1 (w1aP w1bP : ℕ) (oG, bG, wtG, n, m, dEff, lam, bStop, h) {
  x := w1aP(oG, bG, wtG, n, m, h)
  x := w1bP(n, m, dEff, lam, bStop, h)
  return 0
}

/-- Wrapper writing `ctx[12..26]` and `state[0..2] = [0, 0, tankPtr0]`. -/
wram_def pcWriteCtx2 (w2aP w2bP : ℕ) (n, m, h) {
  x := w2aP(n, m, h)
  x := w2bP(n, m, h)
  state := h + 2 * n + 49 * m + 36
  tankPtr0 := h + 3 * n * n + 28 * n + 86 * m + 65
  mem[state] := 0
  mem[state + 1] := 0
  mem[state + 2] := tankPtr0
  return 0
}

/-- Compute `dEff = clampD G d`, `bStop = lam + 9 * Nat.clog 2 n`, and initialize `ctx` and `state`. -/
wram_def pcBuildCtx (clogP maxP w1P w2P : ℕ) (oG, bG, wtG, n, m, d, lam, h) {
  cln := clogP(n)
  maxW := maxP(wtG, m)
  dBound := n * maxW + 1
  dEff := dBound
  if d < dBound {
    dEff := d
  }
  bStop := lam + 9 * cln
  x := w1P(oG, bG, wtG, n, m, dEff, lam, bStop, h)
  x := w2P(n, m, h)
  return 0
}

structure WriteCtx1In where
  G : Graph
  dEff : ℕ
  lam : ℕ
  oG : ℕ
  bG : ℕ
  wtG : ℕ
  h : ℕ

def pcWriteCtx1aSpec (w : ℕ) : Spec WriteCtx1In where
  pre := fun x args =>
    let c := pcTopCtx x.oG x.bG x.wtG x.h x.G.n x.G.m
    ⌜args = [x.oG, x.bG, x.wtG, x.G.n, x.G.m, x.h] ∧
      x.h + pcFixedSpace x.G.n x.G.m < 2 ^ w ∧
      x.oG < 2 ^ w ∧ x.bG < 2 ^ w ∧ x.wtG < 2 ^ w⌝ *
      Assn.list c.ctx (List.replicate 6 0)
  post := fun x args r =>
    let c := pcTopCtx x.oG x.bG x.wtG x.h x.G.n x.G.m
    ⌜args = [x.oG, x.bG, x.wtG, x.G.n, x.G.m, x.h] ∧ r = 0⌝ *
      Assn.list c.ctx [x.oG, x.bG, x.wtG, c.oRev, c.bRev, c.wtRev]

def pcWriteCtx1bSpec (w : ℕ) : Spec WriteCtx1In where
  pre := fun x args =>
    let c := pcTopCtx x.oG x.bG x.wtG x.h x.G.n x.G.m
    ⌜args = [x.G.n, x.G.m, x.dEff, x.lam, x.lam + 9 * Nat.clog 2 x.G.n, x.h] ∧
      x.h + pcFixedSpace x.G.n x.G.m < 2 ^ w ∧
      x.dEff < 2 ^ w ∧ x.lam + 9 * Nat.clog 2 x.G.n < 2 ^ w⌝ *
      Assn.list (c.ctx + 6) (List.replicate 6 0)
  post := fun x args r =>
    let c := pcTopCtx x.oG x.bG x.wtG x.h x.G.n x.G.m
    ⌜args = [x.G.n, x.G.m, x.dEff, x.lam, x.lam + 9 * Nat.clog 2 x.G.n, x.h] ∧ r = 0⌝ *
      Assn.list (c.ctx + 6) [x.G.n, x.G.m, x.dEff, x.lam, x.lam, x.lam + 9 * Nat.clog 2 x.G.n]

def pcWriteCtx1Spec (w : ℕ) : Spec WriteCtx1In where
  pre := fun x args =>
    let c := pcTopCtx x.oG x.bG x.wtG x.h x.G.n x.G.m
    ⌜args = [x.oG, x.bG, x.wtG, x.G.n, x.G.m, x.dEff, x.lam, x.lam + 9 * Nat.clog 2 x.G.n, x.h] ∧
      x.h + pcFixedSpace x.G.n x.G.m < 2 ^ w ∧
      x.oG < 2 ^ w ∧ x.bG < 2 ^ w ∧ x.wtG < 2 ^ w ∧
      x.dEff < 2 ^ w ∧ x.lam + 9 * Nat.clog 2 x.G.n < 2 ^ w⌝ *
      Assn.list c.ctx (List.replicate 12 0)
  post := fun x args r =>
    let c := pcTopCtx x.oG x.bG x.wtG x.h x.G.n x.G.m
    ⌜args = [x.oG, x.bG, x.wtG, x.G.n, x.G.m, x.dEff, x.lam, x.lam + 9 * Nat.clog 2 x.G.n, x.h] ∧
      r = 0⌝ *
      Assn.list c.ctx ((c.toList x.G x.dEff x.lam).take 12)

structure WriteCtx2In where
  G : Graph
  dEff : ℕ
  lam : ℕ
  oG : ℕ
  bG : ℕ
  wtG : ℕ
  h : ℕ

def pcWriteCtx2aSpec (w : ℕ) : Spec WriteCtx2In where
  pre := fun x args =>
    let c := pcTopCtx x.oG x.bG x.wtG x.h x.G.n x.G.m
    ⌜args = [x.G.n, x.G.m, x.h] ∧ x.h + pcFixedSpace x.G.n x.G.m < 2 ^ w⌝ *
      Assn.list (c.ctx + 12) (List.replicate 7 0)
  post := fun x args r =>
    let c := pcTopCtx x.oG x.bG x.wtG x.h x.G.n x.G.m
    ⌜args = [x.G.n, x.G.m, x.h] ∧ r = 0⌝ *
      Assn.list (c.ctx + 12) [c.st1, c.st2, c.md, c.tmpMark, c.tmpMark2, c.parOut, c.parIn]

def pcWriteCtx2bSpec (w : ℕ) : Spec WriteCtx2In where
  pre := fun x args =>
    let c := pcTopCtx x.oG x.bG x.wtG x.h x.G.n x.G.m
    ⌜args = [x.G.n, x.G.m, x.h] ∧ x.h + pcFixedSpace x.G.n x.G.m < 2 ^ w⌝ *
      Assn.list (c.ctx + 19) (List.replicate 8 0)
  post := fun x args r =>
    let c := pcTopCtx x.oG x.bG x.wtG x.h x.G.n x.G.m
    ⌜args = [x.G.n, x.G.m, x.h] ∧ r = 0⌝ *
      Assn.list (c.ctx + 19) [c.piArr, c.nextArr, c.headArr, c.tailArr, c.repArr, c.edgeU, c.edgeV, c.edgeW]

def pcWriteCtx2Spec (w : ℕ) : Spec WriteCtx2In where
  pre := fun x args =>
    let c := pcTopCtx x.oG x.bG x.wtG x.h x.G.n x.G.m
    ⌜args = [x.G.n, x.G.m, x.h] ∧ x.h + pcFixedSpace x.G.n x.G.m < 2 ^ w ∧ 100 < 2 ^ w⌝ *
      Assn.list (c.ctx + 12) (List.replicate 15 0) *
      Assn.list (pcStatePtr x.h x.G.n x.G.m) (List.replicate 3 0)
  post := fun x args r =>
    let c := pcTopCtx x.oG x.bG x.wtG x.h x.G.n x.G.m
    ⌜args = [x.G.n, x.G.m, x.h] ∧ r = 0⌝ *
      Assn.list (c.ctx + 12) ((c.toList x.G x.dEff x.lam).drop 12) *
      Assn.list (pcStatePtr x.h x.G.n x.G.m) [0, 0, pcTankPtr0 x.h x.G.n x.G.m]

structure BuildCtxIn where
  G : Graph
  d : ℕ
  lam : ℕ
  oG : ℕ
  bG : ℕ
  wtG : ℕ
  h : ℕ

def pcBuildCtxSpec (w : ℕ) : Spec BuildCtxIn where
  pre := fun x args =>
    let c := pcTopCtx x.oG x.bG x.wtG x.h x.G.n x.G.m
    ⌜args = [x.oG, x.bG, x.wtG, x.G.n, x.G.m, x.d, x.lam, x.h] ∧
      x.G.IsValid ∧ x.G.IsNonneg ∧ 1 ≤ x.d ∧
      10000 * Real.logb 2 ((x.G.n : ℝ) + 2) ^ 4 ≤ (x.lam : ℝ) ∧
      WordFits pathCoverFit x.G w ∧
      x.h + pathCoverSpace x.G.n x.G.m x.lam < 2 ^ w ∧
      x.oG < 2 ^ w ∧ x.bG < 2 ^ w ∧ x.wtG < 2 ^ w ∧ x.d < 2 ^ w⌝ *
      Assn.list x.wtG (wTargetsNat x.G) *
      Assn.list c.ctx (List.replicate 27 0) *
      Assn.list (pcStatePtr x.h x.G.n x.G.m) (List.replicate 3 0)
  post := fun x args r =>
    let c := pcTopCtx x.oG x.bG x.wtG x.h x.G.n x.G.m
    ⌜args = [x.oG, x.bG, x.wtG, x.G.n, x.G.m, x.d, x.lam, x.h] ∧ r = 0⌝ *
      Assn.list x.wtG (wTargetsNat x.G) *
      Assn.list c.ctx (c.toList x.G (clampD x.G x.d) x.lam) *
      Assn.list (pcStatePtr x.h x.G.n x.G.m) [0, 0, pcTankPtr0 x.h x.G.n x.G.m]

end

theorem pcWriteCtx1a_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some pcWriteCtx1a) :
    Meets w p f ((pcWriteCtx1aSpec w).withCost fun _ _ => 120) := by
  sep_enter x with hfit hoG hbG hwtG
  set c := pcTopCtx x.oG x.bG x.wtG x.h x.G.n x.G.m
  have hctx_eq : c.ctx = x.h + 2 * x.G.n + 49 * x.G.m + 9 := by
    dsimp only [c, pcTopCtx]; unfold graphReverseSpace pcOutBufSize pcNCap pcMCap; omega
  have hfix : x.h + 28 * x.G.n + 86 * x.G.m + 65 < 2 ^ w := by
    unfold pcFixedSpace at hfit; omega
  have hoRev : c.oRev = x.h + 7 + 3 * x.G.m := rfl
  have hbRev : c.bRev = x.h + 7 + x.G.n + 1 + 4 * x.G.m := rfl
  have hwtRev : c.wtRev = x.h + 7 + x.G.n + 1 + 5 * x.G.m := rfl
  sep_run
  have h0 : ctx = c.ctx := by omega
  subst h0
  simp only [Nat.add_sub_cancel_left]
  rw [hoRev_1, hbRev_1, hwtRev_1, hhRev]
  rfl

theorem pcWriteCtx1b_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some pcWriteCtx1b) :
    Meets w p f ((pcWriteCtx1bSpec w).withCost fun _ _ => 120) := by
  sep_enter x with hfit hdEff hbStop
  set c := pcTopCtx x.oG x.bG x.wtG x.h x.G.n x.G.m
  have hctx_eq : c.ctx = x.h + 2 * x.G.n + 49 * x.G.m + 9 := by
    dsimp only [c, pcTopCtx]; unfold graphReverseSpace pcOutBufSize pcNCap pcMCap; omega
  have hfix : x.h + 28 * x.G.n + 86 * x.G.m + 65 < 2 ^ w := by
    unfold pcFixedSpace at hfit; omega
  sep_run

theorem pcWriteCtx1_meets {w : ℕ} {p : Program} {f w1aP w1bP : ℕ}
    (hp : p.procs[f]? = some (pcWriteCtx1 w1aP w1bP))
    (h1a : Meets w p w1aP ((pcWriteCtx1aSpec w).withCost fun _ _ => 120))
    (h1b : Meets w p w1bP ((pcWriteCtx1bSpec w).withCost fun _ _ => 120)) :
    Meets w p f ((pcWriteCtx1Spec w).withCost fun _ _ => 280) := by
  sep_enter x with hfit hoG hbG hwtG hdEff hbStop
  set c := pcTopCtx x.oG x.bG x.wtG x.h x.G.n x.G.m
  have hsplit : Assn.list c.ctx (List.replicate 12 0) =
      Assn.list c.ctx (List.replicate 6 0) * Assn.list (c.ctx + 6) (List.replicate 6 0) := by
    rw [show (12 : ℕ) = 6 + 6 by rfl, list_replicate_split]
  sep_apply hsplit
  sep_step from x
  sep_step from x
  have hjoin : Assn.list c.ctx [x.oG, x.bG, x.wtG, c.oRev, c.bRev, c.wtRev] *
      Assn.list (c.ctx + 6) [x.G.n, x.G.m, x.dEff, x.lam, x.lam, x.lam + 9 * Nat.clog 2 x.G.n] =
      Assn.list c.ctx ((c.toList x.G x.dEff x.lam).take 12) := by
    rw [show (c.toList x.G x.dEff x.lam).take 12 =
      [x.oG, x.bG, x.wtG, c.oRev, c.bRev, c.wtRev] ++
      [x.G.n, x.G.m, x.dEff, x.lam, x.lam, x.lam + 9 * Nat.clog 2 x.G.n] from rfl,
      Assn.list_append]
    rfl
  sep_apply hjoin
  sep_run

theorem pcWriteCtx2a_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some pcWriteCtx2a) :
    Meets w p f ((pcWriteCtx2aSpec w).withCost fun _ _ => 160) := by
  sep_enter x with hfit
  set c := pcTopCtx x.oG x.bG x.wtG x.h x.G.n x.G.m
  have hctx_eq : c.ctx = x.h + 2 * x.G.n + 49 * x.G.m + 9 := by
    dsimp only [c, pcTopCtx]; unfold graphReverseSpace pcOutBufSize pcNCap pcMCap; omega
  have hfix : x.h + 28 * x.G.n + 86 * x.G.m + 65 < 2 ^ w := by
    unfold pcFixedSpace at hfit; omega
  have hst1 : c.st1 = c.ctx + 30 + 3 * x.G.n := rfl
  have hst2 : c.st2 = c.st1 + 7 * x.G.n + 10 := by dsimp only [c, pcTopCtx]; unfold dijStateSize; omega
  have hmd : c.md = c.st2 + 7 * x.G.n + 10 := by dsimp only [c, pcTopCtx]; unfold dijStateSize; omega
  have htm1 : c.tmpMark = c.md + 6 := rfl
  have htm2 : c.tmpMark2 = c.tmpMark + x.G.n := rfl
  have hpo : c.parOut = c.tmpMark2 + x.G.n := rfl
  have hpi : c.parIn = c.parOut + x.G.n := rfl
  sep_step; sep_step; sep_step; sep_step
  have h0 : ctx = c.ctx := by omega
  have e1 : st1 = c.st1 := by omega
  have e2 : st2 = c.st2 := by omega
  have e3 : md = c.md := by omega
  subst h0; subst e1; subst e2; subst e3
  sep_run
  rw [hparIn, hparOut, htmpMark2, htmpMark]
  rfl

theorem pcWriteCtx2b_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some pcWriteCtx2b) :
    Meets w p f ((pcWriteCtx2bSpec w).withCost fun _ _ => 200) := by
  sep_enter x with hfit
  set c := pcTopCtx x.oG x.bG x.wtG x.h x.G.n x.G.m
  have hctx_eq : c.ctx = x.h + 2 * x.G.n + 49 * x.G.m + 9 := by
    dsimp only [c, pcTopCtx]; unfold graphReverseSpace pcOutBufSize pcNCap pcMCap; omega
  have hfix : x.h + 28 * x.G.n + 86 * x.G.m + 65 < 2 ^ w := by
    unfold pcFixedSpace at hfit; omega
  have hpia : c.piArr = x.h + 23 * x.G.n + 49 * x.G.m + 65 := by
    dsimp only [c, pcTopCtx]; unfold graphReverseSpace pcOutBufSize pcNCap pcMCap dijStateSize; omega
  have hnx : c.nextArr = c.piArr + (x.G.n + 8 * x.G.m) := rfl
  have hhd : c.headArr = c.nextArr + (x.G.n + 8 * x.G.m) := rfl
  have htl : c.tailArr = c.headArr + x.G.n := rfl
  have hrp : c.repArr = c.tailArr + x.G.n := rfl
  have heu : c.edgeU = c.repArr + x.G.n := rfl
  have hev : c.edgeV = c.edgeU + 7 * x.G.m := rfl
  have hew : c.edgeW = c.edgeV + 7 * x.G.m := rfl
  sep_step; sep_step; sep_step
  have h0 : ctx = c.ctx := by omega
  have e1 : piArr = c.piArr := by omega
  have e_nc : nCap = x.G.n + 8 * x.G.m := by omega
  subst h0; subst e1; subst e_nc
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  have e_mc : mCap = 7 * x.G.m := by omega
  subst e_mc
  sep_run
  rw [hedgeW, hedgeV, hedgeU, hrepArr, htailArr, hheadArr, hnextArr]
  rfl

theorem pcWriteCtx2_meets {w : ℕ} {p : Program} {f w2aP w2bP : ℕ}
    (hp : p.procs[f]? = some (pcWriteCtx2 w2aP w2bP))
    (h2a : Meets w p w2aP ((pcWriteCtx2aSpec w).withCost fun _ _ => 160))
    (h2b : Meets w p w2bP ((pcWriteCtx2bSpec w).withCost fun _ _ => 200)) :
    Meets w p f ((pcWriteCtx2Spec w).withCost fun _ _ => 450) := by
  sep_enter x with hfit h100
  set c := pcTopCtx x.oG x.bG x.wtG x.h x.G.n x.G.m
  have hsplit : Assn.list (c.ctx + 12) (List.replicate 15 0) =
      Assn.list (c.ctx + 12) (List.replicate 7 0) * Assn.list (c.ctx + 19) (List.replicate 8 0) := by
    rw [show (15 : ℕ) = 7 + 8 by rfl, list_replicate_split, show c.ctx + 12 + 7 = c.ctx + 19 by omega]
  sep_apply hsplit
  sep_step from x
  sep_step from x
  have hjoin : Assn.list (c.ctx + 12) [c.st1, c.st2, c.md, c.tmpMark, c.tmpMark2, c.parOut, c.parIn] *
      Assn.list (c.ctx + 19) [c.piArr, c.nextArr, c.headArr, c.tailArr, c.repArr, c.edgeU, c.edgeV, c.edgeW] =
      Assn.list (c.ctx + 12) ((c.toList x.G x.dEff x.lam).drop 12) := by
    rw [show (c.toList x.G x.dEff x.lam).drop 12 =
      [c.st1, c.st2, c.md, c.tmpMark, c.tmpMark2, c.parOut, c.parIn] ++
      [c.piArr, c.nextArr, c.headArr, c.tailArr, c.repArr, c.edgeU, c.edgeV, c.edgeW] from rfl,
      Assn.list_append]
    rw [show [c.st1, c.st2, c.md, c.tmpMark, c.tmpMark2, c.parOut, c.parIn].length = 7 from rfl,
      show c.ctx + 12 + 7 = c.ctx + 19 by omega]
  sep_apply hjoin
  have hfix : x.h + 3 * x.G.n * x.G.n + 28 * x.G.n + 86 * x.G.m + 65 < 2 ^ w := by
    unfold pcFixedSpace at hfit; omega
  have hst_eq : pcStatePtr x.h x.G.n x.G.m = x.h + 2 * x.G.n + 49 * x.G.m + 36 := rfl
  have htk_eq : pcTankPtr0 x.h x.G.n x.G.m = x.h + 3 * x.G.n * x.G.n + 28 * x.G.n + 86 * x.G.m + 65 := by
    unfold pcTankPtr0 pcFixedSpace; omega
  sep_run

theorem pcBuildCtx_meets {w : ℕ} {p : Program} {f clogP maxP w1P w2P : ℕ}
    (hp : p.procs[f]? = some (pcBuildCtx clogP maxP w1P w2P))
    (hclog : Meets w p clogP ((pcClog2Spec w).withCost fun x _ => 30 * Nat.clog 2 x + 30))
    (hmax : Meets w p maxP (maxArrSpec.withCost fun xs _ => 35 * xs.length + 25))
    (hw1 : Meets w p w1P ((pcWriteCtx1Spec w).withCost fun _ _ => 280))
    (hw2 : Meets w p w2P ((pcWriteCtx2Spec w).withCost fun _ _ => 450)) :
    Meets w p f ((pcBuildCtxSpec w).withCost fun x _ => 35 * x.G.m + 30 * lg x.G.n + 900) := by
  sep_enter x with hv hnn hd1 hlam hwf hfit hoG hbG hwtG hd_lt
  obtain ⟨hw1_lt, h2n, _, hrad, hbm, _⟩ := wordFits_pc_bounds (d := x.d) hv hlam hwf hfit
  have h2n0 : 2 * x.G.n < 2 ^ w := by omega
  have hwt_len : (wTargetsNat x.G).length = x.G.m := length_wTargetsNat_eq hv.1
  have hmax_eq : (wTargetsNat x.G).foldr max 0 = x.G.maxWeight :=
    foldr_max_wTargetsNat_eq_maxWeight hv hnn
  have hfix_lt : x.h + pcFixedSpace x.G.n x.G.m < 2 ^ w := by
    unfold pathCoverSpace at hfit; omega
  have hbStop_lt : x.lam + 9 * Nat.clog 2 x.G.n < 2 ^ w := by
    have hcl := clog_le_lg x.G.n
    have hlg1 := lg_pos x.G.n
    have h1 : x.lam + 9 * Nat.clog 2 x.G.n ≤ 10 * (x.lam + 1) * lg x.G.n := by
      have hl1 : x.lam ≤ (x.lam + 1) * lg x.G.n := le_trans (by omega) (Nat.le_mul_of_pos_right _ hlg1)
      have hl2 : Nat.clog 2 x.G.n ≤ (x.lam + 1) * lg x.G.n :=
        le_trans hcl (Nat.le_mul_of_pos_left _ (by omega))
      have hexp : 10 * (x.lam + 1) * lg x.G.n = (x.lam + 1) * lg x.G.n + 9 * ((x.lam + 1) * lg x.G.n) := by ring
      omega
    have h2 : 10 * (x.lam + 1) * lg x.G.n ≤ pcTankRem x.G.n x.G.m x.lam := by
      unfold pcTankRem
      have hmul := Nat.mul_le_mul_right ((x.lam + 1) * lg x.G.n) (show 10 ≤ 7040 * (x.G.n + x.G.m + 1) by omega)
      have heq1 : 10 * ((x.lam + 1) * lg x.G.n) = 10 * (x.lam + 1) * lg x.G.n := by ring
      have heq2 : 7040 * (x.G.n + x.G.m + 1) * ((x.lam + 1) * lg x.G.n) =
          7040 * (x.G.n + x.G.m + 1) * (x.lam + 1) * lg x.G.n := by ring
      omega
    unfold pathCoverSpace at hfit; omega
  have h100_lt : 100 < 2 ^ w := by
    have h1 : 32 ≤ (x.G.n + 2) ^ 5 :=
      le_trans (by norm_num : 32 ≤ 2 ^ 5) (Nat.pow_le_pow_left (by omega : 2 ≤ x.G.n + 2) 5)
    have h2 : 32 ≤ (x.G.maxWeight + 2) ^ 5 :=
      le_trans (by norm_num : 32 ≤ 2 ^ 5) (Nat.pow_le_pow_left (by omega : 2 ≤ x.G.maxWeight + 2) 5)
    have hw5 : 1024 ≤ (x.G.n + 2) ^ 5 * (x.G.maxWeight + 2) ^ 5 := Nat.mul_le_mul h1 h2
    unfold WordFits pathCoverFit at hwf; omega
  have hdBound_lt : x.G.n * x.G.maxWeight + 1 < 2 ^ w := by omega
  have hdEff_lt : clampD x.G x.d < 2 ^ w := by
    have : clampD x.G x.d ≤ x.G.n * x.G.maxWeight + 1 := Nat.min_le_right _ _
    omega
  set c := pcTopCtx x.oG x.bG x.wtG x.h x.G.n x.G.m
  have hsplit27 : Assn.list c.ctx (List.replicate 27 0) =
      Assn.list c.ctx (List.replicate 12 0) * Assn.list (c.ctx + 12) (List.replicate 15 0) := by
    rw [show (27 : ℕ) = 12 + 15 by rfl, list_replicate_split]
  sep_apply hsplit27
  sep_step from x.G.n
  sep_step from (wTargetsNat x.G)
  rw [hmax_eq] at hmaxW
  subst hmaxW
  subst hcln
  sep_step
  subst hdBound
  sep_step
  have hcl_le : Nat.clog 2 x.G.n ≤ lg x.G.n := clog_le_lg x.G.n
  have hjoin : Assn.list c.ctx ((c.toList x.G (clampD x.G x.d) x.lam).take 12) *
      Assn.list (c.ctx + 12) ((c.toList x.G (clampD x.G x.d) x.lam).drop 12) =
      Assn.list c.ctx (c.toList x.G (clampD x.G x.d) x.lam) := by
    have hlen12 : ((c.toList x.G (clampD x.G x.d) x.lam).take 12).length = 12 := by simp
    conv_rhs => rw [← List.take_append_drop 12 (c.toList x.G (clampD x.G x.d) x.lam)]
    rw [Assn.list_append, hlen12]
  sep_step
  · -- `d < dBound`, so `clampD G d = d`
    have hclamp : clampD x.G x.d = x.d := Nat.min_eq_left (le_of_lt hcond)
    sep_step
    sep_step
    let w1In : WriteCtx1In := ⟨x.G, x.d, x.lam, x.oG, x.bG, x.wtG, x.h⟩
    let w2In : WriteCtx2In := ⟨x.G, x.d, x.lam, x.oG, x.bG, x.wtG, x.h⟩
    sep_step from w1In
    sep_step from w2In
    have hjoin' : Assn.list c.ctx ((c.toList x.G x.d x.lam).take 12) *
        Assn.list (c.ctx + 12) ((c.toList x.G x.d x.lam).drop 12) =
        Assn.list c.ctx (c.toList x.G (clampD x.G x.d) x.lam) := by
      conv_lhs => rw [← hclamp]
      exact hjoin
    sep_apply hjoin'
    sep_run
  · -- `¬ (d < dBound)`, so `clampD G d = dBound`
    have hclamp : clampD x.G x.d = x.G.n * x.G.maxWeight + 1 := Nat.min_eq_right (by omega)
    sep_step
    sep_step
    let w1In : WriteCtx1In := ⟨x.G, x.G.n * x.G.maxWeight + 1, x.lam, x.oG, x.bG, x.wtG, x.h⟩
    let w2In : WriteCtx2In := ⟨x.G, x.G.n * x.G.maxWeight + 1, x.lam, x.oG, x.bG, x.wtG, x.h⟩
    sep_step from w1In
    sep_step from w2In
    have hjoin' : Assn.list c.ctx ((c.toList x.G (x.G.n * x.G.maxWeight + 1) x.lam).take 12) *
        Assn.list (c.ctx + 12) ((c.toList x.G (x.G.n * x.G.maxWeight + 1) x.lam).drop 12) =
        Assn.list c.ctx (c.toList x.G (clampD x.G x.d) x.lam) := by
      conv_lhs => rw [← hclamp]
      exact hjoin
    sep_apply hjoin'
    sep_run

/-! ## Procedure 5: `pcTopRun` (reverse + buildCtx + ssInitAll + `pcRec`) -/

@[expose] public section

/-- Build `Grev`, initialize context/state/sparse-set, and execute `pcRec` on `Finset.range n`. -/
wram_def pcTopRun (revP buildCtxP initAllP recP : ℕ) (oG, bG, wtG, n, m, d, lam, h) {
  hRev := h + 7
  x := revP(oG, bG, wtG, n, m, hRev)
  x := buildCtxP(oG, bG, wtG, n, m, d, lam, h)
  oRev := hRev + 3 * m
  ctx := h + 2 * n + 49 * m + 9
  state := ctx + 27
  ssBase := state + 3
  degAll := initAllP(oG, oRev, ssBase, n)
  framePtr := h + 28 * n + 86 * m + 65
  x := recP(ctx, state, ssBase, n, degAll, framePtr)
  return 0
}

structure PcTopRunIn where
  G : Graph
  d : ℕ
  lam : ℕ
  oG : ℕ
  bG : ℕ
  wtG : ℕ
  h : ℕ

structure PcTopRunOut (G : Graph) (d lam : ℕ) where
  pis : List ℕ
  reps : List ℕ
  edges : List (ℕ × ℕ × ℕ)
  tankPtr1 : ℕ

def pcTopRunSpec (w : ℕ) : Spec PcTopRunIn where
  pre := fun x args =>
    let c := pcTopCtx x.oG x.bG x.wtG x.h x.G.n x.G.m
    ⌜args = [x.oG, x.bG, x.wtG, x.G.n, x.G.m, x.d, x.lam, x.h] ∧
      x.G.IsValid ∧ x.G.IsNonneg ∧ 1 ≤ x.d ∧
      10000 * Real.logb 2 ((x.G.n : ℝ) + 2) ^ 4 ≤ (x.lam : ℝ) ∧
      WordFits pathCoverFit x.G w ∧
      x.h + pathCoverSpace x.G.n x.G.m x.lam < 2 ^ w ∧
      x.oG < 2 ^ w ∧ x.bG < 2 ^ w ∧ x.wtG < 2 ^ w ∧ x.d < 2 ^ w⌝ *
      wadjNat x.oG x.bG x.wtG x.G *
      Assn.free (x.h + 7) (graphReverseSpace x.G.n x.G.m) *
      Assn.list c.ctx (List.replicate 27 0) *
      Assn.list (pcStatePtr x.h x.G.n x.G.m) (List.replicate 3 0) *
      Assn.list (pcSSBase x.h x.G.n x.G.m) (List.replicate (3 * x.G.n) 0) *
      pcScratch c x.G.n *
      Assn.list c.piArr (List.replicate (pcNCap x.G.n x.G.m) 0) *
      Assn.list c.nextArr (List.replicate (pcNCap x.G.n x.G.m) 0) *
      Assn.list c.headArr (List.replicate x.G.n 0) *
      Assn.list c.tailArr (List.replicate x.G.n 0) *
      Assn.list c.repArr (List.replicate x.G.n 0) *
      Assn.list c.edgeU (List.replicate (pcMCap x.G.m) 0) *
      Assn.list c.edgeV (List.replicate (pcMCap x.G.m) 0) *
      Assn.list c.edgeW (List.replicate (pcMCap x.G.m) 0) *
      Assn.list (pcFramePtr x.h x.G.n x.G.m) (List.replicate (x.G.n * (3 * x.G.n)) 0) *
      Assn.list (pcTankPtr0 x.h x.G.n x.G.m) (List.replicate (pcTankRem x.G.n x.G.m x.lam) 0)
  post := fun x args r =>
    let c := pcTopCtx x.oG x.bG x.wtG x.h x.G.n x.G.m
    ⨆ (res : PcTopRunOut x.G x.d x.lam),
      let G' : Graph := ⟨res.pis.length, castEdges res.edges⟩
      ⌜args = [x.oG, x.bG, x.wtG, x.G.n, x.G.m, x.d, x.lam, x.h] ∧ r = 0 ∧
        res.pis.length ≤ pcNCap x.G.n x.G.m ∧
        res.edges.length ≤ pcMCap x.G.m ∧
        res.reps.length = x.G.n ∧
        G'.IsNonneg ∧
        IsPathCoverOutput 100 x.G G' (fun v => res.pis.getD v 0) (fun v => res.reps.getD v 0) x.d x.lam⌝ *
      wadjNat x.oG x.bG x.wtG x.G *
      Assn.list (pcStatePtr x.h x.G.n x.G.m) [res.pis.length, res.edges.length, res.tankPtr1] *
      Assn.list c.piArr res.pis *
      Assn.list c.repArr res.reps *
      Assn.list c.edgeU (res.edges.map (·.1)) *
      Assn.list c.edgeV (res.edges.map (·.2.1)) *
      Assn.list c.edgeW (res.edges.map (·.2.2)) *
      Assn.gc

end

private theorem pcTopRun_preRec {w K : ℕ} {x : PcTopRunIn}
    (hv : x.G.IsValid) (hnn : x.G.IsNonneg) (hd1 : 1 ≤ x.d)
    (hlam : 10000 * Real.logb 2 ((x.G.n : ℝ) + 2) ^ 4 ≤ (x.lam : ℝ))
    (hwf : WordFits pathCoverFit x.G w)
    (hfit : x.h + pathCoverSpace x.G.n x.G.m x.lam < 2 ^ w)
    (hGrev : SameGraph (csrReverse x.G) x.G.reverse) :
    let c := pcTopCtx x.oG x.bG x.wtG x.h x.G.n x.G.m
    let bud := 110 * K * pathCoverCost x.G x.lam
    let rIn : PcRecIn := {
      G := x.G, Grev := csrReverse x.G, dEff := clampD x.G x.d, lam := x.lam,
      nCap := pcNCap x.G.n x.G.m, mCap := pcMCap x.G.m, c := c,
      state := pcStatePtr x.h x.G.n x.G.m, ssBase := pcSSBase x.h x.G.n x.G.m,
      framePtr := pcFramePtr x.h x.G.n x.G.m, A := Finset.range x.G.n,
      pis0 := [], nexts0 := List.replicate (pcNCap x.G.n x.G.m) 0,
      heads0 := List.replicate x.G.n 0, tails0 := List.replicate x.G.n 0,
      reps0 := List.replicate x.G.n 0, buckets0 := fun _ => [],
      edges0 := [], tankPtr0 := pcTankPtr0 x.h x.G.n x.G.m,
      tankRem0 := pcTankRem x.G.n x.G.m x.lam, budget := bud }
    PcRecPrePure w K rIn
      [c.ctx, pcStatePtr x.h x.G.n x.G.m, pcSSBase x.h x.G.n x.G.m,
       (Finset.range x.G.n).card, x.G.degSum (Finset.range x.G.n), pcFramePtr x.h x.G.n x.G.m] := by
  intro c bud rIn
  obtain ⟨hw1, _, h2m_sq, hrad, hbm, _⟩ := wordFits_pc_bounds hv hlam hwf hfit
  have hss_fit : pcSSBase x.h x.G.n x.G.m + 3 * x.G.n < 2 ^ w := by
    unfold pathCoverSpace pcFixedSpace at hfit; unfold pcSSBase; omega
  have hctxV : PcCtxValid w x.G (csrReverse x.G) (clampD x.G x.d) x.lam
      (pcNCap x.G.n x.G.m) (pcMCap x.G.m) c := by
    refine ⟨hv, hnn, hGrev, ?_, Nat.min_le_right _ _, hlam, ?_, ?_, hw1, h2m_sq, hrad, hbm, ?_, ?_, ?_⟩
    · unfold clampD; omega
    · unfold pathCoverSpace pcFixedSpace at hfit; unfold pcNCap; omega
    · unfold pathCoverSpace pcFixedSpace at hfit; unfold pcMCap; omega
    · unfold pathCoverSpace pcFixedSpace at hfit
      dsimp only [c, pcTopCtx]; unfold dijStateSize graphReverseSpace pcOutBufSize pcNCap pcMCap; omega
    · unfold pathCoverSpace pcFixedSpace at hfit
      dsimp only [c, pcTopCtx]; unfold dijStateSize graphReverseSpace pcOutBufSize pcNCap pcMCap; omega
    · unfold pathCoverSpace pcFixedSpace at hfit
      dsimp only [c, pcTopCtx]; unfold dijStateSize graphReverseSpace pcOutBufSize pcNCap pcMCap; omega
  refine ⟨rfl, hctxV, Finset.Subset.refl _, by simp [rIn], by simp [rIn],
    validBuckets_zero x.G.n (pcNCap x.G.n x.G.m),
    fun _ _ _ h => by simp [rIn] at h,
    fun _ _ => rfl, hss_fit, ?_, ?_, fun chs => ?_⟩
  · have h3n2 : x.G.n * (3 * x.G.n) = 3 * x.G.n * x.G.n := by ring
    dsimp only [rIn]; rw [Finset.card_range, h3n2]
    unfold pathCoverSpace pcFixedSpace at hfit; unfold pcFramePtr; omega
  · dsimp only [rIn]; unfold pathCoverSpace at hfit; unfold pcTankPtr0; omega
  · obtain ⟨hnB, hmB, htkB, hrecB⟩ := pcTop_model_bounds (K := K) hv hnn hlam chs
    simp only [rIn, List.length_nil, Nat.zero_add]
    exact ⟨hnB, hmB, htkB, hrecB⟩

private theorem pcTopRun_cost_ge (K Kinit : ℕ) (G : Graph) (lam : ℕ) :
    110 * K * pathCoverCost G lam + (210 * G.m + 90 * G.n + 250 + graphReverseSpace G.n G.m) +
      (35 * G.m + 30 * lg G.n + 900) + Kinit * (G.n + 1) + 250 ≤
      (110 * K + Kinit + 1500) * pathCoverCost G lam := by
  have hlg1 : 1 ≤ lg G.n := lg_pos G.n
  have hsq1 : 1 ≤ Nat.sqrt lam + 1 := by omega
  have hpc_ge_nm : G.n + G.m + 1 ≤ pathCoverCost G lam := by
    unfold pathCoverCost
    have h1 : 1 ≤ (Nat.sqrt lam + 1) * lg G.n ^ 2 := Nat.mul_pos hsq1 (by positivity)
    calc G.n + G.m + 1 = (G.n + G.m + 1) * 1 := by ring
      _ ≤ (G.n + G.m + 1) * ((Nat.sqrt lam + 1) * lg G.n ^ 2) := Nat.mul_le_mul_left _ h1
      _ = (G.n + G.m + 1) * (Nat.sqrt lam + 1) * lg G.n ^ 2 := by ring
  have hpc_ge_lg : lg G.n ≤ pathCoverCost G lam := by
    unfold pathCoverCost
    have h1 : 1 ≤ (G.n + G.m + 1) * (Nat.sqrt lam + 1) := Nat.mul_pos (by omega) hsq1
    have h2 : lg G.n ≤ lg G.n ^ 2 := by nlinarith
    calc lg G.n = 1 * lg G.n := by ring
      _ ≤ ((G.n + G.m + 1) * (Nat.sqrt lam + 1)) * lg G.n ^ 2 := Nat.mul_le_mul h1 h2
      _ = (G.n + G.m + 1) * (Nat.sqrt lam + 1) * lg G.n ^ 2 := by ring
  have hKinit_le : Kinit * (G.n + 1) ≤ Kinit * pathCoverCost G lam :=
    Nat.mul_le_mul_left Kinit (by omega)
  have hexp : (110 * K + Kinit + 1500) * pathCoverCost G lam =
      110 * K * pathCoverCost G lam + Kinit * pathCoverCost G lam + 1500 * pathCoverCost G lam := by ring
  unfold graphReverseSpace
  omega

private theorem wordFits_100_lt {G : Graph} {w : ℕ} (hwf : WordFits pathCoverFit G w) :
    100 < 2 ^ w := by
  have h1 : 32 ≤ (G.n + 2) ^ 5 :=
    le_trans (by norm_num : 32 ≤ 2 ^ 5) (Nat.pow_le_pow_left (by omega : 2 ≤ G.n + 2) 5)
  have h2 : 32 ≤ (G.maxWeight + 2) ^ 5 :=
    le_trans (by norm_num : 32 ≤ 2 ^ 5) (Nat.pow_le_pow_left (by omega : 2 ≤ G.maxWeight + 2) 5)
  have hw5 : 1024 ≤ (G.n + 2) ^ 5 * (G.maxWeight + 2) ^ 5 := Nat.mul_le_mul h1 h2
  unfold WordFits pathCoverFit at hwf; omega

attribute [local irreducible] wadjNat offsets targets wTargetsNat outAdj pcScratch sparseSet in
theorem pcTopRun_meets {w K Kinit : ℕ} {p : Program} {f revP buildCtxP initAllP recP : ℕ}
    (hp : p.procs[f]? = some (pcTopRun revP buildCtxP initAllP recP))
    (hrev : Meets w p revP ((graphReverseNatSpec w).withCost fun x _ => 210 * x.1.m + 90 * x.1.n + 250))
    (hbc : Meets w p buildCtxP ((pcBuildCtxSpec w).withCost fun x _ => 35 * x.G.m + 30 * lg x.G.n + 900))
    (hinit : Meets w p initAllP ((ssInitAllSpec w).withCost fun x _ => Kinit * (x.1.n + 1)))
    (hrec : Meets w p recP (pcRecSpec w K)) :
    Meets w p f ((pcTopRunSpec w).withCost fun x _ =>
      (110 * K + Kinit + 1500) * pathCoverCost x.G x.lam) := by
  sep_enter x with hv hnn hd1 hlam hwf hfit hoG hbG hwtG hd_lt
  set c := pcTopCtx x.oG x.bG x.wtG x.h x.G.n x.G.m
  obtain ⟨hw1, h2n, _, _, _, h2m1⟩ := wordFits_pc_bounds (d := x.d) hv hlam hwf hfit
  have hev : EdgesValid x.G := hv.1
  have hfix : x.h + 28 * x.G.n + 86 * x.G.m + 65 < 2 ^ w := by
    unfold pathCoverSpace pcFixedSpace at hfit; omega
  have h100 : 100 < 2 ^ w := wordFits_100_lt hwf
  have hrev_fit : x.h + 7 + graphReverseSpace x.G.n x.G.m < 2 ^ w := by
    unfold pathCoverSpace pcFixedSpace at hfit
    unfold graphReverseSpace; omega
  have hrevF := graphReverseNatFree_meets hrev
  -- 1. `graphReverse`
  sep_step
  sep_step from x.G
  have hGrev : SameGraph (csrReverse x.G) x.G.reverse := by assumption
  -- 2. `pcBuildCtx`
  sep_apply wadjNat_eq x.oG x.bG x.wtG x.G
  let bcIn : BuildCtxIn := ⟨x.G, x.d, x.lam, x.oG, x.bG, x.wtG, x.h⟩
  sep_step from bcIn
  -- 3. `ssInitAll`
  have hGrev_n : (csrReverse x.G).n = x.G.n := hGrev.1
  have hss_fit : pcSSBase x.h x.G.n x.G.m + 3 * x.G.n < 2 ^ w := by
    unfold pathCoverSpace pcFixedSpace at hfit; unfold pcSSBase; omega
  have hctx_eq : c.ctx = x.h + 2 * x.G.n + 49 * x.G.m + 9 := by
    dsimp only [c, pcTopCtx]; unfold graphReverseSpace pcOutBufSize pcNCap pcMCap; omega
  have hst_eq : pcStatePtr x.h x.G.n x.G.m = c.ctx + 27 := by
    unfold pcStatePtr; omega
  have hss_eq : pcSSBase x.h x.G.n x.G.m = pcStatePtr x.h x.G.n x.G.m + 3 := by
    unfold pcSSBase pcStatePtr; omega
  sep_step; sep_step
  have hoRev_c : oRev = c.oRev := by dsimp only [c, pcTopCtx]; omega
  have hctx_c : ctx = c.ctx := by omega
  subst hoRev_c; subst hctx_c
  sep_step; sep_step
  have hrev_wadj_eq :
      wadjNat (x.h + 7 + 3 * x.G.m) (x.h + 7 + x.G.n + 1 + 4 * x.G.m)
        (x.h + 7 + x.G.n + 1 + 5 * x.G.m) (csrReverse x.G) =
      wadjNat c.oRev c.bRev c.wtRev (csrReverse x.G) := rfl
  sep_apply hrev_wadj_eq
  sep_apply wadjNat_eq c.oRev c.bRev c.wtRev (csrReverse x.G)
  have hrev_off_eq : Assn.list c.oRev (offsets (csrReverse x.G).n (outAdj (csrReverse x.G))) =
      Assn.list c.oRev (offsets x.G.n (outAdj (csrReverse x.G))) := by rw [hGrev_n]
  sep_apply hrev_off_eq
  sep_step from (x.G, csrReverse x.G)
  sep_apply hrev_off_eq.symm
  have hss_eq_c : sparseSet (c.ctx + 27 + 3) x.G.n (Finset.range x.G.n) =
      sparseSet (pcSSBase x.h x.G.n x.G.m) x.G.n (Finset.range x.G.n) := by
    rw [show c.ctx + 27 + 3 = pcSSBase x.h x.G.n x.G.m by omega]
  sep_apply hss_eq_c
  sep_apply (wadjNat_eq c.oRev c.bRev c.wtRev (csrReverse x.G)).symm
  sep_apply (wadjNat_eq x.oG x.bG x.wtG x.G).symm
  -- 4. Assemble `PcRecIn` and call `pcRec`
  sep_step
  set bud := 110 * K * pathCoverCost x.G x.lam
  let rIn : PcRecIn := {
    G := x.G, Grev := csrReverse x.G, dEff := clampD x.G x.d, lam := x.lam,
    nCap := pcNCap x.G.n x.G.m, mCap := pcMCap x.G.m, c := c,
    state := pcStatePtr x.h x.G.n x.G.m, ssBase := pcSSBase x.h x.G.n x.G.m,
    framePtr := pcFramePtr x.h x.G.n x.G.m, A := Finset.range x.G.n,
    pis0 := [], nexts0 := List.replicate (pcNCap x.G.n x.G.m) 0,
    heads0 := List.replicate x.G.n 0, tails0 := List.replicate x.G.n 0,
    reps0 := List.replicate x.G.n 0, buckets0 := fun _ => [],
    edges0 := [], tankPtr0 := pcTankPtr0 x.h x.G.n x.G.m,
    tankRem0 := pcTankRem x.G.n x.G.m x.lam, budget := bud }
  have hpreRec : PcRecPrePure w K rIn
      [c.ctx, pcStatePtr x.h x.G.n x.G.m, pcSSBase x.h x.G.n x.G.m,
       (Finset.range x.G.n).card, x.G.degSum (Finset.range x.G.n), pcFramePtr x.h x.G.n x.G.m] :=
    pcTopRun_preRec hv hnn hd1 hlam hwf hfit hGrev
  have hro_eq :
      Assn.list (pcTopCtx x.oG x.bG x.wtG x.h x.G.n x.G.m).ctx
        ((pcTopCtx x.oG x.bG x.wtG x.h x.G.n x.G.m).toList x.G (clampD x.G x.d) x.lam) *
      wadjNat x.oG x.bG x.wtG x.G * wadjNat c.oRev c.bRev c.wtRev (csrReverse x.G) =
      pcReadOnly c x.G (csrReverse x.G) (clampD x.G x.d) x.lam := rfl
  have har_eq :
      Assn.list c.piArr (List.replicate (pcNCap x.G.n x.G.m) 0) *
      Assn.list c.nextArr (List.replicate (pcNCap x.G.n x.G.m) 0) *
      Assn.list c.headArr (List.replicate x.G.n 0) *
      Assn.list c.tailArr (List.replicate x.G.n 0) *
      Assn.list c.repArr (List.replicate x.G.n 0) *
      Assn.list c.edgeU (List.replicate (pcMCap x.G.m) 0) *
      Assn.list c.edgeV (List.replicate (pcMCap x.G.m) 0) *
      Assn.list c.edgeW (List.replicate (pcMCap x.G.m) 0) *
      Assn.list (pcStatePtr x.h x.G.n x.G.m) [0, 0, pcTankPtr0 x.h x.G.n x.G.m] =
      pcArena c (pcNCap x.G.n x.G.m) (pcMCap x.G.m) (pcStatePtr x.h x.G.n x.G.m)
        rIn.pis0 rIn.nexts0 rIn.heads0 rIn.tails0 rIn.reps0 rIn.edges0 rIn.tankPtr0 := by
    simp [pcArena, rIn]
  dsimp only [bcIn]
  sep_apply hro_eq
  sep_apply har_eq
  have hcard_eq : (Finset.range x.G.n).card = x.G.n := Finset.card_range x.G.n
  have hfr_eq : Assn.list (pcFramePtr x.h x.G.n x.G.m) (List.replicate (x.G.n * (3 * x.G.n)) 0) =
      Assn.list rIn.framePtr (List.replicate (rIn.A.card * (3 * rIn.G.n)) 0) := by
    dsimp only [rIn]; rw [hcard_eq]
  sep_apply hfr_eq
  have hcost_ge : bud + (210 * x.G.m + 90 * x.G.n + 250 + graphReverseSpace x.G.n x.G.m) +
      (35 * x.G.m + 30 * lg x.G.n + 900) +
      Kinit * (x.G.n + 1) + 250 ≤ (110 * K + Kinit + 1500) * pathCoverCost x.G x.lam :=
    pcTopRun_cost_ge K Kinit x.G x.lam
  have hst_c' : state = pcStatePtr x.h x.G.n x.G.m := by clear * - hstate hst_eq; omega
  have hss_c' : state + 3 = pcSSBase x.h x.G.n x.G.m := by clear * - hst_c' hss_eq; omega
  have hfr_c' : framePtr = pcFramePtr x.h x.G.n x.G.m := by
    unfold pcFramePtr; clear * - hframePtr; omega
  have hpreRec' : PcRecPrePure w K rIn [c.ctx, state, state + 3, x.G.n, degAll, framePtr] := by
    have hargs_eq : [c.ctx, state, state + 3, x.G.n, degAll, framePtr] =
        [c.ctx, pcStatePtr x.h x.G.n x.G.m, pcSSBase x.h x.G.n x.G.m,
         (Finset.range x.G.n).card, x.G.degSum (Finset.range x.G.n), pcFramePtr x.h x.G.n x.G.m] := by
      simp only [List.cons.injEq, true_and, and_true, Finset.card_range]
      exact ⟨hst_c', hss_c', hdegAll, hfr_c'⟩
    rw [hargs_eq]; exact hpreRec
  sep_step from rIn
  rename PcRecOut _ _ _ => outRec
  have hslice := h.2.2.1
  have hslice0 : ArenaSlice x.G (Finset.range x.G.n) 0 outRec.newPis outRec.newEdges
      (fun _ => []) outRec.buckets1 (List.replicate x.G.n 0) outRec.reps1
      (pathCoverAt x.G (clampD x.G x.d : ℝ) (x.lam : ℝ) outRec.chs [] (Finset.range x.G.n))
      outRec.σ := hslice
  have hpcOut := arenaSlice_to_isPathCoverOutput hv hnn hlam hslice0
  have hmodB := pcTop_model_bounds (K := K) hv hnn hlam outRec.chs
  have hpis_le : outRec.newPis.length ≤ pcNCap x.G.n x.G.m := by
    rw [hslice0.1]; exact hmodB.1
  have hedges_le : outRec.newEdges.length ≤ pcMCap x.G.m := by
    rw [hslice0.edges_length]; exact hmodB.2.1
  have hreps_len : outRec.reps1.length = x.G.n := hslice0.2.2.2.2.2.2.1
  -- Unpack `pcReadOnly` and `pcArena` to expose the output lists and discard scratch into `Assn.gc`
  sep_apply (show pcReadOnly c x.G (csrReverse x.G) (clampD x.G x.d) x.lam =
      Assn.list c.ctx (c.toList x.G (clampD x.G x.d) x.lam) *
      wadjNat x.oG x.bG x.wtG x.G * wadjNat c.oRev c.bRev c.wtRev (csrReverse x.G) from rfl)
  sep_apply (show pcArena c (pcNCap x.G.n x.G.m) (pcMCap x.G.m) (pcStatePtr x.h x.G.n x.G.m)
      ([] ++ outRec.newPis) outRec.nexts1 outRec.heads1 outRec.tails1 outRec.reps1
      ([] ++ outRec.newEdges) (pcTankPtr0 x.h x.G.n x.G.m + outRec.tankUsed) =
      Assn.list c.piArr (outRec.newPis ++ List.replicate (pcNCap x.G.n x.G.m - outRec.newPis.length) 0) *
      Assn.list c.nextArr outRec.nexts1 *
      Assn.list c.headArr outRec.heads1 *
      Assn.list c.tailArr outRec.tails1 *
      Assn.list c.repArr outRec.reps1 *
      Assn.list c.edgeU (outRec.newEdges.map (·.1) ++ List.replicate (pcMCap x.G.m - outRec.newEdges.length) 0) *
      Assn.list c.edgeV (outRec.newEdges.map (·.2.1) ++ List.replicate (pcMCap x.G.m - outRec.newEdges.length) 0) *
      Assn.list c.edgeW (outRec.newEdges.map (·.2.2) ++ List.replicate (pcMCap x.G.m - outRec.newEdges.length) 0) *
      Assn.list (pcStatePtr x.h x.G.n x.G.m)
        [outRec.newPis.length, outRec.newEdges.length, pcTankPtr0 x.h x.G.n x.G.m + outRec.tankUsed] by
    simp [pcArena])
  sep_apply Assn.list_append c.piArr outRec.newPis _
  sep_apply Assn.list_append c.edgeU (outRec.newEdges.map (·.1)) _
  sep_apply Assn.list_append c.edgeV (outRec.newEdges.map (·.2.1)) _
  sep_apply Assn.list_append c.edgeW (outRec.newEdges.map (·.2.2)) _
  -- Discard `pcScratch`, `sparseSet`, `wadjNat Grev`, etc. into `Assn.gc`
  have hnd_wadjR : wadjNat c.oRev c.bRev c.wtRev (csrReverse x.G) ≤ Assn.gc := by
    unfold wadjNat; exact ((Assn.noDebt_list _ _).mul (Assn.noDebt_list _ _)).mul (Assn.noDebt_list _ _)
  have hnd_scr : pcScratch c x.G.n ≤ Assn.gc := by
    unfold pcScratch
    exact ((((((Assn.noDebt_list _ _).mul (Assn.noDebt_list _ _)).mul (Assn.noDebt_list _ _)).mul
      (Assn.noDebt_list _ _)).mul (Assn.noDebt_list _ _)).mul (Assn.noDebt_list _ _)).mul
      (Assn.noDebt_list _ _)
  have hnd_ss : sparseSet (pcSSBase x.h x.G.n x.G.m) x.G.n (Finset.range x.G.n) ≤ Assn.gc := by
    unfold sparseSet sparseSetAt
    refine Assn.noDebt_iSup fun raw => ?_
    exact (((Assn.noDebt_pure _).mul (Assn.noDebt_list _ _)).mul (Assn.noDebt_list _ _)).mul
      (Assn.noDebt_list _ _)
  sep_apply hnd_wadjR
  sep_apply hnd_scr
  sep_apply hnd_ss
  let res : PcTopRunOut x.G x.d x.lam :=
    ⟨outRec.newPis, outRec.reps1, outRec.newEdges, pcTankPtr0 x.h x.G.n x.G.m + outRec.tankUsed⟩
  refine SE.ret (EvalsTo.const (by omega)) rfl rfl ?_
  refine le_trans ?_ (Assn.mul_le_mul_of_le (Assn.le_iSup_of res le_rfl) le_rfl)
  dsimp only [argRegs, List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.getD_some, Expr.size, bcIn, rIn, res]
  sep_entail
  · exact hpcOut.1
  · exact hpcOut.2

/-! ## Procedure 6: `pcWriteHeader` and `pcTopFinish` -/

@[expose] public section

/-- Write the 7-word output header `[n', m', o', b', wt', piArr, repArr]` at `h`. -/
wram_def pcWriteHeader (h, n', m', o', b', wt', piArr, repArr) {
  mem[h] := n'
  mem[h + 1] := m'
  mem[h + 2] := o'
  mem[h + 3] := b'
  mem[h + 4] := wt'
  mem[h + 5] := piArr
  mem[h + 6] := repArr
  return 0
}

def pcWriteHeaderSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (h, n', m', o', b', wt', piArr, repArr) args =>
    ⌜args = [h, n', m', o', b', wt', piArr, repArr] ∧
      h + 7 < 2 ^ w ∧ n' < 2 ^ w ∧ m' < 2 ^ w ∧ o' < 2 ^ w ∧
      b' < 2 ^ w ∧ wt' < 2 ^ w ∧ piArr < 2 ^ w ∧ repArr < 2 ^ w⌝ *
      Assn.list h (List.replicate 7 0)
  post := fun (h, n', m', o', b', wt', piArr, repArr) args r =>
    ⌜args = [h, n', m', o', b', wt', piArr, repArr] ∧ r = 0⌝ *
      Assn.list h [n', m', o', b', wt', piArr, repArr]

/-- Compute and return `h + pathCoverSpace n m lam`. -/
wram_def pcAddSpace (clogP : ℕ) (n, m, lam, h) {
  lgn := clogP(n + 2)
  fixed := 3 * n * n + 28 * n + 86 * m + 65
  tankRem := 7040 * (n + m + 1) * (lam + 1) * lgn
  return h + fixed + tankRem
}

def pcAddSpaceSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ × ℕ) where
  pre := fun (n, m, lam, h) args =>
    ⌜args = [n, m, lam, h] ∧ 2 * (n + 2) < 2 ^ w ∧ 7040 < 2 ^ w ∧
      h + pathCoverSpace n m lam < 2 ^ w⌝
  post := fun (n, m, lam, h) args v =>
    ⌜args = [n, m, lam, h] ∧ v = h + pathCoverSpace n m lam⌝

/-- Build `wadjNat` for `G'` from `(edgeU, edgeV, edgeW)`, write the 7-word header at `h`,
and return `h + pathCoverSpace n m lam`. -/
wram_def pcTopFinish (wadjP hdrP addSpP : ℕ) (n, m, lam, h) {
  hOut := h + n + 6 * m + 8
  state := h + 2 * n + 49 * m + 36
  piArr := h + 23 * n + 49 * m + 65
  repArr := h + 27 * n + 65 * m + 65
  edgeU := h + 28 * n + 65 * m + 65
  edgeV := h + 28 * n + 72 * m + 65
  edgeW := h + 28 * n + 79 * m + 65
  n' := mem[state]
  m' := mem[state + 1]
  x := wadjP(edgeU, edgeV, edgeW, n', m', hOut)
  o' := hOut + 2 * m'
  b' := hOut + n' + 1 + 3 * m'
  wt' := hOut + n' + 1 + 4 * m'
  x := hdrP(h, n', m', o', b', wt', piArr, repArr)
  v := addSpP(n, m, lam, h)
  return v
}

structure PcTopFinishIn where
  G : Graph
  lam : ℕ
  oG : ℕ
  bG : ℕ
  wtG : ℕ
  h : ℕ
  pis : List ℕ
  edges : List (ℕ × ℕ × ℕ)
  tankPtr1 : ℕ

def pcTopFinishSpec (w : ℕ) : Spec PcTopFinishIn where
  pre := fun x args =>
    let c := pcTopCtx x.oG x.bG x.wtG x.h x.G.n x.G.m
    let G' : Graph := ⟨x.pis.length, castEdges x.edges⟩
    ⌜args = [x.G.n, x.G.m, x.lam, x.h] ∧
      x.G.IsValid ∧ G'.IsValid ∧
      x.pis.length ≤ pcNCap x.G.n x.G.m ∧
      x.edges.length ≤ pcMCap x.G.m ∧
      WordFits pathCoverFit x.G w ∧
      10000 * Real.logb 2 ((x.G.n : ℝ) + 2) ^ 4 ≤ (x.lam : ℝ) ∧
      x.h + pathCoverSpace x.G.n x.G.m x.lam < 2 ^ w⌝ *
      Assn.list x.h (List.replicate 7 0) *
      Assn.free (x.h + 7 + graphReverseSpace x.G.n x.G.m) (pcOutBufSize x.G.n x.G.m) *
      Assn.list (pcStatePtr x.h x.G.n x.G.m) [x.pis.length, x.edges.length, x.tankPtr1] *
      Assn.list c.edgeU (x.edges.map (·.1)) *
      Assn.list c.edgeV (x.edges.map (·.2.1)) *
      Assn.list c.edgeW (x.edges.map (·.2.2))
  post := fun x args v =>
    let c := pcTopCtx x.oG x.bG x.wtG x.h x.G.n x.G.m
    let G' : Graph := ⟨x.pis.length, castEdges x.edges⟩
    let hOut := x.h + 7 + graphReverseSpace x.G.n x.G.m
    let o' := hOut + 2 * G'.m
    let b' := hOut + G'.n + 1 + 3 * G'.m
    let wt' := hOut + G'.n + 1 + 4 * G'.m
    ⌜args = [x.G.n, x.G.m, x.lam, x.h] ∧ v = x.h + pathCoverSpace x.G.n x.G.m x.lam⌝ *
      Assn.list x.h [G'.n, G'.m, o', b', wt', c.piArr, c.repArr] *
      wadjNat o' b' wt' G' *
      Assn.gc

end

theorem pcWriteHeader_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some pcWriteHeader) :
    Meets w p f ((pcWriteHeaderSpec w).withCost fun _ _ => 120) := by
  sep_enter ⟨h, n', m', o', b', wt', piArr, repArr⟩
    with hh hn' hm' ho' hb' hwt' hpi hrep
  sep_run

theorem pcAddSpace_meets {w : ℕ} {p : Program} {f clogP : ℕ}
    (hp : p.procs[f]? = some (pcAddSpace clogP))
    (hclog : Meets w p clogP ((pcClog2Spec w).withCost fun x _ => 30 * Nat.clog 2 x + 30)) :
    Meets w p f ((pcAddSpaceSpec w).withCost fun x _ => 30 * lg x.1 + 120) := by
  sep_enter ⟨n, m, lam, h⟩ with h2n h7040 hfit
  have hlg_eq : Nat.clog 2 (n + 2) = lg n := rfl
  have hlg1 : 1 ≤ lg n := lg_pos n
  have hfix : h + (3 * n * n + 28 * n + 86 * m + 65) + 7040 * (n + m + 1) * (lam + 1) * lg n < 2 ^ w := by
    unfold pathCoverSpace pcFixedSpace pcTankRem at hfit; omega
  have hsp_eq : h + (3 * n * n + 28 * n + 86 * m + 65) + 7040 * (n + m + 1) * (lam + 1) * lg n =
      h + pathCoverSpace n m lam := by
    unfold pathCoverSpace pcFixedSpace pcTankRem; omega
  have hpos1 : 1 ≤ (lam + 1) * lg n := Nat.mul_pos (by omega) hlg1
  have hle1 : 7040 * (n + m + 1) ≤ 7040 * (n + m + 1) * (lam + 1) * lg n := by
    have : 7040 * (n + m + 1) * ((lam + 1) * lg n) = 7040 * (n + m + 1) * (lam + 1) * lg n := by ring
    rw [← this]; exact Nat.le_mul_of_pos_right _ hpos1
  have hle2 : 7040 * (n + m + 1) * (lam + 1) ≤ 7040 * (n + m + 1) * (lam + 1) * lg n :=
    Nat.le_mul_of_pos_right _ hlg1
  have hle_lam : lam + 1 ≤ 7040 * (n + m + 1) * (lam + 1) * lg n := by
    have : 1 ≤ 7040 * (n + m + 1) := by omega
    have h1 : lam + 1 ≤ 7040 * (n + m + 1) * (lam + 1) := Nat.le_mul_of_pos_left _ this
    exact le_trans h1 hle2
  sep_step from (n + 2)
  rw [hlg_eq] at hlgn
  subst hlgn
  sep_run

attribute [local irreducible] wadjNat offsets targets wTargetsNat outAdj in
theorem pcTopFinish_meets {w : ℕ} {p : Program} {f wadjP hdrP addSpP : ℕ}
    (hp : p.procs[f]? = some (pcTopFinish wadjP hdrP addSpP))
    (hwad : Meets w p wadjP ((buildWAdjSpec w).withCost fun x _ => buildWAdjCost x.1 x.2.1.length))
    (hhdr : Meets w p hdrP ((pcWriteHeaderSpec w).withCost fun _ _ => 120))
    (hadd : Meets w p addSpP ((pcAddSpaceSpec w).withCost fun x _ => 30 * lg x.1 + 120)) :
    Meets w p f ((pcTopFinishSpec w).withCost fun x _ =>
      1600 * (x.G.n + x.G.m + 1) + 30 * lg x.G.n + 650) := by
  sep_enter x with hv hG'v hpis_le hedges_le hwf hlam hfit
  set c := pcTopCtx x.oG x.bG x.wtG x.h x.G.n x.G.m
  set G' : Graph := ⟨x.pis.length, castEdges x.edges⟩
  set hOut := x.h + 7 + graphReverseSpace x.G.n x.G.m
  obtain ⟨hw1, h2n, _, _, _, _⟩ := wordFits_pc_bounds (d := 1) hv hlam hwf hfit
  have hOut_eq : hOut = x.h + x.G.n + 6 * x.G.m + 8 := by
    unfold hOut graphReverseSpace; omega
  have hst_eq : pcStatePtr x.h x.G.n x.G.m = x.h + 2 * x.G.n + 49 * x.G.m + 36 := rfl
  have hpia_eq : c.piArr = x.h + 23 * x.G.n + 49 * x.G.m + 65 := by
    dsimp only [c, pcTopCtx]; unfold graphReverseSpace pcOutBufSize pcNCap pcMCap dijStateSize; omega
  have hrpa_eq : c.repArr = x.h + 27 * x.G.n + 65 * x.G.m + 65 := by
    dsimp only [c, pcTopCtx]; unfold graphReverseSpace pcOutBufSize pcNCap pcMCap dijStateSize; omega
  have heu_eq : c.edgeU = x.h + 28 * x.G.n + 65 * x.G.m + 65 := by
    dsimp only [c, pcTopCtx]; unfold graphReverseSpace pcOutBufSize pcNCap pcMCap dijStateSize; omega
  have hev_eq : c.edgeV = x.h + 28 * x.G.n + 72 * x.G.m + 65 := by
    dsimp only [c, pcTopCtx]; unfold graphReverseSpace pcOutBufSize pcNCap pcMCap dijStateSize; omega
  have hew_eq : c.edgeW = x.h + 28 * x.G.n + 79 * x.G.m + 65 := by
    dsimp only [c, pcTopCtx]; unfold graphReverseSpace pcOutBufSize pcNCap pcMCap dijStateSize; omega
  have hm'_eq : G'.m = x.edges.length := by simp [G', Graph.m, castEdges]
  have hbuf_le : x.pis.length + 1 + 5 * x.edges.length ≤ pcOutBufSize x.G.n x.G.m := by
    unfold pcOutBufSize; omega
  have hwadF := buildWAdjFree_meets hwad
  set rem := pcOutBufSize x.G.n x.G.m - (x.pis.length + 1 + 5 * x.edges.length)
  have hfree_eq : Assn.free hOut (pcOutBufSize x.G.n x.G.m) =
      Assn.free hOut (x.pis.length + 1 + 5 * (x.edges.map (·.1)).length) *
      Assn.list (hOut + (x.pis.length + 1 + 5 * (x.edges.map (·.1)).length)) (List.replicate rem 0) := by
    have hsum : pcOutBufSize x.G.n x.G.m = (x.pis.length + 1 + 5 * (x.edges.map (·.1)).length) + rem := by
      simp only [List.length_map, rem]; omega
    unfold Assn.free
    rw [hsum, list_replicate_split]
  sep_apply hfree_eq
  have hu_lt : ∀ u ∈ x.edges.map (·.1), u < x.pis.length := by
    intro u hu
    simp only [List.mem_map] at hu
    rcases hu with ⟨e, he, rfl⟩
    have hmem : (e.1, e.2.1, (e.2.2 : ℤ)) ∈ G'.edges :=
      List.mem_map.2 ⟨e, he, rfl⟩
    exact (hG'v.1 _ hmem).1
  have hwadj_fit : hOut + x.pis.length + 1 + 5 * (x.edges.map (·.1)).length < 2 ^ w := by
    simp only [List.length_map]
    unfold pathCoverSpace pcFixedSpace at hfit
    unfold pcOutBufSize pcNCap pcMCap at hbuf_le
    dsimp only [hOut]; unfold graphReverseSpace; omega
  have h7040_lt : 7040 < 2 ^ w := by
    have hlam10000 : 10000 ≤ x.lam := by exact_mod_cast (slack_n_of_add_two x.G.n hlam).1
    have hlg1 : 1 ≤ lg x.G.n := lg_pos x.G.n
    unfold pathCoverSpace pcTankRem at hfit
    have hpos : 1 ≤ (x.G.n + x.G.m + 1) * (x.lam + 1) * lg x.G.n :=
      Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hlg1
    have h7 : 7040 ≤ 7040 * (x.G.n + x.G.m + 1) * (x.lam + 1) * lg x.G.n := by
      have heq : 7040 * (x.G.n + x.G.m + 1) * (x.lam + 1) * lg x.G.n =
          7040 * ((x.G.n + x.G.m + 1) * (x.lam + 1) * lg x.G.n) := by ring
      rw [heq]; exact Nat.le_mul_of_pos_right 7040 hpos
    omega
  have hfix_lt : x.h + 3 * x.G.n * x.G.n + 28 * x.G.n + 86 * x.G.m + 65 < 2 ^ w := by
    unfold pathCoverSpace pcFixedSpace at hfit; omega
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step
  sep_step from (x.pis.length, x.edges.map (·.1), x.edges.map (·.2.1), x.edges.map (·.2.2))
  have hwadj_eq := indexedTails_castEdges_wadjNat (n' := x.pis.length) (newEdges := x.edges)
  have hwadj_pred :
      Assn.list (hOut + 2 * (x.edges.map (·.1)).length)
        (offsets x.pis.length (adjOf (indexedTails (x.edges.map (·.1))))) *
      Assn.list (hOut + x.pis.length + 1 + 3 * (x.edges.map (·.1)).length)
        ((targets x.pis.length (adjOf (indexedTails (x.edges.map (·.1))))).map
          fun i => (x.edges.map (·.2.1)).getD i 0) *
      Assn.list (hOut + x.pis.length + 1 + 4 * (x.edges.map (·.1)).length)
        ((targets x.pis.length (adjOf (indexedTails (x.edges.map (·.1))))).map
          fun i => (x.edges.map (·.2.2)).getD i 0) =
      wadjNat (hOut + 2 * G'.m) (hOut + G'.n + 1 + 3 * G'.m) (hOut + G'.n + 1 + 4 * G'.m) G' := by
    rw [hwadj_eq.1, hwadj_eq.2.1, hwadj_eq.2.2]
    simp only [List.length_map, ← hm'_eq]
    exact (wadjNat_eq _ _ _ G').symm
  sep_apply hwadj_pred
  sep_step; sep_step; sep_step
  sep_step from (x.h, x.pis.length, x.edges.length, hOut + 2 * x.edges.length,
    hOut + x.pis.length + 1 + 3 * x.edges.length, hOut + x.pis.length + 1 + 4 * x.edges.length,
    c.piArr, c.repArr)
  sep_step from (x.G.n, x.G.m, x.lam, x.h)
  have hv_eq : v = x.h + pathCoverSpace x.G.n x.G.m x.lam := by assumption
  subst hv_eq
  refine SE.ret (EvalsTo.reg _) rfl rfl ?_
  dsimp only [pcTopFinishSpec, Spec.withCost, argRegs, List.getD_cons_succ, List.getD_cons_zero, Expr.size]
  have hG'_eq : ({ n := x.pis.length, edges := castEdges x.edges } : Graph) = G' := rfl
  have hhOut_def : x.h + 7 + graphReverseSpace x.G.n x.G.m = hOut := rfl
  have hG'n_eq : G'.n = x.pis.length := rfl
  rw [hG'_eq, hhOut_def, hm'_eq, hG'n_eq]
  sep_entail
  have he : buildWAdjCost x.pis.length (x.edges.map (·.1)).length +
      (x.pis.length + 1 + 5 * (x.edges.map (·.1)).length) ≤
      36 * x.G.n + 1548 * x.G.m + 201 := by
    have hp1 : x.pis.length ≤ x.G.n + 8 * x.G.m := hpis_le
    have he1 : (x.edges.map (·.1)).length ≤ 7 * x.G.m := by
      simpa only [List.length_map, pcMCap] using hedges_le
    have hbw : buildWAdjCost x.pis.length (x.edges.map (·.1)).length =
        175 * (x.edges.map (·.1)).length + 35 * x.pis.length + 200 := rfl
    clear * - hp1 he1 hbw
    omega
  have hz : ((buildWAdjCost x.pis.length (x.edges.map (·.1)).length +
      (x.pis.length + 1 + 5 * (x.edges.map (·.1)).length) : ℕ) : ℤ) ≤
      36 * (x.G.n : ℤ) + 1548 * (x.G.m : ℤ) + 201 := by
    exact_mod_cast he
  clear * - hz
  omega

/-! ## Procedure 7: `pathCoverProg` (top-level entry point) -/

@[expose] public section

/-- Top-level deterministic `PathCover` procedure meeting `NegSSSP.Spec.pathCoverSpec w 100 pathCoverSpace`. -/
wram_def pathCoverProg (topRunP topFinP : ℕ) (o, b, wt, n, m, d, lam, h) {
  x := topRunP(o, b, wt, n, m, d, lam, h)
  v := topFinP(n, m, lam, h)
  return v
}

end

theorem pathCoverProg_meets {w K Kinit : ℕ} {p : Program} {f topRunP topFinP : ℕ}
    (hp : p.procs[f]? = some (pathCoverProg topRunP topFinP))
    (hrun : Meets w p topRunP ((pcTopRunSpec w).withCost fun x _ =>
      (110 * K + Kinit + 1500) * pathCoverCost x.G x.lam))
    (hfin : Meets w p topFinP ((pcTopFinishSpec w).withCost fun x _ =>
      1600 * (x.G.n + x.G.m + 1) + 30 * lg x.G.n + 650)) :
    Meets w p f ((pathCoverSpec w 100 pathCoverSpace).withCost fun x _ =>
      (110 * K + Kinit + 4000) * pathCoverCost x.1 x.2.2.1) := by
  sep_enter ⟨H, d, lam, r⟩ with hv hnn hd1 hlam hwf hfit
  sep_words
  have ho_lt : o < 2 ^ w := by assumption
  have hb_lt : b < 2 ^ w := by assumption
  have hwt_lt : wt < 2 ^ w := by assumption
  have hd_lt : d < 2 ^ w := by assumption
  sep_apply pcTop_free_split o b wt h H.n H.m lam
  let runIn : PcTopRunIn := ⟨H, d, lam, o, b, wt, h⟩
  sep_step from runIn
  rename PcTopRunOut _ _ _ => res
  have hG'v : (⟨res.pis.length, castEdges res.edges⟩ : Graph).IsValid := by
    have hpc : IsPathCoverOutput 100 H ⟨res.pis.length, castEdges res.edges⟩
        (fun v => res.pis.getD v 0) (fun v => res.reps.getD v 0) d lam := by assumption
    exact hpc.1
  let finIn : PcTopFinishIn := ⟨H, lam, o, b, wt, h, res.pis, res.edges, res.tankPtr1⟩
  sep_step from finIn
  have hv_eq : v = h + pathCoverSpace H.n H.m lam := by assumption
  subst hv_eq
  set G' : Graph := ⟨res.pis.length, castEdges res.edges⟩
  set c := pcTopCtx o b wt h H.n H.m
  set hOut := h + 7 + graphReverseSpace H.n H.m
  set o' := hOut + 2 * G'.m
  set b' := hOut + G'.n + 1 + 3 * G'.m
  set wt' := hOut + G'.n + 1 + 4 * G'.m
  refine SE.ret (EvalsTo.reg _) rfl rfl ?_
  refine le_trans ?_
    (Assn.mul_le_mul_of_le
      (Assn.le_iSup_of o (Assn.le_iSup_of b (Assn.le_iSup_of wt (Assn.le_iSup_of h
        (Assn.le_iSup_of G' (Assn.le_iSup_of o' (Assn.le_iSup_of b' (Assn.le_iSup_of wt'
          (Assn.le_iSup_of c.piArr (Assn.le_iSup_of c.repArr
            (Assn.le_iSup_of res.pis (Assn.le_iSup_of res.reps le_rfl)))))))))))) le_rfl)
  simp only [argRegs, List.getD_cons_succ, List.getD_cons_zero, Expr.size, runIn, finIn]
  sep_entail
  have hlg1 : 1 ≤ lg H.n := lg_pos H.n
  have hpc_ge_nm : H.n + H.m + 1 ≤ pathCoverCost H lam := by
    unfold pathCoverCost
    have h1 : 1 ≤ (Nat.sqrt lam + 1) * lg H.n ^ 2 := Nat.mul_pos (by omega) (by positivity)
    calc H.n + H.m + 1 = (H.n + H.m + 1) * 1 := by ring
      _ ≤ (H.n + H.m + 1) * ((Nat.sqrt lam + 1) * lg H.n ^ 2) := Nat.mul_le_mul_left _ h1
      _ = (H.n + H.m + 1) * (Nat.sqrt lam + 1) * lg H.n ^ 2 := by ring
  have hpc_ge_lg : lg H.n ≤ pathCoverCost H lam := by
    unfold pathCoverCost
    have h1 : 1 ≤ (H.n + H.m + 1) * (Nat.sqrt lam + 1) := Nat.mul_pos (by omega) (by omega)
    have h2 : lg H.n ≤ lg H.n ^ 2 := by
      calc lg H.n = lg H.n * 1 := by ring
        _ ≤ lg H.n * lg H.n := Nat.mul_le_mul_left _ hlg1
        _ = lg H.n ^ 2 := by ring
    calc lg H.n = 1 * lg H.n := by ring
      _ ≤ ((H.n + H.m + 1) * (Nat.sqrt lam + 1)) * lg H.n ^ 2 := Nat.mul_le_mul h1 h2
      _ = (H.n + H.m + 1) * (Nat.sqrt lam + 1) * lg H.n ^ 2 := by ring
  have htot : (110 * K + Kinit + 1500) * pathCoverCost H lam +
      (1600 * (H.n + H.m + 1) + 30 * lg H.n + 650) + 100 ≤
      (110 * K + Kinit + 4000) * pathCoverCost H lam := by
    have hexp : (110 * K + Kinit + 4000) * pathCoverCost H lam =
        (110 * K + Kinit + 1500) * pathCoverCost H lam + 2500 * pathCoverCost H lam := by ring
    omega
  have hz : (((110 * K + Kinit + 1500) * pathCoverCost H lam : ℕ) : ℤ) +
      ((1600 * (H.n + H.m + 1) + 30 * lg H.n + 650 : ℕ) : ℤ) + 100 ≤
      (((110 * K + Kinit + 4000) * pathCoverCost H lam : ℕ) : ℤ) := by
    exact_mod_cast htot
  rw [Nat.cast_mul, Nat.cast_mul] at hz
  omega

/-! ## Modules, determinism, and unconditional `MeetsO` theorems -/

@[expose] public section

/-- Module containing the top-level `PathCover` wrapper procedures. -/
def pcTopCoreMod : Module String := ⟨[
  ("pcClog2", fun _ => pcClog2),
  ("pcWriteCtx1a", fun _ => pcWriteCtx1a),
  ("pcWriteCtx1b", fun _ => pcWriteCtx1b),
  ("pcWriteCtx1", fun idx => pcWriteCtx1 (idx "pcWriteCtx1a") (idx "pcWriteCtx1b")),
  ("pcWriteCtx2a", fun _ => pcWriteCtx2a),
  ("pcWriteCtx2b", fun _ => pcWriteCtx2b),
  ("pcWriteCtx2", fun idx => pcWriteCtx2 (idx "pcWriteCtx2a") (idx "pcWriteCtx2b")),
  ("pcBuildCtx", fun idx =>
    pcBuildCtx (idx "pcClog2") (idx "maxArr") (idx "pcWriteCtx1") (idx "pcWriteCtx2")),
  ("pcTopRun", fun idx =>
    pcTopRun (idx "graphReverse") (idx "pcBuildCtx") (idx "ssInitAll") (idx "pcRec")),
  ("pcWriteHeader", fun _ => pcWriteHeader),
  ("pcAddSpace", fun idx => pcAddSpace (idx "pcClog2")),
  ("pcTopFinish", fun idx =>
    pcTopFinish (idx "buildWAdj") (idx "pcWriteHeader") (idx "pcAddSpace")),
  ("pathCoverProg", fun idx =>
    pathCoverProg (idx "pcTopRun") (idx "pcTopFinish"))
]⟩

/-- List of `PathCover`-specific modules (excluding shared `arrayMod`, `adjMod`, `inputBuildMod`,
`reverseMod`, `dijMod`). -/
def pathCoverOnlySubMods : List (Module String) :=
  [dijGrowMod, setOpsMod, walkAncestorsMod, intTestsMod, sparseSetMod,
   arenaMod, arenaLayerMod, arenaMidMod, recSpecMod, caseHelpersMod,
   case1FwdMod, case1BwdMod, case2PrepMod, case2FwdMod, case2BwdMod,
   pcRecCoreMod, pcTopCoreMod]

/-- Module of all `PathCover`-specific procedures, for callers that already link `arrayMod`,
`adjMod`, `inputBuildMod`, `reverseMod`, and `dijMod`. -/
def pathCoverOnlyMod : Module String := ⟨pathCoverOnlySubMods.flatMap Module.procs⟩

/-- Complete list of modules for a standalone self-contained `PathCover` program. -/
def pathCoverSubMods : List (Module String) :=
  [arrayMod, adjMod, inputBuildMod, reverseMod, dijMod, pathCoverOnlyMod]

/-- One self-contained deterministic module containing `pathCoverProg` and every procedure it calls. -/
def pathCoverMod : Module String := ⟨pathCoverSubMods.flatMap Module.procs⟩

end

theorem pcTopCoreMod_noRand : pcTopCoreMod.NoRand := by
  unfold pcTopCoreMod
  wram_no_rand

private theorem arrayMod_noRand : arrayMod.NoRand := by
  unfold arrayMod; wram_no_rand

private theorem adjMod_noRand : adjMod.NoRand := by
  unfold adjMod; wram_no_rand

public theorem pathCoverOnlyMod_noRand : pathCoverOnlyMod.NoRand := by
  intro q hq
  simp only [pathCoverOnlyMod, pathCoverOnlySubMods, List.mem_flatMap, List.mem_cons,
    List.not_mem_nil, or_false] at hq
  rcases hq with ⟨m, rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl, hqm⟩
  · exact dijGrowMod_noRand q hqm
  · exact (by unfold setOpsMod; wram_no_rand : setOpsMod.NoRand) q hqm
  · exact (by unfold walkAncestorsMod; wram_no_rand : walkAncestorsMod.NoRand) q hqm
  · exact intTestsMod_noRand q hqm
  · exact sparseSetMod_noRand q hqm
  · exact arenaMod_noRand q hqm
  · exact arenaLayerMod_noRand q hqm
  · exact arenaMidMod_noRand q hqm
  · exact recSpecMod_noRand q hqm
  · exact caseHelpersMod_noRand q hqm
  · exact case1FwdMod_noRand q hqm
  · exact case1BwdMod_noRand q hqm
  · exact case2PrepMod_noRand q hqm
  · exact case2FwdMod_noRand q hqm
  · exact case2BwdMod_noRand q hqm
  · exact pcRecCoreMod_noRand q hqm
  · exact pcTopCoreMod_noRand q hqm

theorem pathCoverMod_noRand : pathCoverMod.NoRand := by
  intro q hq
  simp only [pathCoverMod, pathCoverSubMods, List.mem_flatMap, List.mem_cons,
    List.not_mem_nil, or_false] at hq
  rcases hq with ⟨m, rfl | rfl | rfl | rfl | rfl | rfl, hqm⟩
  · exact arrayMod_noRand q hqm
  · exact adjMod_noRand q hqm
  · exact inputBuildMod_noRand q hqm
  · exact reverseMod_noRand q hqm
  · exact dijMod_noRand q hqm
  · exact pathCoverOnlyMod_noRand q hqm

private def pcNames1 : List String :=
  ["copy", "copyDown", "fill", "equal", "reverse", "sum", "argmax", "prefixSums", "copySlice",
   "adjCount", "adjFill", "adjBuild",
   "makeIndexedPairs", "scatterPairs", "buildWAdj", "unpackEncode", "buildGraphFromEncode",
   "expandTailsVertex", "expandTails", "graphReverse",
   "heapSiftUp", "heapBestChild", "heapSiftDown", "heapPush", "heapPop",
   "dijStart", "dijHeapSize", "dijMinKey", "dijIsScanning", "dijSettledCount", "dijAccesses",
   "dijSettledAt", "dijDistAt", "dijParAt", "dijZeroPrefix", "dijCleanup", "dijPopSettle",
   "dijRelaxUnseen", "dijRelaxDecKey", "dijRelaxEdge", "dijCheckFinish", "dijStepWork",
   "dijStep", "dijRun", "dijEncodeDists", "dijNonnegSSSP"]

private def pcNames2 : List String :=
  ["growShellDone", "growAdvanceShell", "growCheckShell", "growOneStep",
   "dijGrowInterleave", "dijGrowFinish", "dijGrowRead", "dijGrowCleanup",
   "markVerts", "clearVerts", "filterByMark", "setDiff", "setInter", "setUnion",
   "walkOne", "walkAncestors",
   "case1Test", "maxArr",
   "ssInsert", "ssDelete", "ssInsertList", "ssDeleteList", "ssClear", "ssInitAll",
   "arenaAddVert", "arenaAddEdge", "arenaDetach", "arenaMerge", "arenaBaseOne",
   "addInterChain", "addInterVertex", "addInterFwd", "addInterOutVert", "addInterRange", "scatterArr",
   "midAllocVerts", "midAddEdgesVert", "midAddEdges", "midSetReps", "arenaBuildMid",
   "sumDegs"]

private def pcNames3 : List String :=
  ["pcAddInterMarked", "pcAddInterMarked2", "pcRunSmallChild", "pcRunLargeChild",
   "pcReadOutSide", "pcReadInSide",
   "pcCase1FwdStage1", "pcCase1FwdStage2", "pcCase1Fwd",
   "pcCase1BwdStage1", "pcCase1BwdStage2", "pcCase1Bwd",
   "pcCase2FinishIn", "pcCase2FinishOut", "pcCase2ReadBoth",
   "pcCase2CleanupScatter", "pcCase2ComputeMid",
   "pcCase2FwdPrep1", "pcCase2Prep2", "pcCase2FwdPrep", "pcCase2BuildMidWrap",
   "pcCase2FwdDiffLarge", "pcCase2FwdStage1", "pcCase2FwdStage2", "pcCase2FwdStage3", "pcCase2Fwd",
   "pcCase2BwdPrep1", "pcCase2BwdPrep", "pcCase2BwdDiffSmall", "pcCase2BwdStage1",
   "pcCase2BwdInterInner", "pcCase2BwdUnionDetach", "pcCase2BwdStage2",
   "pcCase2BwdAddInterFwd", "pcCase2BwdMerge", "pcCase2BwdStage3", "pcCase2Bwd",
   "midVertsFromM", "pcFirstVert", "pcBaseOneWrap", "pcGrowBranch", "pcRec",
   "pcClog2", "pcWriteCtx1a", "pcWriteCtx1b", "pcWriteCtx1", "pcWriteCtx2a", "pcWriteCtx2b",
   "pcWriteCtx2", "pcBuildCtx", "pcTopRun", "pcWriteHeader", "pcAddSpace", "pcTopFinish", "pathCoverProg"]

private def sortedDisjAux : ℕ → List String → List String → Bool
  | 0, _, _ => false
  | _ + 1, [], _ => true
  | _ + 1, _, [] => true
  | k + 1, a :: as, b :: bs =>
    match compare a b with
    | .lt => sortedDisjAux k as (b :: bs)
    | .gt => sortedDisjAux k (a :: as) bs
    | .eq => false

private theorem disjoint_of_sortedDisj :
    ∀ {k : ℕ} {xs ys : List String}, xs.Pairwise (· < ·) → ys.Pairwise (· < ·) →
      sortedDisjAux k xs ys = true → ∀ x ∈ xs, x ∉ ys
  | 0, _, _, _, _, hd, _, _, _ => by simp [sortedDisjAux] at hd
  | _ + 1, [], _, _, _, _, _, hx, _ => nomatch hx
  | _ + 1, _ :: _, [], _, _, _, _, _, hy => nomatch hy
  | k + 1, a :: as, b :: bs, hxs, hys, hd, x, hx, hy => by
    simp only [sortedDisjAux] at hd
    rw [List.pairwise_cons] at hxs hys
    cases hcmp : compare a b with
    | lt =>
      rw [hcmp] at hd
      have hab : a < b := compare_lt_iff_lt.mp hcmp
      rcases List.mem_cons.1 hx with rfl | hx'
      · rcases List.mem_cons.1 hy with rfl | hy'
        · exact lt_irrefl _ hab
        · exact lt_irrefl _ (hab.trans (hys.1 _ hy'))
      · exact disjoint_of_sortedDisj hxs.2 (List.pairwise_cons.2 hys) hd x hx' hy
    | gt =>
      rw [hcmp] at hd
      have hba : b < a := compare_gt_iff_gt.mp hcmp
      rcases List.mem_cons.1 hy with rfl | hy'
      · rcases List.mem_cons.1 hx with rfl | hx'
        · exact lt_irrefl _ hba
        · exact lt_irrefl _ (hba.trans (hxs.1 _ hx'))
      · exact disjoint_of_sortedDisj (List.pairwise_cons.2 hxs) hys.2 hd x hx hy'
    | eq => rw [hcmp] at hd; exact Bool.false_ne_true hd

private theorem pathCoverMod_names_eq : pathCoverMod.names = pcNames1 ++ pcNames2 ++ pcNames3 := by
  have hn_arr : arrayMod.names = ["copy", "copyDown", "fill", "equal", "reverse", "sum", "argmax", "prefixSums", "copySlice"] := rfl
  have hn_adj : adjMod.names = ["adjCount", "adjFill", "adjBuild"] := rfl
  have hn_ib : inputBuildMod.names = ["makeIndexedPairs", "scatterPairs", "buildWAdj", "unpackEncode", "buildGraphFromEncode"] := rfl
  have hn_rev : reverseMod.names = ["expandTailsVertex", "expandTails", "graphReverse"] := rfl
  have hn_dij : dijMod.names = ["heapSiftUp", "heapBestChild", "heapSiftDown", "heapPush", "heapPop",
    "dijStart", "dijHeapSize", "dijMinKey", "dijIsScanning", "dijSettledCount", "dijAccesses",
    "dijSettledAt", "dijDistAt", "dijParAt", "dijZeroPrefix", "dijCleanup", "dijPopSettle",
    "dijRelaxUnseen", "dijRelaxDecKey", "dijRelaxEdge", "dijCheckFinish", "dijStepWork",
    "dijStep", "dijRun", "dijEncodeDists", "dijNonnegSSSP"] := rfl
  have hn_dg : dijGrowMod.names = ["growShellDone", "growAdvanceShell", "growCheckShell", "growOneStep",
    "dijGrowInterleave", "dijGrowFinish", "dijGrowRead", "dijGrowCleanup"] := rfl
  have hn_so : setOpsMod.names = ["markVerts", "clearVerts", "filterByMark", "setDiff", "setInter", "setUnion"] := rfl
  have hn_wa : walkAncestorsMod.names = ["walkOne", "walkAncestors"] := rfl
  have hn_it : intTestsMod.names = ["case1Test", "maxArr"] := rfl
  have hn_ss : sparseSetMod.names = ["ssInsert", "ssDelete", "ssInsertList", "ssDeleteList", "ssClear", "ssInitAll"] := rfl
  have hn_ar : arenaMod.names = ["arenaAddVert", "arenaAddEdge", "arenaDetach", "arenaMerge", "arenaBaseOne"] := rfl
  have hn_al : arenaLayerMod.names = ["addInterChain", "addInterVertex", "addInterFwd", "addInterOutVert", "addInterRange", "scatterArr"] := rfl
  have hn_am : arenaMidMod.names = ["midAllocVerts", "midAddEdgesVert", "midAddEdges", "midSetReps", "arenaBuildMid"] := rfl
  have hn_rs : recSpecMod.names = ["sumDegs"] := rfl
  have hn_ch : caseHelpersMod.names = ["pcAddInterMarked", "pcAddInterMarked2", "pcRunSmallChild", "pcRunLargeChild", "pcReadOutSide", "pcReadInSide"] := rfl
  have hn_c1f : case1FwdMod.names = ["pcCase1FwdStage1", "pcCase1FwdStage2", "pcCase1Fwd"] := rfl
  have hn_c1b : case1BwdMod.names = ["pcCase1BwdStage1", "pcCase1BwdStage2", "pcCase1Bwd"] := rfl
  have hn_c2p : case2PrepMod.names = ["pcCase2FinishIn", "pcCase2FinishOut", "pcCase2ReadBoth", "pcCase2CleanupScatter", "pcCase2ComputeMid"] := rfl
  have hn_c2f : case2FwdMod.names = ["pcCase2FwdPrep1", "pcCase2Prep2", "pcCase2FwdPrep", "pcCase2BuildMidWrap",
    "pcCase2FwdDiffLarge", "pcCase2FwdStage1", "pcCase2FwdStage2", "pcCase2FwdStage3", "pcCase2Fwd"] := rfl
  have hn_c2b : case2BwdMod.names = ["pcCase2BwdPrep1", "pcCase2BwdPrep", "pcCase2BwdDiffSmall", "pcCase2BwdStage1",
    "pcCase2BwdInterInner", "pcCase2BwdUnionDetach", "pcCase2BwdStage2",
    "pcCase2BwdAddInterFwd", "pcCase2BwdMerge", "pcCase2BwdStage3", "pcCase2Bwd"] := rfl
  have hn_co : pcRecCoreMod.names = ["midVertsFromM", "pcFirstVert", "pcBaseOneWrap", "pcGrowBranch", "pcRec"] := rfl
  have hn_tp : pcTopCoreMod.names = ["pcClog2", "pcWriteCtx1a", "pcWriteCtx1b", "pcWriteCtx1", "pcWriteCtx2a", "pcWriteCtx2b",
    "pcWriteCtx2", "pcBuildCtx", "pcTopRun", "pcWriteHeader", "pcAddSpace", "pcTopFinish", "pathCoverProg"] := rfl
  have hflat : ∀ ms : List (WordRAM.Module String),
      (WordRAM.Module.mk (ms.flatMap WordRAM.Module.procs)).names = ms.flatMap WordRAM.Module.names := fun ms => by
    simp only [WordRAM.Module.names, List.map_flatMap]; rfl
  rw [show pathCoverMod = WordRAM.Module.mk (pathCoverSubMods.flatMap WordRAM.Module.procs) from rfl, hflat]
  simp only [pathCoverSubMods, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [show pathCoverOnlyMod = WordRAM.Module.mk (pathCoverOnlySubMods.flatMap WordRAM.Module.procs) from rfl, hflat]
  simp only [pathCoverOnlySubMods, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [hn_arr, hn_adj, hn_ib, hn_rev, hn_dij, hn_dg, hn_so, hn_wa, hn_it, hn_ss, hn_ar, hn_al,
    hn_am, hn_rs, hn_ch, hn_c1f, hn_c1b, hn_c2p, hn_c2f, hn_c2b, hn_co, hn_tp]
  rfl

/-- All procedure names in `pathCoverMod` are distinct (linkable without collisions). -/
theorem pathCoverMod_names_nodup : pathCoverMod.names.Nodup := by
  rw [pathCoverMod_names_eq]
  have hfl : ∀ l : List String, (l.map fun x => [x]).flatten = l := fun l => by
    induction l with
    | nil => rfl
    | cons a l ih => simp [ih]
  let s1 := WordRAM.mergeAll 6 (pcNames1.map fun x => [x])
  let s2 := WordRAM.mergeAll 6 (pcNames2.map fun x => [x])
  let s3 := WordRAM.mergeAll 6 (pcNames3.map fun x => [x])
  have hp1 : s1.Perm pcNames1 := by simpa [s1, hfl] using WordRAM.mergeAll_perm 6 (pcNames1.map fun x => [x])
  have hp2 : s2.Perm pcNames2 := by simpa [s2, hfl] using WordRAM.mergeAll_perm 6 (pcNames2.map fun x => [x])
  have hp3 : s3.Perm pcNames3 := by simpa [s3, hfl] using WordRAM.mergeAll_perm 6 (pcNames3.map fun x => [x])
  have hs1 : s1.Pairwise (· < ·) := WordRAM.pairwise_of_strictlySorted (by decide : WordRAM.strictlySorted s1 = true)
  have hs2 : s2.Pairwise (· < ·) := WordRAM.pairwise_of_strictlySorted (by decide : WordRAM.strictlySorted s2 = true)
  have hs3 : s3.Pairwise (· < ·) := WordRAM.pairwise_of_strictlySorted (by decide : WordRAM.strictlySorted s3 = true)
  have hnd1 : pcNames1.Nodup := hp1.nodup_iff.mp (hs1.imp fun h => ne_of_lt h)
  have hnd2 : pcNames2.Nodup := hp2.nodup_iff.mp (hs2.imp fun h => ne_of_lt h)
  have hnd3 : pcNames3.Nodup := hp3.nodup_iff.mp (hs3.imp fun h => ne_of_lt h)
  have hd12 : ∀ x ∈ pcNames1, x ∉ pcNames2 := fun x hx1 hx2 =>
    disjoint_of_sortedDisj hs1 hs2 (by decide : sortedDisjAux 200 s1 s2 = true) x (hp1.mem_iff.mpr hx1) (hp2.mem_iff.mpr hx2)
  have hd13 : ∀ x ∈ pcNames1, x ∉ pcNames3 := fun x hx1 hx3 =>
    disjoint_of_sortedDisj hs1 hs3 (by decide : sortedDisjAux 200 s1 s3 = true) x (hp1.mem_iff.mpr hx1) (hp3.mem_iff.mpr hx3)
  have hd23 : ∀ x ∈ pcNames2, x ∉ pcNames3 := fun x hx2 hx3 =>
    disjoint_of_sortedDisj hs2 hs3 (by decide : sortedDisjAux 200 s2 s3 = true) x (hp2.mem_iff.mpr hx2) (hp3.mem_iff.mpr hx3)
  have hnd12 : (pcNames1 ++ pcNames2).Nodup := List.nodup_append.mpr ⟨hnd1, hnd2, fun x hx1 y hy2 heq => hd12 x hx1 (heq ▸ hy2)⟩
  refine List.nodup_append.mpr ⟨hnd12, hnd3, fun x hx12 y hy3 heq => ?_⟩
  rcases List.mem_append.1 hx12 with hx1 | hx2
  · exact hd13 x hx1 (heq ▸ hy3)
  · exact hd23 x hx2 (heq ▸ hy3)

private theorem placed_top_proc {p : Program} {idx : String → ℕ} {m : Module String}
    (hp : m.Placed p idx) (i : ℕ) (hi : i < m.procs.length) :
    p.procs[idx (m.procs[i]'hi).1]? = some ((m.procs[i]'hi).2 idx) :=
  hp _ _ (List.getElem_mem hi)

private theorem placed_only_sub {p : Program} {idx : String → ℕ}
    (hp : pathCoverOnlyMod.Placed p idx) (i : ℕ) (hi : i < pathCoverOnlySubMods.length) :
    (pathCoverOnlySubMods[i]'hi).Placed p idx :=
  fun n b h => hp n b (List.mem_flatMap.2 ⟨pathCoverOnlySubMods[i], List.getElem_mem hi, h⟩)

private theorem placed_all_sub {p : Program} {idx : String → ℕ}
    (hp : pathCoverMod.Placed p idx) (i : ℕ) (hi : i < pathCoverSubMods.length) :
    (pathCoverSubMods[i]'hi).Placed p idx :=
  fun n b h => hp n b (List.mem_flatMap.2 ⟨pathCoverSubMods[i], List.getElem_mem hi, h⟩)

private theorem placed_pcRecAll_of_only {p : Program} {idx : String → ℕ}
    (honly : pathCoverOnlyMod.Placed p idx) (hdij : dijMod.Placed p idx) :
    pcRecAllMod.Placed p idx := by
  intro n b h
  simp only [pcRecAllMod, pcRecSubMods, List.mem_flatMap, List.mem_cons,
    List.not_mem_nil, or_false] at h
  rcases h with ⟨m, hm, hqm⟩
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  · exact hdij n b hqm
  · exact placed_only_sub honly 0 (by decide) n b hqm
  · exact placed_only_sub honly 1 (by decide) n b hqm
  · exact placed_only_sub honly 2 (by decide) n b hqm
  · exact placed_only_sub honly 3 (by decide) n b hqm
  · exact placed_only_sub honly 4 (by decide) n b hqm
  · exact placed_only_sub honly 5 (by decide) n b hqm
  · exact placed_only_sub honly 6 (by decide) n b hqm
  · exact placed_only_sub honly 7 (by decide) n b hqm
  · exact placed_only_sub honly 8 (by decide) n b hqm
  · exact placed_only_sub honly 9 (by decide) n b hqm
  · exact placed_only_sub honly 10 (by decide) n b hqm
  · exact placed_only_sub honly 11 (by decide) n b hqm
  · exact placed_only_sub honly 12 (by decide) n b hqm
  · exact placed_only_sub honly 13 (by decide) n b hqm
  · exact placed_only_sub honly 14 (by decide) n b hqm
  · exact placed_only_sub honly 15 (by decide) n b hqm

@[expose] public section

/-- Word-size-independent cost constant for `pathCoverProg` (`pathCoverSpec w 100 pathCoverSpace`). -/
def pathCoverConst : ℕ := 110 * pcRecConst + 140 + 4000

end

/-- **Theorem 4.5 (word-RAM program, modular linking, word-size-independent constant).**
In any program placing `pathCoverOnlyMod` together with the shared modules `arrayMod`, `adjMod`,
`inputBuildMod`, `reverseMod`, and `dijMod`, `"pathCoverProg"` unconditionally meets
`NegSSSP.Spec.pathCoverSpec w 100 pathCoverSpace` with cost `pathCoverConst * pathCoverCost`. -/
public theorem pathCoverOnlyMod_meets_const {w : ℕ} {p : Program} {idx : String → ℕ}
    (honly : pathCoverOnlyMod.Placed p idx)
    (harr : arrayMod.Placed p idx)
    (hadj : adjMod.Placed p idx)
    (hib : inputBuildMod.Placed p idx)
    (hrev : reverseMod.Placed p idx)
    (hdij : dijMod.Placed p idx) :
    Meets w p (idx "pathCoverProg")
      ((pathCoverSpec w 100 pathCoverSpace).withCost fun x _ =>
        pathCoverConst * pathCoverCost x.1 x.2.2.1) := by
  by_cases hw : 1 < 2 ^ w
  · have hrecAll : pcRecAllMod.Placed p idx := placed_pcRecAll_of_only honly hdij
    have hrec := pcRec_meets_const (w := w) hrecAll harr
    have hitP : intTestsMod.Placed p idx := placed_only_sub honly 3 (by decide)
    have hssP : sparseSetMod.Placed p idx := placed_only_sub honly 4 (by decide)
    have htopP : pcTopCoreMod.Placed p idx := placed_only_sub honly 16 (by decide)
    have hinit : Meets w p (idx "ssInitAll")
        ((ssInitAllSpec w).withCost fun x _ => 140 * (x.1.n + 1)) :=
      (ssInitAll_meets (placed_top_proc hssP 5 (by decide))
        (ssInsert_meets (w := w) (placed_top_proc hssP 0 (by decide)))).withCost_mono
        fun _ _ => by dsimp; omega
    have hmax := maxArr_meets hw (placed_top_proc hitP 1 (by decide))
    have hclog := pcClog2_meets (w := w) (placed_top_proc htopP 0 (by decide))
    have hw1a := pcWriteCtx1a_meets (w := w) (placed_top_proc htopP 1 (by decide))
    have hw1b := pcWriteCtx1b_meets (w := w) (placed_top_proc htopP 2 (by decide))
    have hw1 := pcWriteCtx1_meets (placed_top_proc htopP 3 (by decide)) hw1a hw1b
    have hw2a := pcWriteCtx2a_meets (w := w) (placed_top_proc htopP 4 (by decide))
    have hw2b := pcWriteCtx2b_meets (w := w) (placed_top_proc htopP 5 (by decide))
    have hw2 := pcWriteCtx2_meets (placed_top_proc htopP 6 (by decide)) hw2a hw2b
    have hbc := pcBuildCtx_meets (placed_top_proc htopP 7 (by decide)) hclog hmax hw1 hw2
    -- Build `buildWAdj` and `graphReverse` witnesses
    have hpair := makeIndexedPairs_meets hw (placed_top_proc hib 0 (by decide))
    have hscat := scatterPairs_meets hw (placed_top_proc hib 1 (by decide))
    have hadjM : Meets w p (idx "adjBuild")
        ((adjBuildSpec w).withCost fun x _ => adjBuildCost x.1 x.2.1.length) :=
      adjBuild_meets (placed_top_proc hadj 2 (by decide))
        (adjCount_meets hw (placed_top_proc hadj 0 (by decide)))
        (prefixSums_meets (arrayMod_get harr (n := "prefixSums") (s := prefixSums) (by simp [arrayMod])))
        (adjFill_meets hw (placed_top_proc hadj 1 (by decide)))
    have hwad := buildWAdj_meets (placed_top_proc hib 2 (by decide)) hpair hadjM hscat
    have hexp := expandTails_meets hw (placed_top_proc hrev 1 (by decide))
      (expandTailsVertex_meets hw (placed_top_proc hrev 0 (by decide)))
    have hrevM := graphReverseNat_meets (placed_top_proc hrev 2 (by decide)) hexp hwad
    have hrun := pcTopRun_meets (placed_top_proc htopP 8 (by decide)) hrevM hbc hinit hrec
    have hhdr := pcWriteHeader_meets (w := w) (placed_top_proc htopP 9 (by decide))
    have hadd := pcAddSpace_meets (placed_top_proc htopP 10 (by decide)) hclog
    have hfin := pcTopFinish_meets (placed_top_proc htopP 11 (by decide)) hwad hhdr hadd
    exact pathCoverProg_meets (placed_top_proc htopP 12 (by decide)) hrun hfin
  · -- Vacuous case `2 ^ w ≤ 1`: `WordFits 5 H w` in `pathCoverSpec.pre` is impossible.
    have htopP : pcTopCoreMod.Placed p idx := placed_only_sub honly 16 (by decide)
    refine ⟨_, placed_top_proc htopP 12 (by decide), fun ⟨H, d, lam, r⟩ args => ?_⟩
    intro st ω h_heap hf c hsat _ _ _ _
    exfalso
    simp only [Spec.withCost, pathCoverSpec] at hsat
    obtain ⟨_, _, _, _, -, -, -, _, h1⟩ := hsat
    obtain ⟨_, _, _, _, -, -, -, h2, _⟩ := h1
    obtain ⟨o, h3⟩ := (Assn.iSup_apply _ _ _).1 h2
    obtain ⟨b, h4⟩ := (Assn.iSup_apply _ _ _).1 h3
    obtain ⟨wt, h5⟩ := (Assn.iSup_apply _ _ _).1 h4
    obtain ⟨h, h6⟩ := (Assn.iSup_apply _ _ _).1 h5
    obtain ⟨_, _, _, _, -, -, -, h7, _⟩ := h6
    obtain ⟨_, _, _, _, -, -, -, h8, _⟩ := h7
    obtain ⟨_, _, _, _, -, -, -, h9, _⟩ := h8
    have hwf : WordFits pathCoverFit H w := h9.1.2.2.2.2.2.1
    unfold WordFits pathCoverFit at hwf
    have : 2 ^ 5 * 2 ^ 5 ≤ (H.n + 2) ^ 5 * (H.maxWeight + 2) ^ 5 :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 5) (Nat.pow_le_pow_left (by omega) 5)
    omega

/-- **Theorem 4.5 (word-RAM program, modular linking).**
In any program placing `pathCoverOnlyMod` together with the shared modules `arrayMod`, `adjMod`,
`inputBuildMod`, `reverseMod`, and `dijMod`, `"pathCoverProg"` unconditionally meets
`NegSSSP.Spec.pathCoverSpec w 100 pathCoverSpace` with cost `NegSSSP.Spec.pathCoverCost`. -/
theorem pathCoverOnlyMod_meetsO {w : ℕ} {p : Program} {idx : String → ℕ}
    (honly : pathCoverOnlyMod.Placed p idx)
    (harr : arrayMod.Placed p idx)
    (hadj : adjMod.Placed p idx)
    (hib : inputBuildMod.Placed p idx)
    (hrev : reverseMod.Placed p idx)
    (hdij : dijMod.Placed p idx) :
    MeetsO w p (idx "pathCoverProg") (pathCoverSpec w 100 pathCoverSpace)
      fun x _ => pathCoverCost x.1 x.2.2.1 :=
  MeetsO.of_meets (pathCoverOnlyMod_meets_const honly harr hadj hib hrev hdij)
    ⟨pathCoverConst, fun _ => le_rfl⟩

/-- **Theorem 4.5 (word-RAM program, self-contained single module, word-size-independent constant).** -/
theorem pathCoverMod_meets_const {w : ℕ} {p : Program} {idx : String → ℕ}
    (hp : pathCoverMod.Placed p idx) :
    Meets w p (idx "pathCoverProg")
      ((pathCoverSpec w 100 pathCoverSpace).withCost fun x _ =>
        pathCoverConst * pathCoverCost x.1 x.2.2.1) :=
  pathCoverOnlyMod_meets_const
    (placed_all_sub hp 5 (by decide))
    (placed_all_sub hp 0 (by decide))
    (placed_all_sub hp 1 (by decide))
    (placed_all_sub hp 2 (by decide))
    (placed_all_sub hp 3 (by decide))
    (placed_all_sub hp 4 (by decide))

/-- **Theorem 4.5 (word-RAM program, self-contained single module).**
In any program placing `pathCoverMod`, `"pathCoverProg"` unconditionally meets
`NegSSSP.Spec.pathCoverSpec w 100 pathCoverSpace` with cost `NegSSSP.Spec.pathCoverCost`. -/
theorem pathCoverMod_meetsO {w : ℕ} {p : Program} {idx : String → ℕ}
    (hp : pathCoverMod.Placed p idx) :
    MeetsO w p (idx "pathCoverProg") (pathCoverSpec w 100 pathCoverSpace)
      fun x _ => pathCoverCost x.1 x.2.2.1 :=
  pathCoverOnlyMod_meetsO
    (placed_all_sub hp 5 (by decide))
    (placed_all_sub hp 0 (by decide))
    (placed_all_sub hp 1 (by decide))
    (placed_all_sub hp 2 (by decide))
    (placed_all_sub hp 3 (by decide))
    (placed_all_sub hp 4 (by decide))

/-- The standalone linked program `WordRAM.link [pathCoverMod]` is deterministic. -/
theorem pathCoverLinked_deterministic : (WordRAM.link [pathCoverMod]).IsDeterministic :=
  link_isDeterministic fun m hm => by
    simp only [List.mem_singleton] at hm
    subst hm
    exact pathCoverMod_noRand

/-- The standalone linked program `WordRAM.link [pathCoverMod]` unconditionally satisfies
`NegSSSP.Spec.pathCoverSpec w 100 pathCoverSpace` with cost `NegSSSP.Spec.pathCoverCost`. -/
theorem pathCoverLinked_meetsO {w : ℕ} :
    MeetsO w (WordRAM.link [pathCoverMod]) (linkIndex [pathCoverMod] "pathCoverProg")
      (pathCoverSpec w 100 pathCoverSpace) fun x _ => pathCoverCost x.1 x.2.2.1 := by
  have hnd : (linkNames [pathCoverMod]).Nodup := by
    simpa [linkNames, linkProcs, Module.names] using pathCoverMod_names_nodup
  have hpl : pathCoverMod.Placed (WordRAM.link [pathCoverMod]) (linkIndex [pathCoverMod]) :=
    link_placed hnd List.mem_cons_self
  exact pathCoverMod_meetsO hpl

end NegSSSP.PathCover
