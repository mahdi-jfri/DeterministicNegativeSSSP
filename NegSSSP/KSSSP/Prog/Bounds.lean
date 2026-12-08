module

public import NegSSSP.KSSSP.Size
public import NegSSSP.KSSSP.Prog.MathHelpers
public import NegSSSP.KSSSP.Prog.PreSize
public import NegSSSP.KSSSP.Prog.RestoreWeights
public import NegSSSP.KSSSP.Prog.BuildGC
public import NegSSSP.KSSSP.Prog.BuildLayered
public import NegSSSP.KSSSP.Prog.PotentialAndCombine
public import NegSSSP.KSSSP.Prog.BuildSPT
import NegSSSP.Graph.Potential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Recursion invariant and arithmetic/space/cost bounds for `kSSSP` on the word RAM

This file defines:

* `KSSSPParams c lamC S_pc E_pc spacePC`: the hypotheses on the path-cover blowup constant `c`,
  the slack multiplier `lamC`, and the polynomial space bound `(S_pc, E_pc)` for `spacePC`;
* `levelSpace S_pc E_pc N` and `restrictedSSSPSpace S_pc E_pc n m`: polynomial heap-space budgets
  for one recursion level and for the full algorithm;
* `levelCostConst K_PC K_54 K_55 lamC`: the per-level cost constant so that every level of
  `kSSSP` costs at most `levelCostConst * (N + M + 1) * (lg N)^7`;
* `LevelInv lamC N M w H s k`: the invariant preserved across all recursive calls of `kSSSPRec`;
* modular standalone lemmas (`recStep_sizes`, `recStep_levelInv`, `recStep_layered_fits`,
  `recStep_space`, `recStep_cost`) for `OneLevel.lean`, `Recursion.lean`, and `Main.lean`.
-/

@[expose] public section

open NegSSSP.Wram NegSSSP.Spec

namespace NegSSSP.KSSSP

/-! ## Parameters, space budgets, and cost constants -/

/-- Hypotheses on the path-cover blowup constant `c`, the slack multiplier `lamC`, and the
polynomial space bound `(S_pc, E_pc)` for `spacePC`. -/
structure KSSSPParams (c : ℝ) (lamC S_pc E_pc : ℕ) (spacePC : ℕ → ℕ → ℕ → ℕ) : Prop where
  hc : 0 ≤ c
  hlam_lo : 10000 * 10 ^ 4 ≤ lamC
  hlam_pc : (c * 100) ^ 2 ≤ (lamC : ℝ)
  hlam_hi : lamC ≤ 2 ^ 200
  hspacePC : ∀ n m lam, spacePC n m lam ≤ S_pc * (n + m + lam + 2) ^ E_pc

/-- Exponent of `(N + 2)` in `levelSpace`. Covers `G''` (`4`), `spacePC` (`4 * E_pc`), and
`computeSCC` inside `buildGC`, `lemma54Space`, and `lemma55Space` (`9 * sccWordConst`). -/
noncomputable def kssspSpaceExp (E_pc : ℕ) : ℕ :=
  max 4 (max (4 * E_pc) (9 * sccWordConst))

/-- Uniform heap-space budget for a single level of `kSSSPRec` on a top-level graph of `N`
vertices (excluding the recursive call). -/
noncomputable def levelSpace (S_pc E_pc N : ℕ) : ℕ :=
  (S_pc + 1000) * (N + 2) ^ kssspSpaceExp E_pc

/-- Total heap-space budget of `restrictedSSSPProg` (`restrictedSSSPSpec`), a single monomial in
`n + 2` computable in `O(1)` word-RAM steps. -/
noncomputable def restrictedSSSPSpace (S_pc E_pc n _m : ℕ) : ℕ :=
  (S_pc + 1000) * (n + 2) ^ (kssspSpaceExp E_pc + 1)

/-- Uniform magnitude bound on finite distance entries returned by `kSSSPRec` at every recursion
level on a top-level graph of `N` vertices (independent of recursion depth because `copyPhiLayer`
clamps intermediate potentials to `[-G'.n, G'.n]`). -/
def recDistBound (N : ℕ) : ℕ := 5 * (N + 2) ^ 11

/-- The strong (paper) hypotheses under which `kSSSP(H, s, k)` computes exact shortest-path
distances: `(H, s)` is restricted and every shortest path from `s` uses at most `k` negative edges. -/
def GoodInput (H : Graph) (s k : ℕ) : Prop :=
  H.IsRestricted s ∧ ∀ v p, H.IsShortestPath s v p → H.negCount p ≤ k

/-- Uniform per-level cost constant for `kSSSPRec` (multiplying `(N + M + 1) * (lg N)^7`). -/
noncomputable def levelCostConst (K_PC K_54 K_55 lamC : ℕ) : ℕ :=
  (5000 * K_PC + 16000 * K_54 + 2000 * K_55 + 3000000) * lamC + 1000 * buildGCConst + 500000

/-- Recursion invariant maintained across every call `kSSSPRec(H, s, k, lam, h)` starting from a
top-level pre-restricted graph with `N` vertices and `M` edges (`lam = lamC * (lg N)^6`).
Does not assume the cycle-weight condition of `Graph.IsRestricted`, so termination, word-size fit,
and the `O((N + M) (lg N)^8)` time bound hold on every `IsPreRestricted` input. -/
structure LevelInv (lamC N M w : ℕ) (H : Graph) (s k : ℕ) : Prop where
  valid : H.IsValid
  preRestr : IsPreRestricted H s
  k_le_N : k ≤ N
  k_le_Hn : k ≤ H.n
  M_le_sq : M ≤ N * N
  wordFits_top : (N + 2) ^ restrictedSSSPFit * 2 ^ restrictedSSSPFit < 2 ^ w
  budget : (H.m : ℝ) + (lg N : ℝ) ≤ levelBudget N M (kSSSPDepth (lamC * lg N ^ 6) k)
  top_or_rec : (H.n = N ∧ H.m = M) ∨ (H.inDeg s = 0 ∧ 2 * (lamC * lg N ^ 6) ≤ N)

/-! ## Elementary power and logarithm helpers -/

theorem clog2_pow_le (a k : ℕ) : Nat.clog 2 (a ^ k) ≤ k * Nat.clog 2 a := by
  refine (Nat.clog_le_iff_le_pow (by omega)).2 ?_
  calc a ^ k ≤ (2 ^ Nat.clog 2 a) ^ k := Nat.pow_le_pow_left (Nat.le_pow_clog (by omega) a) k
    _ = 2 ^ (Nat.clog 2 a * k) := (Nat.pow_mul 2 _ k).symm
    _ = 2 ^ (k * Nat.clog 2 a) := by rw [Nat.mul_comm]

theorem lg_le_mul_of_le_pow {a b k : ℕ} (h : a + 2 ≤ (b + 2) ^ k) : lg a ≤ k * lg b := by
  unfold lg
  calc Nat.clog 2 (a + 2) ≤ Nat.clog 2 ((b + 2) ^ k) := Nat.clog_mono_right 2 h
    _ ≤ k * Nat.clog 2 (b + 2) := clog2_pow_le (b + 2) k

theorem two_lt_two_pow_of_wordFits {N w : ℕ}
    (hw : (N + 2) ^ restrictedSSSPFit * 2 ^ restrictedSSSPFit < 2 ^ w) : 2 < 2 ^ w := by
  unfold restrictedSSSPFit at hw
  have h1 : 2 ^ 128 * 2 ^ 128 ≤ (N + 2) ^ 128 * 2 ^ 128 :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 128)
  have h2 : 2 < 2 ^ 128 * 2 ^ 128 := by
    rw [← pow_add]
    exact lt_of_lt_of_le (by omega : 2 < 2 ^ 2) (Nat.pow_le_pow_right (by omega) (by omega))
  exact lt_trans (lt_of_lt_of_le h2 h1) hw

theorem pow_le_wordFits {N w e : ℕ} (he : e ≤ 128)
    (hw : (N + 2) ^ restrictedSSSPFit * 2 ^ restrictedSSSPFit < 2 ^ w) :
    (N + 2) ^ e < 2 ^ w := by
  unfold restrictedSSSPFit at hw
  have h1 : (N + 2) ^ e ≤ (N + 2) ^ 128 := Nat.pow_le_pow_right (by omega) he
  have h2 : 1 ≤ 2 ^ 128 := Nat.one_le_two_pow
  have h3 : (N + 2) ^ 128 ≤ (N + 2) ^ 128 * 2 ^ 128 := Nat.le_mul_of_pos_right _ (by omega)
  exact lt_of_le_of_lt (le_trans h1 h3) hw

theorem two_mul_lam_lt_two_pow {c : ℝ} {lamC S_pc E_pc N w : ℕ} {spacePC : ℕ → ℕ → ℕ → ℕ}
    (hP : KSSSPParams c lamC S_pc E_pc spacePC)
    (hw : (N + 2) ^ restrictedSSSPFit * 2 ^ restrictedSSSPFit < 2 ^ w) :
    2 * (lamC * lg N ^ 6) < 2 ^ w := by
  unfold restrictedSSSPFit at hw
  have hL_le : lg N ≤ N + 1 := clog2_add_two_le N
  have hL6 : lg N ^ 6 ≤ (N + 2) ^ 6 := Nat.pow_le_pow_left (by omega) 6
  have hlam : 2 * lamC ≤ (N + 2) ^ 122 * 2 ^ 128 := by
    have h2 : 2 * lamC ≤ 2 ^ 201 := by
      have hhi := hP.hlam_hi
      have h201 : 2 ^ 201 = 2 * 2 ^ 200 := by
        rw [show (201 : ℕ) = 200 + 1 by omega, pow_succ, Nat.mul_comm]
      omega
    have h3 : 2 ^ 201 ≤ 2 ^ 122 * 2 ^ 128 := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    have h4 : 2 ^ 122 ≤ (N + 2) ^ 122 := Nat.pow_le_pow_left (by omega) 122
    exact le_trans h2 (le_trans h3 (Nat.mul_le_mul_right _ h4))
  have hprod : 2 * (lamC * lg N ^ 6) ≤ (N + 2) ^ 128 * 2 ^ 128 := by
    calc 2 * (lamC * lg N ^ 6) = (2 * lamC) * lg N ^ 6 := by ring
      _ ≤ ((N + 2) ^ 122 * 2 ^ 128) * (N + 2) ^ 6 := Nat.mul_le_mul hlam hL6
      _ = (N + 2) ^ 128 * 2 ^ 128 := by rw [mul_right_comm, ← pow_add]
  exact lt_of_le_of_lt hprod hw

/-! ## Top-level entry into `LevelInv` -/

theorem LevelInv.of_top {lamC w : ℕ} {H : Graph} {s : ℕ}
    (hH : H.IsValid) (hPR : IsPreRestricted H s) (hfit : WordFits restrictedSSSPFit H w) :
    LevelInv lamC H.n H.m w H s H.n := by
  refine ⟨hH, hPR, le_rfl, le_rfl, m_le_n_sq hH, ?_, ?_, Or.inl ⟨rfl, rfl⟩⟩
  · have h2 : 2 ^ restrictedSSSPFit ≤ (H.maxWeight + 2) ^ restrictedSSSPFit :=
      Nat.pow_le_pow_left (by omega) _
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ h2) hfit
  · unfold levelBudget lg
    set L := Nat.clog 2 (H.n + 2)
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast clog2_add_two_pos H.n
    have hpow : (1 : ℝ) ≤ (1 + 3 / (L : ℝ)) ^ (L - kSSSPDepth (lamC * L ^ 6) H.n) :=
      one_le_pow₀ (by linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 3) (le_of_lt hL_pos)])
    have hnn : (0 : ℝ) ≤ (H.m : ℝ) + (L : ℝ) := by positivity
    nlinarith

theorem goodInput_of_top {H : Graph} {s : ℕ} (hR : H.IsRestricted s) :
    GoodInput H s H.n :=
  ⟨hR, fun _ _ hsp => by have := hR.negCount_le_of_isShortestPath hsp; omega⟩

theorem top_buildSPT_fit {w : ℕ} {H : Graph} {s : ℕ}
    (hPR : IsPreRestricted H s) (hfit : WordFits restrictedSSSPFit H w) :
    2 * (recDistBound H.n + H.maxWeight) + 1 < 2 ^ w := by
  have h2w : 2 ^ restrictedSSSPFit ≤ (H.maxWeight + 2) ^ restrictedSSSPFit :=
    Nat.pow_le_pow_left (by omega) _
  have hwf : (H.n + 2) ^ restrictedSSSPFit * 2 ^ restrictedSSSPFit < 2 ^ w :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ h2w) hfit
  have hW : H.maxWeight ≤ H.n := isPreRestricted_maxWeight_le hPR
  have h11 : H.n + 2 ≤ (H.n + 2) ^ 11 := le_self_pow₀ (by omega) (by omega)
  have h16 : 2 * (recDistBound H.n + H.maxWeight) + 1 ≤ (H.n + 2) ^ 16 := by
    unfold recDistBound
    have h12 : 12 ≤ (H.n + 2) ^ 5 := by
      have : 2 ^ 5 ≤ (H.n + 2) ^ 5 := Nat.pow_le_pow_left (by omega) 5
      omega
    calc 2 * (5 * (H.n + 2) ^ 11 + H.maxWeight) + 1
        ≤ 12 * (H.n + 2) ^ 11 := by omega
      _ ≤ (H.n + 2) ^ 5 * (H.n + 2) ^ 11 := Nat.mul_le_mul_right _ h12
      _ = (H.n + 2) ^ 16 := by rw [← pow_add]
  exact lt_of_le_of_lt h16 (pow_le_wordFits (by omega) hwf)

/-! ## Consequences of `LevelInv` at every level -/

theorem LevelInv.hm_hn_le {lamC N M w : ℕ} {H : Graph} {s k : ℕ}
    (hI : LevelInv lamC N M w H s k) :
    H.m ≤ 135 * (N + M + 1) ∧ H.n ≤ 136 * (N + M + 1) := by
  have hbud : (H.m : ℝ) + (lg N : ℝ) ≤ 135 * ((M : ℝ) + (lg N : ℝ)) :=
    le_trans hI.budget (levelBudget_le N M _)
  have hL_le : lg N ≤ N + 1 := clog2_add_two_le N
  have hL_r : (lg N : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hL_le
  have hL_pos : (1 : ℝ) ≤ (lg N : ℝ) := by exact_mod_cast clog2_add_two_pos N
  have hm_r : (H.m : ℝ) ≤ 135 * ((N : ℝ) + (M : ℝ) + 1) := by linarith
  have hm_nat : H.m ≤ 135 * (N + M + 1) := by exact_mod_cast hm_r
  have hn_le : H.n ≤ H.m + 1 := isPreRestricted_n_le_m_add_one hI.preRestr
  exact ⟨hm_nat, by omega⟩

theorem LevelInv.hm_le_135_sq {lamC N M w : ℕ} {H : Graph} {s k : ℕ}
    (hI : LevelInv lamC N M w H s k) :
    H.m ≤ 135 * (N + 2) ^ 2 := by
  have hbud : (H.m : ℝ) + (lg N : ℝ) ≤ 135 * ((M : ℝ) + (lg N : ℝ)) :=
    le_trans hI.budget (levelBudget_le N M _)
  have hL_le : lg N ≤ N + 1 := clog2_add_two_le N
  have hM := hI.M_le_sq
  have hML : M + lg N ≤ (N + 2) ^ 2 := by
    have : (N + 2) ^ 2 = N * N + 4 * N + 4 := by ring
    omega
  have hML_r : (M : ℝ) + (lg N : ℝ) ≤ ((N : ℝ) + 2) ^ 2 := by exact_mod_cast hML
  have hL_nn : (0 : ℝ) ≤ (lg N : ℝ) := Nat.cast_nonneg _
  have hm_r : (H.m : ℝ) ≤ 135 * ((N : ℝ) + 2) ^ 2 := by linarith
  exact_mod_cast hm_r

theorem LevelInv.hn_hm_le_cube {c : ℝ} {lamC S_pc E_pc N M w : ℕ} {spacePC : ℕ → ℕ → ℕ → ℕ}
    {H : Graph} {s k : ℕ}
    (hP : KSSSPParams c lamC S_pc E_pc spacePC) (hI : LevelInv lamC N M w H s k) :
    H.n + 2 ≤ (N + 2) ^ 3 ∧ H.m + 2 ≤ (N + 2) ^ 3 ∧ H.maxWeight + 2 ≤ (N + 2) ^ 3 := by
  have hW : H.maxWeight ≤ H.n := isPreRestricted_maxWeight_le hI.preRestr
  rcases hI.top_or_rec with ⟨hn, hm⟩ | ⟨_, hlamN⟩
  · have hM := hI.M_le_sq
    have h1 : H.n + 2 ≤ (N + 2) ^ 3 := by
      rw [hn]
      exact le_self_pow₀ (by omega) (by omega)
    have h2 : H.m + 2 ≤ (N + 2) ^ 3 := by
      rw [hm]
      have hsq : N * N + 2 ≤ (N + 2) ^ 2 := by
        have : (N + 2) ^ 2 = N * N + 4 * N + 4 := by ring
        omega
      have h23 : (N + 2) ^ 2 ≤ (N + 2) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    exact ⟨h1, h2, by omega⟩
  · have hL1 : 1 ≤ lg N := clog2_add_two_pos N
    have hL6 : 1 ≤ lg N ^ 6 := Nat.one_le_pow 6 _ hL1
    have hlam_lo := hP.hlam_lo
    have hN_big : 20000 ≤ N := by nlinarith
    have hm_nat : H.m ≤ 135 * (N + 2) ^ 2 := hI.hm_le_135_sq
    have hn_le : H.n ≤ H.m + 1 := isPreRestricted_n_le_m_add_one hI.preRestr
    have hsq : 4 ≤ (N + 2) ^ 2 := Nat.pow_le_pow_left (by omega : 2 ≤ N + 2) 2
    have hm_cube : H.m + 2 ≤ (N + 2) ^ 3 := by
      calc H.m + 2 ≤ 135 * (N + 2) ^ 2 + (N + 2) ^ 2 := by omega
        _ = 136 * (N + 2) ^ 2 := by ring
        _ ≤ (N + 2) * (N + 2) ^ 2 := Nat.mul_le_mul_right _ (by omega)
        _ = (N + 2) ^ 3 := by ring
    have hn_cube : H.n + 2 ≤ (N + 2) ^ 3 := by
      calc H.n + 2 ≤ 135 * (N + 2) ^ 2 + (N + 2) ^ 2 := by omega
        _ = 136 * (N + 2) ^ 2 := by ring
        _ ≤ (N + 2) * (N + 2) ^ 2 := Nat.mul_le_mul_right _ (by omega)
        _ = (N + 2) ^ 3 := by ring
    exact ⟨hn_cube, hm_cube, by omega⟩

theorem LevelInv.lg_Hn_le {c : ℝ} {lamC S_pc E_pc N M w : ℕ} {spacePC : ℕ → ℕ → ℕ → ℕ}
    {H : Graph} {s k : ℕ}
    (hP : KSSSPParams c lamC S_pc E_pc spacePC) (hI : LevelInv lamC N M w H s k) :
    lg H.n ≤ 3 * lg N :=
  lg_le_mul_of_le_pow (hI.hn_hm_le_cube hP).1

theorem LevelInv.wordFits_lemma55 {c : ℝ} {lamC S_pc E_pc N M w : ℕ} {spacePC : ℕ → ℕ → ℕ → ℕ}
    {H : Graph} {s k : ℕ}
    (hP : KSSSPParams c lamC S_pc E_pc spacePC) (hI : LevelInv lamC N M w H s k) :
    WordFits lemma55Fit H w := by
  obtain ⟨hn, _, hW⟩ := hI.hn_hm_le_cube hP
  unfold WordFits lemma55Fit
  have h1 : (H.n + 2) ^ 12 ≤ (N + 2) ^ 36 := by
    calc (H.n + 2) ^ 12 ≤ ((N + 2) ^ 3) ^ 12 := Nat.pow_le_pow_left hn 12
      _ = (N + 2) ^ 36 := by rw [← pow_mul]
  have h2 : (H.maxWeight + 2) ^ 12 ≤ (N + 2) ^ 36 := by
    calc (H.maxWeight + 2) ^ 12 ≤ ((N + 2) ^ 3) ^ 12 := Nat.pow_le_pow_left hW 12
      _ = (N + 2) ^ 36 := by rw [← pow_mul]
  have h3 : (H.n + 2) ^ 12 * (H.maxWeight + 2) ^ 12 ≤ (N + 2) ^ 72 := by
    calc _ ≤ (N + 2) ^ 36 * (N + 2) ^ 36 := Nat.mul_le_mul h1 h2
      _ = (N + 2) ^ 72 := by rw [← pow_add]
  exact lt_of_le_of_lt h3 (pow_le_wordFits (by omega) hI.wordFits_top)

theorem LevelInv.base_distBound_le {c : ℝ} {lamC S_pc E_pc N M w : ℕ} {spacePC : ℕ → ℕ → ℕ → ℕ}
    {H : Graph} {s k : ℕ}
    (hP : KSSSPParams c lamC S_pc E_pc spacePC) (hI : LevelInv lamC N M w H s k) :
    (H.n + 1) ^ 2 * (H.maxWeight + 1) ≤ recDistBound N := by
  obtain ⟨hn, _, hW⟩ := hI.hn_hm_le_cube hP
  unfold recDistBound
  have h1 : (H.n + 1) ^ 2 ≤ (N + 2) ^ 6 := by
    calc (H.n + 1) ^ 2 ≤ ((N + 2) ^ 3) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ = (N + 2) ^ 6 := by rw [← pow_mul]
  have h9 : (H.n + 1) ^ 2 * (H.maxWeight + 1) ≤ (N + 2) ^ 9 := by
    calc _ ≤ (N + 2) ^ 6 * (N + 2) ^ 3 := Nat.mul_le_mul h1 (by omega)
      _ = (N + 2) ^ 9 := by rw [← pow_add]
  have h911 : (N + 2) ^ 9 ≤ (N + 2) ^ 11 := Nat.pow_le_pow_right (by omega) (by omega)
  omega

theorem LevelInv.base_space_le {c : ℝ} {lamC S_pc E_pc N M w : ℕ} {spacePC : ℕ → ℕ → ℕ → ℕ}
    {H : Graph} {s k : ℕ}
    (hP : KSSSPParams c lamC S_pc E_pc spacePC) (hI : LevelInv lamC N M w H s k) :
    lemma55Space H.n H.m k ≤ levelSpace S_pc E_pc N := by
  obtain ⟨hn, hm, _⟩ := hI.hn_hm_le_cube hP
  have hk : k + 1 ≤ N + 2 := by have := hI.k_le_N; omega
  have hsum : H.n + H.m + 1 ≤ 2 * (N + 2) ^ 3 := by omega
  set E := kssspSpaceExp E_pc
  have h4 : 4 ≤ E := le_max_left _ _
  have hEscc : 9 * sccWordConst ≤ E := le_trans (le_max_right _ _) (le_max_right _ _)
  have hpow4 : (N + 2) ^ 4 ≤ (N + 2) ^ E := Nat.pow_le_pow_right (by omega) h4
  have h1 : 1 ≤ (N + 2) ^ 4 := Nat.one_le_pow 4 _ (by omega)
  have hnL : (k + 1) * H.n ≤ (N + 2) ^ 4 := by
    calc (k + 1) * H.n ≤ (N + 2) * (N + 2) ^ 3 := Nat.mul_le_mul hk (by omega)
      _ = (N + 2) ^ 4 := by ring
  have hmL : (k + 1) * H.m ≤ (N + 2) ^ 4 := by
    calc (k + 1) * H.m ≤ (N + 2) * (N + 2) ^ 3 := Nat.mul_le_mul hk (by omega)
      _ = (N + 2) ^ 4 := by ring
  have hscc_arg : 4 * ((k + 1) * H.n) + 4 * ((k + 1) * H.m) + 12 ≤ (N + 2) ^ 9 := by
    have h20 : 20 ≤ (N + 2) ^ 5 := by
      have : 2 ^ 5 ≤ (N + 2) ^ 5 := Nat.pow_le_pow_left (by omega) 5
      omega
    calc 4 * ((k + 1) * H.n) + 4 * ((k + 1) * H.m) + 12
        ≤ 20 * (N + 2) ^ 4 := by omega
      _ ≤ (N + 2) ^ 5 * (N + 2) ^ 4 := Nat.mul_le_mul_right _ h20
      _ = (N + 2) ^ 9 := by rw [← pow_add]
  have hscc_pow : (4 * ((k + 1) * H.n) + 4 * ((k + 1) * H.m) + 12) ^ sccWordConst ≤ (N + 2) ^ E := by
    calc _ ≤ ((N + 2) ^ 9) ^ sccWordConst := Nat.pow_le_pow_left hscc_arg _
      _ = (N + 2) ^ (9 * sccWordConst) := by rw [← Nat.pow_mul]
      _ ≤ (N + 2) ^ E := Nat.pow_le_pow_right (by omega) hEscc
  have hbase_term : 128 * (k + 1) * (H.n + H.m + 1) ≤ 256 * (N + 2) ^ 4 := by
    calc 128 * (k + 1) * (H.n + H.m + 1)
        ≤ 128 * (N + 2) * (2 * (N + 2) ^ 3) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 128 hk) hsum
      _ = 256 * (N + 2) ^ 4 := by ring
  unfold lemma55Space lemma54Space sccSpace levelSpace
  have htot : (S_pc + 1000) * (N + 2) ^ E = S_pc * (N + 2) ^ E + 1000 * (N + 2) ^ E :=
    Nat.add_mul ..
  change _ ≤ (S_pc + 1000) * (N + 2) ^ E
  rw [htot]
  omega

theorem LevelInv.base_cost_le {c : ℝ} {lamC S_pc E_pc K_PC K_54 K_55 N M w : ℕ}
    {spacePC : ℕ → ℕ → ℕ → ℕ} {H : Graph} {s k : ℕ}
    (hP : KSSSPParams c lamC S_pc E_pc spacePC) (hI : LevelInv lamC N M w H s k)
    (hbase : k < 2 * (lamC * lg N ^ 6)) :
    K_55 * lemma55Cost H k + 200 ≤
      levelCostConst K_PC K_54 K_55 lamC * (N + M + 1) * lg N ^ 7 := by
  obtain ⟨hm, hn⟩ := hI.hm_hn_le
  have hlg : lg H.n ≤ 3 * lg N := hI.lg_Hn_le hP
  have hk1 : k + 1 ≤ 2 * lamC * lg N ^ 6 := by
    have : 2 * (lamC * lg N ^ 6) = 2 * lamC * lg N ^ 6 := by ring
    omega
  have hnm : H.n + H.m + 1 ≤ 272 * (N + M + 1) := by omega
  have hL1 : 1 ≤ lg N := clog2_add_two_pos N
  have hL7 : 1 ≤ lg N ^ 7 := Nat.one_le_pow 7 _ hL1
  have hcost : lemma55Cost H k ≤ 1632 * lamC * (N + M + 1) * lg N ^ 7 := by
    unfold lemma55Cost
    calc (k + 1) * (H.n + H.m + 1) * lg H.n
        ≤ (2 * lamC * lg N ^ 6) * (272 * (N + M + 1)) * (3 * lg N) :=
          Nat.mul_le_mul (Nat.mul_le_mul hk1 hnm) hlg
      _ = 1632 * lamC * (N + M + 1) * lg N ^ 7 := by ring
  have hC : 1632 * K_55 * lamC + 200 ≤ levelCostConst K_PC K_54 K_55 lamC := by
    unfold levelCostConst
    have h1 : 1632 * K_55 * lamC ≤ 2000 * K_55 * lamC :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    have h2 : 2000 * K_55 * lamC ≤ (5000 * K_PC + 16000 * K_54 + 2000 * K_55 + 3000000) * lamC :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have h1 : 1 ≤ (N + M + 1) * lg N ^ 7 := Nat.mul_pos (by omega) (by omega)
  calc K_55 * lemma55Cost H k + 200
      ≤ K_55 * (1632 * lamC * (N + M + 1) * lg N ^ 7) + 200 * ((N + M + 1) * lg N ^ 7) := by
        have ha := Nat.mul_le_mul_left K_55 hcost
        have hb : 200 ≤ 200 * ((N + M + 1) * lg N ^ 7) := Nat.le_mul_of_pos_right 200 h1
        omega
    _ = (1632 * K_55 * lamC + 200) * (N + M + 1) * lg N ^ 7 := by ring
    _ ≤ levelCostConst K_PC K_54 K_55 lamC * (N + M + 1) * lg N ^ 7 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hC)

/-! ## Recursive-step preconditions and modular step lemmas (`2 * lam ≤ k`) -/

theorem LevelInv.rec_preconds {c : ℝ} {lamC S_pc E_pc N M w : ℕ} {spacePC : ℕ → ℕ → ℕ → ℕ}
    {H : Graph} {s k : ℕ}
    (hP : KSSSPParams c lamC S_pc E_pc spacePC) (hI : LevelInv lamC N M w H s k)
    (hrec : 2 * (lamC * lg N ^ 6) ≤ k) :
    let lam := lamC * lg N ^ 6
    20000 ≤ N ∧ 2 ≤ H.n ∧ 1 ≤ k / (2 * lam) ∧ 1 ≤ lam ∧
    10000 * Real.logb 2 ((H.n : ℝ) + 2) ^ 4 ≤ (lam : ℝ) ∧
    c * Real.logb 2 ((H.n : ℝ) + 2) ^ 2 / Real.sqrt (lam : ℝ) ≤ 1 / (lg N : ℝ) ∧
    WordFits pathCoverFit H.posPart w := by
  intro lam
  have hL1 : 1 ≤ lg N := clog2_add_two_pos N
  have hL6 : 1 ≤ lg N ^ 6 := Nat.one_le_pow 6 _ hL1
  have hlam_lo := hP.hlam_lo
  have hlam_ge : 10000 ≤ lam := by dsimp only [lam]; nlinarith
  have hN_big : 20000 ≤ N := by have := hI.k_le_N; omega
  have hHn2 : 2 ≤ H.n := by have := hI.k_le_Hn; omega
  have hd1 : 1 ≤ k / (2 * lam) := Nat.div_pos hrec (by omega)
  have hlog : Real.logb 2 ((H.n : ℝ) + 2) ≤ 10 * (Nat.clog 2 (N + 2) : ℝ) :=
    logb_n_le_ten_mul_L_pre hI.M_le_sq hI.preRestr hI.budget
  obtain ⟨hpc1, hpc2⟩ :=
    pathCover_precond_of_log_le_const hP.hc hP.hlam_lo hP.hlam_pc N hlog
  obtain ⟨hn, _, hW⟩ := hI.hn_hm_le_cube hP
  have hWp : H.posPart.maxWeight + 2 ≤ (N + 2) ^ 3 := by
    have := Graph.maxWeight_posPart_le H; omega
  have hwf : WordFits pathCoverFit H.posPart w := by
    unfold WordFits pathCoverFit
    have h1 : (H.posPart.n + 2) ^ 5 ≤ (N + 2) ^ 15 := by
      change (H.n + 2) ^ 5 ≤ (N + 2) ^ 15
      calc (H.n + 2) ^ 5 ≤ ((N + 2) ^ 3) ^ 5 := Nat.pow_le_pow_left hn 5
        _ = (N + 2) ^ 15 := by rw [← pow_mul]
    have h2 : (H.posPart.maxWeight + 2) ^ 5 ≤ (N + 2) ^ 15 := by
      calc (H.posPart.maxWeight + 2) ^ 5 ≤ ((N + 2) ^ 3) ^ 5 := Nat.pow_le_pow_left hWp 5
        _ = (N + 2) ^ 15 := by rw [← pow_mul]
    have h3 : (H.posPart.n + 2) ^ 5 * (H.posPart.maxWeight + 2) ^ 5 ≤ (N + 2) ^ 30 := by
      calc _ ≤ (N + 2) ^ 15 * (N + 2) ^ 15 := Nat.mul_le_mul h1 h2
        _ = (N + 2) ^ 30 := by rw [← pow_add]
    exact lt_of_le_of_lt h3 (pow_le_wordFits (by omega) hI.wordFits_top)
  exact ⟨hN_big, hHn2, hd1, by omega, hpc1, hpc2, hwf⟩

/-- Step lemma 1: vertex and edge size bounds for `G'` and `G''` at a recursive step. -/
theorem recStep_sizes {c : ℝ} {lamC S_pc E_pc N M w : ℕ}
    {spacePC : ℕ → ℕ → ℕ → ℕ} {H G'₀ : Graph} {s k : ℕ} {π rep : ℕ → ℕ}
    (hP : KSSSPParams c lamC S_pc E_pc spacePC)
    (hI : LevelInv lamC N M w H s k)
    (hrec : 2 * (lamC * lg N ^ 6) ≤ k)
    (hpc : IsPathCoverOutput c H.posPart G'₀ π rep (k / (2 * (lamC * lg N ^ 6))) (lamC * lg N ^ 6)) :
    let lam := lamC * lg N ^ 6
    let x := 2 * lam
    let G' := restoreWeights H G'₀ π
    let G'' := layeredGraph H G' π rep s x
    G'.m ≤ 2 * H.m ∧ G'.n ≤ 4 * H.m ∧
    G'.n ≤ 540 * (N + M + 1) ∧ G'.m ≤ 270 * (N + M + 1) ∧
    G'.n + 2 ≤ (N + 2) ^ 3 ∧ G'.m + 2 ≤ (N + 2) ^ 3 ∧
    G''.n ≤ 4 * x * H.m + 1 ∧ G''.m ≤ 10 * x * H.m ∧
    G''.n + 2 ≤ (N + 2) ^ 4 ∧ G''.m + 2 ≤ (N + 2) ^ 4 := by
  intro lam x G' G''
  obtain ⟨hN_big, hHn2, _, _, _, hpc2, _⟩ := hI.rec_preconds hP hrec
  obtain ⟨hHm_135, _⟩ := hI.hm_hn_le
  have hHm_sq : H.m ≤ 135 * (N + 2) ^ 2 := hI.hm_le_135_sq
  obtain ⟨_, hcov, hedge_r, hdeg_r⟩ := hpc
  have hG'_m : G'.m = G'₀.m := restoreWeights_m H G'₀ π
  set ε : ℝ := c * Real.logb 2 ((H.n : ℝ) + 2) ^ 2 / Real.sqrt (lam : ℝ)
  have hL_ge1 : (1 : ℝ) ≤ (lg N : ℝ) := by exact_mod_cast clog2_add_two_pos N
  have hε_le1 : ε ≤ 1 := le_trans hpc2 (div_le_one_of_le₀ hL_ge1 (by linarith))
  have hpn : H.posPart.n = H.n := rfl
  have hpm : H.posPart.m = H.m := by simp [Graph.posPart, Graph.m]
  rw [hpn, hpm] at hedge_r hdeg_r
  have hedge_H : (G'₀.m : ℝ) ≤ (1 + ε) * (H.m : ℝ) := hedge_r
  have hdeg_H : ((∑ v ∈ Finset.range G'₀.n, H.deg (π v) : ℕ) : ℝ) ≤ (1 + ε) * (2 * (H.m : ℝ)) := by
    have hdeg_pos : ∀ u, H.posPart.deg u = H.deg u := fun u => by
      simp [Graph.deg, Graph.outDeg, Graph.inDeg, Graph.posPart, List.filter_map, Function.comp_def]
    simpa only [hdeg_pos] using hdeg_r
  have hG'm_2H : G'.m ≤ 2 * H.m := by
    have hr : (G'.m : ℝ) ≤ 2 * (H.m : ℝ) := by
      rw [hG'_m]; nlinarith [Nat.cast_nonneg (α := ℝ) H.m]
    exact_mod_cast hr
  have hG'n_4H : G'.n ≤ 4 * H.m := by
    have h1 : G'₀.n ≤ ∑ v ∈ Finset.range G'₀.n, H.deg (π v) :=
      pathCover_n_le_deg_sum_pre hI.preRestr hHn2 hcov.1.1
    have h1r : (G'.n : ℝ) ≤ ((∑ v ∈ Finset.range G'₀.n, H.deg (π v) : ℕ) : ℝ) := by
      exact_mod_cast h1
    have hr : (G'.n : ℝ) ≤ 4 * (H.m : ℝ) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) H.m]
    exact_mod_cast hr
  have hsq : 4 ≤ (N + 2) ^ 2 := Nat.pow_le_pow_left (by omega : 2 ≤ N + 2) 2
  have hcu : 8 ≤ (N + 2) ^ 3 := Nat.pow_le_pow_left (by omega : 2 ≤ N + 2) 3
  have hG'n_cube : G'.n + 2 ≤ (N + 2) ^ 3 := by
    calc G'.n + 2 ≤ 4 * (135 * (N + 2) ^ 2) + (N + 2) ^ 2 := by omega
      _ = 541 * (N + 2) ^ 2 := by ring
      _ ≤ (N + 2) * (N + 2) ^ 2 := Nat.mul_le_mul_right _ (by omega)
      _ = (N + 2) ^ 3 := by ring
  have hG'm_cube : G'.m + 2 ≤ (N + 2) ^ 3 := by
    calc G'.m + 2 ≤ 2 * (135 * (N + 2) ^ 2) + (N + 2) ^ 2 := by omega
      _ = 271 * (N + 2) ^ 2 := by ring
      _ ≤ (N + 2) * (N + 2) ^ 2 := Nat.mul_le_mul_right _ (by omega)
      _ = (N + 2) ^ 3 := by ring
  let out : PathCoverOut := ⟨G'₀, π, rep⟩
  have hG''n_nat : G''.n ≤ 4 * x * H.m + 1 := by
    have h1 := layeredGraph_n_le_pre (out := out) (x := x) hI.preRestr hHn2 hcov.1.1 hdeg_H
    change (G''.n : ℝ) ≤ 2 * (x : ℝ) * (1 + ε) * (H.m : ℝ) + 1 at h1
    have h12 : (1 + ε) * (H.m : ℝ) ≤ 2 * (H.m : ℝ) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) H.m]
    have h2 : 2 * (x : ℝ) * ((1 + ε) * (H.m : ℝ)) ≤ 2 * (x : ℝ) * (2 * (H.m : ℝ)) :=
      mul_le_mul_of_nonneg_left h12 (by positivity)
    have hr : (G''.n : ℝ) ≤ 4 * (x : ℝ) * (H.m : ℝ) + 1 := by linarith
    exact_mod_cast hr
  have hG''m_nat : G''.m ≤ 10 * x * H.m := by
    have h1 := layeredGraph_m_le_pre (out := out) (x := x) hI.preRestr hHn2 hcov.1.1 hedge_H hdeg_H
    change (G''.m : ℝ) ≤ 5 * (x : ℝ) * (1 + ε) * (H.m : ℝ) at h1
    have h12 : (1 + ε) * (H.m : ℝ) ≤ 2 * (H.m : ℝ) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) H.m]
    have h2 : 5 * (x : ℝ) * ((1 + ε) * (H.m : ℝ)) ≤ 5 * (x : ℝ) * (2 * (H.m : ℝ)) :=
      mul_le_mul_of_nonneg_left h12 (by positivity)
    have hr : (G''.m : ℝ) ≤ 10 * (x : ℝ) * (H.m : ℝ) := by linarith
    exact_mod_cast hr
  have hx_le_N : x ≤ N := by have := hI.k_le_N; omega
  have hG''n_pow4 : G''.n + 2 ≤ (N + 2) ^ 4 := by
    have h4xh : 4 * x * H.m ≤ 540 * (N + 2) ^ 3 := by
      calc 4 * x * H.m ≤ 4 * (N + 2) * (135 * (N + 2) ^ 2) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 4 (by omega)) hHm_sq
        _ = 540 * (N + 2) ^ 3 := by ring
    calc G''.n + 2 ≤ 540 * (N + 2) ^ 3 + (N + 2) ^ 3 := by omega
      _ = 541 * (N + 2) ^ 3 := by ring
      _ ≤ (N + 2) * (N + 2) ^ 3 := Nat.mul_le_mul_right _ (by omega)
      _ = (N + 2) ^ 4 := by ring
  have hG''m_pow4 : G''.m + 2 ≤ (N + 2) ^ 4 := by
    have h10xh : 10 * x * H.m ≤ 1350 * (N + 2) ^ 3 := by
      calc 10 * x * H.m ≤ 10 * (N + 2) * (135 * (N + 2) ^ 2) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 10 (by omega)) hHm_sq
        _ = 1350 * (N + 2) ^ 3 := by ring
    calc G''.m + 2 ≤ 1350 * (N + 2) ^ 3 + (N + 2) ^ 3 := by omega
      _ = 1351 * (N + 2) ^ 3 := by ring
      _ ≤ (N + 2) * (N + 2) ^ 3 := Nat.mul_le_mul_right _ (by omega)
      _ = (N + 2) ^ 4 := by ring
  exact ⟨hG'm_2H, hG'n_4H, by omega, by omega, hG'n_cube, hG'm_cube,
         hG''n_nat, hG''m_nat, hG''n_pow4, hG''m_pow4⟩

/-- Step lemma 2: preservation of `LevelInv` for the recursive call on `(G^C, G'.n, k / 2)`
under `IsPreRestricted` alone (without assuming the cycle-weight condition). -/
theorem recStep_levelInv {c : ℝ} {lamC S_pc E_pc N M w : ℕ}
    {spacePC : ℕ → ℕ → ℕ → ℕ} {H G'₀ : Graph} {s k : ℕ} {π rep : ℕ → ℕ} {comp : List ℕ}
    (hP : KSSSPParams c lamC S_pc E_pc spacePC)
    (hI : LevelInv lamC N M w H s k)
    (hrec : 2 * (lamC * lg N ^ 6) ≤ k)
    (hpc : IsPathCoverOutput c H.posPart G'₀ π rep (k / (2 * (lamC * lg N ^ 6))) (lamC * lg N ^ 6))
    (htopo : IsTopoSCC (restoreWeights H G'₀ π) comp) :
    let G' := restoreWeights H G'₀ π
    let GC := sccGraph G' (fun u => comp.getD u 0)
    LevelInv lamC N M w GC G'.n (k / 2) := by
  intro G' GC
  set lam := lamC * lg N ^ 6
  obtain ⟨_, hHn2, _, hlam1, _, hpc2, _⟩ := hI.rec_preconds hP hrec
  obtain ⟨hG'₀_val, hcov, hedge_r, hdeg_r⟩ := hpc
  have hG'_val : G'.IsValid := restoreWeights_isValid hG'₀_val
  let out : PathCoverOut := ⟨G'₀, π, rep⟩
  obtain ⟨scc, hscc_eq⟩ := exists_sccTool_of_isTopoSCC hG'_val htopo
  have hGC_eq : GC = sccGraph G' (scc.comp G') := by dsimp only [GC]; rw [hscc_eq]
  have hGC_val : GC.IsValid := sccGraph_isValid hG'_val _
  have hGC_pre : IsPreRestricted GC G'.n :=
    isPreRestricted_sccGraph hI.valid hI.preRestr hcov
  have hGC_n_ge : k / 2 ≤ GC.n := by
    have hHn_le_G'n : H.n ≤ G'.n := n_le_of_hasReps hcov.2.1
    have := hI.k_le_Hn
    change k / 2 ≤ G'.n + 1
    omega
  have hdepth_step : kSSSPDepth lam k = 1 + kSSSPDepth lam (k / 2) := by
    conv_lhs => rw [kSSSPDepth]
    have hnot : ¬ (k < 2 * lam ∨ lam = 0) := by omega
    simp [hnot]
  have hdepth_lt : kSSSPDepth lam k < lg N := by
    have h1 := kSSSPDepth_lt_clog2 lam k
    have h2 : Nat.clog 2 (k + 2) ≤ Nat.clog 2 (N + 2) :=
      Nat.clog_mono_right 2 (by have := hI.k_le_N; omega)
    unfold lg; omega
  have hpn : H.posPart.n = H.n := rfl
  have hpm : H.posPart.m = H.m := by simp [Graph.posPart, Graph.m]
  rw [hpn, hpm] at hedge_r hdeg_r
  have hedge_H : (out.G'.m : ℝ) ≤
      (1 + c * Real.logb 2 ((H.n : ℝ) + 2) ^ 2 / Real.sqrt (lam : ℝ)) * (H.m : ℝ) := hedge_r
  have hdeg_H : ((∑ v ∈ Finset.range out.G'.n, H.deg (out.π v) : ℕ) : ℝ) ≤
      (1 + c * Real.logb 2 ((H.n : ℝ) + 2) ^ 2 / Real.sqrt (lam : ℝ)) * (2 * (H.m : ℝ)) := by
    have hdeg_pos : ∀ u, H.posPart.deg u = H.deg u := fun u => by
      simp [Graph.deg, Graph.outDeg, Graph.inDeg, Graph.posPart, List.filter_map, Function.comp_def]
    simpa only [hdeg_pos] using hdeg_r
  have hGC_budget : (GC.m : ℝ) + (lg N : ℝ) ≤ levelBudget N M (kSSSPDepth lam (k / 2)) := by
    rcases hI.top_or_rec with ⟨_, hmM⟩ | ⟨hin0, _⟩
    · exact levelBudget_step_top_pre (out := out) hI.valid hI.preRestr hHn2 (by omega) hpc2
        hcov.1.1 hcov.2.1 hedge_H hdeg_H _
    · rw [hGC_eq]
      have hr1 : 1 ≤ kSSSPDepth lam k := by omega
      have hrL : kSSSPDepth lam k ≤ Nat.clog 2 (N + 2) := by unfold lg at hdepth_lt; omega
      have hsub : kSSSPDepth lam k - 1 = kSSSPDepth lam (k / 2) := by omega
      rw [← hsub]
      exact levelBudget_step_rec_pre (out := out) hr1 hrL hI.valid hI.preRestr hHn2 hin0 hI.budget
        (Nat.cast_nonneg _) hpc2 hG'₀_val hcov hedge_H hdeg_H scc
  have hGC_inDeg : GC.inDeg G'.n = 0 := sccGraph_inDeg_src hG'_val _
  exact ⟨hGC_val, hGC_pre, by have := hI.k_le_N; omega, hGC_n_ge,
         hI.M_le_sq, hI.wordFits_top, hGC_budget, Or.inr ⟨hGC_inDeg, by have := hI.k_le_N; omega⟩⟩

/-- Conditional preservation of `GoodInput` (`lemma_5_7` + `lemma_5_8`) for the recursive call on
`(G^C, G'.n, k / 2)`. -/
theorem recStep_goodInput {c : ℝ} {lamC S_pc E_pc N M w : ℕ}
    {spacePC : ℕ → ℕ → ℕ → ℕ} {H G'₀ : Graph} {s k : ℕ} {π rep : ℕ → ℕ} {comp : List ℕ}
    (hP : KSSSPParams c lamC S_pc E_pc spacePC)
    (hI : LevelInv lamC N M w H s k)
    (hrec : 2 * (lamC * lg N ^ 6) ≤ k)
    (hpc : IsPathCoverOutput c H.posPart G'₀ π rep (k / (2 * (lamC * lg N ^ 6))) (lamC * lg N ^ 6))
    (htopo : IsTopoSCC (restoreWeights H G'₀ π) comp)
    (hgood : GoodInput H s k) :
    let G' := restoreWeights H G'₀ π
    let GC := sccGraph G' (fun u => comp.getD u 0)
    GoodInput GC G'.n (k / 2) := by
  intro G' GC
  set lam := lamC * lg N ^ 6
  obtain ⟨_, _, _, hlam1, _, _, _⟩ := hI.rec_preconds hP hrec
  obtain ⟨hG'₀_val, hcov, _, _⟩ := hpc
  have hG'_val : G'.IsValid := restoreWeights_isValid hG'₀_val
  let out : PathCoverOut := ⟨G'₀, π, rep⟩
  obtain ⟨scc, hscc_eq⟩ := exists_sccTool_of_isTopoSCC hG'_val htopo
  have hGC_eq : GC = sccGraph G' (scc.comp G') := by dsimp only [GC]; rw [hscc_eq]
  have hGC_restr : GC.IsRestricted G'.n := by
    rw [hGC_eq]; exact (lemma_5_7 (out := out) hI.valid hgood.1 hG'₀_val hcov scc).2
  have hlam_d : lam * (k / (2 * lam)) ≤ k / 2 := by
    have hmul : (2 * lam) * (k / (2 * lam)) ≤ k := Nat.mul_div_le k (2 * lam)
    have heq : (2 * lam) * (k / (2 * lam)) = 2 * (lam * (k / (2 * lam))) := by ring
    omega
  have hGC_neg : ∀ v p, GC.IsShortestPath G'.n v p → GC.negCount p ≤ k / 2 := by
    rw [hGC_eq]
    intro v p hsp
    exact lemma_5_8 (out := out) hI.valid hgood.1 hG'₀_val hcov scc hlam_d hsp
  exact ⟨hGC_restr, hGC_neg⟩

/-- Conditional SCC nonnegativity (`lemma_5_9`) of `G''_φ` when `H` is restricted and
`φ = layeredPotential G' x (GC.dist G'.n)`. -/
theorem recStep_scc_nonneg {c : ℝ} {lamC N M w : ℕ}
    {H G'₀ : Graph} {s k : ℕ} {π rep : ℕ → ℕ} {comp : List ℕ}
    (hI : LevelInv lamC N M w H s k)
    (hpc : IsPathCoverOutput c H.posPart G'₀ π rep (k / (2 * (lamC * lg N ^ 6))) (lamC * lg N ^ 6))
    (htopo : IsTopoSCC (restoreWeights H G'₀ π) comp)
    (hR : H.IsRestricted s) :
    let lam := lamC * lg N ^ 6
    let x := 2 * lam
    let G' := restoreWeights H G'₀ π
    let GC := sccGraph G' (fun u => comp.getD u 0)
    let G'' := layeredGraph H G' π rep s x
    let φ := layeredPotential G' x (GC.dist G'.n)
    ∀ e ∈ (G''.adjust φ).edges, e.2.1 ∈ (G''.adjust φ).scc e.1 → 0 ≤ e.2.2 := by
  intro lam x G' GC G'' φ
  obtain ⟨hG'₀_val, hcov, _, _⟩ := hpc
  have hG'_val : G'.IsValid := restoreWeights_isValid hG'₀_val
  let out : PathCoverOut := ⟨G'₀, π, rep⟩
  obtain ⟨scc, hscc_eq⟩ := exists_sccTool_of_isTopoSCC hG'_val htopo
  have hGC_eq : GC = sccGraph G' (scc.comp G') := by dsimp only [GC]; rw [hscc_eq]
  have hlem := lemma_5_9 (out := out) (d := ((k / (2 * lam) : ℕ) : ℝ)) (lam := (lam : ℝ))
    (x := x) hI.valid hR hG'₀_val hcov scc
  intro e he hscc
  have hφ_eq : φ = layeredPotential G' x ((sccGraph G' (scc.comp G')).dist G'.n) := by
    dsimp only [φ]; rw [hGC_eq]
  rw [hφ_eq] at he hscc
  exact hlem e he hscc

/-- Step lemma 3: validity, `WordFits lemma54Fit`, `AdjustFits`, clamp bound `2 * G'.n + 1 < 2 ^ w`,
and unconditional combine-distance bounds (both `recDistBound N` and `< 2 ^ w`) for `G''` and
`G''_φ`, holding for ANY potential `φ` bounded by `G'.n` (in particular `clampedLayeredPotential`). -/
theorem recStep_layered_fits {c : ℝ} {lamC S_pc E_pc N M w : ℕ}
    {spacePC : ℕ → ℕ → ℕ → ℕ} {H G'₀ : Graph} {s k : ℕ} {π rep : ℕ → ℕ} {φ : ℕ → ℤ}
    (hP : KSSSPParams c lamC S_pc E_pc spacePC)
    (hI : LevelInv lamC N M w H s k)
    (hrec : 2 * (lamC * lg N ^ 6) ≤ k)
    (hpc : IsPathCoverOutput c H.posPart G'₀ π rep (k / (2 * (lamC * lg N ^ 6))) (lamC * lg N ^ 6))
    (hφ_le : ∀ v, (φ v).natAbs ≤ G'₀.n) :
    let lam := lamC * lg N ^ 6
    let x := 2 * lam
    let G' := restoreWeights H G'₀ π
    let G'' := layeredGraph H G' π rep s x
    (G''.adjust φ).IsValid ∧
    2 * G'.n + 1 < 2 ^ w ∧
    WordFits lemma54Fit (G''.adjust φ) w ∧
    AdjustFits w G'' φ ∧
    (∀ v < x * G'.n, ∀ z : ℤ,
      z.natAbs ≤ ((G''.adjust φ).n + 1) ^ 2 * ((G''.adjust φ).maxWeight + 1) →
      z.natAbs + (φ v).natAbs ≤ recDistBound N ∧ encInt (z + φ v) + 1 < 2 ^ w) := by
  intro lam x G' G''
  obtain ⟨hN_big, _, _, _, _, _, _⟩ := hI.rec_preconds hP hrec
  obtain ⟨_, _, _, _, hG'n_cube, _, _, _, hG''n_pow4, _⟩ := recStep_sizes hP hI hrec hpc
  change G'.n + 2 ≤ (N + 2) ^ 3 at hG'n_cube
  change G''.n + 2 ≤ (N + 2) ^ 4 at hG''n_pow4
  obtain ⟨_, _, hHW_cube⟩ := hI.hn_hm_le_cube hP
  obtain ⟨hG'₀_val, hcov, _, _⟩ := hpc
  have hG'_val : G'.IsValid := restoreWeights_isValid hG'₀_val
  have hG''_val : G''.IsValid := layeredGraph_isValid hI.valid hG'_val hcov.2.1
  have hG''φ_val : (G''.adjust φ).IsValid := hG''_val.adjust φ
  have hφ_bound : ∀ v, (φ v).natAbs ≤ (N + 2) ^ 3 := fun v => by
    have := hφ_le v
    change G'₀.n + 2 ≤ (N + 2) ^ 3 at hG'n_cube
    omega
  have hlim_lt : 2 * G'.n + 1 < 2 ^ w := by
    have h4 : 2 * G'.n + 1 ≤ (N + 2) ^ 4 := by
      calc 2 * G'.n + 1 ≤ 2 * (N + 2) ^ 3 := by omega
        _ ≤ (N + 2) * (N + 2) ^ 3 := Nat.mul_le_mul_right _ (by omega)
        _ = (N + 2) ^ 4 := by ring
    exact lt_of_le_of_lt h4 (pow_le_wordFits (by omega) hI.wordFits_top)
  have hG''W_le : G''.maxWeight ≤ (N + 2) ^ 3 := by
    have h1 := maxWeight_layeredGraph_le (H := H) (G'₀ := G'₀) (π := π) (rep := rep) (s := s) (x := x)
      hI.valid hcov.1.1
    change G''.maxWeight ≤ H.maxWeight at h1
    omega
  have hG''φW_3 : (G''.adjust φ).maxWeight + 2 ≤ 3 * (N + 2) ^ 3 := by
    have h1 := maxWeight_adjust_le hG''_val.1 (φ := φ) (B := (N + 2) ^ 3) (fun v _ => hφ_bound v)
    have h3 : 2 ≤ (N + 2) ^ 3 :=
      le_trans (by decide : 2 ≤ 2 ^ 3) (Nat.pow_le_pow_left (by omega : 2 ≤ N + 2) 3)
    have hH_le : G''.maxWeight + 2 ≤ (N + 2) ^ 3 := by
      have h1' := maxWeight_layeredGraph_le (H := H) (G'₀ := G'₀) (π := π) (rep := rep) (s := s) (x := x)
        hI.valid hcov.1.1
      change G''.maxWeight ≤ H.maxWeight at h1'
      omega
    omega
  have hG''φW_4 : (G''.adjust φ).maxWeight + 2 ≤ (N + 2) ^ 4 := by
    calc (G''.adjust φ).maxWeight + 2 ≤ 3 * (N + 2) ^ 3 := hG''φW_3
      _ ≤ (N + 2) * (N + 2) ^ 3 := Nat.mul_le_mul_right _ (by omega)
      _ = (N + 2) ^ 4 := by ring
  have hwf54 : WordFits lemma54Fit (G''.adjust φ) w := by
    unfold WordFits lemma54Fit
    have hn6 : ((G''.adjust φ).n + 2) ^ 6 ≤ (N + 2) ^ 24 := by
      change (G''.n + 2) ^ 6 ≤ (N + 2) ^ 24
      calc (G''.n + 2) ^ 6 ≤ ((N + 2) ^ 4) ^ 6 := Nat.pow_le_pow_left hG''n_pow4 6
        _ = (N + 2) ^ 24 := by rw [← pow_mul]
    have hw6 : ((G''.adjust φ).maxWeight + 2) ^ 6 ≤ (N + 2) ^ 24 := by
      calc ((G''.adjust φ).maxWeight + 2) ^ 6 ≤ ((N + 2) ^ 4) ^ 6 :=
            Nat.pow_le_pow_left hG''φW_4 6
        _ = (N + 2) ^ 24 := by rw [← pow_mul]
    have hprod : ((G''.adjust φ).n + 2) ^ 6 * ((G''.adjust φ).maxWeight + 2) ^ 6 ≤ (N + 2) ^ 48 := by
      calc _ ≤ (N + 2) ^ 24 * (N + 2) ^ 24 := Nat.mul_le_mul hn6 hw6
        _ = (N + 2) ^ 48 := by rw [← pow_add]
    exact lt_of_le_of_lt hprod (pow_le_wordFits (by omega) hI.wordFits_top)
  have hadjFits : AdjustFits w G'' φ := by
    intro e he
    have hew : e.2.2.natAbs ≤ G''.maxWeight := Graph.natAbs_le_maxWeight he
    have h1 : (e.2.2 + φ e.1).natAbs ≤ 2 * (N + 2) ^ 3 := by
      calc (e.2.2 + φ e.1).natAbs ≤ e.2.2.natAbs + (φ e.1).natAbs := Int.natAbs_add_le _ _
        _ ≤ (N + 2) ^ 3 + (N + 2) ^ 3 := by have := hφ_bound e.1; omega
        _ = 2 * (N + 2) ^ 3 := by ring
    have h2 : (e.2.2 + φ e.1 - φ e.2.1).natAbs ≤ 3 * (N + 2) ^ 3 := by
      calc (e.2.2 + φ e.1 - φ e.2.1).natAbs
          ≤ (e.2.2 + φ e.1).natAbs + (φ e.2.1).natAbs := Int.natAbs_sub_le _ _
        _ ≤ 2 * (N + 2) ^ 3 + (N + 2) ^ 3 := by have := hφ_bound e.2.1; omega
        _ = 3 * (N + 2) ^ 3 := by ring
    have henc : ∀ z : ℤ, encInt z ≤ 2 * z.natAbs := encInt_le_two_mul_natAbs
    have hlt4 : 6 * (N + 2) ^ 3 < 2 ^ w := by
      have h4 : 6 * (N + 2) ^ 3 ≤ (N + 2) ^ 4 := by
        calc 6 * (N + 2) ^ 3 ≤ (N + 2) * (N + 2) ^ 3 := Nat.mul_le_mul_right _ (by omega)
          _ = (N + 2) ^ 4 := by ring
      exact lt_of_le_of_lt h4 (pow_le_wordFits (by omega) hI.wordFits_top)
    exact ⟨lt_of_le_of_lt (le_trans (henc _) (by omega)) hlt4,
           lt_of_le_of_lt (le_trans (henc _) (by omega)) hlt4⟩
  have hcombFits : ∀ v < x * G'.n, ∀ z : ℤ,
      z.natAbs ≤ ((G''.adjust φ).n + 1) ^ 2 * ((G''.adjust φ).maxWeight + 1) →
      z.natAbs + (φ v).natAbs ≤ recDistBound N ∧ encInt (z + φ v) + 1 < 2 ^ w := by
    intro v _ z hz_bd
    have hn2 : ((G''.adjust φ).n + 1) ^ 2 ≤ (N + 2) ^ 8 := by
      change (G''.n + 1) ^ 2 ≤ (N + 2) ^ 8
      calc (G''.n + 1) ^ 2 ≤ ((N + 2) ^ 4) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ = (N + 2) ^ 8 := by rw [← pow_mul]
    have hz_11 : z.natAbs ≤ 3 * (N + 2) ^ 11 := by
      calc z.natAbs ≤ ((G''.adjust φ).n + 1) ^ 2 * ((G''.adjust φ).maxWeight + 1) := hz_bd
        _ ≤ (N + 2) ^ 8 * (3 * (N + 2) ^ 3) := Nat.mul_le_mul hn2 (by omega)
        _ = 3 * (N + 2) ^ 11 := by ring
    have hφ_11 : (φ v).natAbs ≤ (N + 2) ^ 11 :=
      le_trans (hφ_bound v) (Nat.pow_le_pow_right (by omega) (by omega))
    have hsum_le : z.natAbs + (φ v).natAbs ≤ recDistBound N := by
      unfold recDistBound; omega
    have henc : encInt (z + φ v) ≤ 2 * (z + φ v).natAbs := encInt_le_two_mul_natAbs _
    have habs : (z + φ v).natAbs ≤ z.natAbs + (φ v).natAbs := Int.natAbs_add_le _ _
    have h12 : 2 * recDistBound N + 1 ≤ (N + 2) ^ 12 := by
      unfold recDistBound
      have h1 : 1 ≤ (N + 2) ^ 11 := Nat.one_le_pow 11 _ (by omega)
      calc 2 * (5 * (N + 2) ^ 11) + 1 ≤ 11 * (N + 2) ^ 11 := by omega
        _ ≤ (N + 2) * (N + 2) ^ 11 := Nat.mul_le_mul_right _ (by omega)
        _ = (N + 2) ^ 12 := by ring
    exact ⟨hsum_le, lt_of_le_of_lt (show encInt (z + φ v) + 1 ≤ (N + 2) ^ 12 by omega)
      (pow_le_wordFits (by omega) hI.wordFits_top)⟩
  exact ⟨hG''φ_val, hlim_lt, hwf54, hadjFits, hcombFits⟩

/-- Step lemma 4: total heap space of Stage 1 + Stage 2 fits in `levelSpace S_pc E_pc N`. -/
theorem recStep_space {c : ℝ} {lamC S_pc E_pc N M w : ℕ}
    {spacePC : ℕ → ℕ → ℕ → ℕ} {H G'₀ : Graph} {s k : ℕ} {π rep : ℕ → ℕ}
    (hP : KSSSPParams c lamC S_pc E_pc spacePC)
    (hI : LevelInv lamC N M w H s k)
    (hrec : 2 * (lamC * lg N ^ 6) ≤ k)
    (hpc : IsPathCoverOutput c H.posPart G'₀ π rep (k / (2 * (lamC * lg N ^ 6))) (lamC * lg N ^ 6)) :
    let lam := lamC * lg N ^ 6
    let x := 2 * lam
    let G' := restoreWeights H G'₀ π
    let G'' := layeredGraph H G' π rep s x
    H.n + 11 + H.m + spacePC H.n H.m lam + restoreSpace H.n G'.m + 4 + buildGCSpace G'.n G'.m +
      4 + layeredSpace G'.n G''.m x + G''.n + G''.m + lemma54Space G''.n G''.m ≤
      levelSpace S_pc E_pc N := by
  intro lam x G' G''
  obtain ⟨hN_big, _, _, _, _, _, _⟩ := hI.rec_preconds hP hrec
  obtain ⟨hHn_cube, hHm_cube, _⟩ := hI.hn_hm_le_cube hP
  obtain ⟨_, _, _, _, hG'n_cube, hG'm_cube, _, _, hG''n_pow4, hG''m_pow4⟩ :=
    recStep_sizes hP hI hrec hpc
  change G'.n + 2 ≤ (N + 2) ^ 3 at hG'n_cube
  change G'.m + 2 ≤ (N + 2) ^ 3 at hG'm_cube
  change G''.n + 2 ≤ (N + 2) ^ 4 at hG''n_pow4
  change G''.m + 2 ≤ (N + 2) ^ 4 at hG''m_pow4
  set E := kssspSpaceExp E_pc
  have hE4 : 4 ≤ E := le_max_left _ _
  have hEpc : 4 * E_pc ≤ E := le_trans (le_max_left _ _) (le_max_right _ _)
  have hEscc9 : 9 * sccWordConst ≤ E := le_trans (le_max_right _ _) (le_max_right _ _)
  have hEscc : 4 * sccWordConst ≤ E := le_trans (by omega) hEscc9
  have hpow4 : (N + 2) ^ 4 ≤ (N + 2) ^ E := Nat.pow_le_pow_right (by omega) hE4
  have hpow34 : (N + 2) ^ 3 ≤ (N + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
  have hlam_cube : lam ≤ (N + 2) ^ 3 := by
    have h1 : lam ≤ N := by have := hI.k_le_N; omega
    have h2 : N + 2 ≤ (N + 2) ^ 3 := le_self_pow₀ (by omega) (by omega)
    omega
  have hspPC : spacePC H.n H.m lam ≤ S_pc * (N + 2) ^ E := by
    have harg : H.n + H.m + lam + 2 ≤ (N + 2) ^ 4 := by
      calc H.n + H.m + lam + 2 ≤ 3 * (N + 2) ^ 3 := by omega
        _ ≤ (N + 2) * (N + 2) ^ 3 := Nat.mul_le_mul_right _ (by omega)
        _ = (N + 2) ^ 4 := by ring
    calc spacePC H.n H.m lam
        ≤ S_pc * (H.n + H.m + lam + 2) ^ E_pc := hP.hspacePC H.n H.m lam
      _ ≤ S_pc * ((N + 2) ^ 4) ^ E_pc := Nat.mul_le_mul_left S_pc (Nat.pow_le_pow_left harg E_pc)
      _ = S_pc * (N + 2) ^ (4 * E_pc) := by rw [← Nat.pow_mul]
      _ ≤ S_pc * (N + 2) ^ E := Nat.mul_le_mul_left S_pc (Nat.pow_le_pow_right (by omega) hEpc)
  have hspSCC : sccSpace G'.n G'.m ≤ 3 * (N + 2) ^ E := by
    unfold sccSpace
    have harg : 4 * G'.n + 4 * G'.m + 12 ≤ (N + 2) ^ 4 := by
      calc 4 * G'.n + 4 * G'.m + 12 ≤ 8 * (N + 2) ^ 3 := by omega
        _ ≤ (N + 2) * (N + 2) ^ 3 := Nat.mul_le_mul_right _ (by omega)
        _ = (N + 2) ^ 4 := by ring
    have hp : (4 * G'.n + 4 * G'.m + 12) ^ sccWordConst ≤ (N + 2) ^ E := by
      calc _ ≤ ((N + 2) ^ 4) ^ sccWordConst := Nat.pow_le_pow_left harg _
        _ = (N + 2) ^ (4 * sccWordConst) := by rw [← Nat.pow_mul]
        _ ≤ (N + 2) ^ E := Nat.pow_le_pow_right (by omega) hEscc
    have h1 : G'.n + G'.m + 6 ≤ (N + 2) ^ 4 := by
      calc G'.n + G'.m + 6 ≤ 3 * (N + 2) ^ 3 := by omega
        _ ≤ (N + 2) * (N + 2) ^ 3 := Nat.mul_le_mul_right _ (by omega)
        _ = (N + 2) ^ 4 := by ring
    omega
  have hspSCC2 : sccSpace G''.n G''.m ≤ 10 * (N + 2) ^ E := by
    unfold sccSpace
    have h1 : 1 ≤ (N + 2) ^ 4 := Nat.one_le_pow 4 _ (by omega)
    have harg : 4 * G''.n + 4 * G''.m + 12 ≤ (N + 2) ^ 9 := by
      have h20 : 20 ≤ (N + 2) ^ 5 := by
        have : 2 ^ 5 ≤ (N + 2) ^ 5 := Nat.pow_le_pow_left (by omega) 5
        omega
      calc 4 * G''.n + 4 * G''.m + 12 ≤ 20 * (N + 2) ^ 4 := by omega
        _ ≤ (N + 2) ^ 5 * (N + 2) ^ 4 := Nat.mul_le_mul_right _ h20
        _ = (N + 2) ^ 9 := by rw [← pow_add]
    have hp : (4 * G''.n + 4 * G''.m + 12) ^ sccWordConst ≤ (N + 2) ^ E := by
      calc _ ≤ ((N + 2) ^ 9) ^ sccWordConst := Nat.pow_le_pow_left harg _
        _ = (N + 2) ^ (9 * sccWordConst) := by rw [← Nat.pow_mul]
        _ ≤ (N + 2) ^ E := Nat.pow_le_pow_right (by omega) hEscc9
    omega
  have hrest :
      H.n + 11 + H.m + restoreSpace H.n G'.m + 4 + (G'.n + filterSpace G'.n G'.m + addSourceSpace G'.n G'.m) +
      4 + layeredSpace G'.n G''.m x + G''.n + G''.m + (64 * (G''.n + G''.m) + 64) ≤
      900 * (N + 2) ^ 4 := by
    unfold restoreSpace filterSpace addSourceSpace layeredSpace
    have hxn'_le : x * G'.n ≤ G''.n := by change x * G'.n ≤ x * G'.n + 1; omega
    have h1 : 1 ≤ (N + 2) ^ 4 := Nat.one_le_pow 4 _ (by omega)
    omega
  have hbgc : buildGCSpace G'.n G'.m =
      G'.n + sccSpace G'.n G'.m + filterSpace G'.n G'.m + addSourceSpace G'.n G'.m := rfl
  have hl54 : lemma54Space G''.n G''.m =
      sccSpace G''.n G''.m + 64 * (G''.n + G''.m) + 64 := rfl
  rw [hbgc, hl54]
  unfold levelSpace
  have htot : (S_pc + 1000) * (N + 2) ^ E = S_pc * (N + 2) ^ E + 1000 * (N + 2) ^ E :=
    Nat.add_mul ..
  rw [htot]
  omega

/-- Step lemma 5: total cost of Stage 1 + Stage 2 + wrapper overhead is at most
`levelCostConst K_PC K_54 K_55 lamC * (N + M + 1) * (lg N)^7`. -/
theorem recStep_cost {c : ℝ} {lamC S_pc E_pc K_PC K_54 K_55 N M w : ℕ}
    {spacePC : ℕ → ℕ → ℕ → ℕ} {H G'₀ : Graph} {s k : ℕ} {π rep : ℕ → ℕ} {φ : ℕ → ℤ}
    (hP : KSSSPParams c lamC S_pc E_pc spacePC)
    (hI : LevelInv lamC N M w H s k)
    (hrec : 2 * (lamC * lg N ^ 6) ≤ k)
    (hpc : IsPathCoverOutput c H.posPart G'₀ π rep (k / (2 * (lamC * lg N ^ 6))) (lamC * lg N ^ 6)) :
    let lam := lamC * lg N ^ 6
    let x := 2 * lam
    let G' := restoreWeights H G'₀ π
    let G'' := layeredGraph H G' π rep s x
    (40 * H.m + 15) + K_PC * pathCoverCost H.posPart lam +
      300 * (H.n + H.m + G'.n + G'.m + 1) + buildGCConst * (G'.n + G'.m + 1) +
      400 * (G''.n + G''.m + x + 1) + ((60 * G'.n + 90) * x + 30) +
      (135 * G''.m + 60 * G''.n + 30) + K_54 * nonnegSSSPCost (G''.adjust φ) +
      ((160 * G'.n + 60) * x + 30) + 1000 ≤
      levelCostConst K_PC K_54 K_55 lamC * (N + M + 1) * lg N ^ 7 := by
  intro lam x G' G''
  obtain ⟨hHm_135, hHn_136⟩ := hI.hm_hn_le
  obtain ⟨_, _, hG'n_540, hG'm_270, _, _, hG''n_nat, hG''m_nat, hG''n_pow4, _⟩ :=
    recStep_sizes hP hI hrec hpc
  change G'.n ≤ 540 * (N + M + 1) at hG'n_540
  change G'.m ≤ 270 * (N + M + 1) at hG'm_270
  change G''.n ≤ 4 * x * H.m + 1 at hG''n_nat
  change G''.m ≤ 10 * x * H.m at hG''m_nat
  change G''.n + 2 ≤ (N + 2) ^ 4 at hG''n_pow4
  set L := lg N
  set NM1 := N + M + 1
  have hL1 : 1 ≤ L := clog2_add_two_pos N
  have hL6_le_L7 : L ^ 6 ≤ L ^ 7 := Nat.pow_le_pow_right hL1 (by omega)
  have hL5_le_L7 : L ^ 5 ≤ L ^ 7 := Nat.pow_le_pow_right hL1 (by omega)
  have hlamC_ge1 : 1 ≤ lamC := by have := hP.hlam_lo; omega
  have hNM1_ge1 : 1 ≤ NM1 := by omega
  have hx_eq : x = 2 * lamC * L ^ 6 := by dsimp only [x, lam]; ring
  have hlgH : lg H.posPart.n ≤ 3 * L := by change lg H.n ≤ 3 * L; exact hI.lg_Hn_le hP
  have hsqrt_lam : Nat.sqrt lam ≤ lamC * L ^ 3 := by
    have hle : lam ≤ (lamC * L ^ 3) * (lamC * L ^ 3) := by
      dsimp only [lam]
      have hsq : lamC ≤ lamC * lamC := Nat.le_mul_self lamC
      calc lamC * L ^ 6 ≤ (lamC * lamC) * L ^ 6 := Nat.mul_le_mul_right _ hsq
        _ = (lamC * L ^ 3) * (lamC * L ^ 3) := by ring
    exact le_trans (Nat.sqrt_le_sqrt hle) (by rw [Nat.sqrt_eq])
  have hsqrt1 : Nat.sqrt lam + 1 ≤ 2 * lamC * L ^ 3 := by
    have hpos : 1 ≤ lamC * L ^ 3 := Nat.mul_pos hlamC_ge1 (Nat.pow_pos (by omega))
    have h2 : 2 * lamC * L ^ 3 = lamC * L ^ 3 + lamC * L ^ 3 := by ring
    omega
  have hpc_cost : pathCoverCost H.posPart lam ≤ 4896 * lamC * NM1 * L ^ 7 := by
    unfold pathCoverCost
    have hnm : H.posPart.n + H.posPart.m + 1 ≤ 272 * NM1 := by
      have hpn : H.posPart.n = H.n := rfl
      have hpm : H.posPart.m = H.m := by simp [Graph.posPart, Graph.m]
      rw [hpn, hpm]; omega
    have hlg2 : lg H.posPart.n ^ 2 ≤ 9 * L ^ 2 := by
      calc lg H.posPart.n ^ 2 ≤ (3 * L) ^ 2 := Nat.pow_le_pow_left hlgH 2
        _ = 9 * L ^ 2 := by ring
    calc (H.posPart.n + H.posPart.m + 1) * (Nat.sqrt lam + 1) * lg H.posPart.n ^ 2
        ≤ (272 * NM1) * (2 * lamC * L ^ 3) * (9 * L ^ 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul hnm hsqrt1) hlg2
      _ = 4896 * lamC * NM1 * L ^ 5 := by ring
      _ ≤ 4896 * lamC * NM1 * L ^ 7 := Nat.mul_le_mul_left _ hL5_le_L7
  set B6 := lamC * NM1 * L ^ 6
  have hB6_pos : 1 ≤ B6 :=
    Nat.mul_pos (Nat.mul_pos hlamC_ge1 hNM1_ge1) (Nat.pow_pos (by omega))
  have hG''n_NM : G''.n ≤ 1081 * B6 := by
    have h1 : 4 * x * H.m ≤ 1080 * B6 := by
      rw [hx_eq]
      calc 4 * (2 * lamC * L ^ 6) * H.m
          ≤ 4 * (2 * lamC * L ^ 6) * (135 * NM1) := Nat.mul_le_mul_left _ hHm_135
        _ = 1080 * B6 := by dsimp only [B6]; ring
    omega
  have hG''m_NM : G''.m ≤ 2700 * B6 := by
    rw [hx_eq] at hG''m_nat
    calc G''.m ≤ 10 * (2 * lamC * L ^ 6) * H.m := hG''m_nat
      _ ≤ 10 * (2 * lamC * L ^ 6) * (135 * NM1) := Nat.mul_le_mul_left _ hHm_135
      _ = 2700 * B6 := by dsimp only [B6]; ring
  have hG''_lg : lg (G''.adjust φ).n ≤ 4 * L := by
    have han : (G''.adjust φ).n = G''.n := rfl
    rw [han]
    exact lg_le_mul_of_le_pow hG''n_pow4
  have h54_cost : nonnegSSSPCost (G''.adjust φ) ≤ 15128 * lamC * NM1 * L ^ 7 := by
    unfold nonnegSSSPCost
    have hnm : (G''.adjust φ).n + (G''.adjust φ).m + 1 ≤ 3782 * B6 := by
      have han : (G''.adjust φ).n = G''.n := rfl
      have ham : (G''.adjust φ).m = G''.m := by simp [Graph.adjust, Graph.m]
      rw [han, ham]; omega
    calc ((G''.adjust φ).n + (G''.adjust φ).m + 1) * lg (G''.adjust φ).n
        ≤ (3782 * B6) * (4 * L) := Nat.mul_le_mul hnm hG''_lg
      _ = 15128 * lamC * NM1 * L ^ 7 := by dsimp only [B6]; ring
  have hx_NM : x ≤ 2 * B6 := by
    rw [hx_eq]
    calc 2 * lamC * L ^ 6 = 2 * lamC * 1 * L ^ 6 := by ring
      _ ≤ 2 * lamC * NM1 * L ^ 6 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hNM1_ge1)
      _ = 2 * B6 := by dsimp only [B6]; ring
  have hG'n_x : G'.n * x ≤ 1080 * B6 := by
    rw [hx_eq]
    calc G'.n * (2 * lamC * L ^ 6)
        ≤ (540 * NM1) * (2 * lamC * L ^ 6) := Nat.mul_le_mul_right _ hG'n_540
      _ = 1080 * B6 := by dsimp only [B6]; ring
  have hlin_lam :
      400 * (G''.n + G''.m + x + 1) + ((60 * G'.n + 90) * x + 30) +
      (135 * G''.m + 60 * G''.n + 30) + ((160 * G'.n + 60) * x + 30) ≤
      2500000 * lamC * NM1 * L ^ 7 := by
    have hmul6 : (60 * G'.n + 90) * x = 60 * (G'.n * x) + 90 * x := by ring
    have hmul7 : (160 * G'.n + 60) * x = 160 * (G'.n * x) + 60 * x := by ring
    rw [hmul6, hmul7]
    have hle6 : 400 * (G''.n + G''.m + x + 1) + (60 * (G'.n * x) + 90 * x + 30) +
        (135 * G''.m + 60 * G''.n + 30) + (160 * (G'.n * x) + 60 * x + 30) ≤
        2500000 * B6 := by omega
    calc _ ≤ 2500000 * B6 := hle6
      _ = 2500000 * lamC * NM1 * L ^ 6 := by dsimp only [B6]; ring
      _ ≤ 2500000 * lamC * NM1 * L ^ 7 := Nat.mul_le_mul_left _ hL6_le_L7
  have hlin_no_lam :
      (40 * H.m + 15) + 300 * (H.n + H.m + G'.n + G'.m + 1) + 1000 ≤
      400000 * (NM1 * L ^ 7) := by
    have hle1 : (40 * H.m + 15) + 300 * (H.n + H.m + G'.n + G'.m + 1) + 1000 ≤
        400000 * NM1 := by omega
    exact le_trans hle1 (Nat.mul_le_mul_left 400000 (Nat.le_mul_of_pos_right NM1 (Nat.pow_pos (by omega))))
  have hgc_term : buildGCConst * (G'.n + G'.m + 1) ≤ 1000 * buildGCConst * (NM1 * L ^ 7) := by
    have h1 : G'.n + G'.m + 1 ≤ 1000 * NM1 := by omega
    calc buildGCConst * (G'.n + G'.m + 1)
        ≤ buildGCConst * (1000 * NM1) := Nat.mul_le_mul_left _ h1
      _ = 1000 * buildGCConst * NM1 := by ring
      _ ≤ 1000 * buildGCConst * (NM1 * L ^ 7) :=
        Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right NM1 (Nat.pow_pos (by omega)))
  have hpc_term : K_PC * pathCoverCost H.posPart lam ≤ 5000 * K_PC * lamC * (NM1 * L ^ 7) := by
    calc K_PC * pathCoverCost H.posPart lam
        ≤ K_PC * (4896 * lamC * NM1 * L ^ 7) := Nat.mul_le_mul_left K_PC hpc_cost
      _ = 4896 * (K_PC * lamC * (NM1 * L ^ 7)) := by ring
      _ ≤ 5000 * (K_PC * lamC * (NM1 * L ^ 7)) := Nat.mul_le_mul_right _ (by decide)
      _ = 5000 * K_PC * lamC * (NM1 * L ^ 7) := by ring
  have h54_term : K_54 * nonnegSSSPCost (G''.adjust φ) ≤ 16000 * K_54 * lamC * (NM1 * L ^ 7) := by
    calc K_54 * nonnegSSSPCost (G''.adjust φ)
        ≤ K_54 * (15128 * lamC * NM1 * L ^ 7) := Nat.mul_le_mul_left K_54 h54_cost
      _ = 15128 * (K_54 * lamC * (NM1 * L ^ 7)) := by ring
      _ ≤ 16000 * (K_54 * lamC * (NM1 * L ^ 7)) := Nat.mul_le_mul_right _ (by decide)
      _ = 16000 * K_54 * lamC * (NM1 * L ^ 7) := by ring
  have hexpand : levelCostConst K_PC K_54 K_55 lamC * NM1 * L ^ 7 =
      5000 * K_PC * lamC * (NM1 * L ^ 7) +
      16000 * K_54 * lamC * (NM1 * L ^ 7) +
      2000 * K_55 * lamC * (NM1 * L ^ 7) +
      3000000 * lamC * (NM1 * L ^ 7) +
      1000 * buildGCConst * (NM1 * L ^ 7) +
      500000 * (NM1 * L ^ 7) := by
    unfold levelCostConst; ring
  have hlin_lam' : 2500000 * lamC * NM1 * L ^ 7 ≤ 3000000 * lamC * (NM1 * L ^ 7) := by
    calc 2500000 * lamC * NM1 * L ^ 7
        = 2500000 * (lamC * (NM1 * L ^ 7)) := by ring
      _ ≤ 3000000 * (lamC * (NM1 * L ^ 7)) := Nat.mul_le_mul_right _ (by decide)
      _ = 3000000 * lamC * (NM1 * L ^ 7) := by ring
  rw [hexpand]
  omega

/-! ## Top-level space and cost aggregation -/

theorem total_space_le_restrictedSSSPSpace (S_pc E_pc lam N M : ℕ) :
    N + (kSSSPDepth lam N + 1) * levelSpace S_pc E_pc N ≤ restrictedSSSPSpace S_pc E_pc N M := by
  have hd : kSSSPDepth lam N + 1 ≤ lg N := kSSSPDepth_lt_clog2 lam N
  have hL : lg N ≤ N + 1 := clog2_add_two_le N
  have h1 : kSSSPDepth lam N + 1 ≤ N + 1 := le_trans hd hL
  have hN_le : N ≤ levelSpace S_pc E_pc N := by
    unfold levelSpace
    have hE : 1 ≤ kssspSpaceExp E_pc := le_trans (by omega : 1 ≤ 4) (le_max_left _ _)
    have hpow : N + 2 ≤ (N + 2) ^ kssspSpaceExp E_pc :=
      le_self_pow₀ (by omega) (by omega)
    nlinarith
  unfold restrictedSSSPSpace
  rw [pow_succ]
  have hmul : (S_pc + 1000) * ((N + 2) ^ kssspSpaceExp E_pc * (N + 2)) =
      (N + 2) * levelSpace S_pc E_pc N := by unfold levelSpace; ring
  rw [hmul]
  have hstep : (N + 2) * levelSpace S_pc E_pc N =
      levelSpace S_pc E_pc N + (N + 1) * levelSpace S_pc E_pc N := by ring
  rw [hstep]
  have h2 := Nat.mul_le_mul_right (levelSpace S_pc E_pc N) h1
  omega

theorem total_cost_le_restrictedSSSPCost (C_lvl lam : ℕ) (H : Graph) :
    (kSSSPDepth lam H.n + 1) * (C_lvl * (H.n + H.m + 1) * lg H.n ^ 7) ≤
      C_lvl * restrictedSSSPCost H := by
  have hd : kSSSPDepth lam H.n + 1 ≤ lg H.n := kSSSPDepth_lt_clog2 lam H.n
  unfold restrictedSSSPCost
  calc (kSSSPDepth lam H.n + 1) * (C_lvl * (H.n + H.m + 1) * lg H.n ^ 7)
      ≤ lg H.n * (C_lvl * (H.n + H.m + 1) * lg H.n ^ 7) := Nat.mul_le_mul_right _ hd
    _ = C_lvl * ((H.n + H.m + 1) * lg H.n ^ 8) := by ring

end NegSSSP.KSSSP
