module

public import WordRAM.Sep.Tactic
public import WordRAM.Sep.CostSpec
public import WordRAM.Std.Array
public import WordRAM.Std.Adjacency
public import WordRAM.Syntax
public import WordRAM.Module
public import NegSSSP.Wram.WeightOps
public import NegSSSP.Wram.Compact
public import NegSSSP.Reduction.Scale
import NegSSSP.Wram.AddSource

/-!
# Linear-time weight and graph helpers for the Lemma 5.2 reduction

This file provides verified `O(1)` and `O(n + m + 1)` word-RAM procedures implementing the
elementary graph and potential operations of `NegSSSP/Reduction/`:

* `zMulNat`: multiply a zigzag-encoded integer `encInt z` by `k : ℕ` (`O(1)`).
* `zCeilDivPlusOne`: compute `encInt (ceilDiv w W + 1)` for `W > 0` (`O(1)`).
* `graphMinNegWeight`: compute `minNegWeight G` from `wTargets G` (`O(m + 1)`).
* `arrMulNatZ`: multiply an array of zigzag integers by `k : ℕ` (`O(len + 1)`), serving both
  `scaleWeights G k` and `φ(v) = W * d(v)`.
* `arrAddConstZ`: add a constant `encInt M` to an array of zigzag integers (`O(len + 1)`),
  implementing `shiftWeights G M`.
* `arrCeilDivPlusOne`: apply `ceilDiv · W + 1` across `wTargets G` (`O(m + 1)`), implementing
  `scaleEdgeWeights G W`.
* `vecAddZ`: elementwise addition of two zigzag potential arrays (`O(n + 1)`).
* `graphAddSource`: construct `wadj` of `addSource G` directly from `wadj` of `G` (`O(n + m + 1)`).

All procedures are collected in `weightHelpersMod : Module String`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std
open NegSSSP NegSSSP.Graph NegSSSP.Wram

namespace NegSSSP.Reduction

/-! ## `O(1)` arithmetic procedures: `zMulNat` and `zCeilDivPlusOne` -/

/-- Multiply a zigzag-encoded integer `encInt z` by `k : ℕ`: returns `encInt ((k : ℤ) * z)`. -/
wram_def zMulNat (x, k) {
  if x == 0 {
    return 0
  } else {
    if k == 0 {
      return 0
    } else {
      if x % 2 == 0 {
        t := (x / 2) * k
        return t + t
      } else {
        t := (x / 2 + 1) * k
        return (t - 1) + t
      }
    }
  }
}

def zMulNatSpec (w : ℕ) : Spec (ℤ × ℕ) where
  pre := fun (z, k) args => ⌜args = [encInt z, k] ∧ 2 < 2 ^ w ∧ encInt ((k : ℤ) * z) < 2 ^ w⌝
  post := fun (z, k) args v => ⌜args = [encInt z, k] ∧ v = encInt ((k : ℤ) * z)⌝

theorem zMulNat_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some zMulNat) :
    Meets w p f ((zMulNatSpec w).withCost fun _ _ => 30) := by
  sep_enter ⟨z, k⟩ with hw hfit
  sep_step
  · have hz0 : z = 0 := (encInt_eq_zero_iff z).mp hcond
    subst hz0
    sep_run
  · sep_step
    · subst hcond_1
      sep_run
    · sep_step
      · have hz_nn : 0 ≤ z := (encInt_mod_two_eq_zero_iff z).mp hcond_2
        have hdiv : encInt z / 2 = z.toNat := encInt_nonneg_div_two hz_nn
        have hkz : encInt ((k : ℤ) * z) = 2 * (z.toNat * k) := by
          unfold encInt
          have hnn : 0 ≤ (k : ℤ) * z := mul_nonneg (Nat.cast_nonneg k) hz_nn
          simp only [hnn, ↓reduceIte]
          have h1 : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz_nn
          have h2 : ((k : ℤ) * z).toNat = z.toNat * k := by
            conv_lhs => rw [← h1]
            rw [← Int.natCast_mul, Int.toNat_natCast, Nat.mul_comm]
          rw [h2]
        rw [hkz] at hfit
        have ht_lt : (encInt z / 2) * k < 2 ^ w := by rw [hdiv]; omega
        sep_run
        · rw [ht, hdiv]; omega
        · rw [ht, hdiv, hkz]; omega
      · have hz_neg : z < 0 := (encInt_mod_two_eq_one_iff z).mp (by omega)
        have hdiv : encInt z / 2 + 1 = z.natAbs := encInt_neg_div_two hz_neg
        have hkz_neg : (k : ℤ) * z < 0 :=
          mul_neg_of_pos_of_neg (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcond_1)) hz_neg
        have hkz : encInt ((k : ℤ) * z) = 2 * (z.natAbs * k) - 1 := by
          unfold encInt
          have hnot : ¬ (0 : ℤ) ≤ (k : ℤ) * z := by omega
          simp only [hnot, ↓reduceIte]
          rw [Int.natAbs_mul, Int.natAbs_natCast]
          ring_nf
        rw [hkz] at hfit
        have hpos : 1 ≤ z.natAbs * k := Nat.mul_pos (by omega) (Nat.pos_of_ne_zero hcond_1)
        have hle_mul : z.natAbs ≤ z.natAbs * k :=
          Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hcond_1)
        have ht_lt : (encInt z / 2 + 1) * k < 2 ^ w := by rw [hdiv]; omega
        have hdiv_lt : encInt z / 2 + 1 < 2 ^ w := by rw [hdiv]; omega
        sep_run
        · rw [ht, hdiv]; omega
        · rw [ht, hdiv, hkz]; omega

/-- Compute `encInt (ceilDiv w W + 1)` from `encInt w` and `W > 0`. -/
wram_def zCeilDivPlusOne (x, W) {
  if x % 2 == 0 {
    a := x / 2
    q := (a + W - 1) / W + 1
    return q + q
  } else {
    a := x / 2 + 1
    q := a / W
    if q == 0 {
      return 2
    } else {
      if q == 1 {
        return 0
      } else {
        return (q - 2) + (q - 1)
      }
    }
  }
}

def zCeilDivPlusOneSpec (w : ℕ) : Spec (ℤ × ℕ) where
  pre := fun (z, W) args => ⌜args = [encInt z, W] ∧ 0 < W ∧ 2 < 2 ^ w ∧
    z.natAbs + W < 2 ^ w ∧ encInt (ceilDiv z W + 1) < 2 ^ w⌝
  post := fun (z, W) args v => ⌜args = [encInt z, W] ∧ v = encInt (ceilDiv z W + 1)⌝

private theorem ceilDiv_of_nonneg {z : ℤ} {W : ℕ} (hz : 0 ≤ z) (hW : 0 < W) :
    ceilDiv z W = (((z.toNat + W - 1) / W : ℕ) : ℤ) := by
  unfold ceilDiv
  have h1 : z + (W : ℤ) - 1 = ((z.toNat + W - 1 : ℕ) : ℤ) := by omega
  rw [h1]
  exact Int.natCast_ediv (z.toNat + W - 1) W

private theorem ceilDiv_of_neg {z : ℤ} {W : ℕ} (hz : z < 0) (hW : 0 < W) :
    ceilDiv z W = -((z.natAbs / W : ℕ) : ℤ) := by
  have hle := le_mul_ceilDiv z hW
  have hlt := mul_ceilDiv_lt z hW
  have hdiv : W * (z.natAbs / W) + z.natAbs % W = z.natAbs := Nat.div_add_mod z.natAbs W
  have hmod : z.natAbs % W < W := Nat.mod_lt z.natAbs hW
  have hz_eq : z = -(z.natAbs : ℤ) := by omega
  have hdiv_z : (W : ℤ) * ((z.natAbs / W : ℕ) : ℤ) + ((z.natAbs % W : ℕ) : ℤ) = (z.natAbs : ℤ) := by
    have h := congrArg (Nat.cast : ℕ → ℤ) hdiv
    simpa [Nat.cast_add, Nat.cast_mul] using h
  have hmod_z : (0 : ℤ) ≤ ((z.natAbs % W : ℕ) : ℤ) ∧ ((z.natAbs % W : ℕ) : ℤ) < (W : ℤ) := by
    exact ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr hmod⟩
  have h1 : (W : ℤ) * (-((z.natAbs / W : ℕ) : ℤ) - 1) < z := by linarith
  have h2 : z ≤ (W : ℤ) * (-((z.natAbs / W : ℕ) : ℤ)) := by linarith
  have hW' : (0 : ℤ) < (W : ℤ) := by omega
  nlinarith

theorem zCeilDivPlusOne_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some zCeilDivPlusOne) :
    Meets w p f ((zCeilDivPlusOneSpec w).withCost fun _ _ => 45) := by
  sep_enter ⟨z, W⟩ with hW hw hsum hfit
  sep_step
  · have hz_nn : 0 ≤ z := (encInt_mod_two_eq_zero_iff z).mp hcond
    have hdiv : encInt z / 2 = z.toNat := encInt_nonneg_div_two hz_nn
    have hcd := ceilDiv_of_nonneg hz_nn hW
    set qv : ℕ := (z.toNat + W - 1) / W
    have hres : encInt (ceilDiv z W + 1) = 2 * (qv + 1) := by
      rw [hcd]
      unfold encInt
      have hnn : (0 : ℤ) ≤ (qv : ℤ) + 1 := by
        have := Int.natCast_nonneg qv; linarith
      simp only [hnn, ↓reduceIte]
      have : ((qv : ℤ) + 1).toNat = qv + 1 := by
        change ((qv + 1 : ℕ) : ℤ).toNat = qv + 1; exact Int.toNat_natCast _
      rw [this]
    have ha_fit : z.toNat + W < 2 ^ w := by omega
    have hq_fit : qv + 1 < 2 ^ w := by omega
    sep_step
    have ha_eq : a = z.toNat := by rw [ha, hdiv]
    subst ha_eq
    sep_run
  · have hz_neg : z < 0 := (encInt_mod_two_eq_one_iff z).mp (by omega)
    have hdiv : encInt z / 2 + 1 = z.natAbs := encInt_neg_div_two hz_neg
    have hcd := ceilDiv_of_neg hz_neg hW
    have ha_lt : encInt z / 2 + 1 < 2 ^ w := by rw [hdiv]; omega
    sep_step
    have ha_eq : a = z.natAbs := by rw [ha, hdiv]
    subst ha_eq
    sep_step
    subst hq
    set qv : ℕ := z.natAbs / W
    sep_step
    · -- q = 0
      have hres : encInt (ceilDiv z W + 1) = 2 := by rw [hcd, hcond_1]; decide
      sep_run
    · sep_step
      · -- q = 1
        have hres : encInt (ceilDiv z W + 1) = 0 := by rw [hcd, hcond_2]; decide
        sep_run
      · -- q ≥ 2
        have hq_ge : 2 ≤ qv := by
          have h1 : qv ≠ 0 := hcond_1
          have h2 : qv ≠ 1 := hcond_2
          cases hqv : qv with
          | zero => exact absurd hqv h1
          | succ n =>
            cases n with
            | zero => exact absurd hqv h2
            | succ m => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le m))
        have hres : encInt (ceilDiv z W + 1) = 2 * (qv - 1) - 1 := by
          rw [hcd]
          unfold encInt
          have hneg : ¬ (0 : ℤ) ≤ -(qv : ℤ) + 1 := by
            have : (2 : ℤ) ≤ (qv : ℤ) := Nat.ofNat_le_cast.mpr hq_ge
            linarith
          simp only [hneg, ↓reduceIte]
          have : (-(qv : ℤ) + 1).natAbs = qv - 1 := by
            have hq1 : (qv : ℤ) = ((qv - 1 : ℕ) : ℤ) + 1 := by
              have : qv = (qv - 1) + 1 := by omega
              exact_mod_cast this
            rw [hq1]; simp
          rw [this]
        sep_run

/-! ## `graphMinNegWeight` -/

/-- Compute `minNegWeight G` by scanning `wTargets G` of length `G.m`. -/
wram_def graphMinNegWeight (wt, m) {
  mx := 0
  for k in 0 .. m {
    x := mem[wt + k]
    if x % 2 == 1 {
      a := x / 2 + 1
      if mx < a {
        mx := a
      }
    }
  }
  return mx
}

/-- Prefix maximum of negative magnitudes over a list of zigzag-encoded words. -/
def minNegOfWords : List ℕ → ℕ
  | [] => 0
  | x :: xs => max (if x % 2 = 1 then x / 2 + 1 else 0) (minNegOfWords xs)

private theorem minNegOfWords_append (l₁ l₂ : List ℕ) :
    minNegOfWords (l₁ ++ l₂) = max (minNegOfWords l₁) (minNegOfWords l₂) := by
  induction l₁ with
  | nil => simp [minNegOfWords]
  | cons x xs ih => simp [minNegOfWords, ih, Nat.max_assoc]

private theorem minNegOfWords_perm {l₁ l₂ : List ℕ} (hp : l₁.Perm l₂) :
    minNegOfWords l₁ = minNegOfWords l₂ := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp [minNegOfWords, ih]
  | swap x y l => simp [minNegOfWords, Nat.max_left_comm]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem minNegOfWords_wTargets {G : Graph} (hG : EdgesValid G) :
    minNegOfWords (wTargets G) = minNegWeight G := by
  have hperm : (wTargets G).Perm (G.edges.map fun e => encInt e.2.2) := by
    have h1 := (csrEdges_perm hG).map (fun e : ℕ × ℕ × ℤ => encInt e.2.2)
    have h2 : (csrEdges G).map (fun e => encInt e.2.2) = wTargets G := by
      simp only [csrEdges, wTargets, outWts, List.map_flatMap]
      apply List.flatMap_congr; intro u _
      rw [List.map_map, List.map_map]; rfl
    rwa [h2] at h1
  rw [minNegOfWords_perm hperm]
  unfold minNegWeight
  induction G.edges with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons, minNegOfWords, List.foldr_cons, ih]
    congr 1
    by_cases h : e.2.2 < 0
    · simp only [h, ↓reduceIte, (encInt_mod_two_eq_one_iff e.2.2).mpr h, encInt_neg_div_two h]
    · have h0 : encInt e.2.2 % 2 = 0 := (encInt_mod_two_eq_zero_iff e.2.2).mpr (by omega)
      simp [h, h0]

def graphMinNegWeightSpec (w : ℕ) : Spec Graph where
  pre G args := ⨆ (wt : ℕ),
    ⌜args = [wt, G.m] ∧ EdgesValid G ∧ 2 < 2 ^ w⌝ * Assn.list wt (wTargets G)
  post G args v := ⨆ (wt : ℕ),
    ⌜args = [wt, G.m] ∧ v = minNegWeight G⌝ * Assn.list wt (wTargets G)

theorem graphMinNegWeight_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some graphMinNegWeight) :
    Meets w p f ((graphMinNegWeightSpec w).withCost fun G _ => 55 * G.m + 20) := by
  sep_enter G with hG hw
  have hlen : (wTargets G).length = G.m := length_wTargets_eq hG
  sep_step
  sep_for (fun k (t : ℕ × ℕ) =>
      ⟨[wt, G.m, minNegOfWords ((wTargets G).take k), k, t.1, t.2],
       k ≤ G.m, 45 * (G.m - k) + 5, [Assn.list wt (wTargets G)]⟩) with ⟨x, a⟩
  · have hstep : minNegOfWords ((wTargets G).take (k + 1)) =
        max (minNegOfWords ((wTargets G).take k))
          (if (wTargets G)[k]'(by omega) % 2 = 1 then (wTargets G)[k]'(by omega) / 2 + 1 else 0) := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some,
        minNegOfWords_append, minNegOfWords, minNegOfWords, Nat.max_eq_left (Nat.zero_le _)]
    sep_words
    have hx_lt : (wTargets G)[k]'(by omega) < 2 ^ w := hwords_1 _ (List.getElem_mem _)
    have ha_lt : (wTargets G)[k]'(by omega) / 2 + 1 < 2 ^ w := by omega
    sep_run
    all_goals (rw [hstep]; split_ifs <;> omega)
  · sep_run
    rw [← hlen, List.take_length, minNegOfWords_wTargets hG]

/-! ## Array map procedures (`arrMulNatZ`, `arrAddConstZ`, `arrCeilDivPlusOne`, `vecAddZ`) -/

/-- Map `zMulNat · k` across an array of `len` zigzag-encoded integers. -/
wram_def arrMulNatZ (mulP : ℕ) (src, dst, len, k) {
  for i in 0 .. len {
    x := mem[src + i]
    y := mulP(x, k)
    mem[dst + i] := y
  }
  return 0
}

def arrMulNatZSpec (w : ℕ) : Spec (List ℤ × ℕ) where
  pre := fun (zs, k) args => ⨆ (src : ℕ) (dst : ℕ),
    ⌜args = [src, dst, zs.length, k] ∧ 2 < 2 ^ w ∧
      (∀ z ∈ zs, encInt ((k : ℤ) * z) < 2 ^ w)⌝ *
      Assn.list src (zs.map encInt) * Assn.list dst (List.replicate zs.length 0)
  post := fun (zs, k) args v => ⨆ (src : ℕ) (dst : ℕ),
    ⌜args = [src, dst, zs.length, k] ∧ v = 0⌝ *
      Assn.list src (zs.map encInt) * Assn.list dst (zs.map fun z => encInt ((k : ℤ) * z))

theorem arrMulNatZ_meets {w : ℕ} {p : Program} {f mulP : ℕ}
    (hp : p.procs[f]? = some (arrMulNatZ mulP))
    (hmul : Meets w p mulP ((zMulNatSpec w).withCost fun _ _ => 30)) :
    Meets w p f ((arrMulNatZSpec w).withCost fun x _ => 70 * x.1.length + 20) := by
  sep_enter ⟨zs, k⟩ with hw hfit
  have h0 : List.replicate zs.length 0 =
      (zs.map fun z => encInt ((k : ℤ) * z)).take 0 ++ List.replicate (zs.length - 0) 0 := by simp
  sep_apply (congrArg (Assn.list dst) h0)
  sep_for (fun i (t : ℕ × ℕ) =>
      ⟨[src, dst, zs.length, k, i, t.1, t.2],
       i ≤ zs.length, 60 * (zs.length - i) + 5,
       [Assn.list src (zs.map encInt),
        Assn.list dst ((zs.map fun z => encInt ((k : ℤ) * z)).take i ++
          List.replicate (zs.length - i) 0)]⟩) with ⟨x, y⟩
  · have hz_fit : encInt ((k : ℤ) * zs[i]'hhi) < 2 ^ w := hfit _ (List.getElem_mem hhi)
    sep_step
    have hx_eq : x_1 = encInt (zs[i]'hhi) := by rw [hx_1]; simp
    sep_step from (zs[i]'hhi, k)
    have hlen_d : i < ((zs.map fun z => encInt ((k : ℤ) * z)).take i ++
        List.replicate (zs.length - i) 0).length := by simp; omega
    sep_run
    rw [hy_1]
    exact set_take_append_rep (by simp) (by simp; exact hhi) (by simp)
  · sep_run

/-- Map `zAdd · encM` across an array of `len` zigzag-encoded integers (`shiftWeights`). -/
wram_def arrAddConstZ (addP : ℕ) (src, dst, len, encM) {
  for i in 0 .. len {
    x := mem[src + i]
    y := addP(x, encM)
    mem[dst + i] := y
  }
  return 0
}

def arrAddConstZSpec (w : ℕ) : Spec (List ℤ × ℤ) where
  pre := fun (zs, M) args => ⨆ (src : ℕ) (dst : ℕ),
    ⌜args = [src, dst, zs.length, encInt M] ∧ 2 < 2 ^ w ∧
      (∀ z ∈ zs, encInt (z + M) < 2 ^ w)⌝ *
      Assn.list src (zs.map encInt) * Assn.list dst (List.replicate zs.length 0)
  post := fun (zs, M) args v => ⨆ (src : ℕ) (dst : ℕ),
    ⌜args = [src, dst, zs.length, encInt M] ∧ v = 0⌝ *
      Assn.list src (zs.map encInt) * Assn.list dst (zs.map fun z => encInt (z + M))

theorem arrAddConstZ_meets {w : ℕ} {p : Program} {f addP : ℕ}
    (hp : p.procs[f]? = some (arrAddConstZ addP))
    (hadd : Meets w p addP ((zAddSpec w).withCost fun _ _ => 35)) :
    Meets w p f ((arrAddConstZSpec w).withCost fun x _ => 75 * x.1.length + 20) := by
  sep_enter ⟨zs, M⟩ with hw hfit
  have h0 : List.replicate zs.length 0 =
      (zs.map fun z => encInt (z + M)).take 0 ++ List.replicate (zs.length - 0) 0 := by simp
  sep_apply (congrArg (Assn.list dst) h0)
  sep_for (fun i (t : ℕ × ℕ) =>
      ⟨[src, dst, zs.length, encInt M, i, t.1, t.2],
       i ≤ zs.length, 65 * (zs.length - i) + 5,
       [Assn.list src (zs.map encInt),
        Assn.list dst ((zs.map fun z => encInt (z + M)).take i ++
          List.replicate (zs.length - i) 0)]⟩) with ⟨x, y⟩
  · have hz_fit : encInt (zs[i]'hhi + M) < 2 ^ w := hfit _ (List.getElem_mem hhi)
    sep_step
    have hx_eq : x_1 = encInt (zs[i]'hhi) := by rw [hx_1]; simp
    sep_step from (zs[i]'hhi, M)
    have hlen_d : i < ((zs.map fun z => encInt (z + M)).take i ++
        List.replicate (zs.length - i) 0).length := by simp; omega
    sep_run
    rw [hy_1]
    exact set_take_append_rep (by simp) (by simp; exact hhi) (by simp)
  · sep_run

/-- Map `zCeilDivPlusOne · W` across an array of `len` zigzag-encoded integers (`scaleEdgeWeights`). -/
wram_def arrCeilDivPlusOne (cdP : ℕ) (src, dst, len, W) {
  for i in 0 .. len {
    x := mem[src + i]
    y := cdP(x, W)
    mem[dst + i] := y
  }
  return 0
}

def arrCeilDivPlusOneSpec (w : ℕ) : Spec (List ℤ × ℕ) where
  pre := fun (zs, W) args => ⨆ (src : ℕ) (dst : ℕ),
    ⌜args = [src, dst, zs.length, W] ∧ 0 < W ∧ 2 < 2 ^ w ∧
      (∀ z ∈ zs, z.natAbs + W < 2 ^ w ∧ encInt (ceilDiv z W + 1) < 2 ^ w)⌝ *
      Assn.list src (zs.map encInt) * Assn.list dst (List.replicate zs.length 0)
  post := fun (zs, W) args v => ⨆ (src : ℕ) (dst : ℕ),
    ⌜args = [src, dst, zs.length, W] ∧ v = 0⌝ *
      Assn.list src (zs.map encInt) *
      Assn.list dst (zs.map fun z => encInt (ceilDiv z W + 1))

theorem arrCeilDivPlusOne_meets {w : ℕ} {p : Program} {f cdP : ℕ}
    (hp : p.procs[f]? = some (arrCeilDivPlusOne cdP))
    (hcd : Meets w p cdP ((zCeilDivPlusOneSpec w).withCost fun _ _ => 45)) :
    Meets w p f ((arrCeilDivPlusOneSpec w).withCost fun x _ => 85 * x.1.length + 20) := by
  sep_enter ⟨zs, W⟩ with hW hw hfit
  have h0 : List.replicate zs.length 0 =
      (zs.map fun z => encInt (ceilDiv z W + 1)).take 0 ++ List.replicate (zs.length - 0) 0 := by simp
  sep_apply (congrArg (Assn.list dst) h0)
  sep_for (fun i (t : ℕ × ℕ) =>
      ⟨[src, dst, zs.length, W, i, t.1, t.2],
       i ≤ zs.length, 75 * (zs.length - i) + 5,
       [Assn.list src (zs.map encInt),
        Assn.list dst ((zs.map fun z => encInt (ceilDiv z W + 1)).take i ++
          List.replicate (zs.length - i) 0)]⟩) with ⟨x, y⟩
  · obtain ⟨h1, h2⟩ := hfit _ (List.getElem_mem hhi)
    sep_step
    have hx_eq : x_1 = encInt (zs[i]'hhi) := by rw [hx_1]; simp
    sep_step from (zs[i]'hhi, W)
    have hlen_d : i < ((zs.map fun z => encInt (ceilDiv z W + 1)).take i ++
        List.replicate (zs.length - i) 0).length := by simp; omega
    sep_run
    rw [hy_1]
    exact set_take_append_rep (by simp) (by simp; exact hhi) (by simp)
  · sep_run

/-- Elementwise addition of two zigzag-encoded integer arrays (`encPhi n (φ + ψ)`). -/
wram_def vecAddZ (addP : ℕ) (a, b, out, n) {
  for i in 0 .. n {
    x := mem[a + i]
    y := mem[b + i]
    z := addP(x, y)
    mem[out + i] := z
  }
  return 0
}

def vecAddZSpec (w : ℕ) : Spec (ℕ × (ℕ → ℤ) × (ℕ → ℤ)) where
  pre := fun (n, φ, ψ) args => ⨆ (a : ℕ) (b : ℕ) (out : ℕ),
    ⌜args = [a, b, out, n] ∧ 2 < 2 ^ w ∧
      (∀ v < n, encInt (φ v + ψ v) < 2 ^ w)⌝ *
      Assn.list a (encPhi n φ) * Assn.list b (encPhi n ψ) * Assn.list out (List.replicate n 0)
  post := fun (n, φ, ψ) args v => ⨆ (a : ℕ) (b : ℕ) (out : ℕ),
    ⌜args = [a, b, out, n] ∧ v = 0⌝ *
      Assn.list a (encPhi n φ) * Assn.list b (encPhi n ψ) *
      Assn.list out (encPhi n fun u => φ u + ψ u)

theorem vecAddZ_meets {w : ℕ} {p : Program} {f addP : ℕ}
    (hp : p.procs[f]? = some (vecAddZ addP))
    (hadd : Meets w p addP ((zAddSpec w).withCost fun _ _ => 35)) :
    Meets w p f ((vecAddZSpec w).withCost fun x _ => 80 * x.1 + 20) := by
  sep_enter ⟨n, φ, ψ⟩ with hw hfit
  have h0 : List.replicate n 0 =
      (encPhi n fun u => φ u + ψ u).take 0 ++ List.replicate (n - 0) 0 := by simp
  sep_apply (congrArg (Assn.list out) h0)
  sep_for (fun i (t : ℕ × ℕ × ℕ) =>
      ⟨[a, b, out, n, i, t.1, t.2.1, t.2.2],
       i ≤ n, 70 * (n - i) + 5,
       [Assn.list a (encPhi n φ),
        Assn.list b (encPhi n ψ),
        Assn.list out ((encPhi n fun u => φ u + ψ u).take i ++ List.replicate (n - i) 0)]⟩)
    with ⟨x, y, z⟩
  · have hfi := hfit i hhi
    sep_step
    have hx_eq : x_1 = encInt (φ i) := by rw [hx_1]; simp [encPhi]
    sep_step
    have hy_eq : y_1 = encInt (ψ i) := by rw [hy_1]; simp [encPhi]
    sep_step from (φ i, ψ i)
    have hlen_o : i < ((encPhi n fun u => φ u + ψ u).take i ++ List.replicate (n - i) 0).length := by
      simp; omega
    sep_run
    rw [hz_1]
    exact set_take_append_rep (by simp) (by simp; exact hhi) (by simp [encPhi])
  · sep_run

/-! ## CSR identities for `scaleWeights`, `shiftWeights`, `scaleEdgeWeights`, `addSource` -/

theorem outAdj_scaleWeights (G : Graph) (k : ℕ) : outAdj (scaleWeights G k) = outAdj G := by
  funext u; simp [outAdj, outEdges, scaleWeights, List.filter_map, List.map_map]; rfl

theorem wTargets_scaleWeights (G : Graph) (k : ℕ) :
    wTargets (scaleWeights G k) = ((List.range G.n).flatMap (outWts G)).map fun z =>
      encInt ((k : ℤ) * z) := by
  simp only [wTargets, outWts, outEdges, scaleWeights, List.filter_map, List.map_map,
    List.map_flatMap]
  apply List.flatMap_congr; intro u _; rfl

theorem outAdj_shiftWeights (G : Graph) (M : ℤ) : outAdj (shiftWeights G M) = outAdj G := by
  funext u; simp [outAdj, outEdges, shiftWeights, List.filter_map, List.map_map]; rfl

theorem wTargets_shiftWeights (G : Graph) (M : ℤ) :
    wTargets (shiftWeights G M) = ((List.range G.n).flatMap (outWts G)).map fun z =>
      encInt (z + M) := by
  simp only [wTargets, outWts, outEdges, shiftWeights, List.filter_map, List.map_map,
    List.map_flatMap]
  apply List.flatMap_congr; intro u _; rfl

theorem outAdj_scaleEdgeWeights (G : Graph) (W : ℕ) :
    outAdj (scaleEdgeWeights G W) = outAdj G := by
  funext u; simp [outAdj, outEdges, scaleEdgeWeights, List.filter_map, List.map_map]; rfl

theorem wTargets_scaleEdgeWeights (G : Graph) (W : ℕ) :
    wTargets (scaleEdgeWeights G W) = ((List.range G.n).flatMap (outWts G)).map fun z =>
      encInt (ceilDiv z W + 1) := by
  simp only [wTargets, outWts, outEdges, scaleEdgeWeights, List.filter_map, List.map_map,
    List.map_flatMap]
  apply List.flatMap_congr; intro u _; rfl

theorem flatMap_outWts_mem_iff {G : Graph} (hG : EdgesValid G) {z : ℤ} :
    z ∈ (List.range G.n).flatMap (outWts G) ↔ ∃ e ∈ G.edges, e.2.2 = z := by
  simp only [List.mem_flatMap, List.mem_range, outWts, List.mem_map]
  constructor
  · rintro ⟨u, _, ⟨v, w⟩, hm, rfl⟩
    exact ⟨(u, v, w), mem_outEdges_iff.mp hm, rfl⟩
  · rintro ⟨⟨u, v, w⟩, he, rfl⟩
    exact ⟨u, (hG _ he).1, (v, w), mem_outEdges_iff.mpr he, rfl⟩

/-! ## `graphAddSource`: building `wadj` of `Reduction.addSource G` in `O(n + m + 1)` -/

theorem reduction_addSource_eq_wram (G : Graph) :
    NegSSSP.Reduction.addSource G = NegSSSP.Wram.addSource G := rfl

/-- Build `wadj oOut bOut wtOut (addSource G)` from `wadj o b wt G` using `copy`, in
`O(n + m + 1)` steps. Output buffers have sizes `n + 2`, `m + n`, `m + n` (zero-initialized). -/
wram_def graphAddSource (copyP : ℕ) (o, b, wt, oOut, bOut, wtOut, n, m) {
  x := copyP(o, oOut, n + 1)
  mem[oOut + n + 1] := m + n
  x := copyP(b, bOut, m)
  for v in 0 .. n {
    mem[bOut + m + v] := v
  }
  x := copyP(wt, wtOut, m)
  return 0
}

def graphAddSourceSpec (w : ℕ) : Spec Graph where
  pre G args := ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (oOut : ℕ) (bOut : ℕ) (wtOut : ℕ),
    ⌜args = [o, b, wt, oOut, bOut, wtOut, G.n, G.m] ∧ EdgesValid G ∧
      G.m + G.n < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      wadj o b wt G *
      Assn.list oOut (List.replicate (G.n + 2) 0) *
      Assn.list bOut (List.replicate (G.m + G.n) 0) *
      Assn.list wtOut (List.replicate (G.m + G.n) 0)
  post G args v := ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (oOut : ℕ) (bOut : ℕ) (wtOut : ℕ),
    ⌜args = [o, b, wt, oOut, bOut, wtOut, G.n, G.m] ∧ v = 0⌝ *
      wadj o b wt G *
      wadj oOut bOut wtOut (NegSSSP.Reduction.addSource G)

theorem graphAddSource_meets {w : ℕ} {p : Program} {f copyP : ℕ}
    (hp : p.procs[f]? = some (graphAddSource copyP))
    (hcopy : Meets w p copyP ((copySpec w).withCost fun x _ => 17 * x.1.length + 10)) :
    Meets w p f ((graphAddSourceSpec w).withCost fun G _ => 45 * G.m + 45 * G.n + 120) := by
  sep_enter G with hG hmn hw
  have htlen : (targets G.n (outAdj G)).length = G.m := length_targets_outAdj hG
  have hwlen : (wTargets G).length = G.m := length_wTargets_eq hG
  have hwadj : wadj o b wt G =
      Assn.list o (offsets G.n (outAdj G)) * Assn.list b (targets G.n (outAdj G)) *
        Assn.list wt (wTargets G) := rfl
  sep_apply hwadj
  have hsp_o : Assn.list oOut (List.replicate (G.n + 2) 0) =
      Assn.list oOut (List.replicate (G.n + 1) 0) * (oOut + (G.n + 1) ↦ 0) := by
    have h1 : List.replicate (G.n + 2) 0 = List.replicate (G.n + 1) 0 ++ [0] := by
      rw [show G.n + 2 = (G.n + 1) + 1 by omega, List.replicate_add]; rfl
    rw [h1, Assn.list_concat, List.length_replicate]
  sep_apply hsp_o
  sep_apply list_replicate_split bOut G.m G.n
  sep_apply list_replicate_split wtOut G.m G.n
  sep_step from (offsets G.n (outAdj G), List.replicate (G.n + 1) 0)
  sep_step
  sep_step from (targets G.n (outAdj G), List.replicate G.m 0)
  have h0r : List.replicate G.n 0 = (List.range G.n).take 0 ++ List.replicate (G.n - 0) 0 := by simp
  sep_apply (congrArg (Assn.list (bOut + G.m)) h0r)
  sep_for fun v =>
      ⟨[o, b, wt, oOut, bOut, wtOut, G.n, G.m, 0, v],
       v ≤ G.n,
       17 * G.m + 15 * (G.n - v) + 25,
       [Assn.list o (offsets G.n (outAdj G)),
        Assn.list b (targets G.n (outAdj G)),
        Assn.list wt (wTargets G),
        Assn.list oOut (offsets G.n (outAdj G)),
        (oOut + (G.n + 1) ↦ G.m + G.n),
        Assn.list bOut (targets G.n (outAdj G)),
        Assn.list (bOut + G.m) ((List.range G.n).take v ++ List.replicate (G.n - v) 0),
        Assn.list wtOut (List.replicate G.m 0),
        Assn.list (wtOut + G.m) (List.replicate G.n 0)]⟩
  · have hlen_r : v < ((List.range G.n).take v ++ List.replicate (G.n - v) 0).length := by
      simp; omega
    sep_run
    exact set_take_append_rep (by simp) (by simp; exact hhi) (by simp)
  · sep_step from (wTargets G, List.replicate G.m 0)
    have hjoin_o : Assn.list oOut (offsets G.n (outAdj G)) * (oOut + (G.n + 1) ↦ G.m + G.n) =
        Assn.list oOut (offsets (G.n + 1) (outAdj (NegSSSP.Reduction.addSource G))) := by
      conv_rhs => rw [reduction_addSource_eq_wram, show G.n + 1 = (NegSSSP.Wram.addSource G).n from rfl]
      rw [NegSSSP.Wram.offsets_addSource hG, Assn.list_concat, length_offsets_outAdj]
    have hjoin_b : Assn.list bOut (targets G.n (outAdj G)) *
          Assn.list (bOut + G.m) ((List.range G.n).take G.n ++ List.replicate (G.n - G.n) 0) =
        Assn.list bOut (targets (G.n + 1) (outAdj (NegSSSP.Reduction.addSource G))) := by
      simp only [List.take_range, Nat.min_self, Nat.sub_self, List.replicate_zero, List.append_nil]
      conv_rhs => rw [reduction_addSource_eq_wram, show G.n + 1 = (NegSSSP.Wram.addSource G).n from rfl]
      rw [NegSSSP.Wram.targets_addSource hG, Assn.list_append, htlen]
    have hjoin_w : Assn.list wtOut (wTargets G) * Assn.list (wtOut + G.m) (List.replicate G.n 0) =
        Assn.list wtOut (wTargets (NegSSSP.Reduction.addSource G)) := by
      rw [reduction_addSource_eq_wram, NegSSSP.Wram.wTargets_addSource hG, Assn.list_append, hwlen]
    sep_apply hjoin_o
    sep_apply hjoin_b
    sep_apply hjoin_w
    sep_run
    rw [hwadj, wadj_eq]; sep_entail

/-! ## Module -/

/-- The reduction weight/graph helper module. Depends on `signedIntMod` (`zAdd`) and
`arrayMod` (`copy`). -/
def weightHelpersMod : Module String := ⟨[
  ("zMulNat", fun _ => zMulNat),
  ("zCeilDivPlusOne", fun _ => zCeilDivPlusOne),
  ("graphMinNegWeight", fun _ => graphMinNegWeight),
  ("arrMulNatZ", fun idx => arrMulNatZ (idx "zMulNat")),
  ("arrAddConstZ", fun idx => arrAddConstZ (idx "zAdd")),
  ("arrCeilDivPlusOne", fun idx => arrCeilDivPlusOne (idx "zCeilDivPlusOne")),
  ("vecAddZ", fun idx => vecAddZ (idx "zAdd")),
  ("bcfGraphAddSource", fun idx => graphAddSource (idx "copy"))
]⟩

theorem weightHelpersMod_noRand : weightHelpersMod.NoRand := by wram_no_rand

end NegSSSP.Reduction
