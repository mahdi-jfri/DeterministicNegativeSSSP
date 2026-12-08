module

public import WordRAM.Sep.Tactic
public import WordRAM.Syntax
public import NegSSSP.Wram.SCC
public import NegSSSP.Spec.Programs

/-!
# Space-computation helpers for Lemmas 5.4 and 5.5

This file provides `O(1)` Word-RAM helper procedures that compute the space offsets
`h + lemma54Space n m` and `h + lemma55Space n m k` (via `powConst` for the fixed constant
exponent `sccWordConst`), together with monotonicity of `lemma54Space`.
-/

@[expose] public section

open WordRAM WordRAM.Sep
open NegSSSP.Wram NegSSSP.Spec

namespace NegSSSP.FewNeg

theorem lemma54Space_mono {n₁ n₂ m₁ m₂ : ℕ} (hn : n₁ ≤ n₂) (hm : m₁ ≤ m₂) :
    lemma54Space n₁ m₁ ≤ lemma54Space n₂ m₂ := by
  unfold lemma54Space
  have := sccSpace_mono hn hm
  omega

/-- Compute `base ^ c` for a fixed Lean constant `c : ℕ`, in `O(c + 1)` time. -/
wram_def powConst (c : ℕ) (base) {
  res := 1
  for i in 0 .. c {
    res := res * base
  }
  return res
}

def powConstSpec (w c : ℕ) : Spec ℕ where
  pre base args := ⌜args = [base] ∧ 1 ≤ base ∧ 1 < 2 ^ w ∧ c < 2 ^ w ∧ base ^ c < 2 ^ w⌝
  post base args v := ⌜args = [base] ∧ v = base ^ c⌝

theorem powConst_meets {w c : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some (powConst c)) :
    Meets w p f ((powConstSpec w c).withCost fun _ _ => 25 * c + 20) := by
  sep_enter base with hb1 hw hc hfit
  sep_step
  sep_for fun i => ⟨[base, base ^ i, i], i ≤ c, 15 * (c - i) + 5, []⟩
  · have hpow_le : base ^ i * base ≤ base ^ c := by
      rw [← Nat.pow_succ]
      exact Nat.pow_le_pow_right hb1 hhi
    sep_run
  · sep_run

/-- Compute `h + lemma54Space n m` in `O(1)` time (for the fixed constant `sccWordConst`). -/
wram_def addLemma54Space (powP : ℕ) (h, n, m) {
  nm := n + m
  base := 4 * nm + 12
  pw := powP(base)
  sp := 65 * nm + 70 + pw + pw
  return h + sp
}

def addLemma54SpaceSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ) where
  pre := fun (h, n, m) args => ⌜args = [h, n, m] ∧ h + lemma54Space n m < 2 ^ w⌝
  post := fun (h, n, m) args v => ⌜args = [h, n, m] ∧ v = h + lemma54Space n m⌝

theorem addLemma54Space_meets {w : ℕ} {p : Program} {f powP : ℕ}
    (hp : p.procs[f]? = some (addLemma54Space powP))
    (hpow : Meets w p powP ((powConstSpec w sccWordConst).withCost fun _ _ => 25 * sccWordConst + 20)) :
    Meets w p f ((addLemma54SpaceSpec w).withCost fun _ _ => 25 * sccWordConst + 60) := by
  sep_enter ⟨h, n, m⟩ with hfit
  have hge4 : 4 ≤ sccWordConst := le_max_left 4 sccMinW
  have hbase_le : 4 * (n + m) + 12 ≤ (4 * (n + m) + 12) ^ sccWordConst := by
    calc 4 * (n + m) + 12 = (4 * (n + m) + 12) ^ 1 := (Nat.pow_one _).symm
      _ ≤ (4 * (n + m) + 12) ^ sccWordConst := Nat.pow_le_pow_right (by omega) (by omega)
  have hc_lt : sccWordConst < (4 * (n + m) + 12) ^ sccWordConst := by
    calc sccWordConst < 2 ^ sccWordConst := Nat.lt_two_pow_self
      _ ≤ (4 * (n + m) + 12) ^ sccWordConst := Nat.pow_le_pow_left (by omega) sccWordConst
  have hsp_eq : lemma54Space n m =
      65 * (n + m) + 70 + (4 * (n + m) + 12) ^ sccWordConst +
        (4 * (n + m) + 12) ^ sccWordConst := by
    unfold lemma54Space sccSpace
    have hbase_eq : 4 * n + 4 * m + 12 = 4 * (n + m) + 12 := by omega
    rw [hbase_eq]; omega
  rw [hsp_eq] at hfit
  sep_step
  sep_step
  sep_step from (4 * (n + m) + 12)
  sep_run

/-- Compute `h + lemma55Space n m k` in `O(1)` time. -/
wram_def addLemma55Space (add54P : ℕ) (h, n, m, k) {
  k1 := k + 1
  n1 := k1 * n
  m1 := k1 * m
  h1 := add54P(h, n1, m1)
  extra := 128 * k1 * (n + m + 1)
  return h1 + extra
}

def addLemma55SpaceSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ × ℕ) where
  pre := fun (h, n, m, k) args => ⌜args = [h, n, m, k] ∧ h + lemma55Space n m k < 2 ^ w⌝
  post := fun (h, n, m, k) args v => ⌜args = [h, n, m, k] ∧ v = h + lemma55Space n m k⌝

theorem addLemma55Space_meets {w : ℕ} {p : Program} {f add54P : ℕ}
    (hp : p.procs[f]? = some (addLemma55Space add54P))
    (h54 : Meets w p add54P ((addLemma54SpaceSpec w).withCost fun _ _ => 25 * sccWordConst + 60)) :
    Meets w p f ((addLemma55SpaceSpec w).withCost fun _ _ => 25 * sccWordConst + 110) := by
  sep_enter ⟨h, n, m, k⟩ with hfit
  have hsp_eq : lemma55Space n m k =
      lemma54Space ((k + 1) * n) ((k + 1) * m) + 128 * (k + 1) * (n + m + 1) := rfl
  rw [hsp_eq] at hfit
  have hk1_lt : k + 1 < 2 ^ w := by
    have : k + 1 ≤ 128 * (k + 1) * (n + m + 1) := by
      calc k + 1 = 1 * (k + 1) * 1 := by ring
        _ ≤ 128 * (k + 1) * (n + m + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (by omega)
    omega
  have hn1_lt : (k + 1) * n < 2 ^ w := by
    have : (k + 1) * n ≤ 128 * (k + 1) * (n + m + 1) := by
      calc (k + 1) * n = 1 * (k + 1) * n := by ring
        _ ≤ 128 * (k + 1) * (n + m + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (by omega)
    omega
  have hm1_lt : (k + 1) * m < 2 ^ w := by
    have : (k + 1) * m ≤ 128 * (k + 1) * (n + m + 1) := by
      calc (k + 1) * m = 1 * (k + 1) * m := by ring
        _ ≤ 128 * (k + 1) * (n + m + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (by omega)
    omega
  have h128k1_lt : 128 * (k + 1) < 2 ^ w := by
    have : 128 * (k + 1) ≤ 128 * (k + 1) * (n + m + 1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hnm1_lt : n + m + 1 < 2 ^ w := by
    have : n + m + 1 ≤ 128 * (k + 1) * (n + m + 1) :=
      Nat.le_mul_of_pos_left _ (by omega)
    omega
  sep_step; sep_step; sep_step
  sep_step from (h, (k + 1) * n, (k + 1) * m)
  sep_run

end NegSSSP.FewNeg
