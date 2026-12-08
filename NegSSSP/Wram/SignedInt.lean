module

public import WordRAM.Sep.Tactic
public import WordRAM.Sep.CostSpec
public import WordRAM.Syntax
public import WordRAM.Module
public import WordRAM.Cost.Dominated
public import NegSSSP.Statement.Graph

/-!
# Signed integers on the word RAM

This file fixes the internal one-word representation of signed integers (`ℤ`) on the word RAM:
zigzag encoding (`encInt`), which maps `0 ↦ 0`, `-1 ↦ 1`, `1 ↦ 2`, `-2 ↦ 3`, `2 ↦ 4`, and in
general

* `encInt z = 2 * z.toNat` for `z ≥ 0` (even words), and
* `encInt z = 2 * z.natAbs - 1` for `z < 0` (odd words).

`encInt` and `decInt` form an exact bijection `ℤ ≃ ℕ` with `encInt 0 = 0`, so zero-initialized
memory from `Assn.tank` represents `0 : ℤ`, and weighted adjacency arrays store one weight word per
edge aligned with `targets`.

This file provides verified `O(1)` word-RAM procedures for all signed-integer operations needed by
the shortest-path algorithms:

* `zNeg`, `zAdd`, `zSub`: negation, addition, subtraction (with no intermediate overflow beyond the
  output itself fitting in `2 ^ w`);
* `zLt`, `zLe`: signed comparisons (returning `1` for true, `0` for false);
* `zMaxZero`, `zMaxZeroNat`: truncation `max 0 z` as an encoded integer or as a plain `ℕ`;
* `zOfSignMag`, `zSign`, `zAbs`, `zOfNat`, `zNegNat`: conversions between `encodeInt` (the
  two-word input/output format `[sign, mag]`), `ℕ`, and `encInt`.

All procedures are collected in `signedIntMod : Module String`.
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace NegSSSP.Wram

/-! ### Zigzag encoding and decoding -/

/-- One-word zigzag encoding of an integer: `0 ↦ 0, -1 ↦ 1, 1 ↦ 2, -2 ↦ 3, 2 ↦ 4, …`. -/
def encInt (z : ℤ) : ℕ :=
  if 0 ≤ z then 2 * z.toNat else 2 * z.natAbs - 1

/-- Decoding a zigzag-encoded word back to `ℤ`. -/
def decInt (x : ℕ) : ℤ :=
  if x % 2 = 0 then (x / 2 : ℕ) else -((x / 2 + 1 : ℕ) : ℤ)

@[simp] theorem encInt_zero : encInt 0 = 0 := rfl

@[simp] theorem decInt_zero : decInt 0 = 0 := rfl

theorem encInt_ofNat (n : ℕ) : encInt (n : ℤ) = 2 * n := by
  simp [encInt]

theorem encInt_neg_ofNat {n : ℕ} (hn : 0 < n) : encInt (-(n : ℤ)) = 2 * n - 1 := by
  unfold encInt; split_ifs <;> omega

theorem decInt_encInt (z : ℤ) : decInt (encInt z) = z := by
  unfold encInt decInt; split_ifs <;> omega

theorem encInt_decInt (x : ℕ) : encInt (decInt x) = x := by
  unfold decInt encInt
  split_ifs <;> omega

theorem encInt_injective : Function.Injective encInt :=
  Function.LeftInverse.injective decInt_encInt

@[simp] theorem encInt_eq_iff {a b : ℤ} : encInt a = encInt b ↔ a = b :=
  encInt_injective.eq_iff

theorem encInt_mod_two_eq_zero_iff (z : ℤ) : encInt z % 2 = 0 ↔ 0 ≤ z := by
  unfold encInt
  split_ifs with h <;> omega

theorem encInt_mod_two_eq_one_iff (z : ℤ) : encInt z % 2 = 1 ↔ z < 0 := by
  unfold encInt
  split_ifs with h <;> omega

theorem encInt_le_two_mul_natAbs (z : ℤ) : encInt z ≤ 2 * z.natAbs := by
  unfold encInt
  split_ifs <;> omega

theorem encInt_lt_of_natAbs_lt {z : ℤ} {B : ℕ} (h : 2 * z.natAbs < B) : encInt z < B :=
  lt_of_le_of_lt (encInt_le_two_mul_natAbs z) h

theorem encInt_nonneg_div_two {z : ℤ} (hz : 0 ≤ z) : encInt z / 2 = z.toNat := by
  simp only [encInt, hz, ↓reduceIte]; omega

theorem encInt_neg_div_two {z : ℤ} (hz : z < 0) : encInt z / 2 + 1 = z.natAbs := by
  have h : ¬ (0 : ℤ) ≤ z := by omega
  simp only [encInt, h, ↓reduceIte]; omega

theorem encInt_eq_zero_iff (z : ℤ) : encInt z = 0 ↔ z = 0 := by
  rw [← encInt_zero, encInt_eq_iff]

/-- Relation between `encodeInt` (`[sign, mag]`) and `encInt`. -/
theorem encodeInt_to_encInt (z : ℤ) :
    let ws := encodeInt z
    ws.length = 2 ∧
      (if ws.getD 0 0 = 0 then ws.getD 1 0 + ws.getD 1 0
       else ws.getD 1 0 - 1 + ws.getD 1 0) = encInt z := by
  unfold encodeInt encInt
  split_ifs with h <;> simp <;> omega

/-! ### Arithmetic formulas on zigzag words -/

private theorem zNeg_val (z : ℤ) :
    (if encInt z = 0 then 0 else if encInt z % 2 = 0 then encInt z - 1 else encInt z + 1) =
      encInt (-z) := by
  unfold encInt
  split_ifs <;> omega

private theorem zAdd_val (a b : ℤ) :
    (if encInt a % 2 = 0 then
       if encInt b % 2 = 0 then encInt a + encInt b
       else if encInt b < encInt a then encInt a - encInt b - 1 else encInt b - encInt a
     else
       if encInt b % 2 = 0 then
         if encInt a < encInt b then encInt b - encInt a - 1 else encInt a - encInt b
       else encInt a + encInt b + 1) = encInt (a + b) := by
  unfold encInt
  split_ifs <;> omega

private theorem zSub_val (a b : ℤ) :
    (if encInt a % 2 = 0 then
       if encInt b % 2 = 0 then
         if encInt a < encInt b then encInt b - encInt a - 1 else encInt a - encInt b
       else encInt a + encInt b + 1
     else
       if encInt b % 2 = 0 then encInt a + encInt b
       else if encInt b < encInt a then encInt a - encInt b - 1 else encInt b - encInt a) =
      encInt (a - b) := by
  unfold encInt
  split_ifs <;> omega

private theorem zLt_val (a b : ℤ) :
    (if encInt a % 2 = encInt b % 2 then
       if encInt a % 2 = 0 then (if encInt a < encInt b then 1 else 0)
       else (if encInt b < encInt a then 1 else 0)
     else encInt a % 2) = (if a < b then 1 else 0) := by
  unfold encInt
  split_ifs <;> omega

private theorem zLe_val (a b : ℤ) :
    (if encInt a % 2 = encInt b % 2 then
       if encInt a % 2 = 0 then (if encInt b < encInt a then 0 else 1)
       else (if encInt a < encInt b then 0 else 1)
     else encInt a % 2) = (if a ≤ b then 1 else 0) := by
  unfold encInt
  split_ifs <;> omega

private theorem zMaxZero_val (a : ℤ) :
    (if encInt a % 2 = 0 then encInt a else 0) = encInt (max 0 a) := by
  unfold encInt
  split_ifs <;> omega

private theorem zMaxZeroNat_val (a : ℤ) :
    (if encInt a % 2 = 0 then encInt a / 2 else 0) = (max 0 a).toNat := by
  unfold encInt
  split_ifs <;> omega

/-! ### Verified `O(1)` procedures -/

/-- Negate a zigzag-encoded integer: `encInt z ↦ encInt (-z)`. -/
wram_def zNeg (x) {
  if x == 0 {
    return 0
  } else {
    if x % 2 == 0 {
      return x - 1
    } else {
      return x + 1
    }
  }
}

def zNegSpec (w : ℕ) : Spec ℤ where
  pre z args := ⌜args = [encInt z] ∧ 2 < 2 ^ w ∧ encInt (-z) < 2 ^ w⌝
  post z args v := ⌜args = [encInt z] ∧ v = encInt (-z)⌝

theorem zNeg_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some zNeg) :
    Meets w p f ((zNegSpec w).withCost fun _ _ => 20) := by
  sep_enter z with hw hfit
  have hval := zNeg_val z
  sep_run
  all_goals (simp only [← hval] at hfit ⊢; split_ifs at hfit ⊢ <;> wr_omega)

theorem zNeg_meetsO {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some zNeg) :
    MeetsO w p f (zNegSpec w) fun _ _ => 1 :=
  MeetsO.of_meets (zNeg_meets hp) ⟨20, fun _ => by dsimp; wr_omega⟩

/-- Add two zigzag-encoded integers: `(encInt a, encInt b) ↦ encInt (a + b)`. -/
wram_def zAdd (x, y) {
  sx := x % 2
  sy := y % 2
  if sx == 0 {
    if sy == 0 {
      return x + y
    } else {
      if y < x {
        return x - y - 1
      } else {
        return y - x
      }
    }
  } else {
    if sy == 0 {
      if x < y {
        return y - x - 1
      } else {
        return x - y
      }
    } else {
      return x + y + 1
    }
  }
}

def zAddSpec (w : ℕ) : Spec (ℤ × ℤ) where
  pre := fun (a, b) args => ⌜args = [encInt a, encInt b] ∧ 2 < 2 ^ w ∧ encInt (a + b) < 2 ^ w⌝
  post := fun (a, b) args v => ⌜args = [encInt a, encInt b] ∧ v = encInt (a + b)⌝

theorem zAdd_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some zAdd) :
    Meets w p f ((zAddSpec w).withCost fun _ _ => 35) := by
  sep_enter ⟨a, b⟩ with hw hfit
  have hval := zAdd_val a b
  sep_run
  all_goals (simp only [← hval] at hfit ⊢; split_ifs at hfit ⊢ <;> wr_omega)

theorem zAdd_meetsO {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some zAdd) :
    MeetsO w p f (zAddSpec w) fun _ _ => 1 :=
  MeetsO.of_meets (zAdd_meets hp) ⟨35, fun _ => by dsimp; wr_omega⟩

/-- Subtract two zigzag-encoded integers: `(encInt a, encInt b) ↦ encInt (a - b)`. -/
wram_def zSub (x, y) {
  sx := x % 2
  sy := y % 2
  if sx == 0 {
    if sy == 0 {
      if x < y {
        return y - x - 1
      } else {
        return x - y
      }
    } else {
      return x + y + 1
    }
  } else {
    if sy == 0 {
      return x + y
    } else {
      if y < x {
        return x - y - 1
      } else {
        return y - x
      }
    }
  }
}

def zSubSpec (w : ℕ) : Spec (ℤ × ℤ) where
  pre := fun (a, b) args => ⌜args = [encInt a, encInt b] ∧ 2 < 2 ^ w ∧ encInt (a - b) < 2 ^ w⌝
  post := fun (a, b) args v => ⌜args = [encInt a, encInt b] ∧ v = encInt (a - b)⌝

theorem zSub_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some zSub) :
    Meets w p f ((zSubSpec w).withCost fun _ _ => 35) := by
  sep_enter ⟨a, b⟩ with hw hfit
  have hval := zSub_val a b
  sep_run
  all_goals (simp only [← hval] at hfit ⊢; split_ifs at hfit ⊢ <;> wr_omega)

theorem zSub_meetsO {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some zSub) :
    MeetsO w p f (zSubSpec w) fun _ _ => 1 :=
  MeetsO.of_meets (zSub_meets hp) ⟨35, fun _ => by dsimp; wr_omega⟩

/-- Signed strict comparison: returns `1` if `a < b`, `0` otherwise. -/
wram_def zLt (x, y) {
  sx := x % 2
  sy := y % 2
  if sx == sy {
    if sx == 0 {
      return x < y
    } else {
      return y < x
    }
  } else {
    return sx
  }
}

def zLtSpec (w : ℕ) : Spec (ℤ × ℤ) where
  pre := fun (a, b) args => ⌜args = [encInt a, encInt b] ∧ 2 < 2 ^ w⌝
  post := fun (a, b) args v => ⌜args = [encInt a, encInt b] ∧ v = if a < b then 1 else 0⌝

theorem zLt_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some zLt) :
    Meets w p f ((zLtSpec w).withCost fun _ _ => 30) := by
  sep_enter ⟨a, b⟩ with hw
  have hval := zLt_val a b
  sep_run
  all_goals (rw [← hval]; split_ifs <;> wr_omega)

theorem zLt_meetsO {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some zLt) :
    MeetsO w p f (zLtSpec w) fun _ _ => 1 :=
  MeetsO.of_meets (zLt_meets hp) ⟨30, fun _ => by dsimp; wr_omega⟩

/-- Signed non-strict comparison: returns `1` if `a ≤ b`, `0` otherwise. -/
wram_def zLe (x, y) {
  sx := x % 2
  sy := y % 2
  if sx == sy {
    if sx == 0 {
      if y < x {
        return 0
      } else {
        return 1
      }
    } else {
      if x < y {
        return 0
      } else {
        return 1
      }
    }
  } else {
    return sx
  }
}

def zLeSpec (w : ℕ) : Spec (ℤ × ℤ) where
  pre := fun (a, b) args => ⌜args = [encInt a, encInt b] ∧ 2 < 2 ^ w⌝
  post := fun (a, b) args v => ⌜args = [encInt a, encInt b] ∧ v = if a ≤ b then 1 else 0⌝

theorem zLe_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some zLe) :
    Meets w p f ((zLeSpec w).withCost fun _ _ => 35) := by
  sep_enter ⟨a, b⟩ with hw
  have hval := zLe_val a b
  sep_run
  all_goals (rw [← hval]; split_ifs <;> wr_omega)

theorem zLe_meetsO {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some zLe) :
    MeetsO w p f (zLeSpec w) fun _ _ => 1 :=
  MeetsO.of_meets (zLe_meets hp) ⟨35, fun _ => by dsimp; wr_omega⟩

/-- Truncate at zero as an encoded integer: `encInt a ↦ encInt (max 0 a)`. -/
wram_def zMaxZero (x) {
  if x % 2 == 0 {
    return x
  } else {
    return 0
  }
}

def zMaxZeroSpec (w : ℕ) : Spec ℤ where
  pre a args := ⌜args = [encInt a] ∧ 2 < 2 ^ w⌝
  post a args v := ⌜args = [encInt a] ∧ v = encInt (max 0 a)⌝

theorem zMaxZero_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some zMaxZero) :
    Meets w p f ((zMaxZeroSpec w).withCost fun _ _ => 15) := by
  sep_enter a with hw
  have hval := zMaxZero_val a
  sep_run
  all_goals (rw [← hval]; split_ifs <;> wr_omega)

theorem zMaxZero_meetsO {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some zMaxZero) :
    MeetsO w p f (zMaxZeroSpec w) fun _ _ => 1 :=
  MeetsO.of_meets (zMaxZero_meets hp) ⟨15, fun _ => by dsimp; wr_omega⟩

/-- Truncate at zero as a plain `ℕ`: `encInt a ↦ (max 0 a).toNat`. -/
wram_def zMaxZeroNat (x) {
  if x % 2 == 0 {
    return x / 2
  } else {
    return 0
  }
}

def zMaxZeroNatSpec (w : ℕ) : Spec ℤ where
  pre a args := ⌜args = [encInt a] ∧ 2 < 2 ^ w⌝
  post a args v := ⌜args = [encInt a] ∧ v = (max 0 a).toNat⌝

theorem zMaxZeroNat_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some zMaxZeroNat) :
    Meets w p f ((zMaxZeroNatSpec w).withCost fun _ _ => 15) := by
  sep_enter a with hw
  have hval := zMaxZeroNat_val a
  sep_run
  all_goals (rw [← hval]; split_ifs <;> wr_omega)

theorem zMaxZeroNat_meetsO {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some zMaxZeroNat) :
    MeetsO w p f (zMaxZeroNatSpec w) fun _ _ => 1 :=
  MeetsO.of_meets (zMaxZeroNat_meets hp) ⟨15, fun _ => by dsimp; wr_omega⟩

/-- Convert `(s, a)` from the two-word input encoding `encodeInt z = [s, a]` to `encInt z`. -/
wram_def zOfSignMag (s, a) {
  if s == 0 {
    return a + a
  } else {
    return (a - 1) + a
  }
}

def zOfSignMagSpec (w : ℕ) : Spec ℤ where
  pre z args := ⨆ (s : ℕ) (a : ℕ),
    ⌜args = [s, a] ∧ [s, a] = encodeInt z ∧ 2 < 2 ^ w ∧ encInt z < 2 ^ w⌝
  post z args v := ⌜args = encodeInt z ∧ v = encInt z⌝

theorem zOfSignMag_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some zOfSignMag) :
    Meets w p f ((zOfSignMagSpec w).withCost fun _ _ => 15) := by
  sep_enter z with henc hw hfit
  unfold encodeInt at henc
  split_ifs at henc with hz
  · have hs : s = 0 := by simpa using congrArg (fun l => l.getD 0 0) henc
    have ha : a = z.toNat := by simpa using congrArg (fun l => l.getD 1 0) henc
    subst hs; subst ha
    have hencz : encInt z = 2 * z.toNat := by simp [encInt, hz]
    sep_run
    unfold encodeInt; simp [hz]
  · have hs : s = 1 := by simpa using congrArg (fun l => l.getD 0 0) henc
    have ha : a = z.natAbs := by simpa using congrArg (fun l => l.getD 1 0) henc
    subst hs; subst ha
    have hencz : encInt z = 2 * z.natAbs - 1 := by simp [encInt, hz]
    have hpos : 0 < z.natAbs := by omega
    sep_run
    unfold encodeInt; simp [hz]

theorem zOfSignMag_meetsO {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some zOfSignMag) :
    MeetsO w p f (zOfSignMagSpec w) fun _ _ => 1 :=
  MeetsO.of_meets (zOfSignMag_meets hp) ⟨15, fun _ => by dsimp; wr_omega⟩

/-- Extract the sign bit of `encInt z`: `0` if `z ≥ 0`, `1` if `z < 0`. -/
wram_def zSign (x) {
  return x % 2
}

def zSignSpec (w : ℕ) : Spec ℤ where
  pre z args := ⌜args = [encInt z] ∧ 2 < 2 ^ w⌝
  post z args v := ⌜args = [encInt z] ∧ v = (encodeInt z).getD 0 0⌝

theorem zSign_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some zSign) :
    Meets w p f ((zSignSpec w).withCost fun _ _ => 10) := by
  sep_enter z with hw
  sep_run
  unfold encodeInt encInt
  split_ifs <;> (simp only [List.getD_cons_zero]; omega)

theorem zSign_meetsO {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some zSign) :
    MeetsO w p f (zSignSpec w) fun _ _ => 1 :=
  MeetsO.of_meets (zSign_meets hp) ⟨10, fun _ => by dsimp; wr_omega⟩

/-- Extract the absolute value `z.natAbs` of `encInt z`. -/
wram_def zAbs (x) {
  if x % 2 == 0 {
    return x / 2
  } else {
    return x / 2 + 1
  }
}

def zAbsSpec (w : ℕ) : Spec ℤ where
  pre z args := ⌜args = [encInt z] ∧ 2 < 2 ^ w⌝
  post z args v := ⌜args = [encInt z] ∧ v = z.natAbs⌝

theorem zAbs_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some zAbs) :
    Meets w p f ((zAbsSpec w).withCost fun _ _ => 15) := by
  sep_enter z with hw
  sep_run
  · have hz : 0 ≤ z := (encInt_mod_two_eq_zero_iff z).1 (by omega)
    rw [encInt_nonneg_div_two hz]; omega
  · have hz : z < 0 := (encInt_mod_two_eq_one_iff z).1 (by omega)
    exact encInt_neg_div_two hz

theorem zAbs_meetsO {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some zAbs) :
    MeetsO w p f (zAbsSpec w) fun _ _ => 1 :=
  MeetsO.of_meets (zAbs_meets hp) ⟨15, fun _ => by dsimp; wr_omega⟩

/-- Encode a natural number as a nonnegative integer: `n ↦ encInt (n : ℤ)`. -/
wram_def zOfNat (n) {
  return n + n
}

def zOfNatSpec (w : ℕ) : Spec ℕ where
  pre n args := ⌜args = [n] ∧ 2 * n < 2 ^ w⌝
  post n args v := ⌜args = [n] ∧ v = encInt (n : ℤ)⌝

theorem zOfNat_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some zOfNat) :
    Meets w p f ((zOfNatSpec w).withCost fun _ _ => 10) := by
  sep_enter n with hfit
  sep_run
  rw [encInt_ofNat]; wr_omega

theorem zOfNat_meetsO {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some zOfNat) :
    MeetsO w p f (zOfNatSpec w) fun _ _ => 1 :=
  MeetsO.of_meets (zOfNat_meets hp) ⟨10, fun _ => by dsimp; wr_omega⟩

/-- Encode the negation of a natural number: `n ↦ encInt (-(n : ℤ))`. -/
wram_def zNegNat (n) {
  if n == 0 {
    return 0
  } else {
    return (n - 1) + n
  }
}

def zNegNatSpec (w : ℕ) : Spec ℕ where
  pre n args := ⌜args = [n] ∧ 1 < 2 ^ w ∧ encInt (-(n : ℤ)) < 2 ^ w⌝
  post n args v := ⌜args = [n] ∧ v = encInt (-(n : ℤ))⌝

theorem zNegNat_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some zNegNat) :
    Meets w p f ((zNegNatSpec w).withCost fun _ _ => 15) := by
  sep_enter n with hw hfit
  sep_run
  · have hpos : 0 < n := by omega
    rw [encInt_neg_ofNat hpos] at hfit; wr_omega
  · have hpos : 0 < n := by omega
    rw [encInt_neg_ofNat hpos]; wr_omega

theorem zNegNat_meetsO {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some zNegNat) :
    MeetsO w p f (zNegNatSpec w) fun _ _ => 1 :=
  MeetsO.of_meets (zNegNat_meets hp) ⟨15, fun _ => by dsimp; wr_omega⟩

/-! ### Module -/

/-- The signed-integer arithmetic module. -/
def signedIntMod : Module String := ⟨[
  ("zNeg", fun _ => zNeg),
  ("zAdd", fun _ => zAdd),
  ("zSub", fun _ => zSub),
  ("zLt", fun _ => zLt),
  ("zLe", fun _ => zLe),
  ("zMaxZero", fun _ => zMaxZero),
  ("zMaxZeroNat", fun _ => zMaxZeroNat),
  ("zOfSignMag", fun _ => zOfSignMag),
  ("zSign", fun _ => zSign),
  ("zAbs", fun _ => zAbs),
  ("zOfNat", fun _ => zOfNat),
  ("zNegNat", fun _ => zNegNat)
]⟩

theorem signedIntMod_noRand : signedIntMod.NoRand := by wram_no_rand

/-- Every procedure of `signedIntMod` meets its specification in `O(1)` time. -/
theorem signedIntMod_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hp : signedIntMod.Placed p idx) :
    MeetsO w p (idx "zNeg") (zNegSpec w) (fun _ _ => 1) ∧
    MeetsO w p (idx "zAdd") (zAddSpec w) (fun _ _ => 1) ∧
    MeetsO w p (idx "zSub") (zSubSpec w) (fun _ _ => 1) ∧
    MeetsO w p (idx "zLt") (zLtSpec w) (fun _ _ => 1) ∧
    MeetsO w p (idx "zLe") (zLeSpec w) (fun _ _ => 1) ∧
    MeetsO w p (idx "zMaxZero") (zMaxZeroSpec w) (fun _ _ => 1) ∧
    MeetsO w p (idx "zMaxZeroNat") (zMaxZeroNatSpec w) (fun _ _ => 1) ∧
    MeetsO w p (idx "zOfSignMag") (zOfSignMagSpec w) (fun _ _ => 1) ∧
    MeetsO w p (idx "zSign") (zSignSpec w) (fun _ _ => 1) ∧
    MeetsO w p (idx "zAbs") (zAbsSpec w) (fun _ _ => 1) ∧
    MeetsO w p (idx "zOfNat") (zOfNatSpec w) (fun _ _ => 1) ∧
    MeetsO w p (idx "zNegNat") (zNegNatSpec w) (fun _ _ => 1) := by
  exact ⟨
    zNeg_meetsO (hp.get (n := "zNeg") (b := fun _ => zNeg) (by simp [signedIntMod])),
    zAdd_meetsO (hp.get (n := "zAdd") (b := fun _ => zAdd) (by simp [signedIntMod])),
    zSub_meetsO (hp.get (n := "zSub") (b := fun _ => zSub) (by simp [signedIntMod])),
    zLt_meetsO (hp.get (n := "zLt") (b := fun _ => zLt) (by simp [signedIntMod])),
    zLe_meetsO (hp.get (n := "zLe") (b := fun _ => zLe) (by simp [signedIntMod])),
    zMaxZero_meetsO (hp.get (n := "zMaxZero") (b := fun _ => zMaxZero) (by simp [signedIntMod])),
    zMaxZeroNat_meetsO (hp.get (n := "zMaxZeroNat") (b := fun _ => zMaxZeroNat) (by simp [signedIntMod])),
    zOfSignMag_meetsO (hp.get (n := "zOfSignMag") (b := fun _ => zOfSignMag) (by simp [signedIntMod])),
    zSign_meetsO (hp.get (n := "zSign") (b := fun _ => zSign) (by simp [signedIntMod])),
    zAbs_meetsO (hp.get (n := "zAbs") (b := fun _ => zAbs) (by simp [signedIntMod])),
    zOfNat_meetsO (hp.get (n := "zOfNat") (b := fun _ => zOfNat) (by simp [signedIntMod])),
    zNegNat_meetsO (hp.get (n := "zNegNat") (b := fun _ => zNegNat) (by simp [signedIntMod]))
  ⟩

end NegSSSP.Wram
