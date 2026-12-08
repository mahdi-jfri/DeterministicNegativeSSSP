module

public import WordRAM.Sep.Tactic
public import WordRAM.Sep.CostSpec
public import WordRAM.Std.Array
public import WordRAM.Syntax
public import WordRAM.Module
public import NegSSSP.PathCover.Prog.Layout

/-!
# Local-time vertex set operations (`setDiff`, `setInter`, `setUnion`)

This file implements local-time vertex-set operations using a caller-owned scratch array `mark`
of length `n` (zero outside each call, reset on every touched entry):

* `markVerts (xs, len, mark, val)`: sets `mark[v] := val` for every `v ∈ xs`, in `O(|xs| + 1)`.
* `clearVerts (xs, len, mark)`: resets `mark[v] := 0` for every `v ∈ xs`, restoring `mark` to
  `List.replicate n 0` from any array that is already zero outside `xs`, in `O(|xs| + 1)`.
* `filterByMark (a, lenA, mark, mode, out)`: collects elements of `a` with `mark[v] == 0`
  (`mode = 0`) or `mark[v] != 0` (`mode = 1`), in `O(|a| + 1)`.
* `setDiff`: computes `A \ B` in `O(|A| + |B| + 1)`.
* `setInter`: computes `A ∩ B` in `O(|A| + |B| + 1)`.
* `setUnion`: computes `A ∪ B` in `O(|A| + |B| + 1)`.

All procedures are collected in `setOpsMod : Module String` with `setOpsMod_meetsO`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace NegSSSP.PathCover

/-! ## Pure list helpers for mark arrays -/

/-- Indicator array of length `n` holding `val` on `S` and `0` elsewhere. -/
def markArr (n : ℕ) (S : Finset ℕ) (val : ℕ) : List ℕ :=
  (List.range n).map fun v => if v ∈ S then val else 0

@[simp, sep_len] theorem length_markArr (n : ℕ) (S : Finset ℕ) (val : ℕ) :
    (markArr n S val).length = n := by
  simp [markArr]

theorem markArr_empty (n val : ℕ) : markArr n ∅ val = List.replicate n 0 := by
  refine List.ext_getElem (by simp) fun i h₁ _ => ?_
  simp [markArr]

theorem markArr_getElem {n : ℕ} {S : Finset ℕ} {val i : ℕ} (hi : i < (markArr n S val).length) :
    (markArr n S val)[i] = if i ∈ S then val else 0 := by
  simp [markArr]

theorem markArr_set_insert (n : ℕ) (S : Finset ℕ) (val v : ℕ) :
    (markArr n S val).set v val = markArr n (insert v S) val := by
  refine List.ext_getElem (by simp) fun i h₁ _ => ?_
  simp only [List.length_set, length_markArr] at h₁
  simp only [List.getElem_set, markArr, List.getElem_map, List.getElem_range, Finset.mem_insert]
  by_cases hvi : v = i
  · subst hvi; simp
  · have hiv : i ≠ v := Ne.symm hvi
    simp [hvi, hiv]

/-- `m` with all entries at indices in `xs.take i` zeroed out. -/
def zeroPrefix (m xs : List ℕ) (i : ℕ) : List ℕ :=
  (List.range m.length).map fun v => if v ∈ xs.take i then 0 else m.getD v 0

@[simp, sep_len] theorem length_zeroPrefix (m xs : List ℕ) (i : ℕ) :
    (zeroPrefix m xs i).length = m.length := by
  simp [zeroPrefix]

theorem zeroPrefix_zero (m xs : List ℕ) : zeroPrefix m xs 0 = m := by
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  simp only [zeroPrefix, List.take_zero, List.not_mem_nil, ↓reduceIte, List.getElem_map,
    List.getElem_range]
  exact List.getD_eq_getElem m 0 h₂

theorem zeroPrefix_set_succ (m xs : List ℕ) {i : ℕ} (hi : i < xs.length) :
    (zeroPrefix m xs i).set xs[i] 0 = zeroPrefix m xs (i + 1) := by
  refine List.ext_getElem (by simp) fun j h₁ _ => ?_
  simp only [List.length_set, length_zeroPrefix] at h₁
  simp only [List.getElem_set, zeroPrefix, List.getElem_map, List.getElem_range,
    List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.mem_append,
    List.mem_singleton]
  by_cases hxj : xs[i] = j
  · subst hxj; simp
  · have hjx : j ≠ xs[i] := Ne.symm hxj
    simp [hxj, hjx]

theorem zeroPrefix_all {m xs : List ℕ} (hz : ∀ v < m.length, v ∉ xs → m.getD v 0 = 0) :
    zeroPrefix m xs xs.length = List.replicate m.length 0 := by
  refine List.ext_getElem (by simp) fun j h₁ _ => ?_
  simp only [length_zeroPrefix] at h₁
  simp only [zeroPrefix, List.take_length, List.getElem_map, List.getElem_range,
    List.getElem_replicate]
  split_ifs with hmem
  · rfl
  · exact hz j h₁ hmem

/-! ## Marking and clearing scratch arrays -/

/-- Set `mark[xs[i]] := val` for `i = 0, …, len - 1`. -/
wram_def markVerts (xs, len, mark, val) {
  for i in 0 .. len {
    v := mem[xs + i]
    mem[mark + v] := val
  }
  return 0
}

def markVertsSpec (w : ℕ) : Spec (ℕ × List ℕ × ℕ) where
  pre := fun (n, xs, val) args => ⨆ (a : ℕ) (mark : ℕ),
    ⌜args = [a, xs.length, mark, val] ∧ (∀ v ∈ xs, v < n) ∧ val < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list a xs * Assn.list mark (List.replicate n 0)
  post := fun (n, xs, val) args r => ⨆ (a : ℕ) (mark : ℕ),
    ⌜args = [a, xs.length, mark, val] ∧ r = 0⌝ *
      Assn.list a xs * Assn.list mark (markArr n xs.toFinset val)

theorem markVerts_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some markVerts) :
    Meets w p f ((markVertsSpec w).withCost fun x _ => 25 * x.2.1.length + 15) := by
  sep_enter ⟨n, xs, val⟩ with hlt hval hw1
  sep_apply (congrArg (Assn.list mark) (markArr_empty n val).symm)
  sep_for (fun i (v : ℕ) =>
    ⟨[a, xs.length, mark, val, i, v], i ≤ xs.length,
     16 * (xs.length - i) + 4,
     [Assn.list a xs, Assn.list mark (markArr n (xs.take i).toFinset val)]⟩) with v
  · have hvi : xs[i] < n := hlt xs[i] (List.getElem_mem hhi)
    sep_run
    rw [markArr_set_insert]
    congr 1
    ext x
    simp only [Finset.mem_insert, List.mem_toFinset, List.take_add_one,
      List.getElem?_eq_getElem hhi, Option.toList_some, List.mem_append, List.mem_singleton,
      or_comm]
  · sep_run

theorem markVerts_meetsO {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some markVerts) :
    MeetsO w p f (markVertsSpec w) fun x _ => x.2.1.length + 1 :=
  MeetsO.of_meets (markVerts_meets hp) (by wram_dominated)

/-- Reset `mark[xs[i]] := 0` for `i = 0, …, len - 1`, restoring `mark` to all zeros whenever `mark`
was already zero outside `xs`. -/
wram_def clearVerts (xs, len, mark) {
  for i in 0 .. len {
    v := mem[xs + i]
    mem[mark + v] := 0
  }
  return 0
}

def clearVertsSpec (w : ℕ) : Spec (List ℕ × List ℕ) where
  pre := fun (xs, m) args => ⨆ (a : ℕ) (mark : ℕ),
    ⌜args = [a, xs.length, mark] ∧ (∀ v ∈ xs, v < m.length) ∧
      (∀ v < m.length, v ∉ xs → m.getD v 0 = 0) ∧ 1 < 2 ^ w⌝ *
      Assn.list a xs * Assn.list mark m
  post := fun (xs, m) args r => ⨆ (a : ℕ) (mark : ℕ),
    ⌜args = [a, xs.length, mark] ∧ r = 0⌝ *
      Assn.list a xs * Assn.list mark (List.replicate m.length 0)

theorem clearVerts_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some clearVerts) :
    Meets w p f ((clearVertsSpec w).withCost fun x _ => 25 * x.1.length + 15) := by
  sep_enter ⟨xs, m⟩ with hlt hz hw1
  sep_apply (congrArg (Assn.list mark) (zeroPrefix_zero m xs).symm)
  sep_for (fun i (v : ℕ) =>
    ⟨[a, xs.length, mark, i, v], i ≤ xs.length,
     16 * (xs.length - i) + 4,
     [Assn.list a xs, Assn.list mark (zeroPrefix m xs i)]⟩) with v
  · have hvi : xs[i] < m.length := hlt xs[i] (List.getElem_mem hhi)
    sep_run
    exact zeroPrefix_set_succ m xs hhi
  · sep_run
    exact zeroPrefix_all hz

theorem clearVerts_meetsO {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some clearVerts) :
    MeetsO w p f (clearVertsSpec w) fun x _ => x.1.length + 1 :=
  MeetsO.of_meets (clearVerts_meets hp) (by wram_dominated)

/-! ## Filtering a vertex list by a mark array -/

/-- Filter `xs` by `markArr n B 1`: keep `v ∉ B` (`mode = 0`) or `v ∈ B` (`mode = 1`). -/
def filterBySet (xs : List ℕ) (B : Finset ℕ) (mode : ℕ) : List ℕ :=
  xs.filter fun v => if mode = 0 then decide (v ∉ B) else decide (v ∈ B)

theorem filterBySet_length_le (xs : List ℕ) (B : Finset ℕ) (mode : ℕ) :
    (filterBySet xs B mode).length ≤ xs.length :=
  List.length_filter_le _ _

theorem filterBySet_take_succ (xs : List ℕ) (B : Finset ℕ) (mode : ℕ) {i : ℕ} (hi : i < xs.length) :
    filterBySet (xs.take (i + 1)) B mode =
      if (if mode = 0 then xs[i] ∉ B else xs[i] ∈ B) then
        filterBySet (xs.take i) B mode ++ [xs[i]]
      else filterBySet (xs.take i) B mode := by
  unfold filterBySet
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.filter_append]
  by_cases hm : mode = 0 <;> by_cases hmem : xs[i] ∈ B <;> simp [hm, hmem]

theorem filterBySet_isVertList_diff {A B : Finset ℕ} {xs : List ℕ} (h : IsVertList A xs) :
    IsVertList (A \ B) (filterBySet xs B 0) := by
  refine ⟨h.1.filter _, ?_⟩
  ext v
  simp only [filterBySet, ↓reduceIte, List.mem_toFinset, List.mem_filter, decide_eq_true_eq,
    Finset.mem_sdiff, h.mem_iff]

theorem filterBySet_isVertList_inter {A B : Finset ℕ} {xs : List ℕ} (h : IsVertList A xs) :
    IsVertList (A ∩ B) (filterBySet xs B 1) := by
  refine ⟨h.1.filter _, ?_⟩
  ext v
  simp only [filterBySet, Nat.one_ne_zero, ↓reduceIte, List.mem_toFinset, List.mem_filter,
    decide_eq_true_eq, Finset.mem_inter, h.mem_iff]

/-- Collect elements of `a[0 .. lenA - 1]` with `mark[v] == 0` (`mode = 0`) or `mark[v] != 0`
(`mode = 1`) into `out`, returning the number of kept elements. -/
wram_def filterByMark (a, lenA, mark, mode, out) {
  k := 0
  for i in 0 .. lenA {
    v := mem[a + i]
    mv := mem[mark + v]
    if mode == 0 {
      if mv == 0 {
        mem[out + k] := v
        k := k + 1
      }
    } else {
      if mv {
        mem[out + k] := v
        k := k + 1
      }
    }
  }
  return k
}

def filterByMarkSpec (w : ℕ) : Spec (ℕ × List ℕ × Finset ℕ × ℕ) where
  pre := fun (n, xs, B, mode) args => ⨆ (a : ℕ) (mark : ℕ) (out : ℕ),
    ⌜args = [a, xs.length, mark, mode, out] ∧ (∀ v ∈ xs, v < n) ∧
      mode < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list a xs * Assn.list mark (markArr n B 1) *
      Assn.list out (List.replicate xs.length 0)
  post := fun (n, xs, B, mode) args r => ⨆ (a : ℕ) (mark : ℕ) (out : ℕ),
    ⌜args = [a, xs.length, mark, mode, out] ∧ r = (filterBySet xs B mode).length⌝ *
      Assn.list a xs * Assn.list mark (markArr n B 1) *
      Assn.list out (filterBySet xs B mode ++
        List.replicate (xs.length - (filterBySet xs B mode).length) 0)

theorem filterByMark_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some filterByMark) :
    Meets w p f ((filterByMarkSpec w).withCost fun x _ => 50 * x.2.1.length + 20) := by
  sep_enter ⟨n, xs, B, mode⟩ with hlt hmode hw1
  sep_step
  sep_for (fun i (t : ℕ × ℕ) =>
    let kept := filterBySet (xs.take i) B mode
    ⟨[a, xs.length, mark, mode, out, kept.length, i, t.1, t.2], i ≤ xs.length,
     40 * (xs.length - i) + 4,
     [Assn.list a xs, Assn.list mark (markArr n B 1),
      Assn.list out (kept ++ List.replicate (xs.length - kept.length) 0)]⟩) with ⟨v, mv⟩
  · have hvi : xs[i] < n := hlt xs[i] (List.getElem_mem hhi)
    have hkl : (filterBySet (xs.take i) B mode).length ≤ i :=
      (filterBySet_length_le _ _ _).trans (List.length_take_le _ _)
    have hsucc := filterBySet_take_succ xs B mode hhi
    sep_step
    sep_step
    have hmv : mv_1 = if xs[i] ∈ B then 1 else 0 := by
      rw [hmv_1, markArr_getElem]
    sep_step
    · -- mode = 0
      subst hcond
      by_cases hmem : xs[i] ∈ B
      · simp only [hmem, ↓reduceIte] at hmv hsucc
        subst hmv
        sep_run <;> simp [hsucc]
      · simp only [hmem, ↓reduceIte, not_false_eq_true] at hmv hsucc
        subst hmv
        sep_run
        · rw [hsucc, set_append_replicate (by omega)]; simp
        · rw [hsucc]; simp
    · -- mode ≠ 0
      by_cases hmem : xs[i] ∈ B
      · simp only [hcond, hmem, ↓reduceIte] at hmv hsucc
        subst hmv
        sep_run
        · rw [hsucc, set_append_replicate (by omega)]; simp
        · rw [hsucc]; simp
      · simp only [hcond, hmem, ↓reduceIte] at hmv hsucc
        subst hmv
        sep_run
  · sep_run

theorem filterByMark_meetsO {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some filterByMark) :
    MeetsO w p f (filterByMarkSpec w) fun x _ => x.2.1.length + 1 :=
  MeetsO.of_meets (filterByMark_meets hp) (by wram_dominated)

/-! ## Set difference (`A \ B`) and set intersection (`A ∩ B`) -/

/-- Compute `A \ B` (`mode = 0`) or `A ∩ B` (`mode = 1`) from vertex lists at `a` and `b`,
using the zeroed scratch array `mark` of length `n` (restored to zero), writing the result into
`out` and returning its cardinality. -/
wram_def setOpCore (markP filtP clearP : ℕ) (a, lenA, b, lenB, mark, mode, out) {
  x := markP(b, lenB, mark, 1)
  k := filtP(a, lenA, mark, mode, out)
  x := clearP(b, lenB, mark)
  return k
}

/-- Set difference `A \ B` on vertex lists. -/
wram_def setDiff (markP filtP clearP : ℕ) (a, lenA, b, lenB, mark, out) {
  x := markP(b, lenB, mark, 1)
  k := filtP(a, lenA, mark, 0, out)
  x := clearP(b, lenB, mark)
  return k
}

/-- Set intersection `A ∩ B` on vertex lists. -/
wram_def setInter (markP filtP clearP : ℕ) (a, lenA, b, lenB, mark, out) {
  x := markP(b, lenB, mark, 1)
  k := filtP(a, lenA, mark, 1, out)
  x := clearP(b, lenB, mark)
  return k
}

def setDiffListSpec (w : ℕ) : Spec ((ℕ × Finset ℕ × Finset ℕ) × (List ℕ × List ℕ)) where
  pre := fun ((n, A, B), (vsA, vsB)) args => ⨆ (a : ℕ) (b : ℕ) (mark : ℕ) (out : ℕ),
    ⌜args = [a, A.card, b, B.card, mark, out] ∧
      IsVertList A vsA ∧ IsVertList B vsB ∧
      A ⊆ Finset.range n ∧ B ⊆ Finset.range n ∧ 1 < 2 ^ w⌝ *
      Assn.list a vsA * Assn.list b vsB *
      Assn.list mark (List.replicate n 0) * Assn.list out (List.replicate A.card 0)
  post := fun ((n, A, B), _) args r => ⨆ (a : ℕ) (b : ℕ) (mark : ℕ) (out : ℕ),
    ⌜args = [a, A.card, b, B.card, mark, out] ∧ r = (A \ B).card⌝ *
      vset a A * vset b B *
      Assn.list mark (List.replicate n 0) *
      vset out (A \ B) *
      Assn.list (out + (A \ B).card) (List.replicate (A.card - (A \ B).card) 0)

def setInterListSpec (w : ℕ) : Spec ((ℕ × Finset ℕ × Finset ℕ) × (List ℕ × List ℕ)) where
  pre := fun ((n, A, B), (vsA, vsB)) args => ⨆ (a : ℕ) (b : ℕ) (mark : ℕ) (out : ℕ),
    ⌜args = [a, A.card, b, B.card, mark, out] ∧
      IsVertList A vsA ∧ IsVertList B vsB ∧
      A ⊆ Finset.range n ∧ B ⊆ Finset.range n ∧ 1 < 2 ^ w⌝ *
      Assn.list a vsA * Assn.list b vsB *
      Assn.list mark (List.replicate n 0) * Assn.list out (List.replicate A.card 0)
  post := fun ((n, A, B), _) args r => ⨆ (a : ℕ) (b : ℕ) (mark : ℕ) (out : ℕ),
    ⌜args = [a, A.card, b, B.card, mark, out] ∧ r = (A ∩ B).card⌝ *
      vset a A * vset b B *
      Assn.list mark (List.replicate n 0) *
      vset out (A ∩ B) *
      Assn.list (out + (A ∩ B).card) (List.replicate (A.card - (A ∩ B).card) 0)

/-- Abstract `vset`-level specification of `setDiff`: computes `A \ B` in `O(|A| + |B| + 1)`. -/
def setDiffSpec (w : ℕ) : Spec (ℕ × Finset ℕ × Finset ℕ) where
  pre := fun (n, A, B) args => ⨆ (a : ℕ) (b : ℕ) (mark : ℕ) (out : ℕ),
    ⌜args = [a, A.card, b, B.card, mark, out] ∧
      A ⊆ Finset.range n ∧ B ⊆ Finset.range n ∧ 1 < 2 ^ w⌝ *
      vset a A * vset b B *
      Assn.list mark (List.replicate n 0) * Assn.list out (List.replicate A.card 0)
  post := fun (n, A, B) args r => ⨆ (a : ℕ) (b : ℕ) (mark : ℕ) (out : ℕ),
    ⌜args = [a, A.card, b, B.card, mark, out] ∧ r = (A \ B).card⌝ *
      vset a A * vset b B *
      Assn.list mark (List.replicate n 0) *
      vset out (A \ B) *
      Assn.list (out + (A \ B).card) (List.replicate (A.card - (A \ B).card) 0)

/-- Abstract `vset`-level specification of `setInter`: computes `A ∩ B` in `O(|A| + |B| + 1)`. -/
def setInterSpec (w : ℕ) : Spec (ℕ × Finset ℕ × Finset ℕ) where
  pre := fun (n, A, B) args => ⨆ (a : ℕ) (b : ℕ) (mark : ℕ) (out : ℕ),
    ⌜args = [a, A.card, b, B.card, mark, out] ∧
      A ⊆ Finset.range n ∧ B ⊆ Finset.range n ∧ 1 < 2 ^ w⌝ *
      vset a A * vset b B *
      Assn.list mark (List.replicate n 0) * Assn.list out (List.replicate A.card 0)
  post := fun (n, A, B) args r => ⨆ (a : ℕ) (b : ℕ) (mark : ℕ) (out : ℕ),
    ⌜args = [a, A.card, b, B.card, mark, out] ∧ r = (A ∩ B).card⌝ *
      vset a A * vset b B *
      Assn.list mark (List.replicate n 0) *
      vset out (A ∩ B) *
      Assn.list (out + (A ∩ B).card) (List.replicate (A.card - (A ∩ B).card) 0)

theorem setDiffList_meets {w : ℕ} {p : Program} {f markP filtP clearP Km Kf Kc : ℕ}
    (hp : p.procs[f]? = some (setDiff markP filtP clearP))
    (hmark : Meets w p markP ((markVertsSpec w).withCost fun x _ => Km * (x.2.1.length + 1)))
    (hfilt : Meets w p filtP ((filterByMarkSpec w).withCost fun x _ => Kf * (x.2.1.length + 1)))
    (hclear : Meets w p clearP ((clearVertsSpec w).withCost fun x _ => Kc * (x.1.length + 1))) :
    Meets w p f ((setDiffListSpec w).withCost fun x _ =>
      (Km + Kc) * (x.1.2.1.card + x.1.2.2.card + 1) + Kf * (x.1.2.1.card + 1) + 40) := by
  sep_enter ⟨⟨n, A, B⟩, ⟨vsA, vsB⟩⟩ with hvA hvB hAn hBn hw1
  have hlenA : vsA.length = A.card := hvA.length_eq
  have hlenB : vsB.length = B.card := hvB.length_eq
  have hltA : ∀ v ∈ vsA, v < n := fun _ hv => hvA.lt_of_subset_range hAn hv
  have hltB : ∀ v ∈ vsB, v < n := fun _ hv => hvB.lt_of_subset_range hBn hv
  have hfinB : vsB.toFinset = B := hvB.2
  sep_step from (n, vsB, 1)
  rw [hfinB]
  have hzero : ∀ v < (markArr n B 1).length, v ∉ vsB → (markArr n B 1).getD v 0 = 0 := by
    intro v hv hnot
    rw [List.getD_eq_getElem _ _ hv, markArr_getElem]
    have hnotB : v ∉ B := fun h => hnot (hvB.mem_iff.2 h)
    simp [hnotB]
  sep_step from (n, vsA, B, 0)
  sep_step from (vsB, markArr n B 1)
  have hdiff : IsVertList (A \ B) (filterBySet vsA B 0) := filterBySet_isVertList_diff hvA
  have hdlen : (filterBySet vsA B 0).length = (A \ B).card := hdiff.length_eq
  sep_apply list_append_eq out (filterBySet vsA B 0)
    (List.replicate (vsA.length - (filterBySet vsA B 0).length) 0)
  sep_apply list_le_vset (a := out) hdiff
  sep_apply list_le_vset (a := a) hvA
  sep_apply list_le_vset (a := b) hvB
  sep_run
  rw [hlenA, hlenB]; push_cast; wr_nlinarith

theorem setInterList_meets {w : ℕ} {p : Program} {f markP filtP clearP Km Kf Kc : ℕ}
    (hp : p.procs[f]? = some (setInter markP filtP clearP))
    (hmark : Meets w p markP ((markVertsSpec w).withCost fun x _ => Km * (x.2.1.length + 1)))
    (hfilt : Meets w p filtP ((filterByMarkSpec w).withCost fun x _ => Kf * (x.2.1.length + 1)))
    (hclear : Meets w p clearP ((clearVertsSpec w).withCost fun x _ => Kc * (x.1.length + 1))) :
    Meets w p f ((setInterListSpec w).withCost fun x _ =>
      (Km + Kc) * (x.1.2.1.card + x.1.2.2.card + 1) + Kf * (x.1.2.1.card + 1) + 40) := by
  sep_enter ⟨⟨n, A, B⟩, ⟨vsA, vsB⟩⟩ with hvA hvB hAn hBn hw1
  have hlenA : vsA.length = A.card := hvA.length_eq
  have hlenB : vsB.length = B.card := hvB.length_eq
  have hltA : ∀ v ∈ vsA, v < n := fun _ hv => hvA.lt_of_subset_range hAn hv
  have hltB : ∀ v ∈ vsB, v < n := fun _ hv => hvB.lt_of_subset_range hBn hv
  have hfinB : vsB.toFinset = B := hvB.2
  sep_step from (n, vsB, 1)
  rw [hfinB]
  have hzero : ∀ v < (markArr n B 1).length, v ∉ vsB → (markArr n B 1).getD v 0 = 0 := by
    intro v hv hnot
    rw [List.getD_eq_getElem _ _ hv, markArr_getElem]
    have hnotB : v ∉ B := fun h => hnot (hvB.mem_iff.2 h)
    simp [hnotB]
  sep_step from (n, vsA, B, 1)
  sep_step from (vsB, markArr n B 1)
  have hinter : IsVertList (A ∩ B) (filterBySet vsA B 1) := filterBySet_isVertList_inter hvA
  have hilen : (filterBySet vsA B 1).length = (A ∩ B).card := hinter.length_eq
  sep_apply list_append_eq out (filterBySet vsA B 1)
    (List.replicate (vsA.length - (filterBySet vsA B 1).length) 0)
  sep_apply list_le_vset (a := out) hinter
  sep_apply list_le_vset (a := a) hvA
  sep_apply list_le_vset (a := b) hvB
  sep_run
  rw [hlenA, hlenB]; push_cast; wr_nlinarith

theorem setDiff_meets {w : ℕ} {p : Program} {f markP filtP clearP Km Kf Kc : ℕ}
    (hp : p.procs[f]? = some (setDiff markP filtP clearP))
    (hmark : Meets w p markP ((markVertsSpec w).withCost fun x _ => Km * (x.2.1.length + 1)))
    (hfilt : Meets w p filtP ((filterByMarkSpec w).withCost fun x _ => Kf * (x.2.1.length + 1)))
    (hclear : Meets w p clearP ((clearVertsSpec w).withCost fun x _ => Kc * (x.1.length + 1))) :
    Meets w p f ((setDiffSpec w).withCost fun x _ =>
      (Km + Kc) * (x.2.1.card + x.2.2.card + 1) + Kf * (x.2.1.card + 1) + 40) := by
  refine meets_of_exists_witness ?_ (fun _ _ _ _ => Assn.le_mul_gc _)
    (setDiffList_meets hp hmark hfilt hclear)
  intro ⟨n, A, B⟩ args
  simp only [Spec.withCost, setDiffSpec, setDiffListSpec, vset]
  sep_entail

theorem setDiff_meetsO {w : ℕ} {p : Program} {f markP filtP clearP : ℕ}
    (hp : p.procs[f]? = some (setDiff markP filtP clearP))
    (hmark : MeetsO w p markP (markVertsSpec w) fun x _ => x.2.1.length + 1)
    (hfilt : MeetsO w p filtP (filterByMarkSpec w) fun x _ => x.2.1.length + 1)
    (hclear : MeetsO w p clearP (clearVertsSpec w) fun x _ => x.1.length + 1) :
    MeetsO w p f (setDiffSpec w) fun x _ => x.2.1.card + x.2.2.card + 1 := by
  obtain ⟨Km, hKm⟩ := hmark
  obtain ⟨Kf, hKf⟩ := hfilt
  obtain ⟨Kc, hKc⟩ := hclear
  exact MeetsO.of_meets (setDiff_meets hp hKm hKf hKc) (by wram_dominated)

theorem setInter_meets {w : ℕ} {p : Program} {f markP filtP clearP Km Kf Kc : ℕ}
    (hp : p.procs[f]? = some (setInter markP filtP clearP))
    (hmark : Meets w p markP ((markVertsSpec w).withCost fun x _ => Km * (x.2.1.length + 1)))
    (hfilt : Meets w p filtP ((filterByMarkSpec w).withCost fun x _ => Kf * (x.2.1.length + 1)))
    (hclear : Meets w p clearP ((clearVertsSpec w).withCost fun x _ => Kc * (x.1.length + 1))) :
    Meets w p f ((setInterSpec w).withCost fun x _ =>
      (Km + Kc) * (x.2.1.card + x.2.2.card + 1) + Kf * (x.2.1.card + 1) + 40) := by
  refine meets_of_exists_witness ?_ (fun _ _ _ _ => Assn.le_mul_gc _)
    (setInterList_meets hp hmark hfilt hclear)
  intro ⟨n, A, B⟩ args
  simp only [Spec.withCost, setInterSpec, setInterListSpec, vset]
  sep_entail

theorem setInter_meetsO {w : ℕ} {p : Program} {f markP filtP clearP : ℕ}
    (hp : p.procs[f]? = some (setInter markP filtP clearP))
    (hmark : MeetsO w p markP (markVertsSpec w) fun x _ => x.2.1.length + 1)
    (hfilt : MeetsO w p filtP (filterByMarkSpec w) fun x _ => x.2.1.length + 1)
    (hclear : MeetsO w p clearP (clearVertsSpec w) fun x _ => x.1.length + 1) :
    MeetsO w p f (setInterSpec w) fun x _ => x.2.1.card + x.2.2.card + 1 := by
  obtain ⟨Km, hKm⟩ := hmark
  obtain ⟨Kf, hKf⟩ := hfilt
  obtain ⟨Kc, hKc⟩ := hclear
  exact MeetsO.of_meets (setInter_meets hp hKm hKf hKc) (by wram_dominated)

/-! ## Set union (`A ∪ B`) -/

/-- Set union `A ∪ B` on vertex lists: copy `A` to `out`, then write `B \ A` at `out + lenA`,
returning `(A ∪ B).card`. -/
wram_def setUnion (copyP diffP : ℕ) (a, lenA, b, lenB, mark, out) {
  x := copyP(a, out, lenA)
  k := diffP(b, lenB, a, lenA, mark, out + lenA)
  return lenA + k
}

def setUnionSpec (w : ℕ) : Spec (ℕ × Finset ℕ × Finset ℕ) where
  pre := fun (n, A, B) args => ⨆ (a : ℕ) (b : ℕ) (mark : ℕ) (out : ℕ),
    ⌜args = [a, A.card, b, B.card, mark, out] ∧
      A ⊆ Finset.range n ∧ B ⊆ Finset.range n ∧
      out + A.card + B.card < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      vset a A * vset b B *
      Assn.list mark (List.replicate n 0) * Assn.list out (List.replicate (A.card + B.card) 0)
  post := fun (n, A, B) args r => ⨆ (a : ℕ) (b : ℕ) (mark : ℕ) (out : ℕ),
    ⌜args = [a, A.card, b, B.card, mark, out] ∧ r = (A ∪ B).card⌝ *
      vset a A * vset b B *
      Assn.list mark (List.replicate n 0) *
      vset out (A ∪ B) *
      Assn.list (out + (A ∪ B).card) (List.replicate (A.card + B.card - (A ∪ B).card) 0)

theorem vset_union_append (out : ℕ) (A B : Finset ℕ) :
    vset out A * vset (out + A.card) (B \ A) ≤ vset out (A ∪ B) := by
  unfold vset
  rw [Assn.iSup_mul]
  refine Assn.iSup_le_iff'.2 fun vsA => ?_
  rw [Assn.mul_iSup]
  refine Assn.iSup_le_iff'.2 fun vsB => ?_
  rw [mul_assoc, mul_left_comm (Assn.list out vsA)]
  refine Assn.pure_mul_le.2 fun hA => ?_
  refine Assn.pure_mul_le.2 fun hB => ?_
  have hvl : IsVertList (A ∪ B) (vsA ++ vsB) := by
    refine ⟨?_, ?_⟩
    · rw [List.nodup_append]
      refine ⟨hA.1, hB.1, fun x hxA y hyB heq => ?_⟩
      subst heq
      exact (Finset.mem_sdiff.1 (hB.mem_iff.1 hyB)).2 (hA.mem_iff.1 hxA)
    · rw [List.toFinset_append, hA.2, hB.2, Finset.union_sdiff_self_eq_union]
  refine Assn.le_iSup_of (vsA ++ vsB) (Assn.le_pure_mul hvl ?_)
  rw [Assn.list_append, hA.length_eq]

private theorem card_union_eq_add_sdiff (A B : Finset ℕ) :
    (A ∪ B).card = A.card + (B \ A).card := by
  have hdisj : Disjoint A (B \ A) := disjoint_sdiff_self_right
  rw [← Finset.union_sdiff_self_eq_union, Finset.card_union_of_disjoint hdisj]

def setUnionListSpec (w : ℕ) : Spec ((ℕ × Finset ℕ × Finset ℕ) × List ℕ) where
  pre := fun ((n, A, B), vsA) args => ⨆ (a : ℕ) (b : ℕ) (mark : ℕ) (out : ℕ),
    ⌜args = [a, A.card, b, B.card, mark, out] ∧ IsVertList A vsA ∧
      A ⊆ Finset.range n ∧ B ⊆ Finset.range n ∧
      out + A.card + B.card < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list a vsA * vset b B *
      Assn.list mark (List.replicate n 0) * Assn.list out (List.replicate (A.card + B.card) 0)
  post := fun ((n, A, B), _) args r => (setUnionSpec w).post (n, A, B) args r

theorem setUnionList_meets {w : ℕ} {p : Program} {f copyP diffP Kcp Kd : ℕ}
    (hp : p.procs[f]? = some (setUnion copyP diffP))
    (hcopy : Meets w p copyP ((copySpec w).withCost fun x _ => Kcp * (x.1.length + 1)))
    (hdiff : Meets w p diffP ((setDiffSpec w).withCost fun x _ =>
      Kd * (x.2.1.card + x.2.2.card + 1))) :
    Meets w p f ((setUnionListSpec w).withCost fun x _ =>
      (Kcp + Kd) * (x.1.2.1.card + x.1.2.2.card + 1) + 40) := by
  sep_enter ⟨⟨n, A, B⟩, vsA⟩ with hvA hAn hBn hfit hw1
  have hlenA : vsA.length = A.card := hvA.length_eq
  have hcu : (A ∪ B).card = A.card + (B \ A).card := card_union_eq_add_sdiff A B
  sep_apply list_replicate_split out A.card B.card
  sep_step from (vsA, List.replicate A.card 0)
  · sep_apply list_le_vset (a := a) hvA
    sep_apply list_le_vset (a := out) hvA
    sep_step from (n, B, A)
    sep_apply vset_union_append out A B
    have hsdiff_le : (B \ A).card ≤ B.card := Finset.card_le_card Finset.sdiff_subset
    sep_run
    rw [hlenA]; push_cast; wr_nlinarith

theorem setUnion_meets {w : ℕ} {p : Program} {f copyP diffP Kcp Kd : ℕ}
    (hp : p.procs[f]? = some (setUnion copyP diffP))
    (hcopy : Meets w p copyP ((copySpec w).withCost fun x _ => Kcp * (x.1.length + 1)))
    (hdiff : Meets w p diffP ((setDiffSpec w).withCost fun x _ =>
      Kd * (x.2.1.card + x.2.2.card + 1))) :
    Meets w p f ((setUnionSpec w).withCost fun x _ =>
      (Kcp + Kd) * (x.2.1.card + x.2.2.card + 1) + 40) := by
  refine meets_of_exists_witness ?_ (fun _ _ _ _ => Assn.le_mul_gc _)
    (setUnionList_meets hp hcopy hdiff)
  intro ⟨n, A, B⟩ args
  simp only [Spec.withCost, setUnionSpec, setUnionListSpec, vset]
  sep_entail

theorem setUnion_meetsO {w : ℕ} {p : Program} {f copyP diffP : ℕ}
    (hp : p.procs[f]? = some (setUnion copyP diffP))
    (hcopy : MeetsO w p copyP (copySpec w) fun x _ => x.1.length + 1)
    (hdiff : MeetsO w p diffP (setDiffSpec w) fun x _ => x.2.1.card + x.2.2.card + 1) :
    MeetsO w p f (setUnionSpec w) fun x _ => x.2.1.card + x.2.2.card + 1 := by
  obtain ⟨Kcp, hKcp⟩ := hcopy
  obtain ⟨Kd, hKd⟩ := hdiff
  exact MeetsO.of_meets (setUnion_meets hp hKcp hKd) (by wram_dominated)

/-! ## Module -/

/-- Module containing the local-time vertex set procedures. Calls `"copy"` from `arrayMod`. -/
def setOpsMod : Module String := ⟨[
  ("markVerts", fun _ => markVerts),
  ("clearVerts", fun _ => clearVerts),
  ("filterByMark", fun _ => filterByMark),
  ("setDiff", fun idx => setDiff (idx "markVerts") (idx "filterByMark") (idx "clearVerts")),
  ("setInter", fun idx => setInter (idx "markVerts") (idx "filterByMark") (idx "clearVerts")),
  ("setUnion", fun idx => setUnion (idx "copy") (idx "setDiff"))
]⟩

/-- All procedures of `setOpsMod` meet their `O`-specifications in any program that places
`setOpsMod` and provides `copy`. -/
theorem setOpsMod_meetsO {w : ℕ} {p : Program} {idx : String → ℕ}
    (hp : setOpsMod.Placed p idx)
    (hcopy : MeetsO w p (idx "copy") (copySpec w) fun x _ => x.1.length + 1) :
    MeetsO w p (idx "markVerts") (markVertsSpec w) (fun x _ => x.2.1.length + 1) ∧
    MeetsO w p (idx "clearVerts") (clearVertsSpec w) (fun x _ => x.1.length + 1) ∧
    MeetsO w p (idx "filterByMark") (filterByMarkSpec w) (fun x _ => x.2.1.length + 1) ∧
    MeetsO w p (idx "setDiff") (setDiffSpec w) (fun x _ => x.2.1.card + x.2.2.card + 1) ∧
    MeetsO w p (idx "setInter") (setInterSpec w) (fun x _ => x.2.1.card + x.2.2.card + 1) ∧
    MeetsO w p (idx "setUnion") (setUnionSpec w) (fun x _ => x.2.1.card + x.2.2.card + 1) := by
  have hmark := markVerts_meetsO (w := w)
    (hp.get (n := "markVerts") (b := fun _ => markVerts) (by simp [setOpsMod]))
  have hclear := clearVerts_meetsO (w := w)
    (hp.get (n := "clearVerts") (b := fun _ => clearVerts) (by simp [setOpsMod]))
  have hfilt := filterByMark_meetsO (w := w)
    (hp.get (n := "filterByMark") (b := fun _ => filterByMark) (by simp [setOpsMod]))
  have hdiff := setDiff_meetsO
    (hp.get (n := "setDiff")
      (b := fun idx => setDiff (idx "markVerts") (idx "filterByMark") (idx "clearVerts"))
      (by simp [setOpsMod])) hmark hfilt hclear
  have hinter := setInter_meetsO
    (hp.get (n := "setInter")
      (b := fun idx => setInter (idx "markVerts") (idx "filterByMark") (idx "clearVerts"))
      (by simp [setOpsMod])) hmark hfilt hclear
  have hunion := setUnion_meetsO
    (hp.get (n := "setUnion")
      (b := fun idx => setUnion (idx "copy") (idx "setDiff"))
      (by simp [setOpsMod])) hcopy hdiff
  exact ⟨hmark, hclear, hfilt, hdiff, hinter, hunion⟩

end NegSSSP.PathCover
