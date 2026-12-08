module

public import WordRAM.Sep.Tactic
public import WordRAM.Sep.CostSpec
public import WordRAM.Syntax
public import WordRAM.Module
public import NegSSSP.Dijkstra.State
public import NegSSSP.PathCover.Prog.Layout
import Mathlib.Tactic.Linarith

/-!
# Local-time dynamic vertex set (`SparseSet`) for `PathCover`

This file implements a dynamic vertex set `A ⊆ {0, …, n - 1}` stored in a contiguous `3 * n`-word
block (`mark` at `ssBase`, `elems` at `ssBase + n`, `pos` at `ssBase + 2 * n`), together with
scalar size `|A|` and degree sum `deg_G(A)`:

* `mark` satisfies `ValidMarks n A mark` directly, so it can be passed without conversion to
  `dijGrowInterleave` and `dijGrowFinish`.
* `elems[0]` yields an arbitrary pivot `u ∈ A` in `O(1)` time (and the unique vertex when `|A| = 1`).
* `ssInsert` / `ssDelete`: `O(1)` insertion and branchless swap-with-last deletion updating
  `mark`, `elems`, `pos`, and `deg_G(A)`.
* `ssInsertList` / `ssDeleteList`: `O(|S| + 1)` batch insertion and deletion of a duplicate-free
  vertex list `S` (used to temporarily remove `BoutPrev`/`BinPrev` from `A` and restore them in
  place, and to build fresh frames for small recursive children).
* `ssClear`: `O(|A| + 1)` restoration of the `3 * n`-word block to all zeros.
* `ssInitAll`: `O(n + 1)` initialization of `A = Finset.range n` from a zeroed `3 * n`-word block.

All procedures are collected in `sparseSetMod : Module String` with `sparseSetMod_meetsO`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std NegSSSP.Graph NegSSSP.Dijkstra NegSSSP.Wram

namespace NegSSSP.PathCover

/-! ## Pure `SparseSet` representation and transition lemmas -/

/-- Bundled array contents of a sparse set in memory (single `⨆` binder). -/
structure SparseSetRaw where
  /-- Indicator array (`ValidMarks n A mark`). -/
  mark : List ℕ
  /-- Dense vertex list in `[0 .. A.card - 1]`, zero-padded to length `n`. -/
  elems : List ℕ
  /-- Position map: `pos[v] = i` when `elems[i] = v` (`i < A.card`), and `0` for `v ∉ A`. -/
  pos : List ℕ

/-- Invariant for a sparse set representing `A ⊆ Finset.range n`. -/
def IsSparseSet (n : ℕ) (A : Finset ℕ) (raw : SparseSetRaw) : Prop :=
  A ⊆ Finset.range n ∧
  ValidMarks n A raw.mark ∧
  raw.elems.length = n ∧
  raw.pos.length = n ∧
  (raw.elems.take A.card).Nodup ∧
  (raw.elems.take A.card).toFinset = A ∧
  (∀ i, A.card ≤ i → i < n → raw.elems.getD i 0 = 0) ∧
  (∀ i < A.card, raw.pos.getD (raw.elems.getD i 0) 0 = i) ∧
  (∀ v < n, v ∉ A → raw.pos.getD v 0 = 0)

/-- Concrete separation-logic assertion for a sparse set with witness `raw`. -/
def sparseSetAt (ssBase n : ℕ) (A : Finset ℕ) (raw : SparseSetRaw) : Assn :=
  ⌜IsSparseSet n A raw⌝ *
    Assn.list ssBase raw.mark *
    Assn.list (ssBase + n) raw.elems *
    Assn.list (ssBase + 2 * n) raw.pos

/-- Ownership of a sparse set representing `A` at `ssBase` (`3 * n` words). -/
def sparseSet (ssBase n : ℕ) (A : Finset ℕ) : Assn :=
  ⨆ raw : SparseSetRaw, sparseSetAt ssBase n A raw

instance instAffine_sparseSetAt (ssBase n : ℕ) (A : Finset ℕ) (raw : SparseSetRaw) :
    Affine (sparseSetAt ssBase n A raw) := by
  unfold sparseSetAt; infer_instance

instance instAffine_sparseSet (ssBase n : ℕ) (A : Finset ℕ) :
    Affine (sparseSet ssBase n A) := by
  unfold sparseSet; infer_instance

theorem sparseSetAt_le_sparseSet (ssBase n : ℕ) (A : Finset ℕ) (raw : SparseSetRaw) :
    sparseSetAt ssBase n A raw ≤ sparseSet ssBase n A :=
  Assn.le_iSup_of raw le_rfl

theorem lists_le_sparseSet {ssBase n : ℕ} {A : Finset ℕ} {raw : SparseSetRaw}
    (h : IsSparseSet n A raw) :
    Assn.list ssBase raw.mark * Assn.list (ssBase + n) raw.elems * Assn.list (ssBase + 2 * n) raw.pos ≤
      sparseSet ssBase n A := by
  refine le_trans ?_ (sparseSetAt_le_sparseSet ssBase n A raw)
  unfold sparseSetAt
  have heq : ⌜IsSparseSet n A raw⌝ * Assn.list ssBase raw.mark *
      Assn.list (ssBase + n) raw.elems * Assn.list (ssBase + 2 * n) raw.pos =
      ⌜IsSparseSet n A raw⌝ * (Assn.list ssBase raw.mark *
      Assn.list (ssBase + n) raw.elems * Assn.list (ssBase + 2 * n) raw.pos) := by ac_rfl
  rw [heq]
  exact Assn.le_pure_mul h le_rfl

theorem sparseSet_le_pure_subset (ssBase n : ℕ) (A : Finset ℕ) :
    sparseSet ssBase n A ≤ ⌜A ⊆ Finset.range n⌝ * sparseSet ssBase n A := by
  unfold sparseSet sparseSetAt
  refine Assn.iSup_le_iff'.2 fun raw => ?_
  have heq : ⌜IsSparseSet n A raw⌝ * Assn.list ssBase raw.mark *
      Assn.list (ssBase + n) raw.elems * Assn.list (ssBase + 2 * n) raw.pos =
      ⌜IsSparseSet n A raw⌝ * (Assn.list ssBase raw.mark *
      Assn.list (ssBase + n) raw.elems * Assn.list (ssBase + 2 * n) raw.pos) := by ac_rfl
  rw [heq]
  refine Assn.pure_mul_le.2 fun hraw => ?_
  exact Assn.le_pure_mul hraw.1 (Assn.le_iSup_of raw (by rw [heq]; exact Assn.le_pure_mul hraw le_rfl))

/-- An all-zero `3 * n`-word block represents the empty sparse set `∅`. -/
def emptySparseSetRaw (n : ℕ) : SparseSetRaw :=
  ⟨List.replicate n 0, List.replicate n 0, List.replicate n 0⟩

theorem isSparseSet_empty (n : ℕ) : IsSparseSet n ∅ (emptySparseSetRaw n) := by
  refine ⟨Finset.empty_subset _, ⟨by simp [emptySparseSetRaw], fun v hv => ?_⟩,
    by simp [emptySparseSetRaw], by simp [emptySparseSetRaw], by simp [emptySparseSetRaw],
    by simp [emptySparseSetRaw], fun i _ hi => ?_, fun i hi => by simp at hi, fun v hv _ => ?_⟩
  · simp [emptySparseSetRaw, List.getD_eq_getElem?_getD, hv]
  · simp [emptySparseSetRaw, List.getD_eq_getElem?_getD, hi]
  · simp [emptySparseSetRaw, List.getD_eq_getElem?_getD, hv]

theorem list_replicate_le_sparseSet_empty (ssBase n : ℕ) :
    Assn.list ssBase (List.replicate (3 * n) 0) ≤ sparseSet ssBase n ∅ := by
  have hsplit : 3 * n = n + (n + n) := by omega
  rw [hsplit, list_replicate_split, list_replicate_split]
  have haddr : ssBase + n + n = ssBase + 2 * n := by omega
  rw [haddr, ← mul_assoc]
  exact lists_le_sparseSet (isSparseSet_empty n)

theorem IsSparseSet.card_le {n : ℕ} {A : Finset ℕ} {raw : SparseSetRaw}
    (h : IsSparseSet n A raw) : A.card ≤ n := by
  have := Finset.card_le_card h.1
  rwa [Finset.card_range] at this

theorem IsSparseSet.elem_mem {n : ℕ} {A : Finset ℕ} {raw : SparseSetRaw}
    (h : IsSparseSet n A raw) {i : ℕ} (hi : i < A.card) :
    raw.elems.getD i 0 ∈ A := by
  have hle : A.card ≤ n := h.card_le
  have hel : raw.elems.length = n := h.2.2.1
  have htake : i < (raw.elems.take A.card).length := by simp [hel]; omega
  have hmem : (raw.elems.take A.card)[i]'htake ∈ (raw.elems.take A.card).toFinset :=
    List.mem_toFinset.2 (List.getElem_mem htake)
  rw [h.2.2.2.2.2.1] at hmem
  rw [List.getD_eq_getElem _ _ (by omega : i < raw.elems.length)]
  simpa [List.getElem_take] using hmem

theorem IsSparseSet.elem_lt {n : ℕ} {A : Finset ℕ} {raw : SparseSetRaw}
    (h : IsSparseSet n A raw) {i : ℕ} (hi : i < A.card) :
    raw.elems.getD i 0 < n :=
  Finset.mem_range.1 (h.1 (h.elem_mem hi))

theorem IsSparseSet.head_mem {n : ℕ} {A : Finset ℕ} {raw : SparseSetRaw}
    (h : IsSparseSet n A raw) (hne : 0 < A.card) :
    raw.elems.getD 0 0 ∈ A ∧ raw.elems.getD 0 0 < n :=
  ⟨h.elem_mem hne, h.elem_lt hne⟩

theorem IsSparseSet.singleton_eq {n : ℕ} {A : Finset ℕ} {raw : SparseSetRaw}
    (h : IsSparseSet n A raw) (h1 : A.card = 1) :
    A = {raw.elems.getD 0 0} := by
  have hmem : raw.elems.getD 0 0 ∈ A := h.elem_mem (by omega)
  exact (Finset.eq_singleton_iff_unique_mem.2 ⟨hmem, fun x hx => by
    obtain ⟨y, hy⟩ := Finset.card_eq_one.1 h1
    rw [hy, Finset.mem_singleton] at hmem hx
    rw [hx, hmem]⟩)

theorem IsSparseSet.pos_lt {n : ℕ} {A : Finset ℕ} {raw : SparseSetRaw}
    (h : IsSparseSet n A raw) {v : ℕ} (hv : v ∈ A) :
    raw.pos.getD v 0 < A.card ∧ raw.elems.getD (raw.pos.getD v 0) 0 = v := by
  have hmem : v ∈ raw.elems.take A.card := by
    rw [← List.mem_toFinset, h.2.2.2.2.2.1]; exact hv
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmem
  have hilt : i < A.card := by
    have : (raw.elems.take A.card).length ≤ A.card := List.length_take_le _ _
    omega
  have hel : raw.elems.length = n := h.2.2.1
  have hi_len : i < raw.elems.length := by have := h.card_le; omega
  have heq : raw.elems.getD i 0 = v := by
    rw [List.getD_eq_getElem _ _ hi_len]
    simpa [List.getElem_take] using hget
  have hpos : raw.pos.getD v 0 = i := by
    rw [← heq]; exact h.2.2.2.2.2.2.2.1 i hilt
  exact ⟨hpos ▸ hilt, hpos ▸ heq⟩

theorem IsSparseSet.elems_inj {n : ℕ} {A : Finset ℕ} {raw : SparseSetRaw}
    (h : IsSparseSet n A raw) {i j : ℕ} (hi : i < A.card) (hj : j < A.card)
    (heq : raw.elems.getD i 0 = raw.elems.getD j 0) : i = j := by
  have h1 := h.2.2.2.2.2.2.2.1 i hi
  have h2 := h.2.2.2.2.2.2.2.1 j hj
  rw [heq] at h1
  omega

private theorem getD_set_eq {l : List ℕ} {k v j : ℕ} (hk : k < l.length) (hj : j < l.length) :
    (l.set k v).getD j 0 = if j = k then v else l.getD j 0 := by
  rw [List.getD_eq_getElem _ _ (by simp [hj])]
  by_cases hjk : j = k
  · subst hjk; simp [List.getElem_set_self]
  · simp only [hjk, ↓reduceIte]
    rw [List.getElem_set_ne (Ne.symm hjk), List.getD_eq_getElem _ _ hj]

/-- Pure transition lemma for `ssInsert`: inserting `v ∉ A` (`v < n`). -/
theorem IsSparseSet.insertVert {n : ℕ} {A : Finset ℕ} {raw : SparseSetRaw}
    (h : IsSparseSet n A raw) {v : ℕ} (hv_lt : v < n) (hv_not : v ∉ A) :
    IsSparseSet n (insert v A)
      ⟨raw.mark.set v 1, raw.elems.set A.card v, raw.pos.set v A.card⟩ := by
  have hcard_lt : A.card < n := by
    have hss : A ⊂ Finset.range n := Finset.ssubset_iff_subset_ne.2 ⟨h.1, fun heq =>
      hv_not (heq ▸ Finset.mem_range.2 hv_lt)⟩
    have := Finset.card_lt_card hss
    rwa [Finset.card_range] at this
  have hcard_ins : (insert v A).card = A.card + 1 := Finset.card_insert_of_notMem hv_not
  have hmark_len : raw.mark.length = n := h.2.1.1
  have helems_len : raw.elems.length = n := h.2.2.1
  have hpos_len : raw.pos.length = n := h.2.2.2.1
  have htake_eq : (raw.elems.set A.card v).take (A.card + 1) = raw.elems.take A.card ++ [v] := by
    refine List.ext_getElem (by simp [helems_len]; omega) fun j hj1 hj2 => ?_
    simp only [List.length_take, List.length_set, helems_len] at hj1
    have hj_lt : j < A.card + 1 := by omega
    rw [List.getElem_take]
    by_cases hja : j = A.card
    · subst hja
      rw [List.getElem_set_self, List.getElem_append_right (by simp [helems_len, le_of_lt hcard_lt])]
      simp [helems_len, le_of_lt hcard_lt]
    · have hjc : j < A.card := by omega
      rw [List.getElem_set_ne (Ne.symm hja),
        List.getElem_append_left (by simp [helems_len]; omega), List.getElem_take]
  refine ⟨Finset.insert_subset (Finset.mem_range.2 hv_lt) h.1,
    ⟨by simp [hmark_len], fun x hx => ?_⟩,
    by simp [helems_len], by simp [hpos_len], ?_, ?_, ?_, ?_, ?_⟩
  · rw [getD_set_eq (by omega) (by omega)]
    by_cases hxv : x = v
    · subst hxv; simp
    · simp only [hxv, ↓reduceIte, Finset.mem_insert, false_or]
      exact h.2.1.2 x hx
  · rw [hcard_ins, htake_eq, List.nodup_append]
    refine ⟨h.2.2.2.2.1, List.nodup_singleton v, fun a ha b hb => ?_⟩
    simp only [List.mem_singleton] at hb; subst hb
    intro heq; subst heq
    exact hv_not (h.2.2.2.2.2.1 ▸ List.mem_toFinset.2 ha)
  · rw [hcard_ins, htake_eq, List.toFinset_append, h.2.2.2.2.2.1, List.toFinset_cons,
      List.toFinset_nil, Finset.union_comm, Finset.insert_eq, Finset.union_empty, Finset.singleton_union]
  · intro i hi hi_n
    rw [hcard_ins] at hi
    rw [getD_set_eq (by omega) (by omega)]
    have hne : i ≠ A.card := by omega
    simp only [hne, ↓reduceIte]
    exact h.2.2.2.2.2.2.1 i (by omega) hi_n
  · intro i hi
    rw [hcard_ins] at hi
    dsimp only
    have hel_eq : (raw.elems.set A.card v).getD i 0 = if i = A.card then v else raw.elems.getD i 0 :=
      getD_set_eq (by omega) (by omega)
    rw [hel_eq]
    by_cases hia : i = A.card
    · subst hia
      simp only [↓reduceIte]
      rw [getD_set_eq (by omega) (by omega)]; simp
    · have hic : i < A.card := by omega
      simp only [hia, ↓reduceIte]
      have hel_lt : raw.elems.getD i 0 < n := h.elem_lt hic
      have hel_ne : raw.elems.getD i 0 ≠ v := fun heq => hv_not (heq ▸ h.elem_mem hic)
      rw [getD_set_eq (by omega) (by omega)]
      simp only [hel_ne, ↓reduceIte]
      exact h.2.2.2.2.2.2.2.1 i hic
  · intro x hx hx_not
    have hne : x ≠ v := fun heq => hx_not (heq ▸ Finset.mem_insert_self v A)
    have hnotA : x ∉ A := fun hmem => hx_not (Finset.mem_insert_of_mem hmem)
    rw [getD_set_eq (by omega) (by omega)]
    simp only [hne, ↓reduceIte]
    exact h.2.2.2.2.2.2.2.2 x hx hnotA

/-- Pure transition lemma for `ssDelete`: branchless swap-with-last deletion of `v ∈ A`. -/
theorem IsSparseSet.erase {n : ℕ} {A : Finset ℕ} {raw : SparseSetRaw}
    (h : IsSparseSet n A raw) {v : ℕ} (hv : v ∈ A) :
    let p := raw.pos.getD v 0
    let last := raw.elems.getD (A.card - 1) 0
    IsSparseSet n (A.erase v)
      ⟨raw.mark.set v 0,
       (raw.elems.set p last).set (A.card - 1) 0,
       (raw.pos.set last p).set v 0⟩ := by
  intro p last
  have hv_lt : v < n := Finset.mem_range.1 (h.1 hv)
  have hcard_pos : 0 < A.card := Finset.card_pos.2 ⟨v, hv⟩
  have hcard_le : A.card ≤ n := h.card_le
  have hcard_er : (A.erase v).card = A.card - 1 := Finset.card_erase_of_mem hv
  have ⟨hp_lt, hp_eq⟩ := h.pos_lt hv
  have hlast_mem : last ∈ A := h.elem_mem (by omega)
  have hlast_lt : last < n := h.elem_lt (by omega)
  have hmark_len : raw.mark.length = n := h.2.1.1
  have helems_len : raw.elems.length = n := h.2.2.1
  have hpos_len : raw.pos.length = n := h.2.2.2.1
  set elems' := (raw.elems.set p last).set (A.card - 1) 0
  set pos' := (raw.pos.set last p).set v 0
  have hel'_len : elems'.length = n := by simp [elems', helems_len]
  have hpos'_len : pos'.length = n := by simp [pos', hpos_len]
  have hel'_get : ∀ i < n, elems'.getD i 0 =
      if i = A.card - 1 then 0 else if i = p then last else raw.elems.getD i 0 := by
    intro i hi
    dsimp only [elems']
    rw [getD_set_eq (by simp [helems_len]; omega) (by simp [helems_len]; omega)]
    by_cases h1 : i = A.card - 1
    · simp [h1]
    · simp only [h1, ↓reduceIte]
      exact getD_set_eq (by omega) (by omega)
  have hpos'_get : ∀ x < n, pos'.getD x 0 =
      if x = v then 0 else if x = last then p else raw.pos.getD x 0 := by
    intro x hx
    dsimp only [pos']
    rw [getD_set_eq (by simp [hpos_len]; omega) (by simp [hpos_len]; omega)]
    by_cases h1 : x = v
    · simp [h1]
    · simp only [h1, ↓reduceIte]
      exact getD_set_eq (by omega) (by omega)
  -- Key properties for `i < A.card - 1`
  have hel'_lt_mem : ∀ i < A.card - 1, elems'.getD i 0 ∈ A.erase v := by
    intro i hi
    rw [hel'_get i (by omega)]
    have hne1 : i ≠ A.card - 1 := by omega
    simp only [hne1, ↓reduceIte]
    by_cases hip : i = p
    · simp only [hip, ↓reduceIte]
      have hlv : last ≠ v := by
        intro heq
        have hpos_last := h.2.2.2.2.2.2.2.1 (A.card - 1) (by omega)
        change raw.pos.getD last 0 = A.card - 1 at hpos_last
        rw [heq] at hpos_last
        omega
      exact Finset.mem_erase.2 ⟨hlv, hlast_mem⟩
    · simp only [hip, ↓reduceIte]
      have hne_v : raw.elems.getD i 0 ≠ v := fun heq => hip (h.elems_inj (by omega) hp_lt (heq.trans hp_eq.symm))
      exact Finset.mem_erase.2 ⟨hne_v, h.elem_mem (by omega)⟩
  have hpos'_inv : ∀ i < A.card - 1, pos'.getD (elems'.getD i 0) 0 = i := by
    intro i hi
    have hmem := hel'_lt_mem i hi
    have hne_v : elems'.getD i 0 ≠ v := (Finset.mem_erase.1 hmem).1
    have hlt_n : elems'.getD i 0 < n := Finset.mem_range.1 (h.1 (Finset.mem_erase.1 hmem).2)
    rw [hpos'_get _ hlt_n]
    simp only [hne_v, ↓reduceIte]
    rw [hel'_get i (by omega)]
    have hne1 : i ≠ A.card - 1 := by omega
    simp only [hne1, ↓reduceIte]
    by_cases hip : i = p
    · simp only [hip, ↓reduceIte]
    · simp only [hip, ↓reduceIte]
      have hne_last : raw.elems.getD i 0 ≠ last := fun heq => by
        have := h.elems_inj (by omega) (by omega : A.card - 1 < A.card) heq
        omega
      simp only [hne_last, ↓reduceIte]
      exact h.2.2.2.2.2.2.2.1 i (by omega)
  -- Nodup of `elems'.take (A.card - 1)` directly from `hpos'_inv`
  have hnd' : (elems'.take (A.card - 1)).Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro a b hab
    have ha : a.1 < A.card - 1 := by have := a.2; simp [hel'_len] at this; omega
    have hb : b.1 < A.card - 1 := by have := b.2; simp [hel'_len] at this; omega
    simp only [List.getElem_take] at hab
    have ha' : elems'.getD a.1 0 = elems'[a.1]'(by omega) := List.getD_eq_getElem _ _ (by omega)
    have hb' : elems'.getD b.1 0 = elems'[b.1]'(by omega) := List.getD_eq_getElem _ _ (by omega)
    have heq : elems'.getD a.1 0 = elems'.getD b.1 0 := by rw [ha', hb', hab]
    have h1 := hpos'_inv a.1 ha
    have h2 := hpos'_inv b.1 hb
    rw [heq] at h1
    exact Fin.ext (by omega)
  -- Exact toFinset via subset + card equality
  have hsub' : (elems'.take (A.card - 1)).toFinset ⊆ A.erase v := by
    intro x hx
    rw [List.mem_toFinset] at hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have hi_lt : i < A.card - 1 := by simp [hel'_len] at hi; omega
    have hget : (elems'.take (A.card - 1))[i]'hi = elems'.getD i 0 := by
      rw [List.getElem_take, List.getD_eq_getElem _ _ (by omega)]
    rw [hget]
    exact hel'_lt_mem i hi_lt
  have htoFinset' : (elems'.take (A.card - 1)).toFinset = A.erase v := by
    apply Finset.eq_of_subset_of_card_le hsub'
    rw [List.toFinset_card_of_nodup hnd', List.length_take, hel'_len,
      Nat.min_eq_left (by omega), hcard_er]
  refine ⟨Finset.Subset.trans (Finset.erase_subset v A) h.1,
    ⟨by simp [hmark_len], fun x hx => ?_⟩,
    hel'_len, hpos'_len, hcard_er ▸ hnd', hcard_er ▸ htoFinset', ?_, ?_, ?_⟩
  · rw [getD_set_eq (by omega) (by omega)]
    by_cases hxv : x = v
    · subst hxv; simp
    · have hiff : (x ∈ A.erase v) ↔ (x ∈ A) := by simp [Finset.mem_erase, hxv]
      simp only [hxv, ↓reduceIte, hiff]
      exact h.2.1.2 x hx
  · intro i hi hi_n
    rw [hcard_er] at hi
    rw [hel'_get i hi_n]
    split_ifs with h1 h2
    · rfl
    · omega
    · exact h.2.2.2.2.2.2.1 i (by omega) hi_n
  · intro i hi
    rw [hcard_er] at hi
    exact hpos'_inv i hi
  · intro x hx hx_not
    rw [hpos'_get x hx]
    by_cases hxv : x = v
    · simp [hxv]
    · simp only [hxv, ↓reduceIte]
      have hx_notA : x ∉ A := fun hmem => hx_not (Finset.mem_erase.2 ⟨hxv, hmem⟩)
      have hne_last : x ≠ last := fun heq => hx_notA (heq ▸ hlast_mem)
      simp only [hne_last, ↓reduceIte]
      exact h.2.2.2.2.2.2.2.2 x hx hx_notA

/-! ## Graph degree from `oG` and `oRev` offsets -/

theorem deg_from_offsets {G Grev : Graph} (_hv : G.IsValid) (hrev : SameGraph Grev G.reverse)
    {v : ℕ} (hvn : v < G.n) :
    ((offsets G.n (outAdj G)).getD (v + 1) 0 - (offsets G.n (outAdj G)).getD v 0) +
      ((offsets G.n (outAdj Grev)).getD (v + 1) 0 - (offsets G.n (outAdj Grev)).getD v 0) =
      G.deg v := by
  have h1 : (offsets G.n (outAdj G)).getD (v + 1) 0 - (offsets G.n (outAdj G)).getD v 0 =
      G.outDeg v := by
    rw [offsets_getD _ (by omega), offsets_getD _ (by omega), start_succ, length_outAdj]; omega
  have hn_rev : Grev.n = G.n := hrev.1
  have h2 : (offsets G.n (outAdj Grev)).getD (v + 1) 0 - (offsets G.n (outAdj Grev)).getD v 0 =
      G.inDeg v := by
    rw [offsets_getD _ (by omega), offsets_getD _ (by omega), start_succ, length_outAdj]
    have hd : Grev.outDeg v = G.reverse.outDeg v := hrev.outDeg v
    rw [Graph.outDeg_reverse] at hd
    omega
  rw [h1, h2]; rfl

theorem offsets_getD_le_m {G : Graph} (hv : G.IsValid) {i : ℕ} (hi : i ≤ G.n) :
    (offsets G.n (outAdj G)).getD i 0 ≤ G.m := by
  rw [offsets_getD _ hi]
  calc start (outAdj G) i ≤ start (outAdj G) G.n := start_mono _ hi
    _ = G.m := start_outAdj_n hv.1

/-! ## `ssInsert` and `ssDelete` (`O(1)`) -/

/-- Insert `v ∉ A` into the sparse set at `ssBase`, returning `deg + G.deg v`. -/
wram_def ssInsert (oG, oRev, ssBase, n, len, deg, v) {
  mem[ssBase + v] := 1
  mem[ssBase + n + len] := v
  mem[ssBase + n + n + v] := len
  d1 := mem[oG + v + 1] - mem[oG + v]
  d2 := mem[oRev + v + 1] - mem[oRev + v]
  return deg + d1 + d2
}

def ssInsertSpec (w : ℕ) : Spec (Graph × Graph × Finset ℕ × ℕ) where
  pre := fun (G, Grev, A, v) args => ⨆ (oG : ℕ) (oRev : ℕ) (ssBase : ℕ),
    ⌜args = [oG, oRev, ssBase, G.n, A.card, G.degSum A, v] ∧
      G.IsValid ∧ SameGraph Grev G.reverse ∧
      v < G.n ∧ v ∉ A ∧
      ssBase + 3 * G.n < 2 ^ w ∧ 2 * G.m + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list oG (offsets G.n (outAdj G)) *
      Assn.list oRev (offsets G.n (outAdj Grev)) *
      sparseSet ssBase G.n A
  post := fun (G, Grev, A, v) args r => ⨆ (oG : ℕ) (oRev : ℕ) (ssBase : ℕ),
    ⌜args = [oG, oRev, ssBase, G.n, A.card, G.degSum A, v] ∧
      r = G.degSum (insert v A)⌝ *
      Assn.list oG (offsets G.n (outAdj G)) *
      Assn.list oRev (offsets G.n (outAdj Grev)) *
      sparseSet ssBase G.n (insert v A)

attribute [local irreducible] offsets outAdj in
theorem ssInsert_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some ssInsert) :
    Meets w p f ((ssInsertSpec w).withCost fun _ _ => 110) := by
  sep_enter ⟨G, Grev, A, v⟩ with hv hrev hv_lt hv_not hss h2m hw1
  unfold sparseSet sparseSetAt
  sep_norm
  have hraw : IsSparseSet G.n A raw := h
  have hcard_lt : A.card < G.n := by
    have hss' : A ⊂ Finset.range G.n := Finset.ssubset_iff_subset_ne.2 ⟨hraw.1, fun heq =>
      hv_not (heq ▸ Finset.mem_range.2 hv_lt)⟩
    have := Finset.card_lt_card hss'
    rwa [Finset.card_range] at this
  have hml : raw.mark.length = G.n := hraw.2.1.1
  have hel : raw.elems.length = G.n := hraw.2.2.1
  have hpl : raw.pos.length = G.n := hraw.2.2.2.1
  have hlenO : (offsets G.n (outAdj G)).length = G.n + 1 := length_offsets _ _
  have hlenR : (offsets G.n (outAdj Grev)).length = G.n + 1 := length_offsets _ _
  have hdeg_eq := deg_from_offsets hv hrev hv_lt
  have hdeg_ins : G.degSum (insert v A) = G.degSum A + G.deg v := by
    unfold Graph.degSum; rw [Finset.sum_insert hv_not]; omega
  have hdeg_le : G.degSum (insert v A) ≤ 2 * G.m :=
    hv.degSum_le_two_mul_m (Finset.insert_subset (Finset.mem_range.2 hv_lt) hraw.1)
  have ho_le : (offsets G.n (outAdj G)).getD v 0 ≤ (offsets G.n (outAdj G)).getD (v + 1) 0 := by
    rw [offsets_getD _ (by omega), offsets_getD _ (by omega)]
    exact start_mono _ (by omega)
  have hr_le : (offsets G.n (outAdj Grev)).getD v 0 ≤ (offsets G.n (outAdj Grev)).getD (v + 1) 0 := by
    rw [offsets_getD _ (by omega), offsets_getD _ (by omega)]
    exact start_mono _ (by omega)
  have hdeg_sum_lt : G.degSum A + ((offsets G.n (outAdj G)).getD (v + 1) 0 - (offsets G.n (outAdj G)).getD v 0) +
      ((offsets G.n (outAdj Grev)).getD (v + 1) 0 - (offsets G.n (outAdj Grev)).getD v 0) < 2 ^ w := by
    wr_omega
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  have hd1_eq : d1 = (offsets G.n (outAdj G)).getD (v + 1) 0 - (offsets G.n (outAdj G)).getD v 0 := by
    rw [hd1, List.getD_eq_getElem _ 0 (by omega), List.getD_eq_getElem _ 0 (by omega)]
  have hd2_eq : d2 = (offsets G.n (outAdj Grev)).getD (v + 1) 0 - (offsets G.n (outAdj Grev)).getD v 0 := by
    rw [hd2, List.getD_eq_getElem _ 0 (by omega), List.getD_eq_getElem _ 0 (by omega)]
  have hst : Assn.list ssBase (raw.mark.set v 1) *
      Assn.list (ssBase + G.n) (raw.elems.set A.card v) *
      Assn.list (ssBase + 2 * G.n) (raw.pos.set v A.card) ≤
      sparseSet ssBase G.n (insert v A) :=
    lists_le_sparseSet (hraw.insertVert hv_lt hv_not)
  sep_apply hst
  sep_run

theorem ssInsert_meetsO {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some ssInsert) :
    MeetsO w p f (ssInsertSpec w) fun _ _ => 1 :=
  MeetsO.of_meets (ssInsert_meets hp) (by wram_dominated)

/-- Branchless swap-with-last deletion of `v ∈ A` from the sparse set at `ssBase`,
returning `deg - G.deg v`. -/
wram_def ssDelete (oG, oRev, ssBase, n, len, deg, v) {
  p := mem[ssBase + n + n + v]
  lm1 := len - 1
  last := mem[ssBase + n + lm1]
  mem[ssBase + n + p] := last
  mem[ssBase + n + n + last] := p
  mem[ssBase + n + lm1] := 0
  mem[ssBase + n + n + v] := 0
  mem[ssBase + v] := 0
  d1 := mem[oG + v + 1] - mem[oG + v]
  d2 := mem[oRev + v + 1] - mem[oRev + v]
  return deg - d1 - d2
}

def ssDeleteSpec (w : ℕ) : Spec (Graph × Graph × Finset ℕ × ℕ) where
  pre := fun (G, Grev, A, v) args => ⨆ (oG : ℕ) (oRev : ℕ) (ssBase : ℕ),
    ⌜args = [oG, oRev, ssBase, G.n, A.card, G.degSum A, v] ∧
      G.IsValid ∧ SameGraph Grev G.reverse ∧
      v ∈ A ∧
      ssBase + 3 * G.n < 2 ^ w ∧ 2 * G.m + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list oG (offsets G.n (outAdj G)) *
      Assn.list oRev (offsets G.n (outAdj Grev)) *
      sparseSet ssBase G.n A
  post := fun (G, Grev, A, v) args r => ⨆ (oG : ℕ) (oRev : ℕ) (ssBase : ℕ),
    ⌜args = [oG, oRev, ssBase, G.n, A.card, G.degSum A, v] ∧
      r = G.degSum (A.erase v)⌝ *
      Assn.list oG (offsets G.n (outAdj G)) *
      Assn.list oRev (offsets G.n (outAdj Grev)) *
      sparseSet ssBase G.n (A.erase v)

attribute [local irreducible] offsets outAdj in
theorem ssDelete_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some ssDelete) :
    Meets w p f ((ssDeleteSpec w).withCost fun _ _ => 170) := by
  sep_enter ⟨G, Grev, A, v⟩ with hv hrev hv_mem hss h2m hw1
  unfold sparseSet sparseSetAt
  sep_norm
  have hraw : IsSparseSet G.n A raw := h
  have hv_lt : v < G.n := Finset.mem_range.1 (hraw.1 hv_mem)
  have hcard_pos : 0 < A.card := Finset.card_pos.2 ⟨v, hv_mem⟩
  have hcard_le : A.card ≤ G.n := hraw.card_le
  have hml : raw.mark.length = G.n := hraw.2.1.1
  have hel : raw.elems.length = G.n := hraw.2.2.1
  have hpl : raw.pos.length = G.n := hraw.2.2.2.1
  obtain ⟨hp_lt, _⟩ := hraw.pos_lt hv_mem
  have hlast_lt : raw.elems.getD (A.card - 1) 0 < G.n := hraw.elem_lt (by omega)
  have hlenO : (offsets G.n (outAdj G)).length = G.n + 1 := length_offsets _ _
  have hlenR : (offsets G.n (outAdj Grev)).length = G.n + 1 := length_offsets _ _
  have hdeg_eq := deg_from_offsets hv hrev hv_lt
  have hdeg_er : G.degSum (A.erase v) + G.deg v = G.degSum A := by
    unfold Graph.degSum
    have := Finset.add_sum_erase A G.deg hv_mem
    omega
  have ho_le : (offsets G.n (outAdj G)).getD v 0 ≤ (offsets G.n (outAdj G)).getD (v + 1) 0 := by
    rw [offsets_getD _ (by omega), offsets_getD _ (by omega)]
    exact start_mono _ (by omega)
  have hr_le : (offsets G.n (outAdj Grev)).getD v 0 ≤ (offsets G.n (outAdj Grev)).getD (v + 1) 0 := by
    rw [offsets_getD _ (by omega), offsets_getD _ (by omega)]
    exact start_mono _ (by omega)
  sep_step; sep_step; sep_step
  have hp1_eq : p_1 = raw.pos.getD v 0 := by
    rw [hp_1, ← List.getD_eq_getElem _ 0 (by omega)]
    congr 1; omega
  have hlast_eq : last = raw.elems.getD (A.card - 1) 0 := by
    rw [hlast, ← List.getD_eq_getElem _ 0 (by omega), hlm1]
  have hp1_lt : p_1 < raw.elems.length := by rw [hp1_eq]; omega
  have hlast_lt : last < raw.pos.length := by rw [hlast_eq]; omega
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  have hraw_er := hraw.erase hv_mem
  dsimp only at hraw_er
  have hst : Assn.list ssBase (raw.mark.set v 0) *
      Assn.list (ssBase + G.n) ((raw.elems.set p_1 last).set lm1 0) *
      Assn.list (ssBase + 2 * G.n)
        ((raw.pos.set (ssBase + G.n + G.n + last - (ssBase + 2 * G.n)) p_1).set
          (ssBase + G.n + G.n + v - (ssBase + 2 * G.n)) 0) ≤
      sparseSet ssBase G.n (A.erase v) := by
    rw [show ssBase + G.n + G.n + last - (ssBase + 2 * G.n) = last by omega,
      show ssBase + G.n + G.n + v - (ssBase + 2 * G.n) = v by omega,
      hp1_eq, hlast_eq, hlm1]
    exact lists_le_sparseSet hraw_er
  sep_apply hst
  have hd1_eq : d1 = (offsets G.n (outAdj G)).getD (v + 1) 0 - (offsets G.n (outAdj G)).getD v 0 := by
    rw [hd1, List.getD_eq_getElem _ 0 (by omega), List.getD_eq_getElem _ 0 (by omega)]
  have hd2_eq : d2 = (offsets G.n (outAdj Grev)).getD (v + 1) 0 - (offsets G.n (outAdj Grev)).getD v 0 := by
    rw [hd2, List.getD_eq_getElem _ 0 (by omega), List.getD_eq_getElem _ 0 (by omega)]
  sep_run

theorem ssDelete_meetsO {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some ssDelete) :
    MeetsO w p f (ssDeleteSpec w) fun _ _ => 1 :=
  MeetsO.of_meets (ssDelete_meets hp) (by wram_dominated)

/-! ## Batch insertion (`ssInsertList`) and deletion (`ssDeleteList`) -/

/-- Insert every vertex of a duplicate-free list `xs` (disjoint from `A`) into the sparse set at
`ssBase`, returning `G.degSum (A ∪ xs.toFinset)`. -/
wram_def ssInsertList (insP : ℕ) (oG, oRev, ssBase, n, len, deg, xs, sLen) {
  curLen := len
  curDeg := deg
  for k in 0 .. sLen {
    v := mem[xs + k]
    curDeg := insP(oG, oRev, ssBase, n, curLen, curDeg, v)
    curLen := curLen + 1
  }
  return curDeg
}

def ssInsertListSpec (w : ℕ) : Spec (Graph × Graph × Finset ℕ × List ℕ) where
  pre := fun (G, Grev, A, vs) args => ⨆ (oG : ℕ) (oRev : ℕ) (ssBase : ℕ) (xs : ℕ),
    ⌜args = [oG, oRev, ssBase, G.n, A.card, G.degSum A, xs, vs.length] ∧
      G.IsValid ∧ SameGraph Grev G.reverse ∧
      vs.Nodup ∧ (∀ v ∈ vs, v < G.n) ∧ Disjoint A vs.toFinset ∧
      ssBase + 3 * G.n < 2 ^ w ∧ 2 * G.m + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list oG (offsets G.n (outAdj G)) *
      Assn.list oRev (offsets G.n (outAdj Grev)) *
      sparseSet ssBase G.n A *
      Assn.list xs vs
  post := fun (G, Grev, A, vs) args r => ⨆ (oG : ℕ) (oRev : ℕ) (ssBase : ℕ) (xs : ℕ),
    ⌜args = [oG, oRev, ssBase, G.n, A.card, G.degSum A, xs, vs.length] ∧
      r = G.degSum (A ∪ vs.toFinset)⌝ *
      Assn.list oG (offsets G.n (outAdj G)) *
      Assn.list oRev (offsets G.n (outAdj Grev)) *
      sparseSet ssBase G.n (A ∪ vs.toFinset) *
      Assn.list xs vs

private theorem take_succ_not_mem {vs : List ℕ} (hnd : vs.Nodup) {k : ℕ} (hk : k < vs.length) :
    vs[k] ∉ vs.take k := by
  intro hmem
  obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hmem
  have hj_lt : j < k := by simp at hj; omega
  rw [List.getElem_take] at hget
  have hinj := (List.nodup_iff_injective_getElem.1 hnd)
    (a₁ := ⟨j, by omega⟩) (a₂ := ⟨k, hk⟩) hget
  have : j = k := Fin.mk.inj hinj
  omega

attribute [local irreducible] offsets outAdj in
theorem ssInsertList_meets {w : ℕ} {p : Program} {f insP Kins : ℕ}
    (hp : p.procs[f]? = some (ssInsertList insP))
    (hins : Meets w p insP ((ssInsertSpec w).withCost fun _ _ => Kins)) :
    Meets w p f ((ssInsertListSpec w).withCost fun x _ => (Kins + 40) * x.2.2.2.length + 30) := by
  sep_enter ⟨G, Grev, A, vs⟩ with hv hrev hnd hlt hdisj hss h2m hw1
  sep_apply sparseSet_le_pure_subset ssBase G.n A
  have hAsub : A ⊆ Finset.range G.n := h
  sep_step
  sep_step
  sep_for (fun k (v : ℕ) =>
    ⟨[oG, oRev, ssBase, G.n, A.card, G.degSum A, xs, vs.length,
      (A ∪ (vs.take k).toFinset).card, G.degSum (A ∪ (vs.take k).toFinset), k, v],
     k ≤ vs.length,
     (Kins + 30) * (vs.length - k) + 5,
     [Assn.list oG (offsets G.n (outAdj G)),
      Assn.list oRev (offsets G.n (outAdj Grev)),
      sparseSet ssBase G.n (A ∪ (vs.take k).toFinset),
      Assn.list xs vs]⟩) with v
  · have hvk_lt : vs[k] < G.n := hlt vs[k] (List.getElem_mem hhi)
    have hvk_not_A : vs[k] ∉ A :=
      Finset.disjoint_right.1 hdisj (List.mem_toFinset.2 (List.getElem_mem hhi))
    have hvk_not_tk : vs[k] ∉ (vs.take k).toFinset := by
      rw [List.mem_toFinset]; exact take_succ_not_mem hnd hhi
    have hvk_not : vs[k] ∉ A ∪ (vs.take k).toFinset := by
      simp [hvk_not_A, hvk_not_tk]
    have hins_eq : insert vs[k] (A ∪ (vs.take k).toFinset) = A ∪ (vs.take (k + 1)).toFinset := by
      rw [List.take_add_one, List.getElem?_eq_getElem hhi, Option.toList_some,
        List.toFinset_append, List.toFinset_cons, List.toFinset_nil]
      ext x; simp [or_comm]
    have hcard_step : (A ∪ (vs.take (k + 1)).toFinset).card = (A ∪ (vs.take k).toFinset).card + 1 := by
      rw [← hins_eq, Finset.card_insert_of_notMem hvk_not]
    have hcard_le_n : (A ∪ (vs.take (k + 1)).toFinset).card ≤ G.n := by
      have hsub : A ∪ (vs.take (k + 1)).toFinset ⊆ Finset.range G.n := by
        intro x hx
        rcases Finset.mem_union.1 hx with hA | htk
        · exact hAsub hA
        · exact Finset.mem_range.2 (hlt x (List.mem_of_mem_take (List.mem_toFinset.1 htk)))
      have := Finset.card_le_card hsub
      rwa [Finset.card_range] at this
    sep_step
    sep_step from (G, Grev, A ∪ (vs.take k).toFinset, vs[k])
    sep_apply (congrArg (sparseSet ssBase G.n) hins_eq)
    sep_run
  · sep_run

/-! ## Batch deletion (`ssDeleteList`) -/

/-- Delete every vertex of a duplicate-free list `xs` (`xs ⊆ A`) from the sparse set at `ssBase`,
returning `G.degSum (A \ xs.toFinset)`. -/
wram_def ssDeleteList (delP : ℕ) (oG, oRev, ssBase, n, len, deg, xs, sLen) {
  curLen := len
  curDeg := deg
  for k in 0 .. sLen {
    v := mem[xs + k]
    curDeg := delP(oG, oRev, ssBase, n, curLen, curDeg, v)
    curLen := curLen - 1
  }
  return curDeg
}

def ssDeleteListSpec (w : ℕ) : Spec (Graph × Graph × Finset ℕ × List ℕ) where
  pre := fun (G, Grev, A, vs) args => ⨆ (oG : ℕ) (oRev : ℕ) (ssBase : ℕ) (xs : ℕ),
    ⌜args = [oG, oRev, ssBase, G.n, A.card, G.degSum A, xs, vs.length] ∧
      G.IsValid ∧ SameGraph Grev G.reverse ∧
      vs.Nodup ∧ vs.toFinset ⊆ A ∧
      ssBase + 3 * G.n < 2 ^ w ∧ 2 * G.m + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list oG (offsets G.n (outAdj G)) *
      Assn.list oRev (offsets G.n (outAdj Grev)) *
      sparseSet ssBase G.n A *
      Assn.list xs vs
  post := fun (G, Grev, A, vs) args r => ⨆ (oG : ℕ) (oRev : ℕ) (ssBase : ℕ) (xs : ℕ),
    ⌜args = [oG, oRev, ssBase, G.n, A.card, G.degSum A, xs, vs.length] ∧
      r = G.degSum (A \ vs.toFinset)⌝ *
      Assn.list oG (offsets G.n (outAdj G)) *
      Assn.list oRev (offsets G.n (outAdj Grev)) *
      sparseSet ssBase G.n (A \ vs.toFinset) *
      Assn.list xs vs

attribute [local irreducible] offsets outAdj in
theorem ssDeleteList_meets {w : ℕ} {p : Program} {f delP Kdel : ℕ}
    (hp : p.procs[f]? = some (ssDeleteList delP))
    (hdel : Meets w p delP ((ssDeleteSpec w).withCost fun _ _ => Kdel)) :
    Meets w p f ((ssDeleteListSpec w).withCost fun x _ => (Kdel + 40) * x.2.2.2.length + 30) := by
  sep_enter ⟨G, Grev, A, vs⟩ with hv hrev hnd hsub hss h2m hw1
  sep_step
  sep_step
  sep_for (fun k (v : ℕ) =>
    ⟨[oG, oRev, ssBase, G.n, A.card, G.degSum A, xs, vs.length,
      (A \ (vs.take k).toFinset).card, G.degSum (A \ (vs.take k).toFinset), k, v],
     k ≤ vs.length,
     (Kdel + 30) * (vs.length - k) + 5,
     [Assn.list oG (offsets G.n (outAdj G)),
      Assn.list oRev (offsets G.n (outAdj Grev)),
      sparseSet ssBase G.n (A \ (vs.take k).toFinset),
      Assn.list xs vs]⟩) with v
  · have hvk_in_A : vs[k] ∈ A := hsub (List.mem_toFinset.2 (List.getElem_mem hhi))
    have hvk_not_tk : vs[k] ∉ (vs.take k).toFinset := by
      rw [List.mem_toFinset]; exact take_succ_not_mem hnd hhi
    have hvk_mem : vs[k] ∈ A \ (vs.take k).toFinset :=
      Finset.mem_sdiff.2 ⟨hvk_in_A, hvk_not_tk⟩
    have her_eq : (A \ (vs.take k).toFinset).erase vs[k] = A \ (vs.take (k + 1)).toFinset := by
      rw [List.take_add_one, List.getElem?_eq_getElem hhi, Option.toList_some,
        List.toFinset_append, List.toFinset_cons, List.toFinset_nil]
      ext x; simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_union,
        Finset.mem_insert, Finset.notMem_empty, or_false, not_or]
      tauto
    have hcard_pos : 0 < (A \ (vs.take k).toFinset).card := Finset.card_pos.2 ⟨vs[k], hvk_mem⟩
    have hcard_step : (A \ (vs.take (k + 1)).toFinset).card = (A \ (vs.take k).toFinset).card - 1 := by
      rw [← her_eq, Finset.card_erase_of_mem hvk_mem]
    sep_step
    sep_step from (G, Grev, A \ (vs.take k).toFinset, vs[k])
    sep_apply (congrArg (sparseSet ssBase G.n) her_eq)
    sep_run
  · sep_run

/-! ## Clearing a sparse set back to all zeros (`ssClear`) -/

/-- Zero out all `3 * n` words of a sparse set in `O(|A| + 1)` time. -/
wram_def ssClear (ssBase, n, len) {
  for k in 0 .. len {
    v := mem[ssBase + n + k]
    mem[ssBase + n + k] := 0
    mem[ssBase + v] := 0
    mem[ssBase + n + n + v] := 0
  }
  return 0
}

private def zeroPrefixElems (l : List ℕ) (k : ℕ) : List ℕ :=
  List.replicate k 0 ++ l.drop k

@[simp, sep_len] private theorem length_zeroPrefixElems (l : List ℕ) {k : ℕ} (hk : k ≤ l.length) :
    (zeroPrefixElems l k).length = l.length := by
  simp [zeroPrefixElems]; omega

private theorem zeroPrefixElems_zero (l : List ℕ) : zeroPrefixElems l 0 = l := by
  simp [zeroPrefixElems]

private theorem zeroPrefixElems_set {l : List ℕ} {k : ℕ} (hk : k < l.length) :
    (zeroPrefixElems l k).set k 0 = zeroPrefixElems l (k + 1) := by
  refine List.ext_getElem (by simp [zeroPrefixElems]; omega) fun j hj1 hj2 => ?_
  simp only [List.length_set, length_zeroPrefixElems l (le_of_lt hk)] at hj1
  by_cases hjk : j = k
  · subst hjk
    rw [List.getElem_set_self]
    simp [zeroPrefixElems]
  · rw [List.getElem_set_ne (Ne.symm hjk)]
    by_cases hlt : j < k
    · simp only [zeroPrefixElems,
        List.getElem_append_left (by simp; omega : j < (List.replicate k 0).length),
        List.getElem_append_left (by simp; omega : j < (List.replicate (k + 1) 0).length),
        List.getElem_replicate]
    · have hgt : k + 1 ≤ j := by omega
      simp only [zeroPrefixElems,
        List.getElem_append_right (by simp; omega : (List.replicate k 0).length ≤ j),
        List.getElem_append_right (by simp; omega : (List.replicate (k + 1) 0).length ≤ j),
        List.length_replicate, List.getElem_drop]
      congr 1; omega

private theorem zeroPrefixElems_full {l : List ℕ} {c : ℕ} (hc : c ≤ l.length)
    (hz : ∀ i, c ≤ i → i < l.length → l.getD i 0 = 0) :
    zeroPrefixElems l c = List.replicate l.length 0 := by
  refine List.ext_getElem (by simp [zeroPrefixElems]; omega) fun j hj1 _ => ?_
  simp only [length_zeroPrefixElems l hc] at hj1
  rw [List.getElem_replicate]
  by_cases hlt : j < c
  · simp [zeroPrefixElems, hlt]
  · simp only [zeroPrefixElems,
      List.getElem_append_right (by simp; omega : (List.replicate c 0).length ≤ j),
      List.length_replicate, List.getElem_drop]
    rw [← List.getD_eq_getElem l 0 (by omega)]
    have hadd : c + (j - c) = j := by omega
    rw [hadd]
    exact hz j (by omega) hj1

private def zeroByElems (m elems : List ℕ) (k : ℕ) : List ℕ :=
  (List.range m.length).map fun v => if v ∈ elems.take k then 0 else m.getD v 0

@[simp, sep_len] private theorem length_zeroByElems (m elems : List ℕ) (k : ℕ) :
    (zeroByElems m elems k).length = m.length := by
  simp [zeroByElems]

private theorem zeroByElems_zero (m elems : List ℕ) : zeroByElems m elems 0 = m := by
  refine List.ext_getElem (by simp) fun j _ h2 => ?_
  simp only [zeroByElems, List.take_zero, List.not_mem_nil, ↓reduceIte,
    List.getElem_map, List.getElem_range]
  exact List.getD_eq_getElem m 0 h2

private theorem zeroByElems_set {m elems : List ℕ} {k : ℕ} (hk : k < elems.length) :
    (zeroByElems m elems k).set elems[k] 0 = zeroByElems m elems (k + 1) := by
  refine List.ext_getElem (by simp) fun j hj1 _ => ?_
  simp only [List.length_set, length_zeroByElems] at hj1
  simp only [List.getElem_set, zeroByElems, List.getElem_map, List.getElem_range,
    List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.mem_append,
    List.mem_singleton]
  by_cases hxj : elems[k] = j
  · subst hxj; simp
  · have hjx : j ≠ elems[k] := Ne.symm hxj
    simp [hxj, hjx]

private theorem zeroByElems_full {m elems : List ℕ} {c : ℕ}
    (hz : ∀ v < m.length, v ∉ elems.take c → m.getD v 0 = 0) :
    zeroByElems m elems c = List.replicate m.length 0 := by
  refine List.ext_getElem (by simp) fun j hj1 _ => ?_
  simp only [length_zeroByElems] at hj1
  simp only [zeroByElems, List.getElem_map, List.getElem_range, List.getElem_replicate]
  split_ifs with hmem
  · rfl
  · exact hz j hj1 hmem

def ssClearSpec (w : ℕ) : Spec (ℕ × Finset ℕ) where
  pre := fun (n, A) args => ⨆ ssBase : ℕ,
    ⌜args = [ssBase, n, A.card] ∧ ssBase + 3 * n < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      sparseSet ssBase n A
  post := fun (n, A) args r => ⨆ ssBase : ℕ,
    ⌜args = [ssBase, n, A.card] ∧ r = 0⌝ *
      Assn.list ssBase (List.replicate (3 * n) 0)

theorem ssClear_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some ssClear) :
    Meets w p f ((ssClearSpec w).withCost fun x _ => 50 * x.2.card + 20) := by
  sep_enter ⟨n, A⟩ with hss hw1
  unfold sparseSet sparseSetAt
  sep_norm
  have hraw : IsSparseSet n A raw := h
  have hml : raw.mark.length = n := hraw.2.1.1
  have hel : raw.elems.length = n := hraw.2.2.1
  have hpl : raw.pos.length = n := hraw.2.2.2.1
  have hcard_le : A.card ≤ n := hraw.card_le
  sep_apply (congrArg (Assn.list ssBase) (zeroByElems_zero raw.mark raw.elems).symm)
  sep_apply (congrArg (Assn.list (ssBase + n)) (zeroPrefixElems_zero raw.elems).symm)
  sep_apply (congrArg (Assn.list (ssBase + 2 * n)) (zeroByElems_zero raw.pos raw.elems).symm)
  sep_for (fun k (v : ℕ) =>
    ⟨[ssBase, n, A.card, k, v], k ≤ A.card,
     40 * (A.card - k) + 5,
     [Assn.list ssBase (zeroByElems raw.mark raw.elems k),
      Assn.list (ssBase + n) (zeroPrefixElems raw.elems k),
      Assn.list (ssBase + 2 * n) (zeroByElems raw.pos raw.elems k)]⟩) with v
  · have hkl : k < raw.elems.length := by omega
    have hzlen : (zeroPrefixElems raw.elems k).length = n := by
      rw [length_zeroPrefixElems _ (by omega), hel]
    have hget_el : (zeroPrefixElems raw.elems k)[k]'(by omega) = raw.elems[k]'hkl := by
      simp [zeroPrefixElems]
    have hv_lt : raw.elems[k]'hkl < n := by
      have := hraw.elem_lt hhi
      rwa [List.getD_eq_getElem _ _ hkl] at this
    sep_run
    · rw [hv_1, hget_el, zeroByElems_set hkl]
    · exact zeroPrefixElems_set hkl
    · rw [show ssBase + n + n + v_1 - (ssBase + 2 * n) = v_1 by omega, hv_1, hget_el,
        zeroByElems_set hkl]
  · have hm_z : zeroByElems raw.mark raw.elems A.card = List.replicate n 0 := by
      rw [← hml]
      refine zeroByElems_full fun v hv hnot => ?_
      rw [hml] at hv
      have hnotA : v ∉ A := by rwa [← hraw.2.2.2.2.2.1, List.mem_toFinset]
      rw [hraw.2.1.2 v hv]; simp [hnotA]
    have he_z : zeroPrefixElems raw.elems A.card = List.replicate n 0 := by
      rw [← hel]
      exact zeroPrefixElems_full (by omega) fun i hi hi_n => hraw.2.2.2.2.2.2.1 i hi (by omega)
    have hp_z : zeroByElems raw.pos raw.elems A.card = List.replicate n 0 := by
      rw [← hpl]
      refine zeroByElems_full fun v hv hnot => ?_
      rw [hpl] at hv
      have hnotA : v ∉ A := by rwa [← hraw.2.2.2.2.2.1, List.mem_toFinset]
      exact hraw.2.2.2.2.2.2.2.2 v hv hnotA
    have hjoin : Assn.list ssBase (zeroByElems raw.mark raw.elems A.card) *
        Assn.list (ssBase + n) (zeroPrefixElems raw.elems A.card) *
        Assn.list (ssBase + 2 * n) (zeroByElems raw.pos raw.elems A.card) =
        Assn.list ssBase (List.replicate (3 * n) 0) := by
      have hsplit : 3 * n = n + (n + n) := by omega
      rw [hm_z, he_z, hp_z, hsplit, list_replicate_split, list_replicate_split,
        show ssBase + n + n = ssBase + 2 * n by omega]
      ac_rfl
    sep_apply hjoin
    sep_run

theorem ssClear_meetsO {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some ssClear) :
    MeetsO w p f (ssClearSpec w) fun x _ => x.2.card + 1 :=
  MeetsO.of_meets (ssClear_meets hp) (by wram_dominated)

/-! ## Initializing the full vertex set `Finset.range n` (`ssInitAll`) -/

/-- Initialize the sparse set at `ssBase` (starting from `3 * n` zero words) to `Finset.range n`,
returning `G.degSum (Finset.range n)`. -/
wram_def ssInitAll (insP : ℕ) (oG, oRev, ssBase, n) {
  deg := 0
  for v in 0 .. n {
    deg := insP(oG, oRev, ssBase, n, v, deg, v)
  }
  return deg
}

def ssInitAllSpec (w : ℕ) : Spec (Graph × Graph) where
  pre := fun (G, Grev) args => ⨆ (oG : ℕ) (oRev : ℕ) (ssBase : ℕ),
    ⌜args = [oG, oRev, ssBase, G.n] ∧
      G.IsValid ∧ SameGraph Grev G.reverse ∧
      ssBase + 3 * G.n < 2 ^ w ∧ 2 * G.m + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list oG (offsets G.n (outAdj G)) *
      Assn.list oRev (offsets G.n (outAdj Grev)) *
      Assn.list ssBase (List.replicate (3 * G.n) 0)
  post := fun (G, Grev) args r => ⨆ (oG : ℕ) (oRev : ℕ) (ssBase : ℕ),
    ⌜args = [oG, oRev, ssBase, G.n] ∧ r = G.degSum (Finset.range G.n)⌝ *
      Assn.list oG (offsets G.n (outAdj G)) *
      Assn.list oRev (offsets G.n (outAdj Grev)) *
      sparseSet ssBase G.n (Finset.range G.n)

attribute [local irreducible] offsets outAdj in
theorem ssInitAll_meets {w : ℕ} {p : Program} {f insP Kins : ℕ}
    (hp : p.procs[f]? = some (ssInitAll insP))
    (hins : Meets w p insP ((ssInsertSpec w).withCost fun _ _ => Kins)) :
    Meets w p f ((ssInitAllSpec w).withCost fun x _ => (Kins + 25) * x.1.n + 20) := by
  sep_enter ⟨G, Grev⟩ with hv hrev hss h2m hw1
  sep_apply list_replicate_le_sparseSet_empty ssBase G.n
  sep_step
  have hdeg0 : G.degSum (Finset.range 0) = 0 := by simp [Graph.degSum]
  sep_for fun v =>
    ⟨[oG, oRev, ssBase, G.n, G.degSum (Finset.range v), v],
     v ≤ G.n,
     (Kins + 15) * (G.n - v) + 5,
     [Assn.list oG (offsets G.n (outAdj G)),
      Assn.list oRev (offsets G.n (outAdj Grev)),
      sparseSet ssBase G.n (Finset.range v)]⟩
  · have hnot : v ∉ Finset.range v := by simp
    have hcard : (Finset.range v).card = v := Finset.card_range v
    have hins_eq : insert v (Finset.range v) = Finset.range (v + 1) := by
      rw [Finset.range_add_one]
    sep_step from (G, Grev, Finset.range v, v)
    · rw [h_1, hins_eq]
  · sep_run

/-! ## Module -/

/-- Module bundling all `SparseSet` procedures. -/
def sparseSetMod : Module String := ⟨[
  ("ssInsert", fun _ => ssInsert),
  ("ssDelete", fun _ => ssDelete),
  ("ssInsertList", fun idx => ssInsertList (idx "ssInsert")),
  ("ssDeleteList", fun idx => ssDeleteList (idx "ssDelete")),
  ("ssClear", fun _ => ssClear),
  ("ssInitAll", fun idx => ssInitAll (idx "ssInsert"))
]⟩

theorem sparseSetMod_noRand : sparseSetMod.NoRand := by
  unfold sparseSetMod
  wram_no_rand

structure SparseSetSpecs (w : ℕ) (p : Program) (idx : String → ℕ) : Prop where
  insert : MeetsO w p (idx "ssInsert") (ssInsertSpec w) fun _ _ => 1
  delete : MeetsO w p (idx "ssDelete") (ssDeleteSpec w) fun _ _ => 1
  insertList : MeetsO w p (idx "ssInsertList") (ssInsertListSpec w) fun x _ => x.2.2.2.length + 1
  deleteList : MeetsO w p (idx "ssDeleteList") (ssDeleteListSpec w) fun x _ => x.2.2.2.length + 1
  clear : MeetsO w p (idx "ssClear") (ssClearSpec w) fun x _ => x.2.card + 1
  initAll : MeetsO w p (idx "ssInitAll") (ssInitAllSpec w) fun x _ => x.1.n + 1

theorem sparseSetMod_meetsO {w : ℕ} {p : Program} {idx : String → ℕ}
    (hp : sparseSetMod.Placed p idx) : SparseSetSpecs w p idx := by
  have hi := hp.get (n := "ssInsert") (b := fun _ => ssInsert) (by simp [sparseSetMod])
  have hd := hp.get (n := "ssDelete") (b := fun _ => ssDelete) (by simp [sparseSetMod])
  have hil := hp.get (n := "ssInsertList") (b := fun idx => ssInsertList (idx "ssInsert"))
    (by simp [sparseSetMod])
  have hdl := hp.get (n := "ssDeleteList") (b := fun idx => ssDeleteList (idx "ssDelete"))
    (by simp [sparseSetMod])
  have hc := hp.get (n := "ssClear") (b := fun _ => ssClear) (by simp [sparseSetMod])
  have hia := hp.get (n := "ssInitAll") (b := fun idx => ssInitAll (idx "ssInsert"))
    (by simp [sparseSetMod])
  have hmi := ssInsert_meets (w := w) hi
  have hmd := ssDelete_meets (w := w) hd
  exact {
    insert := ssInsert_meetsO hi
    delete := ssDelete_meetsO hd
    insertList := MeetsO.of_meets (ssInsertList_meets hil hmi) (by wram_dominated)
    deleteList := MeetsO.of_meets (ssDeleteList_meets hdl hmd) (by wram_dominated)
    clear := ssClear_meetsO hc
    initAll := MeetsO.of_meets (ssInitAll_meets hia hmi) (by wram_dominated)
  }

end NegSSSP.PathCover
