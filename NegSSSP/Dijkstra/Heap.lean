module

public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-!
# Pure invariants for an indexed 0-based binary min-heap

This file defines the mathematical invariants and transition lemmas for an indexed binary min-heap
whose keys are stored in an external `dist` array:

* `HeapBij n sz arr pos`: `arr[0 .. sz - 1]` holds `sz` distinct vertices `< n`, `arr[sz .. n - 1]`
  is all zeros, and `pos[v] = i + 1` if `v = arr[i]` (with `i < sz`), or `0` otherwise.
* `HeapOrd sz arr dist`: min-heap order with respect to `dist`: for every `0 < i < sz`,
  `dist[arr[(i - 1) / 2]] ≤ dist[arr[i]]`.
* `HeapOrdExceptUp` and `HeapOrdExceptDown`: loop invariants for `siftUp` and `siftDown`.
* Transition lemmas for swap, insert (`push`), decrease-key (`decKey`), and remove-minimum (`pop`),
  plus exact `Nat.log 2` height lemmas for the `O(log n)` loop bounds.
-/

@[expose] public section

namespace NegSSSP.Dijkstra

/-! ### List `getD` / `set` helpers -/

@[simp]
theorem getD_set_self' {l : List ℕ} {i v : ℕ} (hi : i < l.length) :
    (l.set i v).getD i 0 = v := by
  simp [List.getD_eq_getElem?_getD, hi]

@[simp]
theorem getD_set_ne' {l : List ℕ} {i j v : ℕ} (hne : j ≠ i) :
    (l.set i v).getD j 0 = l.getD j 0 := by
  simp [List.getD_eq_getElem?_getD, Ne.symm hne]

/-! ### Binary tree parent/child arithmetic and `Nat.log 2` height -/

theorem parent_lt {i : ℕ} (hi : 0 < i) : (i - 1) / 2 < i := by omega

theorem parent_left (i : ℕ) : (2 * i + 1 - 1) / 2 = i := by omega

theorem parent_right (i : ℕ) : (2 * i + 2 - 1) / 2 = i := by omega

theorem child_cases {i c : ℕ} (h : (c - 1) / 2 = i) (hc : 0 < c) :
    c = 2 * i + 1 ∨ c = 2 * i + 2 := by omega

theorem log2_parent_add_one {idx : ℕ} (h : 0 < idx) :
    Nat.log 2 ((idx - 1) / 2 + 1) + 1 = Nat.log 2 (idx + 1) := by
  have heq : (idx - 1) / 2 + 1 = (idx + 1) / 2 := by omega
  rw [heq]
  have hge : 2 ≤ idx + 1 := by omega
  rw [Nat.log_of_one_lt_of_le (by norm_num) hge]

theorem log2_left_child (idx : ℕ) :
    Nat.log 2 (2 * idx + 1 + 1) = Nat.log 2 (idx + 1) + 1 := by
  have hge : 2 ≤ 2 * idx + 1 + 1 := by omega
  rw [Nat.log_of_one_lt_of_le (by norm_num) hge]
  congr 1
  have : (2 * idx + 1 + 1) / 2 = idx + 1 := by omega
  rw [this]

theorem log2_right_child (idx : ℕ) :
    Nat.log 2 (2 * idx + 2 + 1) = Nat.log 2 (idx + 1) + 1 := by
  have hge : 2 ≤ 2 * idx + 2 + 1 := by omega
  rw [Nat.log_of_one_lt_of_le (by norm_num) hge]
  congr 1
  have : (2 * idx + 2 + 1) / 2 = idx + 1 := by omega
  rw [this]

/-! ### Core heap invariants -/

/-- Bijection between heap slots `0 .. sz - 1` (`arr`) and vertex indices `< n` (`pos`, 1-based;
`0` means absent). The unused tail `sz .. n - 1` of `arr` is zero. -/
structure HeapBij (n sz : ℕ) (arr pos : List ℕ) : Prop where
  arr_len : arr.length = n
  pos_len : pos.length = n
  sz_le : sz ≤ n
  arr_lt : ∀ i < sz, arr.getD i 0 < n
  pos_arr : ∀ i < sz, pos.getD (arr.getD i 0) 0 = i + 1
  tail_zero : ∀ i, sz ≤ i → i < n → arr.getD i 0 = 0
  pos_spec : ∀ v < n, pos.getD v 0 = 0 ∨
    (pos.getD v 0 ≤ sz ∧ arr.getD (pos.getD v 0 - 1) 0 = v)

/-- Min-heap order on `arr[0 .. sz - 1]` with keys given by `dist`. -/
def HeapOrd (sz : ℕ) (arr dist : List ℕ) : Prop :=
  ∀ i, 0 < i → i < sz →
    dist.getD (arr.getD ((i - 1) / 2) 0) 0 ≤ dist.getD (arr.getD i 0) 0

/-- Min-heap order everywhere except possibly the link between `idx` and its parent. -/
def HeapOrdExceptUp (sz : ℕ) (arr dist : List ℕ) (idx : ℕ) : Prop :=
  (∀ i, 0 < i → i < sz → i ≠ idx →
    dist.getD (arr.getD ((i - 1) / 2) 0) 0 ≤ dist.getD (arr.getD i 0) 0) ∧
  (0 < idx → idx < sz → ∀ c, c < sz → (c - 1) / 2 = idx →
    dist.getD (arr.getD ((idx - 1) / 2) 0) 0 ≤ dist.getD (arr.getD c 0) 0)

/-- Min-heap order everywhere except possibly the links from `idx` to its children. -/
def HeapOrdExceptDown (sz : ℕ) (arr dist : List ℕ) (idx : ℕ) : Prop :=
  (∀ i, 0 < i → i < sz → (i - 1) / 2 ≠ idx →
    dist.getD (arr.getD ((i - 1) / 2) 0) 0 ≤ dist.getD (arr.getD i 0) 0) ∧
  (0 < idx → idx < sz → ∀ c, c < sz → (c - 1) / 2 = idx →
    dist.getD (arr.getD ((idx - 1) / 2) 0) 0 ≤ dist.getD (arr.getD c 0) 0)

/-! ### Consequences of `HeapBij` and `HeapOrd` -/

theorem HeapBij.arr_inj {n sz : ℕ} {arr pos : List ℕ} (hb : HeapBij n sz arr pos)
    {i j : ℕ} (hi : i < sz) (hj : j < sz) (heq : arr.getD i 0 = arr.getD j 0) : i = j := by
  have h1 := hb.pos_arr i hi
  have h2 := hb.pos_arr j hj
  rw [heq] at h1
  omega

theorem HeapBij.pos_ne_zero_iff {n sz : ℕ} {arr pos : List ℕ} (hb : HeapBij n sz arr pos)
    {v : ℕ} (hv : v < n) : pos.getD v 0 ≠ 0 ↔ ∃ i < sz, arr.getD i 0 = v := by
  constructor
  · intro hne
    rcases hb.pos_spec v hv with h0 | ⟨hle, harr⟩
    · exact absurd h0 hne
    · exact ⟨pos.getD v 0 - 1, by omega, harr⟩
  · rintro ⟨i, hi, rfl⟩
    rw [hb.pos_arr i hi]
    omega

theorem HeapBij.pos_le_sz {n sz : ℕ} {arr pos : List ℕ} (hb : HeapBij n sz arr pos)
    {v : ℕ} (hv : v < n) : pos.getD v 0 ≤ sz := by
  rcases hb.pos_spec v hv with h0 | ⟨hle, _⟩
  · omega
  · exact hle

theorem HeapOrd.root_min {sz : ℕ} {arr dist : List ℕ} (ho : HeapOrd sz arr dist)
    {i : ℕ} (hi : i < sz) : dist.getD (arr.getD 0 0) 0 ≤ dist.getD (arr.getD i 0) 0 := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · exact le_rfl
    · have hp : (i - 1) / 2 < i := parent_lt hpos
      exact le_trans (ih _ hp (lt_trans hp hi)) (ho i hpos hi)

/-- Empty heap on `n` vertices. -/
theorem heapBij_zero (n : ℕ) :
    HeapBij n 0 (List.replicate n 0) (List.replicate n 0) :=
  ⟨by simp, by simp, Nat.zero_le _, by intro i hi; omega, by intro i hi; omega,
    by intro i _ hi; simp [List.getD_eq_getElem?_getD, hi],
    by intro v hv; left; simp [List.getD_eq_getElem?_getD, hv]⟩

theorem heapOrd_zero (arr dist : List ℕ) : HeapOrd 0 arr dist := by
  intro i _ hi; omega

/-! ### Swap preserves `HeapBij` and membership -/

theorem HeapBij.swap {n sz : ℕ} {arr pos : List ℕ} (hb : HeapBij n sz arr pos)
    {i j : ℕ} (hi : i < sz) (hj : j < sz) (hne : i ≠ j) :
    let vi := arr.getD i 0
    let vj := arr.getD j 0
    let arr' := (arr.set i vj).set j vi
    let pos' := (pos.set vj (i + 1)).set vi (j + 1)
    HeapBij n sz arr' pos' ∧
    (∀ v, pos'.getD v 0 = 0 ↔ pos.getD v 0 = 0) := by
  intro vi vj arr' pos'
  have hvi_lt : vi < n := hb.arr_lt i hi
  have hvj_lt : vj < n := hb.arr_lt j hj
  have hvivj : vi ≠ vj := fun h => hne (hb.arr_inj hi hj h)
  have hlenA : arr.length = n := hb.arr_len
  have hlenP : pos.length = n := hb.pos_len
  have hsz : sz ≤ n := hb.sz_le
  have harr' : ∀ k, arr'.getD k 0 =
      if k = j then vi else if k = i then vj else arr.getD k 0 := by
    intro k
    dsimp only [arr']
    by_cases hkj : k = j
    · subst hkj; rw [getD_set_self' (by simp [hlenA]; omega)]; simp
    · rw [getD_set_ne' hkj]
      by_cases hki : k = i
      · subst hki; rw [getD_set_self' (by omega)]; simp [hkj]
      · rw [getD_set_ne' hki]; simp [hkj, hki]
  have hpos' : ∀ v, pos'.getD v 0 =
      if v = vi then j + 1 else if v = vj then i + 1 else pos.getD v 0 := by
    intro v
    dsimp only [pos']
    by_cases hv1 : v = vi
    · subst hv1; rw [getD_set_self' (by simp [hlenP]; omega)]; simp
    · rw [getD_set_ne' hv1]
      by_cases hv2 : v = vj
      · subst hv2; rw [getD_set_self' (by omega)]; simp [hv1]
      · rw [getD_set_ne' hv2]; simp [hv1, hv2]
  constructor
  · refine ⟨by simp [arr', hlenA], by simp [pos', hlenP], hsz, ?_, ?_, ?_, ?_⟩
    · intro k hk
      rw [harr' k]
      split_ifs
      · exact hvi_lt
      · exact hvj_lt
      · exact hb.arr_lt k hk
    · intro k hk
      rw [harr' k]
      split_ifs with hkj hki
      · subst hkj; rw [hpos' vi]; simp
      · subst hki; rw [hpos' vj]; simp [Ne.symm hvivj]
      · have hne1 : arr.getD k 0 ≠ vi := fun h => hki (hb.arr_inj hk hi h)
        have hne2 : arr.getD k 0 ≠ vj := fun h => hkj (hb.arr_inj hk hj h)
        rw [hpos' (arr.getD k 0)]
        simp only [hne1, hne2, ↓reduceIte]
        exact hb.pos_arr k hk
    · intro k hge hk
      rw [harr' k]
      have h1 : k ≠ j := by omega
      have h2 : k ≠ i := by omega
      simp only [h1, h2, ↓reduceIte]
      exact hb.tail_zero k hge hk
    · intro v hv
      rw [hpos' v]
      split_ifs with hv1 hv2
      · right; subst hv1
        refine ⟨by omega, ?_⟩
        rw [Nat.add_sub_cancel, harr' j]; simp
      · right; subst hv2
        refine ⟨by omega, ?_⟩
        rw [Nat.add_sub_cancel, harr' i]; simp [hne]
      · rcases hb.pos_spec v hv with h0 | ⟨hle, ha⟩
        · left; exact h0
        · right
          refine ⟨hle, ?_⟩
          rw [harr' (pos.getD v 0 - 1)]
          have hp_ne_j : pos.getD v 0 - 1 ≠ j := by
            intro hc; rw [hc] at ha; exact hv2 ha.symm
          have hp_ne_i : pos.getD v 0 - 1 ≠ i := by
            intro hc; rw [hc] at ha; exact hv1 ha.symm
          simp only [hp_ne_j, hp_ne_i, ↓reduceIte]
          exact ha
  · intro v
    rw [hpos' v]
    split_ifs with hv1 hv2
    · subst hv1
      have hpa : pos.getD vi 0 = i + 1 := hb.pos_arr i hi
      rw [hpa]; simp
    · subst hv2
      have hpa : pos.getD vj 0 = j + 1 := hb.pos_arr j hj
      rw [hpa]; simp
    · rfl

/-! ### `siftUp` order lemmas -/

theorem HeapOrdExceptUp.to_ord_zero {sz : ℕ} {arr dist : List ℕ}
    (ho : HeapOrdExceptUp sz arr dist 0) : HeapOrd sz arr dist := by
  intro i hpos hi
  exact ho.1 i hpos hi (by omega)

theorem HeapOrdExceptUp.to_ord_ge {sz idx : ℕ} {arr dist : List ℕ}
    (ho : HeapOrdExceptUp sz arr dist idx) (hpos : 0 < idx)
    (hge : dist.getD (arr.getD ((idx - 1) / 2) 0) 0 ≤ dist.getD (arr.getD idx 0) 0) :
    HeapOrd sz arr dist := by
  intro i hipos hi
  by_cases h : i = idx
  · subst h; exact hge
  · exact ho.1 i hipos hi h

theorem HeapOrdExceptUp.swap_parent {n sz idx : ℕ} {arr pos dist : List ℕ}
    (hb : HeapBij n sz arr pos) (ho : HeapOrdExceptUp sz arr dist idx)
    (hpos : 0 < idx) (hidx : idx < sz)
    (hlt : dist.getD (arr.getD idx 0) 0 < dist.getD (arr.getD ((idx - 1) / 2) 0) 0) :
    let p := (idx - 1) / 2
    let arr' := (arr.set idx (arr.getD p 0)).set p (arr.getD idx 0)
    HeapOrdExceptUp sz arr' dist p := by
  intro p arr'
  have hp_lt : p < idx := parent_lt hpos
  have hp_sz : p < sz := lt_trans hp_lt hidx
  have hlenA : arr.length = n := hb.arr_len
  have hsz : sz ≤ n := hb.sz_le
  have harr' : ∀ k, arr'.getD k 0 =
      if k = p then arr.getD idx 0 else if k = idx then arr.getD p 0 else arr.getD k 0 := by
    intro k
    dsimp only [arr']
    by_cases hkp : k = p
    · subst hkp; rw [getD_set_self' (by simp [hlenA]; omega)]; simp
    · rw [getD_set_ne' hkp]
      by_cases hki : k = idx
      · subst hki; rw [getD_set_self' (by omega)]; simp [hkp]
      · rw [getD_set_ne' hki]; simp [hkp, hki]
  constructor
  · intro i hipos hi hine
    have hi_ne_p : i ≠ p := hine
    by_cases hi_idx : i = idx
    · subst hi_idx
      rw [harr' ((i - 1) / 2), harr' i]
      have h1 : (i - 1) / 2 = p := rfl
      rw [h1]
      simp only [↓reduceIte, show i ≠ p by omega]
      exact le_of_lt hlt
    · by_cases hpar_idx : (i - 1) / 2 = idx
      · -- `i` is a child of `idx`
        rw [harr' ((i - 1) / 2), hpar_idx, harr' i]
        simp only [show idx ≠ p by omega, ↓reduceIte, hi_ne_p, hi_idx]
        exact ho.2 hpos hidx i hi hpar_idx
      · by_cases hpar_p : (i - 1) / 2 = p
        · -- `i` is the other child (sibling) of `p`
          rw [harr' ((i - 1) / 2), hpar_p, harr' i]
          simp only [↓reduceIte, hi_ne_p, hi_idx]
          have h1 := ho.1 i hipos hi hi_idx
          rw [hpar_p] at h1
          exact le_trans (le_of_lt hlt) h1
        · -- Neither `i` nor its parent is `p` or `idx`
          rw [harr' ((i - 1) / 2), harr' i]
          simp only [hpar_p, hpar_idx, hi_ne_p, hi_idx, ↓reduceIte]
          exact ho.1 i hipos hi hi_idx
  · intro hp_pos _ c hc hcp
    have hc_ne_p : c ≠ p := by omega
    have hgp_ne_p : (p - 1) / 2 ≠ p := by omega
    have hgp_ne_idx : (p - 1) / 2 ≠ idx := by omega
    rw [harr' ((p - 1) / 2), harr' c]
    simp only [hgp_ne_p, hgp_ne_idx, hc_ne_p, ↓reduceIte]
    by_cases hci : c = idx
    · subst hci; simp only [↓reduceIte]
      exact ho.1 p hp_pos hp_sz (by omega)
    · simp only [hci, ↓reduceIte]
      have h1 := ho.1 p hp_pos hp_sz (by omega)
      have h2 := ho.1 c (by omega) hc hci
      rw [hcp] at h2
      omega

/-! ### `siftDown` order lemmas -/

theorem HeapOrdExceptDown.to_ord_no_left {sz idx : ℕ} {arr dist : List ℕ}
    (ho : HeapOrdExceptDown sz arr dist idx) (hnl : sz ≤ 2 * idx + 1) :
    HeapOrd sz arr dist := by
  intro i hpos hi
  exact ho.1 i hpos hi (by omega)

theorem HeapOrdExceptDown.to_ord_le_children {sz idx best : ℕ} {arr dist : List ℕ}
    (ho : HeapOrdExceptDown sz arr dist idx)
    (hbest : ∀ c, 0 < c → c < sz → (c - 1) / 2 = idx →
      dist.getD (arr.getD best 0) 0 ≤ dist.getD (arr.getD c 0) 0)
    (hle : dist.getD (arr.getD idx 0) 0 ≤ dist.getD (arr.getD best 0) 0) :
    HeapOrd sz arr dist := by
  intro i hpos hi
  by_cases hp : (i - 1) / 2 = idx
  · rw [hp]; exact le_trans hle (hbest i hpos hi hp)
  · exact ho.1 i hpos hi hp

theorem HeapOrdExceptDown.swap_child {n sz idx best : ℕ} {arr pos dist : List ℕ}
    (hb : HeapBij n sz arr pos) (ho : HeapOrdExceptDown sz arr dist idx)
    (hbest_sz : best < sz) (hbest_par : (best - 1) / 2 = idx)
    (hbest_pos : 0 < best)
    (hbest_min : ∀ c, 0 < c → c < sz → (c - 1) / 2 = idx →
      dist.getD (arr.getD best 0) 0 ≤ dist.getD (arr.getD c 0) 0)
    (hlt : dist.getD (arr.getD best 0) 0 < dist.getD (arr.getD idx 0) 0) :
    let arr' := (arr.set idx (arr.getD best 0)).set best (arr.getD idx 0)
    HeapOrdExceptDown sz arr' dist best := by
  intro arr'
  have hidx_lt : idx < best := by omega
  have hidx_sz : idx < sz := lt_trans hidx_lt hbest_sz
  have hlenA : arr.length = n := hb.arr_len
  have hsz : sz ≤ n := hb.sz_le
  have harr' : ∀ k, arr'.getD k 0 =
      if k = best then arr.getD idx 0 else if k = idx then arr.getD best 0 else arr.getD k 0 := by
    intro k
    dsimp only [arr']
    by_cases hkb : k = best
    · subst hkb; rw [getD_set_self' (by simp [hlenA]; omega)]; simp
    · rw [getD_set_ne' hkb]
      by_cases hki : k = idx
      · subst hki; rw [getD_set_self' (by omega)]; simp [hkb]
      · rw [getD_set_ne' hki]; simp [hkb, hki]
  constructor
  · intro i hipos hi hpar_ne_best
    by_cases hpar_idx : (i - 1) / 2 = idx
    · -- `i` is a child of `idx`
      rw [harr' ((i - 1) / 2), hpar_idx, harr' i]
      simp only [show idx ≠ best by omega, ↓reduceIte]
      by_cases hib : i = best
      · subst hib; simp only [↓reduceIte]; omega
      · simp only [hib, show i ≠ idx by omega, ↓reduceIte]
        exact hbest_min i hipos hi hpar_idx
    · by_cases hi_idx : i = idx
      · -- `i = idx`, so its parent is `(idx - 1) / 2` (since `idx > 0`)
        subst hi_idx
        have hpar_ne1 : (i - 1) / 2 ≠ best := by omega
        have hpar_ne2 : (i - 1) / 2 ≠ i := by omega
        rw [harr' ((i - 1) / 2), harr' i]
        simp only [hpar_ne1, hpar_ne2, show i ≠ best by omega, ↓reduceIte]
        exact ho.2 hipos hidx_sz best hbest_sz hbest_par
      · -- `i ≠ idx`, `(i - 1) / 2 ≠ idx`, `(i - 1) / 2 ≠ best`
        have hi_ne_best : i ≠ best := fun hc => hpar_idx (hc ▸ hbest_par)
        rw [harr' ((i - 1) / 2), harr' i]
        simp only [hpar_ne_best, hpar_idx, hi_ne_best, hi_idx, ↓reduceIte]
        exact ho.1 i hipos hi hpar_idx
  · intro _ _ c hc hcp
    have hc_ne_best : c ≠ best := by omega
    have hc_ne_idx : c ≠ idx := by omega
    rw [harr' ((best - 1) / 2), hbest_par, harr' c]
    simp only [show idx ≠ best by omega, ↓reduceIte, hc_ne_best, hc_ne_idx]
    have h1 := ho.1 c (by omega) hc (by omega)
    rw [hcp] at h1
    exact h1

/-! ### `push`, `decKey`, and `pop` pure lemmas -/

/-- Inserting a fresh vertex `v` (`pos[v] = 0`) at slot `sz < n` preserves `HeapBij` and gives
`HeapOrdExceptUp` at `sz`. -/
theorem heapPush_pre {n sz v : ℕ} {arr pos dist : List ℕ}
    (hb : HeapBij n sz arr pos) (ho : HeapOrd sz arr dist)
    (hv : v < n) (hpos0 : pos.getD v 0 = 0) (hsz : sz < n) :
    let arr' := arr.set sz v
    let pos' := pos.set v (sz + 1)
    HeapBij n (sz + 1) arr' pos' ∧ HeapOrdExceptUp (sz + 1) arr' dist sz ∧
    (∀ x, pos'.getD x 0 = 0 ↔ x ≠ v ∧ pos.getD x 0 = 0) := by
  intro arr' pos'
  have hlenA : arr.length = n := hb.arr_len
  have hlenP : pos.length = n := hb.pos_len
  have hmem_ne : ∀ i < sz, arr.getD i 0 ≠ v := by
    intro i hi heq
    have := hb.pos_arr i hi
    rw [heq, hpos0] at this; omega
  refine ⟨⟨by simp [arr', hlenA], by simp [pos', hlenP], by omega, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i hi
    dsimp only [arr']
    by_cases his : i = sz
    · subst his; rw [getD_set_self' (by omega)]; exact hv
    · rw [getD_set_ne' his]; exact hb.arr_lt i (by omega)
  · intro i hi
    dsimp only [arr', pos']
    by_cases his : i = sz
    · subst his; rw [getD_set_self' (by omega), getD_set_self' (by omega)]
    · rw [getD_set_ne' his, getD_set_ne' (hmem_ne i (by omega))]
      exact hb.pos_arr i (by omega)
  · intro i hge hi
    dsimp only [arr']
    rw [getD_set_ne' (by omega)]
    exact hb.tail_zero i (by omega) hi
  · intro x hx
    dsimp only [arr', pos']
    by_cases hxv : x = v
    · subst hxv; right
      rw [getD_set_self' (by omega)]
      exact ⟨le_rfl, by rw [Nat.add_sub_cancel, getD_set_self' (by omega)]⟩
    · rw [getD_set_ne' hxv]
      rcases hb.pos_spec x hx with h0 | ⟨hle, ha⟩
      · left; exact h0
      · by_cases h0 : pos.getD x 0 = 0
        · left; exact h0
        · right
          have hpos_ne : pos.getD x 0 - 1 ≠ sz := by omega
          refine ⟨by omega, ?_⟩
          rw [getD_set_ne' hpos_ne]
          exact ha
  · constructor
    · intro i hipos hi hine
      dsimp only [arr']
      have hi' : i < sz := by omega
      rw [getD_set_ne' (by omega), getD_set_ne' hine]
      exact ho i hipos hi'
    · intro _ _ c hc hcp; omega
  · intro x
    dsimp only [pos']
    by_cases hxv : x = v
    · subst hxv; rw [getD_set_self' (by omega)]; simp
    · rw [getD_set_ne' hxv]; simp [hxv]

/-- Decreasing `dist[v]` for `v` in the heap (`pos[v] = idx + 1`) gives `HeapOrdExceptUp` at `idx`. -/
theorem heapDecKey_pre {n sz v nd : ℕ} {arr pos dist : List ℕ}
    (hb : HeapBij n sz arr pos) (ho : HeapOrd sz arr dist)
    (hdist : dist.length = n) (hv : v < n) (hpos : pos.getD v 0 ≠ 0)
    (hlt : nd < dist.getD v 0) :
    HeapOrdExceptUp sz arr (dist.set v nd) (pos.getD v 0 - 1) := by
  set idx := pos.getD v 0 - 1
  have hspec := (hb.pos_spec v hv).resolve_left hpos
  have hidx_sz : idx < sz := by omega
  have harr_idx : arr.getD idx 0 = v := hspec.2
  have hne_idx : ∀ k < sz, k ≠ idx → arr.getD k 0 ≠ v := by
    intro k hk hne heq
    exact hne (hb.arr_inj hk hidx_sz (heq.trans harr_idx.symm))
  constructor
  · intro i hipos hi hine
    have hi_ne : arr.getD i 0 ≠ v := hne_idx i hi hine
    rw [getD_set_ne' hi_ne]
    by_cases hpar : (i - 1) / 2 = idx
    · rw [hpar, harr_idx, getD_set_self' (by omega)]
      have h1 := ho i hipos hi
      rw [hpar, harr_idx] at h1
      omega
    · rw [getD_set_ne' (hne_idx _ (by omega) hpar)]
      exact ho i hipos hi
  · intro hidx_pos _ c hc hcp
    have hp_ne : arr.getD ((idx - 1) / 2) 0 ≠ v := hne_idx _ (by omega) (by omega)
    have hc_ne : arr.getD c 0 ≠ v := hne_idx c hc (by omega)
    rw [getD_set_ne' hp_ne, getD_set_ne' hc_ne]
    have h1 := ho idx hidx_pos hidx_sz
    have h2 := ho c (by omega) hc
    rw [hcp] at h2
    exact le_trans h1 h2

/-- Popping the sole element (`sz = 1`) leaves an empty heap. -/
theorem heapPop_one {n : ℕ} {arr pos dist : List ℕ}
    (hb : HeapBij n 1 arr pos) :
    let root := arr.getD 0 0
    let arr' := arr.set 0 0
    let pos' := pos.set root 0
    HeapBij n 0 arr' pos' ∧ HeapOrd 0 arr' dist ∧
    (∀ x, pos'.getD x 0 = 0) := by
  intro root arr' pos'
  have hroot : root < n := hb.arr_lt 0 (by omega)
  have hlenA : arr.length = n := hb.arr_len
  have hlenP : pos.length = n := hb.pos_len
  have hall0 : ∀ x, pos'.getD x 0 = 0 := by
    intro x
    dsimp only [pos']
    by_cases hxr : x = root
    · subst hxr; rw [getD_set_self' (by omega)]
    · rw [getD_set_ne' hxr]
      by_cases hx : x < n
      · rcases hb.pos_spec x hx with h0 | ⟨hle, ha⟩
        · exact h0
        · by_cases h0 : pos.getD x 0 = 0
          · exact h0
          · have h1 : pos.getD x 0 = 1 := by omega
            rw [h1] at ha; simp at ha; exact absurd ha.symm hxr
      · simp [List.getD_eq_getElem?_getD, hlenP, show ¬ x < n from hx]
  refine ⟨⟨by simp [arr', hlenA], by simp [pos', hlenP], Nat.zero_le _,
    by intro i hi; omega, by intro i hi; omega, ?_, fun v _ => Or.inl (hall0 v)⟩,
    heapOrd_zero _ _, hall0⟩
  intro i _ hi
  dsimp only [arr']
  rcases Nat.eq_zero_or_pos i with rfl | hipos
  · rw [getD_set_self' (by omega)]
  · rw [getD_set_ne' (by omega)]; exact hb.tail_zero i hipos hi

/-- Popping the root when `sz ≥ 2` and moving `arr[sz - 1]` to slot `0` preserves `HeapBij` and
gives `HeapOrdExceptDown` at `0`. -/
theorem heapPop_ge_two {n sz : ℕ} {arr pos dist : List ℕ}
    (hb : HeapBij n sz arr pos) (ho : HeapOrd sz arr dist) (hsz2 : 2 ≤ sz) :
    let root := arr.getD 0 0
    let last := arr.getD (sz - 1) 0
    let arr' := (arr.set 0 last).set (sz - 1) 0
    let pos' := (pos.set root 0).set last 1
    HeapBij n (sz - 1) arr' pos' ∧ HeapOrdExceptDown (sz - 1) arr' dist 0 ∧
    (∀ x, pos'.getD x 0 = 0 ↔ x = root ∨ pos.getD x 0 = 0) := by
  intro root last arr' pos'
  have hroot : root < n := hb.arr_lt 0 (by omega)
  have hlast : last < n := hb.arr_lt (sz - 1) (by omega)
  have hrl : root ≠ last := fun h => by
    have := hb.arr_inj (by omega : 0 < sz) (by omega : sz - 1 < sz) h
    omega
  have hlenA : arr.length = n := hb.arr_len
  have hlenP : pos.length = n := hb.pos_len
  have hsz : sz ≤ n := hb.sz_le
  have harr' : ∀ k, arr'.getD k 0 =
      if k = sz - 1 then 0 else if k = 0 then last else arr.getD k 0 := by
    intro k
    dsimp only [arr']
    by_cases hk1 : k = sz - 1
    · subst hk1; rw [getD_set_self' (by simp [hlenA]; omega)]; simp
    · rw [getD_set_ne' hk1]
      by_cases hk0 : k = 0
      · subst hk0; rw [getD_set_self' (by omega)]; simp [hk1]
      · rw [getD_set_ne' hk0]; simp [hk1, hk0]
  have hpos' : ∀ v, pos'.getD v 0 =
      if v = last then 1 else if v = root then 0 else pos.getD v 0 := by
    intro v
    dsimp only [pos']
    by_cases hv1 : v = last
    · subst hv1; rw [getD_set_self' (by simp [hlenP]; omega)]; simp
    · rw [getD_set_ne' hv1]
      by_cases hv2 : v = root
      · subst hv2; rw [getD_set_self' (by omega)]; simp [hv1]
      · rw [getD_set_ne' hv2]; simp [hv1, hv2]
  refine ⟨⟨by simp [arr', hlenA], by simp [pos', hlenP], by omega, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i hi
    rw [harr' i]
    have h1 : i ≠ sz - 1 := by omega
    simp only [h1, ↓reduceIte]
    split_ifs
    · exact hlast
    · exact hb.arr_lt i (by omega)
  · intro i hi
    rw [harr' i]
    have h1 : i ≠ sz - 1 := by omega
    simp only [h1, ↓reduceIte]
    split_ifs with hi0
    · subst hi0; rw [hpos' last]; simp
    · have hne1 : arr.getD i 0 ≠ last := fun h => h1 (hb.arr_inj (by omega) (by omega) h)
      have hne2 : arr.getD i 0 ≠ root := fun h => hi0 (hb.arr_inj (by omega) (by omega) h)
      rw [hpos' (arr.getD i 0)]
      simp only [hne1, hne2, ↓reduceIte]
      exact hb.pos_arr i (by omega)
  · intro i hge hi
    rw [harr' i]
    by_cases h1 : i = sz - 1
    · simp [h1]
    · have h2 : i ≠ 0 := by omega
      simp only [h1, h2, ↓reduceIte]
      exact hb.tail_zero i (by omega) hi
  · intro v hv
    rw [hpos' v]
    split_ifs with hv1 hv2
    · right; subst hv1
      refine ⟨by omega, ?_⟩
      rw [show 1 - 1 = 0 by omega, harr' 0]
      simp [show (0 : ℕ) ≠ sz - 1 by omega]
    · left; rfl
    · rcases hb.pos_spec v hv with h0 | ⟨hle, ha⟩
      · left; exact h0
      · right
        have hp_ne_sz : pos.getD v 0 ≠ sz := by
          intro hc; rw [hc] at ha; exact hv1 ha.symm
        have hp_ne_1 : pos.getD v 0 ≠ 1 := by
          intro hc; rw [hc] at ha; simp at ha; exact hv2 ha.symm
        have hp_pos : pos.getD v 0 ≠ 0 := by
          intro h0; rw [h0] at ha; simp at ha; exact hv2 ha.symm
        refine ⟨by omega, ?_⟩
        rw [harr' (pos.getD v 0 - 1)]
        simp only [show pos.getD v 0 - 1 ≠ sz - 1 by omega, show pos.getD v 0 - 1 ≠ 0 by omega,
          ↓reduceIte]
        exact ha
  · constructor
    · intro i hipos hi hpar_ne0
      rw [harr' ((i - 1) / 2), harr' i]
      simp only [show (i - 1) / 2 ≠ sz - 1 by omega, hpar_ne0,
        show i ≠ sz - 1 by omega, show i ≠ 0 by omega, ↓reduceIte]
      exact ho i hipos (by omega)
    · intro h0; omega
  · intro x
    rw [hpos' x]
    split_ifs with hx1 hx2
    · subst hx1
      have hpa : pos.getD last 0 = sz - 1 + 1 := hb.pos_arr (sz - 1) (by omega)
      rw [hpa]
      simp [Ne.symm hrl]
    · subst hx2; simp
    · simp [hx2]

end NegSSSP.Dijkstra
