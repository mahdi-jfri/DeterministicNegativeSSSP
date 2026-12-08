module

public import NegSSSP.Dijkstra.HeapSiftUp
public import NegSSSP.Dijkstra.HeapSiftDown

/-!
# Binary min-heap `heapPush` and `heapPop` procedures

* `heapPush (siftUpP) (arrP, posP, distP, sz, v)` inserts a fresh vertex `v` (`pos[v] = 0`) into
  the heap of size `sz < n`, returning `sz + 1`, in `O(log₂ n + 1)` steps.
* `heapPop (siftDownP) (arrP, posP, distP, sz)` removes and returns the minimum-key vertex
  `arr[0]` from a nonempty heap (`0 < sz`), maintaining `HeapBij` (with unused tail zeroed) and
  `HeapOrd`, in `O(log₂ n + 1)` steps.
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace NegSSSP.Dijkstra

/-! ### `heapPush` -/

/-- Insert vertex `v` (not currently in the heap) at slot `sz` and sift up. Returns `sz + 1`. -/
wram_def heapPush (siftUpP : ℕ) (arrP, posP, distP, sz, v) {
  mem[arrP + sz] := v
  mem[posP + v] := sz + 1
  r := siftUpP(arrP, posP, distP, sz)
  return sz + 1
}

/-- Specification of `heapPush`. -/
def heapPushSpec (w : ℕ) : Spec (ℕ × ℕ × List ℕ × List ℕ × List ℕ × ℕ) where
  pre := fun (n, sz, arr, pos, dist, v) args =>
    ⨆ (arrP : ℕ) (posP : ℕ) (distP : ℕ),
      ⌜args = [arrP, posP, distP, sz, v] ∧ n + 1 < 2 ^ w ∧ dist.length = n ∧
        v < n ∧ pos.getD v 0 = 0 ∧ sz < n ∧ HeapBij n sz arr pos ∧ HeapOrd sz arr dist⌝ *
      Assn.list arrP arr * Assn.list posP pos * Assn.list distP dist
  post := fun (n, sz, _, pos, dist, v) args ret =>
    ⨆ (arrP : ℕ) (posP : ℕ) (distP : ℕ) (arr' : List ℕ) (pos' : List ℕ),
      ⌜args = [arrP, posP, distP, sz, v] ∧ ret = sz + 1 ∧
        HeapBij n (sz + 1) arr' pos' ∧ HeapOrd (sz + 1) arr' dist ∧
        (∀ x, pos'.getD x 0 = 0 ↔ x ≠ v ∧ pos.getD x 0 = 0)⌝ *
      Assn.list arrP arr' * Assn.list posP pos' * Assn.list distP dist

/-- Explicit step bound for `heapPush` (with callee cost `T n`). -/
def heapPushCost (T : ℕ → ℕ) (n : ℕ) : ℕ := T n + 35

theorem heapPush_meets {w : ℕ} {p : Program} {f siftUpP : ℕ} {T : ℕ → ℕ}
    (hp : p.procs[f]? = some (heapPush siftUpP))
    (hsift : Meets w p siftUpP ((heapSiftUpSpec w).withCost fun x _ => T x.1)) :
    Meets w p f ((heapPushSpec w).withCost fun x _ => heapPushCost T x.1) := by
  sep_enter ⟨n, sz, arr, pos, dist, v⟩ with hnw hdl hv hpos0 hsz hbij hord
  have hlenA : arr.length = n := hbij.arr_len
  have hlenP : pos.length = n := hbij.pos_len
  obtain ⟨hbij1, hord1, hmem1⟩ := heapPush_pre hbij hord hv hpos0 hsz
  sep_step
  sep_step
  sep_step from (n, sz + 1, arr.set sz v, pos.set v (sz + 1), dist, sz) with hbij2 hord2 hmem2
  sep_run
  · simp only [heapPushCost]; push_cast; wr_omega
  · intro x; rw [hmem2 x, hmem1 x]

theorem heapPush_meetsO {w : ℕ} {p : Program} {f siftUpP : ℕ}
    (hp : p.procs[f]? = some (heapPush siftUpP))
    (hsift : p.procs[siftUpP]? = some heapSiftUp) :
    MeetsO w p f (heapPushSpec w) fun x _ => Nat.log 2 x.1 + 1 :=
  MeetsO.of_meets (heapPush_meets hp (heapSiftUp_meets hsift))
    ⟨145, fun _ => by simp only [heapPushCost, heapSiftUpCost]; wr_omega⟩

/-! ### `heapPop` -/

/-- Remove and return the minimum-key vertex `arr[0]` from a nonempty heap of size `sz`. -/
wram_def heapPop (siftDownP : ℕ) (arrP, posP, distP, sz) {
  root := mem[arrP + 0]
  mem[posP + root] := 0
  sz := sz - 1
  if sz {
    last := mem[arrP + sz]
    mem[arrP + 0] := last
    mem[posP + last] := 1
    mem[arrP + sz] := 0
    r := siftDownP(arrP, posP, distP, sz, 0)
  } else {
    mem[arrP + 0] := 0
  }
  return root
}

/-- Specification of `heapPop`. -/
def heapPopSpec (w : ℕ) : Spec (ℕ × ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (n, sz, arr, pos, dist) args =>
    ⨆ (arrP : ℕ) (posP : ℕ) (distP : ℕ),
      ⌜args = [arrP, posP, distP, sz] ∧ 2 * n + 2 < 2 ^ w ∧ dist.length = n ∧
        0 < sz ∧ HeapBij n sz arr pos ∧ HeapOrd sz arr dist⌝ *
      Assn.list arrP arr * Assn.list posP pos * Assn.list distP dist
  post := fun (n, sz, arr, pos, dist) args root =>
    ⨆ (arrP : ℕ) (posP : ℕ) (distP : ℕ) (arr' : List ℕ) (pos' : List ℕ),
      ⌜args = [arrP, posP, distP, sz] ∧ root = arr.getD 0 0 ∧ root < n ∧
        (∀ i < sz, dist.getD root 0 ≤ dist.getD (arr.getD i 0) 0) ∧
        HeapBij n (sz - 1) arr' pos' ∧ HeapOrd (sz - 1) arr' dist ∧
        (∀ x, pos'.getD x 0 = 0 ↔ x = root ∨ pos.getD x 0 = 0)⌝ *
      Assn.list arrP arr' * Assn.list posP pos' * Assn.list distP dist

/-- Explicit step bound for `heapPop` (with callee cost `T n`). -/
def heapPopCost (T : ℕ → ℕ) (n : ℕ) : ℕ := T n + 70

theorem heapPop_meets {w : ℕ} {p : Program} {f siftDownP : ℕ} {T : ℕ → ℕ}
    (hp : p.procs[f]? = some (heapPop siftDownP))
    (hsift : Meets w p siftDownP ((heapSiftDownSpec w).withCost fun x _ => T x.1)) :
    Meets w p f ((heapPopSpec w).withCost fun x _ => heapPopCost T x.1) := by
  sep_enter ⟨n, sz, arr, pos, dist⟩ with hnw hdl hsz_pos hbij hord
  have hlenA : arr.length = n := hbij.arr_len
  have hlenP : pos.length = n := hbij.pos_len
  have hsz_le : sz ≤ n := hbij.sz_le
  have hroot_eq : arr.getD 0 0 = arr[0]'(by wr_omega) := List.getD_eq_getElem _ _ (by wr_omega)
  have hroot_lt : arr[0]'(by wr_omega) < n := hroot_eq ▸ hbij.arr_lt 0 hsz_pos
  have hmin : ∀ i < sz, dist.getD (arr.getD 0 0) 0 ≤ dist.getD (arr.getD i 0) 0 :=
    fun i hi => hord.root_min hi
  sep_step
  sep_step
  sep_step
  sep_step
  · -- `sz - 1 ≠ 0`, i.e., `2 ≤ sz`
    have hsz2 : 2 ≤ sz := by wr_omega
    have hlast_eq : arr.getD (sz - 1) 0 = arr[sz - 1]'(by wr_omega) :=
      List.getD_eq_getElem _ _ (by wr_omega)
    have hlast_lt : arr[sz - 1]'(by wr_omega) < n := hlast_eq ▸ hbij.arr_lt (sz - 1) (by wr_omega)
    obtain ⟨hbij1, hord1, hmem1⟩ := heapPop_ge_two hbij hord hsz2
    rw [hroot_eq, hlast_eq] at hbij1 hmem1
    rw [hlast_eq] at hord1
    sep_step
    sep_step
    sep_step
    sep_step
    sep_step
    sep_step
    sep_step
    sep_step
    sep_step from (n, sz - 1, (arr.set 0 arr[sz - 1]).set (sz - 1) 0,
        (pos.set arr[0] 0).set arr[sz - 1] 1, dist, 0) with hbij2 hord2 hmem2
    sep_run
    · simp only [heapPopCost]; push_cast; wr_omega
    · intro i hi; rw [← hroot_eq]; exact hmin i hi
    · intro x; rw [hmem2 x, hmem1 x]
  · -- `sz - 1 = 0`, i.e., `sz = 1`
    have hsz1 : sz = 1 := by wr_omega
    subst hsz1
    obtain ⟨hbij1, hord1, hall0⟩ := heapPop_one (dist := dist) hbij
    sep_run
    · simp only [heapPopCost]; push_cast; wr_omega
    · intro i hi; rw [← hroot_eq]; exact hmin i hi
    · rw [← hroot_eq]; exact hbij1
    · intro x
      rw [← hroot_eq, hall0 x]
      simp only [true_iff]
      by_cases hxr : x = arr.getD 0 0
      · left; exact hxr
      · right
        have hpos0 := hall0 x
        rw [getD_set_ne' hxr] at hpos0
        exact hpos0

theorem heapPop_meetsO {w : ℕ} {p : Program} {f siftDownP bestP : ℕ}
    (hp : p.procs[f]? = some (heapPop siftDownP))
    (hsift : p.procs[siftDownP]? = some (heapSiftDown bestP))
    (hbest : p.procs[bestP]? = some heapBestChild) :
    MeetsO w p f (heapPopSpec w) fun x _ => Nat.log 2 x.1 + 1 :=
  MeetsO.of_meets (heapPop_meets hp (heapSiftDown_meets hsift (heapBestChild_meets hbest)))
    ⟨heapBestChildCost + 185, fun _ => by
      simp only [heapPopCost, heapSiftDownCost, heapBestChildCost]; wr_omega⟩

end NegSSSP.Dijkstra
