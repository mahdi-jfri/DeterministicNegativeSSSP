module

public import NegSSSP.Dijkstra.Heap
public import WordRAM.Sep.Tactic
public import WordRAM.Sep.CostSpec
public import WordRAM.Syntax
public import WordRAM.Cost.Dominated

/-!
# Binary min-heap `heapSiftUp` procedure

Restores the min-heap order after inserting a leaf or decreasing a key at index `idx` by
repeatedly swapping with the parent `(idx - 1) >>> 1` while `dist[arr[idx]] < dist[arr[parent]]`.
Maintains `HeapBij` at every iteration and runs in `O(log₂ n + 1)` steps.
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace NegSSSP.Dijkstra

/-- Sift the element at index `idx` up in the 0-based indexed binary min-heap `(arrP, posP)` with
keys in `distP`. Returns the final index. -/
wram_def heapSiftUp (arrP, posP, distP, idx) {
  go := 1
  while go {
    if idx == 0 {
      go := 0
    } else {
      par := (idx - 1) >>> 1
      v := mem[arrP + idx]
      u := mem[arrP + par]
      dv := mem[distP + v]
      du := mem[distP + u]
      if dv < du {
        mem[arrP + idx] := u
        mem[arrP + par] := v
        mem[posP + u] := idx + 1
        mem[posP + v] := par + 1
        idx := par
      } else {
        go := 0
      }
    }
  }
  return idx
}

/-- Specification of `heapSiftUp`: from `HeapBij` and `HeapOrdExceptUp` at `idx0`, restores full
`HeapOrd` while keeping `HeapBij` and heap membership unchanged. -/
def heapSiftUpSpec (w : ℕ) : Spec (ℕ × ℕ × List ℕ × List ℕ × List ℕ × ℕ) where
  pre := fun (n, sz, arr, pos, dist, idx0) args =>
    ⨆ (arrP : ℕ) (posP : ℕ) (distP : ℕ),
      ⌜args = [arrP, posP, distP, idx0] ∧ n + 1 < 2 ^ w ∧ dist.length = n ∧ idx0 < sz ∧
        HeapBij n sz arr pos ∧ HeapOrdExceptUp sz arr dist idx0⌝ *
      Assn.list arrP arr * Assn.list posP pos * Assn.list distP dist
  post := fun (n, sz, _, pos, dist, idx0) args _ =>
    ⨆ (arrP : ℕ) (posP : ℕ) (distP : ℕ) (arr' : List ℕ) (pos' : List ℕ),
      ⌜args = [arrP, posP, distP, idx0] ∧ HeapBij n sz arr' pos' ∧ HeapOrd sz arr' dist ∧
        (∀ x, pos'.getD x 0 = 0 ↔ pos.getD x 0 = 0)⌝ *
      Assn.list arrP arr' * Assn.list posP pos' * Assn.list distP dist

/-- Explicit step bound for `heapSiftUp`. -/
def heapSiftUpCost (n : ℕ) : ℕ := 90 * Nat.log 2 n + 110

theorem heapSiftUp_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some heapSiftUp) :
    Meets w p f ((heapSiftUpSpec w).withCost fun x _ => heapSiftUpCost x.1) := by
  sep_enter ⟨n, sz, arr, pos, dist, idx0⟩ with hnw hdl hidx0 hbij hord
  have hlog0 : Nat.log 2 (idx0 + 1) ≤ Nat.log 2 n :=
    Nat.log_mono_right (by have := hbij.sz_le; wr_omega)
  sep_run
  sep_while (fun (s : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ) =>
      (⟨[arrP, posP, distP, s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1,
          s.2.2.2.2.2.2.1],
        s.2.1 ≤ 1 ∧ s.1 < sz ∧ HeapBij n sz s.2.2.2.2.2.2.2.1 s.2.2.2.2.2.2.2.2 ∧
        (s.2.1 = 1 → HeapOrdExceptUp sz s.2.2.2.2.2.2.2.1 dist s.1) ∧
        (s.2.1 = 0 → HeapOrd sz s.2.2.2.2.2.2.2.1 dist) ∧
        (∀ x, s.2.2.2.2.2.2.2.2.getD x 0 = 0 ↔ pos.getD x 0 = 0),
        90 * (Nat.log 2 (s.1 + 1) + s.2.1) + 10,
        [Assn.list arrP s.2.2.2.2.2.2.2.1, Assn.list posP s.2.2.2.2.2.2.2.2,
          Assn.list distP dist]⟩ : SInv))
    (fun s => Nat.log 2 (s.1 + 1) + s.2.1)
    from (idx0, 1, 0, 0, 0, 0, 0, arr, pos) with ⟨idx, go, parR, vR, uR, dvR, duR, arrC, posC⟩
  · have hgo1 : go = 1 := by wr_omega
    have hordU : HeapOrdExceptUp sz arrC dist idx := hinv_3 hgo1
    have hlenA : arrC.length = n := hinv_2.arr_len
    have hlenP : posC.length = n := hinv_2.pos_len
    have hsz : sz ≤ n := hinv_2.sz_le
    sep_step
    · -- `idx == 0`: done
      have hordF : HeapOrd sz arrC dist := (hcond_1 ▸ hordU).to_ord_zero
      sep_run
    · -- `idx > 0`
      have hidx_pos : 0 < idx := by wr_omega
      have hp_lt : (idx - 1) / 2 < idx := parent_lt hidx_pos
      have hp_sz : (idx - 1) / 2 < sz := lt_trans hp_lt hinv_1
      have hsr : (idx - 1) >>> 1 = (idx - 1) / 2 := by
        rw [Nat.shiftRight_eq_div_pow, pow_one]
      have hv_eq : arrC.getD idx 0 = arrC[idx]'(by wr_omega) :=
        List.getD_eq_getElem _ _ (by wr_omega)
      have hu_eq : arrC.getD ((idx - 1) / 2) 0 = arrC[(idx - 1) / 2]'(by wr_omega) :=
        List.getD_eq_getElem _ _ (by wr_omega)
      have hv_lt : arrC[idx]'(by wr_omega) < n := hv_eq ▸ hinv_2.arr_lt idx hinv_1
      have hu_lt : arrC[(idx - 1) / 2]'(by wr_omega) < n := hu_eq ▸ hinv_2.arr_lt ((idx - 1) / 2) hp_sz
      sep_step
      rw [hsr] at hpar
      subst hpar
      sep_step
      sep_step
      subst hu
      sep_step
      subst hdv
      sep_step
      sep_step
      · -- `dv < du`: swap and continue
        have hlt_getD : dist.getD (arrC.getD idx 0) 0 <
            dist.getD (arrC.getD ((idx - 1) / 2) 0) 0 := by
          rw [hv_eq, hu_eq, List.getD_eq_getElem _ _ (by wr_omega),
            List.getD_eq_getElem _ _ (by wr_omega)]
          wr_omega
        obtain ⟨hbij', hmem'⟩ := hinv_2.swap hinv_1 hp_sz (by wr_omega)
        have hord' := hordU.swap_parent hinv_2 hidx_pos hinv_1 hlt_getD
        have hlog_dec := log2_parent_add_one hidx_pos
        sep_run
        · rw [← hv_eq, ← hu_eq]; exact hbij'
        · intro _; rw [← hv_eq, ← hu_eq]; exact hord'
        · intro x; rw [← hv_eq, ← hu_eq, hmem' x, hinv_5 x]
      · -- `du ≤ dv`: done
        have hge_getD : dist.getD (arrC.getD ((idx - 1) / 2) 0) 0 ≤
            dist.getD (arrC.getD idx 0) 0 := by
          rw [hv_eq, hu_eq, List.getD_eq_getElem _ _ (by wr_omega),
            List.getD_eq_getElem _ _ (by wr_omega)]
          wr_omega
        have hordF : HeapOrd sz arrC dist := hordU.to_ord_ge hidx_pos hge_getD
        sep_run
  · -- Loop exit (`go = 0`)
    have hordF : HeapOrd sz arrC dist := hinv_4 rfl
    sep_run
  · simp only [heapSiftUpCost]; push_cast; wr_omega

theorem heapSiftUp_meetsO {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some heapSiftUp) :
    MeetsO w p f (heapSiftUpSpec w) fun x _ => Nat.log 2 x.1 + 1 :=
  MeetsO.of_meets (heapSiftUp_meets hp) ⟨110, fun _ => by simp only [heapSiftUpCost]; wr_omega⟩

end NegSSSP.Dijkstra
