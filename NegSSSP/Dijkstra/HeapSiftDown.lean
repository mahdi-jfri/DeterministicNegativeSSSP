module

public import NegSSSP.Dijkstra.Heap
public import WordRAM.Sep.Tactic
public import WordRAM.Sep.CostSpec
public import WordRAM.Syntax
public import WordRAM.Cost.Dominated

/-!
# Binary min-heap `heapBestChild` and `heapSiftDown` procedures

* `heapBestChild (arrP, distP, sz, idx)` returns the index of the smaller-key child of `idx`
  (assuming `2 * idx + 1 < sz`), in `O(1)` steps.
* `heapSiftDown (bestP) (arrP, posP, distP, sz, idx)` restores min-heap order from
  `HeapOrdExceptDown` at `idx` by repeatedly swapping with the smaller-key child, in
  `O(log₂ n + 1)` steps.
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace NegSSSP.Dijkstra

/-! ### `heapBestChild` -/

/-- Return the smaller-key child of `idx` in `arrP[0 .. sz - 1]` (given `2 * idx + 1 < sz`). -/
wram_def heapBestChild (arrP, distP, sz, idx) {
  l := idx + idx + 1
  r := l + 1
  best := l
  if r < sz {
    vl := mem[arrP + l]
    vr := mem[arrP + r]
    dl := mem[distP + vl]
    dr := mem[distP + vr]
    if dr < dl {
      best := r
    }
  }
  return best
}

/-- Specification of `heapBestChild`. -/
def heapBestChildSpec (w : ℕ) : Spec (ℕ × ℕ × List ℕ × List ℕ × ℕ) where
  pre := fun (n, sz, arr, dist, idx) args =>
    ⨆ (arrP : ℕ) (distP : ℕ),
      ⌜args = [arrP, distP, sz, idx] ∧ 2 * n + 2 < 2 ^ w ∧
        arr.length = n ∧ dist.length = n ∧ sz ≤ n ∧
        (∀ i < sz, arr.getD i 0 < n) ∧ 2 * idx + 1 < sz⌝ *
      Assn.list arrP arr * Assn.list distP dist
  post := fun (_, sz, arr, dist, idx) args best =>
    ⨆ (arrP : ℕ) (distP : ℕ),
      ⌜args = [arrP, distP, sz, idx] ∧
        (best = 2 * idx + 1 ∨ best = 2 * idx + 2) ∧ best < sz ∧
        (∀ c, 0 < c → c < sz → (c - 1) / 2 = idx →
          dist.getD (arr.getD best 0) 0 ≤ dist.getD (arr.getD c 0) 0)⌝ *
      Assn.list arrP arr * Assn.list distP dist

/-- Explicit step bound for `heapBestChild`. -/
def heapBestChildCost : ℕ := 65

theorem heapBestChild_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some heapBestChild) :
    Meets w p f ((heapBestChildSpec w).withCost fun _ _ => heapBestChildCost) := by
  sep_enter ⟨n, sz, arr, dist, idx⟩ with hnw hal hdl hsz halt hl
  have hl_eq : arr.getD (2 * idx + 1) 0 = arr[2 * idx + 1]'(by wr_omega) :=
    List.getD_eq_getElem _ _ (by wr_omega)
  have hvl_lt : arr[2 * idx + 1]'(by wr_omega) < n := hl_eq ▸ halt (2 * idx + 1) hl
  sep_step
  have hl_def : l = 2 * idx + 1 := by wr_omega
  subst hl_def
  sep_step
  have hr_def : r = 2 * idx + 2 := by wr_omega
  subst hr_def
  sep_step
  subst hbest
  sep_step
  · -- `r < sz`
    have hr_sz : 2 * idx + 2 < sz := by wr_omega
    have hr_eq : arr.getD (2 * idx + 2) 0 = arr[2 * idx + 2]'(by wr_omega) :=
      List.getD_eq_getElem _ _ (by wr_omega)
    have hvr_lt : arr[2 * idx + 2]'(by wr_omega) < n := hr_eq ▸ halt (2 * idx + 2) hr_sz
    sep_run
    · simp only [heapBestChildCost]; wr_omega
    · intro c hc0 hc hcp
      rw [hbest]
      rcases child_cases hcp hc0 with rfl | rfl
      · rw [hl_eq, hr_eq, List.getD_eq_getElem _ _ (by wr_omega),
          List.getD_eq_getElem _ _ (by wr_omega)]
        subst hvl hvr; wr_omega
      · exact le_rfl
    · simp only [heapBestChildCost]; wr_omega
    · intro c hc0 hc hcp
      rcases child_cases hcp hc0 with rfl | rfl
      · exact le_rfl
      · rw [hl_eq, hr_eq, List.getD_eq_getElem _ _ (by wr_omega),
          List.getD_eq_getElem _ _ (by wr_omega)]
        subst hvl hvr; wr_omega
  · -- `sz ≤ r`: only left child exists
    sep_run
    · simp only [heapBestChildCost]; wr_omega
    · intro c hc0 hc hcp
      rcases child_cases hcp hc0 with rfl | rfl
      · exact le_rfl
      · wr_omega

/-! ### `heapSiftDown` -/

/-- Sift the element at `idx` down in the 0-based indexed binary min-heap `(arrP, posP)` with keys
in `distP` and size `sz`. Returns the final index. -/
wram_def heapSiftDown (bestP : ℕ) (arrP, posP, distP, sz, idx) {
  go := 1
  while go {
    l := idx + idx + 1
    if l < sz {
      best := bestP(arrP, distP, sz, idx)
      vi := mem[arrP + idx]
      vb := mem[arrP + best]
      di := mem[distP + vi]
      db := mem[distP + vb]
      if db < di {
        mem[arrP + idx] := vb
        mem[arrP + best] := vi
        mem[posP + vb] := idx + 1
        mem[posP + vi] := best + 1
        idx := best
      } else {
        go := 0
      }
    } else {
      go := 0
    }
  }
  return idx
}

/-- Specification of `heapSiftDown`: from `HeapBij` and `HeapOrdExceptDown` at `idx0`, restores
full `HeapOrd` while keeping `HeapBij` and heap membership unchanged. -/
def heapSiftDownSpec (w : ℕ) : Spec (ℕ × ℕ × List ℕ × List ℕ × List ℕ × ℕ) where
  pre := fun (n, sz, arr, pos, dist, idx0) args =>
    ⨆ (arrP : ℕ) (posP : ℕ) (distP : ℕ),
      ⌜args = [arrP, posP, distP, sz, idx0] ∧ 2 * n + 2 < 2 ^ w ∧ dist.length = n ∧ idx0 < sz ∧
        HeapBij n sz arr pos ∧ HeapOrdExceptDown sz arr dist idx0⌝ *
      Assn.list arrP arr * Assn.list posP pos * Assn.list distP dist
  post := fun (n, sz, _, pos, dist, idx0) args _ =>
    ⨆ (arrP : ℕ) (posP : ℕ) (distP : ℕ) (arr' : List ℕ) (pos' : List ℕ),
      ⌜args = [arrP, posP, distP, sz, idx0] ∧ HeapBij n sz arr' pos' ∧ HeapOrd sz arr' dist ∧
        (∀ x, pos'.getD x 0 = 0 ↔ pos.getD x 0 = 0)⌝ *
      Assn.list arrP arr' * Assn.list posP pos' * Assn.list distP dist

/-- Explicit step bound for `heapSiftDown` (parameterized by `K` of `heapBestChild`). -/
def heapSiftDownCost (K n : ℕ) : ℕ := (K + 95) * Nat.log 2 n + (K + 115)

theorem heapSiftDown_meets {w : ℕ} {p : Program} {f bestP K : ℕ}
    (hp : p.procs[f]? = some (heapSiftDown bestP))
    (hbest : Meets w p bestP ((heapBestChildSpec w).withCost fun _ _ => K)) :
    Meets w p f ((heapSiftDownSpec w).withCost fun x _ => heapSiftDownCost K x.1) := by
  sep_enter ⟨n, sz, arr, pos, dist, idx0⟩ with hnw hdl hidx0 hbij hord
  have hlog0 : Nat.log 2 sz ≤ Nat.log 2 n := Nat.log_mono_right hbij.sz_le
  sep_run
  sep_while (fun (s : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ) =>
      (⟨[arrP, posP, distP, sz, s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1,
          s.2.2.2.2.2.1, s.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.1],
        s.2.1 ≤ 1 ∧ s.1 < sz ∧ HeapBij n sz s.2.2.2.2.2.2.2.2.1 s.2.2.2.2.2.2.2.2.2 ∧
        (s.2.1 = 1 → HeapOrdExceptDown sz s.2.2.2.2.2.2.2.2.1 dist s.1) ∧
        (s.2.1 = 0 → HeapOrd sz s.2.2.2.2.2.2.2.2.1 dist) ∧
        (∀ x, s.2.2.2.2.2.2.2.2.2.getD x 0 = 0 ↔ pos.getD x 0 = 0),
        (((K + 95) * (Nat.log 2 sz - Nat.log 2 (s.1 + 1) + s.2.1) + 10 : ℕ) : ℤ),
        [Assn.list arrP s.2.2.2.2.2.2.2.2.1, Assn.list posP s.2.2.2.2.2.2.2.2.2,
          Assn.list distP dist]⟩ : SInv))
    (fun s => Nat.log 2 sz - Nat.log 2 (s.1 + 1) + s.2.1)
    from (idx0, 1, 0, 0, 0, 0, 0, 0, arr, pos)
    with ⟨idx, go, lR, bestR, viR, vbR, diR, dbR, arrC, posC⟩
  · have hgo1 : go = 1 := by wr_omega
    subst hgo1
    have hordD : HeapOrdExceptDown sz arrC dist idx := hinv_3 rfl
    have hlenA : arrC.length = n := hinv_2.arr_len
    have hlenP : posC.length = n := hinv_2.pos_len
    have hsz : sz ≤ n := hinv_2.sz_le
    sep_step
    sep_step
    · -- `l < sz`: call `heapBestChild`
      have hl_sz : 2 * idx + 1 < sz := by wr_omega
      have halt : ∀ i < sz, arrC.getD i 0 < n := hinv_2.arr_lt
      sep_step from (n, sz, arrC, dist, idx) with hb_cases hb_sz hb_min
      have hbi_eq : arrC.getD idx 0 = arrC[idx]'(by wr_omega) :=
        List.getD_eq_getElem _ _ (by wr_omega)
      have hbb_eq : arrC.getD best 0 = arrC[best]'(by wr_omega) :=
        List.getD_eq_getElem _ _ (by wr_omega)
      have hvi_lt : arrC[idx]'(by wr_omega) < n := hbi_eq ▸ hinv_2.arr_lt idx hinv_1
      have hvb_lt : arrC[best]'(by wr_omega) < n := hbb_eq ▸ hinv_2.arr_lt best hb_sz
      have hb_par : (best - 1) / 2 = idx := by rcases hb_cases with rfl | rfl <;> wr_omega
      have hb_pos : 0 < best := by rcases hb_cases with rfl | rfl <;> wr_omega
      have hb_ne : idx ≠ best := by rcases hb_cases with rfl | rfl <;> wr_omega
      have hlog_child : Nat.log 2 (best + 1) = Nat.log 2 (idx + 1) + 1 := by
        rcases hb_cases with rfl | rfl
        · exact log2_left_child idx
        · exact log2_right_child idx
      have hlog_le : Nat.log 2 (best + 1) ≤ Nat.log 2 sz :=
        Nat.log_mono_right (by wr_omega)
      sep_step
      sep_step
      sep_step
      sep_step
      sep_step
      · -- `db < di`: swap and continue
        have hlt_getD : dist.getD (arrC.getD best 0) 0 < dist.getD (arrC.getD idx 0) 0 := by
          rw [hbi_eq, hbb_eq, List.getD_eq_getElem _ _ (by wr_omega),
            List.getD_eq_getElem _ _ (by wr_omega)]
          wr_omega
        obtain ⟨hbij', hmem'⟩ := hinv_2.swap hinv_1 hb_sz hb_ne
        have hord' := hordD.swap_child hinv_2 hb_sz hb_par hb_pos hb_min hlt_getD
        dsimp only at hbij' hmem' hord'
        rw [hbi_eq, hbb_eq] at hbij' hmem' hord'
        have hsub : Nat.log 2 sz - Nat.log 2 (idx + 1) + 1 =
            (Nat.log 2 sz - Nat.log 2 (best + 1) + 1) + 1 := by wr_omega
        sep_run
        · rw [hsub, Nat.mul_add_one]; push_cast; wr_omega
        · intro x; rw [hmem' x, hinv_5 x]
      · -- `di ≤ db`: done
        have hle_getD : dist.getD (arrC.getD idx 0) 0 ≤ dist.getD (arrC.getD best 0) 0 := by
          rw [hbi_eq, hbb_eq, List.getD_eq_getElem _ _ (by wr_omega),
            List.getD_eq_getElem _ _ (by wr_omega)]
          wr_omega
        have hordF : HeapOrd sz arrC dist := hordD.to_ord_le_children hb_min hle_getD
        sep_run
    · -- `sz ≤ l`: no children, done
      have hordF : HeapOrd sz arrC dist := hordD.to_ord_no_left (by wr_omega)
      sep_run
  · -- Loop exit (`go = 0`)
    have hordF : HeapOrd sz arrC dist := hinv_4 rfl
    sep_run
  · have hmul : (K + 95) * (Nat.log 2 sz - Nat.log 2 (idx0 + 1) + 1) ≤
        (K + 95) * (Nat.log 2 n + 1) :=
      Nat.mul_le_mul_left _ (by wr_omega)
    rw [Nat.mul_add_one] at hmul
    simp only [heapSiftDownCost]
    have hmul' : (((K + 95) * (Nat.log 2 sz - Nat.log 2 (idx0 + 1) + 1) : ℕ) : ℤ) ≤
        (((K + 95) * Nat.log 2 n + (K + 95) : ℕ) : ℤ) := by exact_mod_cast hmul
    push_cast at hmul' ⊢
    wr_omega

theorem heapBestChild_meetsO {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some heapBestChild) :
    MeetsO w p f (heapBestChildSpec w) fun _ _ => 1 :=
  MeetsO.of_meets (heapBestChild_meets hp) ⟨heapBestChildCost, fun _ => by dsimp only; wr_omega⟩

theorem heapSiftDown_meetsO {w : ℕ} {p : Program} {f bestP : ℕ}
    (hp : p.procs[f]? = some (heapSiftDown bestP))
    (hbest : p.procs[bestP]? = some heapBestChild) :
    MeetsO w p f (heapSiftDownSpec w) fun x _ => Nat.log 2 x.1 + 1 :=
  MeetsO.of_meets (heapSiftDown_meets hp (heapBestChild_meets hbest))
    ⟨heapBestChildCost + 115, fun _ => by simp only [heapSiftDownCost, heapBestChildCost]; wr_omega⟩

end NegSSSP.Dijkstra
