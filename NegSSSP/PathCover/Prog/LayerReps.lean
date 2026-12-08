module

public import NegSSSP.PathCover.Prog.LayerMath

/-!
# WordRAM procedures for representative table construction and cleanup (`layeredProj`)

This file implements and verifies the two representative-map helper procedures used by
`Layer2` and `Layer3`:

* `layerAddReps`: scans a layer's representative pair list `repIn` (at vertex offset `off`),
  records first-seen representatives in `mark` (`mark[v] := off + r + 1`) and appends `(v, off + r)`
  to `repOut`, in `O(|reps| + 1)`.
* `clearRepMarks`: clears `mark[v] := 0` for every vertex `v` in `repOut`, restoring `mark` to all
  zeros in `O(|outReps| + 1)`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std NegSSSP.Graph NegSSSP.Wram

namespace NegSSSP.PathCover

/-- Scan `repIn` (`repInLen` pairs `(v, r)`) for a layer at vertex offset `off`.
For each `(v, r)` with `mark[v] == 0`, set `mark[v] := off + r + 1` and append `(v, off + r)`
to `repOut` at pair index `k`. Returns the updated pair count `k`. -/
wram_def layerAddReps (repIn, repInLen, off, mark, repOut, repCur) {
  k := repCur
  for j in 0 .. repInLen {
    v := mem[repIn + j + j]
    r := mem[repIn + j + j + 1]
    mv := mem[mark + v]
    if mv == 0 {
      mem[mark + v] := off + r + 1
      mem[repOut + k + k] := v
      mem[repOut + k + k + 1] := off + r
      k := k + 1
    }
  }
  return k
}

/-- Specification of `layerAddReps`. -/
def layerAddRepsSpec (w : ℕ) :
    Spec (ℕ × ℕ × (ℕ → Option ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ) × ℕ) where
  pre := fun (n, off, acc, prevReps, reps, repCap) args =>
    ⨆ (repIn : ℕ) (mark : ℕ) (repOut : ℕ),
      ⌜args = [repIn, reps.length, off, mark, repOut, prevReps.length] ∧
        (reps.map Prod.fst).Nodup ∧
        (∀ p ∈ reps, p.1 < n ∧ off + p.2 + 1 < 2 ^ w) ∧
        (∀ v y, acc v = some y → y + 1 < 2 ^ w) ∧
        prevReps.length + reps.length ≤ repCap ∧
        repOut + 2 * repCap < 2 ^ w ∧
        repIn + 2 * reps.length ≤ 2 ^ w ∧
        1 < 2 ^ w⌝ *
        Assn.list repIn (repCells reps) *
        Assn.list mark (repMarkArr n acc) *
        Assn.list repOut (repCells prevReps ++ List.replicate (2 * (repCap - prevReps.length)) 0)
  post := fun (n, off, acc, prevReps, reps, repCap) args ret =>
    ⨆ (repIn : ℕ) (mark : ℕ) (repOut : ℕ),
      let newReps := prevReps ++ appendNewReps off acc reps
      ⌜args = [repIn, reps.length, off, mark, repOut, prevReps.length] ∧
        ret = newReps.length⌝ *
        Assn.list repIn (repCells reps) *
        Assn.list mark (repMarkArr n (addRepsFold off acc reps)) *
        Assn.list repOut (repCells newReps ++ List.replicate (2 * (repCap - newReps.length)) 0)

attribute [local irreducible] repMarkArr repCells in
theorem layerAddReps_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some layerAddReps) :
    Meets w p f ((layerAddRepsSpec w).withCost fun x _ => 80 * x.2.2.2.2.1.length + 25) := by
  sep_enter ⟨n, off, acc, prevReps, reps, repCap⟩
    with hnd hreps hacc hcap hrepOut hrepIn hw1
  sep_step
  sep_for (fun j (t : ℕ × ℕ × ℕ) =>
    let curAcc := addRepsFold off acc (reps.take j)
    let curReps := prevReps ++ appendNewReps off acc (reps.take j)
    ⟨[repIn, reps.length, off, mark, repOut, prevReps.length, curReps.length, j, t.1, t.2.1, t.2.2],
      j ≤ reps.length,
      65 * (reps.length - j) + 10,
      [Assn.list repIn (repCells reps),
       Assn.list mark (repMarkArr n curAcc),
       Assn.list repOut (repCells curReps ++ List.replicate (2 * (repCap - curReps.length)) 0)]⟩)
    with t
  · have hj_lt : j < reps.length := hhi
    have htake_succ : reps.take (j + 1) = reps.take j ++ [reps[j]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hj_lt]; rfl
    have hcurLen_le : (prevReps ++ appendNewReps off acc (reps.take j)).length ≤
        prevReps.length + j := by
      simp only [List.length_append]
      have h1 := appendNewReps_length_le off acc (reps.take j)
      have h2 : (reps.take j).length = j := by simp [hj_lt.le]
      omega
    have hcell_len : (repCells reps).length = 2 * reps.length := length_repCells reps
    have hrep_j : reps[j].1 < n ∧ off + reps[j].2 + 1 < 2 ^ w :=
      hreps reps[j] (List.getElem_mem hj_lt)
    have hfst : (repCells reps)[j + j]'(by omega) = reps[j].1 := by
      have h2 : j + j = 2 * j := by omega
      simp only [h2]
      rw [repCells_getElem_fst hj_lt (by omega)]
      simp [hj_lt]
    have hsnd : (repCells reps)[j + j + 1]'(by omega) = reps[j].2 := by
      have h2 : j + j = 2 * j := by omega
      simp only [h2]
      rw [repCells_getElem_snd hj_lt (by omega)]
      simp [hj_lt]
    have hacc_j : addRepsFold off acc (reps.take j) reps[j].1 = acc reps[j].1 :=
      addRepsFold_take_getElem hnd hj_lt
    have hmv_eq : (repMarkArr n (addRepsFold off acc (reps.take j)))[reps[j].1]'(by
        rw [length_repMarkArr]; exact hrep_j.1) =
        match acc reps[j].1 with | none => 0 | some y => y + 1 := by
      rw [repMarkArr_getElem, hacc_j]; cases acc reps[j].1 <;> rfl
    sep_step -- v := mem[repIn + j + j]
    sep_step -- r := mem[repIn + j + j + 1]
    have hv_eq : v = reps[j].1 := by rw [hv, hfst]
    have hr_eq : r = reps[j].2 := by rw [hr, hsnd]
    have hv_lt : v < n := by rw [hv_eq]; exact hrep_j.1
    sep_step -- mv := mem[mark + v]
    have hmv_val : mv = match acc reps[j].1 with | none => 0 | some y => y + 1 := by
      rw [hmv]; convert hmv_eq using 1; congr 1
    cases hacc_case : acc reps[j].1 with
    | none =>
      rw [hacc_case] at hmv_val
      dsimp only at hmv_val
      subst hmv_val
      have hfold_eq : addRepsFold off acc (reps.take (j + 1)) =
          fun x => if x = reps[j].1 then some (off + reps[j].2) else
            addRepsFold off acc (reps.take j) x := by
        rw [htake_succ, addRepsFold_append, addRepsFold_singleton]
        funext x
        simp only [addRepStep]
        by_cases hx : x = reps[j].1
        · subst hx; simp [hacc_j, hacc_case]
        · cases addRepsFold off acc (reps.take j) x <;> simp [hx]
      have hnew_eq : appendNewReps off acc (reps.take (j + 1)) =
          appendNewReps off acc (reps.take j) ++ [(reps[j].1, off + reps[j].2)] := by
        rw [htake_succ]
        simp only [appendNewReps, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
          hacc_case]
      have hmark_set : (repMarkArr n (addRepsFold off acc (reps.take j))).set reps[j].1
          (off + reps[j].2 + 1) = repMarkArr n (addRepsFold off acc (reps.take (j + 1))) := by
        rw [repMarkArr_set_some hrep_j.1, hfold_eq]
      have hcells_set :
          let curReps := prevReps ++ appendNewReps off acc (reps.take j)
          let nextReps := prevReps ++ appendNewReps off acc (reps.take (j + 1))
          ((repCells curReps ++ List.replicate (2 * (repCap - curReps.length)) 0).set
            (curReps.length + curReps.length) reps[j].1).set
            (curReps.length + curReps.length + 1) (off + reps[j].2) =
          repCells nextReps ++ List.replicate (2 * (repCap - nextReps.length)) 0 := by
        intro curReps nextReps
        have hcur_le : curReps.length ≤ prevReps.length + j := hcurLen_le
        have hlen_c : (repCells curReps).length = curReps.length + curReps.length := by
          rw [length_repCells]; omega
        have hrep_sub : 2 * (repCap - curReps.length) = 2 * repCap - (repCells curReps).length := by
          rw [length_repCells]; omega
        have hnext_eq : nextReps = curReps ++ [(reps[j].1, off + reps[j].2)] := by
          simp [curReps, nextReps, hnew_eq, List.append_assoc]
        have hnext_cells : repCells nextReps = repCells curReps ++ [reps[j].1, off + reps[j].2] := by
          rw [hnext_eq, repCells_append]; simp [repCells]
        have hnext_sub : 2 * (repCap - nextReps.length) =
            2 * repCap - ((repCells curReps).length + 2) := by
          rw [hnext_eq, List.length_append, List.length_singleton, length_repCells]; omega
        rw [hrep_sub, ← hlen_c, set_pair_append_replicate (by rw [length_repCells]; omega),
          ← hnext_cells, ← hnext_sub]
      have hro_lt : off + r + 1 < 2 ^ w := by rw [hr_eq]; exact hrep_j.2
      sep_run
      · rw [hv_eq, hr_eq]; exact hmark_set
      · rw [hv_eq, hr_eq]; exact hcells_set
      · simp [hnew_eq]; omega
    | some y₀ =>
      rw [hacc_case] at hmv_val
      dsimp only at hmv_val
      subst hmv_val
      have hfold_eq : addRepsFold off acc (reps.take (j + 1)) =
          addRepsFold off acc (reps.take j) := by
        rw [htake_succ, addRepsFold_append, addRepsFold_singleton]
        funext x
        simp only [addRepStep]
        by_cases hx : x = reps[j].1
        · subst hx; simp [hacc_j, hacc_case]
        · cases addRepsFold off acc (reps.take j) x <;> simp [hx]
      have hnew_eq : appendNewReps off acc (reps.take (j + 1)) =
          appendNewReps off acc (reps.take j) := by
        rw [htake_succ]
        simp only [appendNewReps, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
          hacc_case, List.append_nil]
      sep_step
      · simp at hcond
      · sep_run
        · rw [hfold_eq]
        · rw [hnew_eq]
        · rw [hnew_eq]
  · sep_run
  · simp [appendNewReps]
  · simp [appendNewReps]

/-- Clear every vertex appearing in `repPtr` (`repLen` pairs) back to `0` in `mark`. -/
wram_def clearRepMarks (repPtr, repLen, mark) {
  for j in 0 .. repLen {
    v := mem[repPtr + j + j]
    mem[mark + v] := 0
  }
  return 0
}

/-- Specification of `clearRepMarks`: clears `repMarkArr n rep` back to `List.replicate n 0`
using any pair list `reps` covering all `v` with `(rep v).isSome`. -/
def clearRepMarksSpec (w : ℕ) : Spec (ℕ × (ℕ → Option ℕ) × List (ℕ × ℕ)) where
  pre := fun (n, rep, reps) args =>
    ⨆ (repPtr : ℕ) (mark : ℕ),
      ⌜args = [repPtr, reps.length, mark] ∧
        (∀ p ∈ reps, p.1 < n) ∧
        (∀ v y, rep v = some y → v ∈ reps.map Prod.fst) ∧
        repPtr + 2 * reps.length ≤ 2 ^ w ∧
        1 < 2 ^ w⌝ *
        Assn.list repPtr (repCells reps) *
        Assn.list mark (repMarkArr n rep)
  post := fun (n, _, reps) args ret =>
    ⨆ (repPtr : ℕ) (mark : ℕ),
      ⌜args = [repPtr, reps.length, mark] ∧ ret = 0⌝ *
        Assn.list repPtr (repCells reps) *
        Assn.list mark (List.replicate n 0)

attribute [local irreducible] repMarkArr repCells in
theorem clearRepMarks_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some clearRepMarks) :
    Meets w p f ((clearRepMarksSpec w).withCost fun x _ => 35 * x.2.2.length + 15) := by
  sep_enter ⟨n, rep, reps⟩ with hlt hcov hfit hw1
  sep_for (fun j (t : ℕ) =>
    let curRep : ℕ → Option ℕ := fun u =>
      if u ∈ (reps.take j).map Prod.fst then none else rep u
    ⟨[repPtr, reps.length, mark, j, t], j ≤ reps.length, 22 * (reps.length - j) + 5,
      [Assn.list repPtr (repCells reps), Assn.list mark (repMarkArr n curRep)]⟩) with t
  · have hj_lt : j < reps.length := hhi
    have hcell_len : (repCells reps).length = 2 * reps.length := length_repCells reps
    have hfst : (repCells reps)[j + j]'(by omega) = reps[j].1 := by
      have h2 : j + j = 2 * j := by omega
      simp only [h2]
      rw [repCells_getElem_fst hj_lt (by omega)]
      simp [hj_lt]
    have hv_lt : reps[j].1 < n := hlt reps[j] (List.getElem_mem hj_lt)
    have htake_succ : reps.take (j + 1) = reps.take j ++ [reps[j]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hj_lt]; rfl
    have hset : (repMarkArr n (fun u => if u ∈ (reps.take j).map Prod.fst then none else rep u)).set
        reps[j].1 0 =
        repMarkArr n (fun u => if u ∈ (reps.take (j + 1)).map Prod.fst then none else rep u) := by
      rw [repMarkArr_set_zero hv_lt]
      congr 1; funext u
      have hmem_iff : (u ∈ (reps.take (j + 1)).map Prod.fst) ↔
          (u ∈ (reps.take j).map Prod.fst ∨ u = reps[j].1) := by
        rw [htake_succ, List.map_append, List.map_singleton, List.mem_append, List.mem_singleton]
      rw [if_congr hmem_iff rfl rfl]
      by_cases hu : u = reps[j].1 <;> simp [hu]
    sep_step
    have hv_eq : v = reps[j].1 := by rw [hv, hfst]
    sep_run
    rw [hv_eq]; exact hset
  · sep_run
    have hnone : (fun u => if u ∈ (reps.take reps.length).map Prod.fst then none else rep u) =
        fun _ => none := by
      funext u
      rw [List.take_of_length_le le_rfl]
      cases hru : rep u with
      | none => simp
      | some y => simp [hcov u y hru]
    rw [hnone, repMarkArr_none]

end NegSSSP.PathCover
