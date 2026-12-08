module

public import WordRAM.Std.Adjacency
public import NegSSSP.Wram.GraphLayout

/-!
# Building weighted adjacency arrays from edge lists and `G.encode`

This file provides linear-time `O(n + m + 1)` word-RAM procedures for constructing weighted CSR
adjacency arrays (`wadj`, `wadjNat`, `wadjIn`), reusing `WordRAM.Std.adjBuild`:

* `buildWAdj`: given three parallel arrays `us, vs, ws` of length `m` (tails `< n`, heads, and
  arbitrary weight words), builds the CSR arrays `(o, b, wt)` by calling `adjBuild` on the
  `(tail, edgeIndex)` pairs and scattering `vs` and `ws` through the resulting permutation.
  This single procedure covers both `wadj` (signed zigzag weights), `wadjNat` (nonnegative `ℕ`
  weights), `wadjIn` (swapping `us` and `vs`), and graph reversal (`Reverse.lean`).
* `unpackEncode`: decodes `G.encode` (`n :: m :: edges`, 4 words per edge `[u, v, sign, mag]`)
  into three parallel arrays `us, vs, ws` of length `m` using `zOfSignMag`.
* `buildGraphFromEncode`: reads `G.encode` from memory and builds both the out-adjacency arrays
  `wadj` of `G` and the in-adjacency arrays `wadjIn` of `G` (`wadj` of `G.reverse`) in
  `O(n + m + 1)` steps.

All procedures are collected in `inputBuildMod : Module String`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace NegSSSP.Wram

/-! ### Indexed edge sorting (reusing `adjBuild`) -/

/-- Pair each edge's tail with its index `0, …, us.length - 1`, for `WordRAM.Std.adjBuild`. -/
def indexedTails (us : List ℕ) : List (ℕ × ℕ) :=
  (List.range us.length).map fun i => (us.getD i 0, i)

@[simp, sep_len] theorem length_indexedTails (us : List ℕ) :
    (indexedTails us).length = us.length := by
  simp [indexedTails]

theorem indexedTails_fst_lt {us : List ℕ} {n : ℕ} (hu : ∀ x ∈ us, x < n) :
    ∀ p ∈ indexedTails us, p.1 < n := by
  intro p hp
  simp only [indexedTails, List.mem_map, List.mem_range] at hp
  rcases hp with ⟨i, hi, rfl⟩
  rw [List.getD_eq_getElem _ _ hi]
  exact hu _ (List.getElem_mem hi)

theorem indexedTails_snd_lt {us : List ℕ} : ∀ p ∈ indexedTails us, p.2 < us.length := by
  intro p hp
  simp only [indexedTails, List.mem_map, List.mem_range] at hp
  rcases hp with ⟨i, hi, rfl⟩
  exact hi

theorem adjOf_indexedTails_lt {us : List ℕ} {u idx : ℕ} (h : idx ∈ adjOf (indexedTails us) u) :
    idx < us.length := by
  simp only [adjOf, List.mem_map, List.mem_filter] at h
  rcases h with ⟨p, ⟨hp, _⟩, rfl⟩
  exact indexedTails_snd_lt p hp

theorem targets_indexedTails_lt {us : List ℕ} {n idx : ℕ}
    (h : idx ∈ targets n (adjOf (indexedTails us))) : idx < us.length := by
  simp only [targets, List.mem_flatMap, List.mem_range] at h
  rcases h with ⟨_, _, hi⟩
  exact adjOf_indexedTails_lt hi

private theorem list_range_map_getD {α : Type*} (d : α) (l : List α) :
    (List.range l.length).map (fun i => l.getD i d) = l := by
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  simp only [List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem _ _ h₂]

private theorem adjOf_indexedTails_map {α : Type*} (d : α) (E : List α) (tail : α → ℕ)
    (u : ℕ) :
    (adjOf (indexedTails (E.map tail)) u).map (fun i => E.getD i d) =
      E.filter (fun e => tail e = u) := by
  have h1 : adjOf (indexedTails (E.map tail)) u =
      (List.range E.length).filter (fun i => decide (tail (E.getD i d) = u)) := by
    simp only [adjOf, indexedTails, List.length_map, List.filter_map, List.map_map]
    have hfilt : (List.range E.length).filter
        ((fun e : ℕ × ℕ => decide (e.1 = u)) ∘ fun i => ((E.map tail).getD i 0, i)) =
        (List.range E.length).filter (fun i => decide (tail (E.getD i d) = u)) := by
      apply List.filter_congr; intro i hi
      have hlt : i < E.length := List.mem_range.mp hi
      have hlt' : i < (E.map tail).length := by simpa using hlt
      simp only [Function.comp_apply]
      rw [List.getD_eq_getElem _ _ hlt', List.getElem_map, List.getD_eq_getElem _ _ hlt]
    rw [hfilt]
    exact List.map_id _
  rw [h1]
  have h2 : ((List.range E.length).filter fun i => decide (tail (E.getD i d) = u)).map
      (fun i => E.getD i d) =
      ((List.range E.length).map (fun i => E.getD i d)).filter (fun e => decide (tail e = u)) := by
    rw [List.filter_map]; rfl
  rw [h2, list_range_map_getD]

/-- Relation between `indexedTails` of `G`'s edge tails and `outAdj G` / `wTargets G`. -/
theorem indexedTails_graph_eq (G : Graph) :
    let us := G.edges.map fun e => e.1
    let vs := G.edges.map fun e => e.2.1
    let ws := G.edges.map fun e => encInt e.2.2
    let idxAdj := adjOf (indexedTails us)
    offsets G.n idxAdj = offsets G.n (outAdj G) ∧
      (targets G.n idxAdj).map (fun i => vs.getD i 0) = targets G.n (outAdj G) ∧
      (targets G.n idxAdj).map (fun i => ws.getD i 0) = wTargets G := by
  intro us vs ws idxAdj
  have hmap_v : ∀ u, (idxAdj u).map (fun i => vs.getD i 0) = outAdj G u := by
    intro u
    have hm := adjOf_indexedTails_map (0, 0, (0 : ℤ)) G.edges Prod.fst u
    have hcongr : (idxAdj u).map (fun i => vs.getD i 0) =
        ((idxAdj u).map (fun i => G.edges.getD i (0, 0, 0))).map (fun e => e.2.1) := by
      rw [List.map_map]
      apply List.map_congr_left; intro i hi
      have hlt : i < G.edges.length := by simpa [us] using adjOf_indexedTails_lt hi
      have hlt' : i < vs.length := by simpa [vs] using hlt
      simp only [Function.comp_apply]
      rw [List.getD_eq_getElem _ _ hlt', List.getD_eq_getElem _ _ hlt]
      simp [vs]
    rw [hcongr, hm]
    simp [outAdj, outEdges, List.map_map]
  have hmap_w : ∀ u, (idxAdj u).map (fun i => ws.getD i 0) = (outWts G u).map encInt := by
    intro u
    have hm := adjOf_indexedTails_map (0, 0, (0 : ℤ)) G.edges Prod.fst u
    have hcongr : (idxAdj u).map (fun i => ws.getD i 0) =
        ((idxAdj u).map (fun i => G.edges.getD i (0, 0, 0))).map (fun e => encInt e.2.2) := by
      rw [List.map_map]
      apply List.map_congr_left; intro i hi
      have hlt : i < G.edges.length := by simpa [us] using adjOf_indexedTails_lt hi
      have hlt' : i < ws.length := by simpa [ws] using hlt
      simp only [Function.comp_apply]
      rw [List.getD_eq_getElem _ _ hlt', List.getD_eq_getElem _ _ hlt]
      simp [ws]
    rw [hcongr, hm]
    simp [outWts, outEdges, List.map_map]
  have hlen : ∀ u, (idxAdj u).length = (outAdj G u).length := by
    intro u; rw [← hmap_v u, List.length_map]
  have hstart : ∀ u, start idxAdj u = start (outAdj G) u := by
    intro u
    simp only [start]
    congr 1; apply List.map_congr_left; intro z _; exact hlen z
  refine ⟨?_, ?_, ?_⟩
  · simp only [offsets]
    apply List.map_congr_left; intro u _; exact hstart u
  · simp only [targets, List.map_flatMap]
    apply List.flatMap_congr; intro u _; exact hmap_v u
  · simp only [targets, wTargets, List.map_flatMap]
    apply List.flatMap_congr; intro u _; exact hmap_w u

/-- Same as `indexedTails_graph_eq` for nonnegative `ℕ` weights (`wTargetsNat`). -/
theorem indexedTails_graph_nat_eq (G : Graph) :
    let us := G.edges.map fun e => e.1
    let ws := G.edges.map fun e => e.2.2.toNat
    let idxAdj := adjOf (indexedTails us)
    (targets G.n idxAdj).map (fun i => ws.getD i 0) = wTargetsNat G := by
  intro us ws idxAdj
  simp only [targets, wTargetsNat, List.map_flatMap]
  apply List.flatMap_congr; intro u _
  have hm := adjOf_indexedTails_map (0, 0, (0 : ℤ)) G.edges Prod.fst u
  have hcongr : (idxAdj u).map (fun i => ws.getD i 0) =
      ((idxAdj u).map (fun i => G.edges.getD i (0, 0, 0))).map (fun e => e.2.2.toNat) := by
    rw [List.map_map]
    apply List.map_congr_left; intro i hi
    have hlt : i < G.edges.length := by simpa [us] using adjOf_indexedTails_lt hi
    have hlt' : i < ws.length := by simpa [ws] using hlt
    simp only [Function.comp_apply]
    rw [List.getD_eq_getElem _ _ hlt', List.getD_eq_getElem _ _ hlt]
    simp [ws]
  rw [hcongr, hm]
  simp [outWts, outEdges, List.map_map]

/-! ### Step 1: Build `(us[i], i)` pair array -/

/-- Fill `pairs[2*i] := us[i]` and `pairs[2*i + 1] := i` for `i = 0, …, m - 1`. -/
wram_def makeIndexedPairs (us, pairs, m) {
  for i in 0 .. m {
    mem[pairs + i + i] := mem[us + i]
    mem[pairs + i + i + 1] := i
  }
  return 0
}

def makeIndexedPairsSpec : Spec (List ℕ) where
  pre us args := ⨆ (uAddr : ℕ) (pAddr : ℕ),
    ⌜args = [uAddr, pAddr, us.length]⌝ *
      Assn.list uAddr us * Assn.list pAddr (List.replicate (us.length + us.length) 0)
  post us args v := ⨆ (uAddr : ℕ) (pAddr : ℕ),
    ⌜args = [uAddr, pAddr, us.length] ∧ v = 0⌝ *
      Assn.list uAddr us * Assn.list pAddr (edgeCells (indexedTails us))

private theorem edgeCells_indexedTails_take_succ {us : List ℕ} {i : ℕ} (hi : i < us.length) :
    ((edgeCells (indexedTails (us.take i)) ++ List.replicate (2 * (us.length - i)) 0).set
        (i + i) us[i]).set (i + i + 1) i =
      edgeCells (indexedTails (us.take (i + 1))) ++ List.replicate (2 * (us.length - (i + 1))) 0 := by
  have hlen1 : (edgeCells (indexedTails (us.take i))).length = i + i := by
    rw [length_edgeCells, length_indexedTails, List.length_take, Nat.min_eq_left hi.le]
  have hrem : 2 * (us.length - i) = 2 + 2 * (us.length - (i + 1)) := by omega
  have htake : indexedTails (us.take (i + 1)) = indexedTails (us.take i) ++ [(us[i], i)] := by
    simp only [indexedTails, List.length_take, Nat.min_eq_left (Nat.succ_le_of_lt hi),
      Nat.min_eq_left hi.le, List.range_succ, List.map_append, List.map_singleton]
    congr 1
    · apply List.map_congr_left; intro j hj
      have hj' : j < i := List.mem_range.mp hj
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)]
      simp
    · rw [List.getD_eq_getElem _ _ (by simp; omega)]; simp
  have hec : edgeCells (indexedTails (us.take (i + 1))) =
      edgeCells (indexedTails (us.take i)) ++ [us[i], i] := by
    rw [htake]; simp [edgeCells]
  rw [hec, hrem, List.replicate_add]
  have hrep2 : List.replicate 2 0 = [0, 0] := rfl
  rw [hrep2, List.set_append_right _ _ (by rw [hlen1]), hlen1, Nat.sub_self]
  simp only [List.cons_append, List.nil_append, List.set_cons_zero]
  rw [List.set_append_right _ _ (by rw [hlen1]; omega), hlen1,
    show i + i + 1 - (i + i) = 1 by omega]
  simp [List.append_assoc]

theorem makeIndexedPairs_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some makeIndexedPairs) :
    Meets w p f (makeIndexedPairsSpec.withCost fun us _ => 35 * us.length + 15) := by
  sep_enter us
  have h0 : List.replicate (us.length + us.length) 0 =
      edgeCells (indexedTails (us.take 0)) ++ List.replicate (2 * (us.length - 0)) 0 := by
    simp [indexedTails, edgeCells, show us.length + us.length = 2 * us.length by omega]
  sep_apply (congrArg (Assn.list pAddr) h0)
  sep_for fun i => ⟨[uAddr, pAddr, us.length, i], i ≤ us.length, 25 * (us.length - i) + 5,
    [Assn.list uAddr us,
     Assn.list pAddr (edgeCells (indexedTails (us.take i)) ++
       List.replicate (2 * (us.length - i)) 0)]⟩
  · have hlen : (edgeCells (indexedTails (us.take i))).length = i + i := by
      rw [length_edgeCells, length_indexedTails, List.length_take, Nat.min_eq_left hhi.le]
    sep_run
    exact edgeCells_indexedTails_take_succ hhi
  · sep_run

theorem makeIndexedPairs_meetsO {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some makeIndexedPairs) :
    MeetsO w p f makeIndexedPairsSpec fun us _ => us.length + 1 :=
  MeetsO.of_meets (makeIndexedPairs_meets hw hp) ⟨35, fun _ => by dsimp; wr_omega⟩

/-! ### Step 2: Scatter heads and weights along the index permutation -/

/-- For each `k < m`, copy `vs[edgeIdx[k]]` to `b[k]` and `ws[edgeIdx[k]]` to `wt[k]`. -/
wram_def scatterPairs (edgeIdx, vs, ws, b, wt, m) {
  for k in 0 .. m {
    idx := mem[edgeIdx + k]
    mem[b + k] := mem[vs + idx]
    mem[wt + k] := mem[ws + idx]
  }
  return 0
}

def scatterPairsSpec : Spec (List ℕ × List ℕ × List ℕ) where
  pre := fun (idxs, vs, ws) args => ⨆ (eAddr : ℕ) (vAddr : ℕ) (wAddr : ℕ) (bAddr : ℕ) (wtAddr : ℕ),
    ⌜args = [eAddr, vAddr, wAddr, bAddr, wtAddr, idxs.length] ∧
      vs.length = idxs.length ∧ ws.length = idxs.length ∧
      (∀ i ∈ idxs, i < idxs.length)⌝ *
      Assn.list eAddr idxs * Assn.list vAddr vs * Assn.list wAddr ws *
      Assn.list bAddr (List.replicate idxs.length 0) * Assn.list wtAddr (List.replicate idxs.length 0)
  post := fun (idxs, vs, ws) args v => ⨆ (eAddr : ℕ) (vAddr : ℕ) (wAddr : ℕ) (bAddr : ℕ) (wtAddr : ℕ),
    ⌜args = [eAddr, vAddr, wAddr, bAddr, wtAddr, idxs.length] ∧ v = 0⌝ *
      Assn.list eAddr idxs * Assn.list vAddr vs * Assn.list wAddr ws *
      Assn.list bAddr (idxs.map fun i => vs.getD i 0) *
      Assn.list wtAddr (idxs.map fun i => ws.getD i 0)

private theorem set_map_take_replicate {idxs vs : List ℕ} {k : ℕ}
    (hk : k < idxs.length) (hvi : idxs[k] < vs.length) :
    ((idxs.map fun i => vs.getD i 0).take k ++ List.replicate (idxs.length - k) 0).set k
        vs[idxs[k]] =
      (idxs.map fun i => vs.getD i 0).take (k + 1) ++ List.replicate (idxs.length - (k + 1)) 0 := by
  have h1 : (idxs.map fun i => vs.getD i 0).take (k + 1) =
      (idxs.map fun i => vs.getD i 0).take k ++ [vs[idxs[k]]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using hk)]
    simp only [List.getElem_map, Option.toList_some]
    rw [List.getD_eq_getElem _ _ hvi]
  have hrem : idxs.length - k = 1 + (idxs.length - (k + 1)) := by omega
  rw [h1, hrem, List.replicate_add]
  have hlt : ((idxs.map fun i => vs.getD i 0).take k).length = k := by simp; omega
  rw [List.set_append_right _ _ (by omega), hlt, Nat.sub_self]
  simp [List.append_assoc]

theorem scatterPairs_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some scatterPairs) :
    Meets w p f (scatterPairsSpec.withCost fun x _ => 40 * x.1.length + 20) := by
  sep_enter ⟨idxs, vs, ws⟩ with hvlen hwlen hlt
  have h0b : List.replicate idxs.length 0 =
      (idxs.map fun i => vs.getD i 0).take 0 ++ List.replicate (idxs.length - 0) 0 := by simp
  have h0w : List.replicate idxs.length 0 =
      (idxs.map fun i => ws.getD i 0).take 0 ++ List.replicate (idxs.length - 0) 0 := by simp
  sep_apply (congrArg (Assn.list bAddr) h0b)
  sep_apply (congrArg (Assn.list wtAddr) h0w)
  sep_for (fun k (idx : ℕ) => ⟨[eAddr, vAddr, wAddr, bAddr, wtAddr, idxs.length, k, idx],
      k ≤ idxs.length, 30 * (idxs.length - k) + 5,
      [Assn.list eAddr idxs, Assn.list vAddr vs, Assn.list wAddr ws,
       Assn.list bAddr ((idxs.map fun i => vs.getD i 0).take k ++
         List.replicate (idxs.length - k) 0),
       Assn.list wtAddr ((idxs.map fun i => ws.getD i 0).take k ++
         List.replicate (idxs.length - k) 0)]⟩) with idx
  · have hidx : idxs[k]'hhi < idxs.length := hlt _ (List.getElem_mem hhi)
    sep_run
    · exact set_map_take_replicate hhi (by omega)
    · exact set_map_take_replicate hhi (by omega)
  · sep_run

theorem scatterPairs_meetsO {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some scatterPairs) :
    MeetsO w p f scatterPairsSpec fun x _ => x.1.length + 1 :=
  MeetsO.of_meets (scatterPairs_meets hw hp) ⟨40, fun _ => by dsimp; wr_omega⟩

/-! ### Step 3: Build weighted CSR arrays from parallel arrays `(us, vs, ws)` -/

/-- Build weighted CSR arrays from three parallel edge arrays `(us, vs, ws)` of length `m` using
`n + 1 + 5 * m` cells from the tank at `h`:
* `pairs` (scratch) at `h` (`2 * m` cells),
* `offsets` at `h + 2 * m` (`n + 1` cells),
* `edgeIdx` (scratch) at `h + 2 * m + n + 1` (`m` cells),
* `targets` at `h + n + 1 + 3 * m` (`m` cells),
* `weights` at `h + n + 1 + 4 * m` (`m` cells),
returning the new heap pointer `h + n + 1 + 5 * m`. -/
wram_def buildWAdj (pairP adjP scatP : ℕ) (us, vs, ws, n, m, h) {
  x := pairP(us, h, m)
  o := h + m + m
  h1 := adjP(h, n, m, o)
  x := scatP(o + n + 1, vs, ws, h1, h1 + m, m)
  return h1 + m + m
}

/-- Specification of `buildWAdj` for arbitrary parallel arrays `(us, vs, ws)`. -/
def buildWAdjSpec (w : ℕ) : Spec (ℕ × List ℕ × List ℕ × List ℕ × ℕ) where
  pre := fun (n, us, vs, ws, r) args => ⨆ (uAddr : ℕ) (vAddr : ℕ) (wAddr : ℕ) (h : ℕ),
    ⌜args = [uAddr, vAddr, wAddr, n, us.length, h] ∧
      vs.length = us.length ∧ ws.length = us.length ∧
      (∀ u ∈ us, u < n) ∧ h + n + 1 + 5 * us.length < 2 ^ w⌝ *
      Assn.list uAddr us * Assn.list vAddr vs * Assn.list wAddr ws *
      Assn.tank h (n + 1 + 5 * us.length + r)
  post := fun (n, us, vs, ws, r) args v => ⨆ (uAddr : ℕ) (vAddr : ℕ) (wAddr : ℕ) (h : ℕ),
    ⌜args = [uAddr, vAddr, wAddr, n, us.length, h] ∧ v = h + n + 1 + 5 * us.length⌝ *
      Assn.list uAddr us * Assn.list vAddr vs * Assn.list wAddr ws *
      Assn.list (h + 2 * us.length) (offsets n (adjOf (indexedTails us))) *
      Assn.list (h + n + 1 + 3 * us.length)
        ((targets n (adjOf (indexedTails us))).map fun i => vs.getD i 0) *
      Assn.list (h + n + 1 + 4 * us.length)
        ((targets n (adjOf (indexedTails us))).map fun i => ws.getD i 0) *
      Assn.tank (h + (n + 1 + 5 * us.length)) r

def buildWAdjCost (n m : ℕ) : ℕ := 175 * m + 35 * n + 200

theorem buildWAdj_meets {w : ℕ} {p : Program} {f pairP adjP scatP : ℕ}
    (hp : p.procs[f]? = some (buildWAdj pairP adjP scatP))
    (hpair : Meets w p pairP (makeIndexedPairsSpec.withCost fun us _ => 35 * us.length + 15))
    (hadj : Meets w p adjP ((adjBuildSpec w).withCost fun x _ => adjBuildCost x.1 x.2.1.length))
    (hscat : Meets w p scatP (scatterPairsSpec.withCost fun x _ => 40 * x.1.length + 20)) :
    Meets w p f ((buildWAdjSpec w).withCost fun x _ => buildWAdjCost x.1 x.2.1.length) := by
  sep_enter ⟨n, us, vs, ws, r⟩ with hvlen hwlen hult hfit
  have hsplit1 : n + 1 + 5 * us.length + r =
      (us.length + us.length) + (n + 1 + (indexedTails us).length + (us.length + us.length + r)) := by
    rw [length_indexedTails]; omega
  sep_apply (congrArg (Assn.tank h) hsplit1)
  sep_apply Assn.tank_take h (us.length + us.length)
    (n + 1 + (indexedTails us).length + (us.length + us.length + r))
  have hidx_len : (indexedTails us).length = us.length := length_indexedTails us
  have hidx_lt : ∀ x ∈ indexedTails us, x.1 < n := indexedTails_fst_lt hult
  have hstart : start (adjOf (indexedTails us)) n = us.length := by
    rw [start_adjOf_eq hidx_lt, hidx_len]
  have htlen : (targets n (adjOf (indexedTails us))).length = us.length := by
    rw [length_targets, hstart]
  sep_step
  sep_step
  sep_step from (n, indexedTails us, us.length + us.length + r)
  have hadj_unfold : Assn.adj (h + us.length + us.length) (h + us.length + us.length + n + 1) n
      (adjOf (indexedTails us)) =
      Assn.list (h + us.length + us.length) (offsets n (adjOf (indexedTails us))) *
        Assn.list (h + us.length + us.length + n + 1) (targets n (adjOf (indexedTails us))) := rfl
  sep_apply hadj_unfold
  sep_apply Assn.tank_take (h + us.length + us.length + (n + 1 + (indexedTails us).length))
    (us.length + us.length) r
  sep_apply list_replicate_split (h + us.length + us.length + (n + 1 + (indexedTails us).length))
    us.length us.length
  have hmem : ∀ i ∈ targets n (adjOf (indexedTails us)),
      i < (targets n (adjOf (indexedTails us))).length := fun i hi => by
    rw [htlen]; exact targets_indexedTails_lt hi
  sep_step from (targets n (adjOf (indexedTails us)), vs, ws)
  sep_run
  unfold buildWAdjCost adjBuildCost; rw [hidx_len, htlen]; push_cast; wr_omega

theorem buildWAdj_meetsO {w : ℕ} {p : Program} {f pairP adjP scatP : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some (buildWAdj pairP adjP scatP))
    (hpair : p.procs[pairP]? = some makeIndexedPairs)
    (hadj : Meets w p adjP ((adjBuildSpec w).withCost fun x _ => adjBuildCost x.1 x.2.1.length))
    (hscat : p.procs[scatP]? = some scatterPairs) :
    MeetsO w p f (buildWAdjSpec w) fun x _ => x.1 + x.2.1.length + 1 :=
  MeetsO.of_meets (buildWAdj_meets hp (makeIndexedPairs_meets hw hpair) hadj
      (scatterPairs_meets hw hscat))
    ⟨200, fun _ => by simp only [buildWAdjCost]; wr_omega⟩

/-- Free-memory specification for `buildWAdj` (paying the linear tank credits from cost). -/
def buildWAdjFreeSpec (w : ℕ) : Spec (ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (n, us, vs, ws) args => ⨆ (uAddr : ℕ) (vAddr : ℕ) (wAddr : ℕ) (h : ℕ),
    ⌜args = [uAddr, vAddr, wAddr, n, us.length, h] ∧
      vs.length = us.length ∧ ws.length = us.length ∧
      (∀ u ∈ us, u < n) ∧ h + n + 1 + 5 * us.length < 2 ^ w⌝ *
      Assn.list uAddr us * Assn.list vAddr vs * Assn.list wAddr ws *
      Assn.free h (n + 1 + 5 * us.length)
  post := fun (n, us, vs, ws) args v => ⨆ (uAddr : ℕ) (vAddr : ℕ) (wAddr : ℕ) (h : ℕ),
    ⌜args = [uAddr, vAddr, wAddr, n, us.length, h] ∧ v = h + n + 1 + 5 * us.length⌝ *
      Assn.list uAddr us * Assn.list vAddr vs * Assn.list wAddr ws *
      Assn.list (h + 2 * us.length) (offsets n (adjOf (indexedTails us))) *
      Assn.list (h + n + 1 + 3 * us.length)
        ((targets n (adjOf (indexedTails us))).map fun i => vs.getD i 0) *
      Assn.list (h + n + 1 + 4 * us.length)
        ((targets n (adjOf (indexedTails us))).map fun i => ws.getD i 0)

theorem buildWAdjFree_meets {w : ℕ} {p : Program} {f : ℕ}
    (hwad : Meets w p f ((buildWAdjSpec w).withCost fun x _ => buildWAdjCost x.1 x.2.1.length)) :
    Meets w p f ((buildWAdjFreeSpec w).withCost fun x _ =>
      buildWAdjCost x.1 x.2.1.length + (x.1 + 1 + 5 * x.2.1.length)) := by
  obtain ⟨body, hproc, ht⟩ := hwad
  refine ⟨body, hproc, fun ⟨n, us, vs, ws⟩ args =>
    ((ht (n, us, vs, ws, 0) args).mono_pre fun _ => ?_).mono_post fun _ _ => ?_⟩
  · refine Assn.mul_le_mul_of_le le_rfl ?_
    simp only [Spec.withCost, buildWAdjFreeSpec, buildWAdjSpec]
    rw [Assn.iSup_mul]; refine iSup_le fun uAddr => ?_
    rw [Assn.iSup_mul]; refine iSup_le fun vAddr => ?_
    rw [Assn.iSup_mul]; refine iSup_le fun wAddr => ?_
    rw [Assn.iSup_mul]; refine iSup_le fun h => ?_
    refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup_of_le uAddr (le_iSup_of_le vAddr
      (le_iSup_of_le wAddr (le_iSup_of_le h le_rfl)))) le_rfl)
    have htk : Assn.free h (n + 1 + 5 * us.length) *
        $ ((buildWAdjCost n us.length + (n + 1 + 5 * us.length) : ℕ) : ℤ) =
        Assn.tank h (n + 1 + 5 * us.length + 0) * $ (buildWAdjCost n us.length : ℤ) := by
      rw [Nat.add_zero, Assn.tank, Nat.cast_add, Assn.credits_add]; ac_rfl
    exact le_of_eq (by rw [mul_assoc, htk, ← mul_assoc])
  · simp only [Spec.withCost, buildWAdjFreeSpec, buildWAdjSpec]
    refine iSup_le fun uAddr => iSup_le fun vAddr => iSup_le fun wAddr => iSup_le fun h => ?_
    refine le_trans ?_ (le_iSup_of_le uAddr (le_iSup_of_le vAddr (le_iSup_of_le wAddr (le_iSup_of_le h le_rfl))))
    rw [Assn.tank, Assn.free_zero, Nat.cast_zero, Assn.credits_zero, mul_one, mul_one]

/-! ### Step 4: Unpack `G.encode` into `(us, vs, ws)` and build out + in arrays -/

/-- Unpack `G.encode` (`n, m, u_0, v_0, s_0, a_0, ...`) at `enc` into three arrays `us, vs, ws`
of length `m`, encoding each weight with `zOfSignMag`. -/
wram_def unpackEncode (zsmP : ℕ) (enc, us, vs, ws, m) {
  for i in 0 .. m {
    off := enc + 2 + i + i + i + i
    mem[us + i] := mem[off]
    mem[vs + i] := mem[off + 1]
    s := mem[off + 2]
    a := mem[off + 3]
    z := zsmP(s, a)
    mem[ws + i] := z
  }
  return 0
}

private theorem encode_flat_length (es : List (ℕ × ℕ × ℤ)) :
    (es.flatMap fun e => e.1 :: e.2.1 :: encodeInt e.2.2).length = 4 * es.length := by
  induction es with
  | nil => simp
  | cons e es ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, ih]
    have hlen := (encodeInt_to_encInt e.2.2).1
    omega

private theorem encode_length (G : Graph) : G.encode.length = 2 + 4 * G.m := by
  have hflat := encode_flat_length G.edges
  simp only [Graph.encode, List.length_cons, Graph.m] at hflat ⊢
  omega

private theorem encode_getD_edge {G : Graph} {i : ℕ} (hi : i < G.m) :
    let e := G.edges[i]'hi
    G.encode.getD (2 + 4 * i) 0 = e.1 ∧
    G.encode.getD (2 + 4 * i + 1) 0 = e.2.1 ∧
    [G.encode.getD (2 + 4 * i + 2) 0, G.encode.getD (2 + 4 * i + 3) 0] = encodeInt e.2.2 := by
  have haux : ∀ (es : List (ℕ × ℕ × ℤ)) (i : ℕ) (hi : i < es.length),
      let fl := es.flatMap fun e => e.1 :: e.2.1 :: encodeInt e.2.2
      fl.getD (4 * i) 0 = (es[i]'hi).1 ∧
      fl.getD (4 * i + 1) 0 = (es[i]'hi).2.1 ∧
      [fl.getD (4 * i + 2) 0, fl.getD (4 * i + 3) 0] = encodeInt (es[i]'hi).2.2 := by
    intro es
    induction es with
    | nil => intro i hi; simp at hi
    | cons e es ih =>
      intro i hi
      have hlen_e : (encodeInt e.2.2).length = 2 := (encodeInt_to_encInt e.2.2).1
      cases i with
      | zero =>
        refine ⟨by simp [List.flatMap_cons], by simp [List.flatMap_cons], ?_⟩
        simp only [Nat.mul_zero, Nat.zero_add, List.flatMap_cons, List.cons_append,
          List.getD_cons_succ, List.getElem_cons_zero]
        rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega)]
        unfold encodeInt
        split_ifs <;> rfl
      | succ i =>
        have hi' : i < es.length := Nat.lt_of_succ_lt_succ hi
        obtain ⟨h1, h2, h3⟩ := ih i hi'
        have step4 : ∀ k, ((e :: es).flatMap fun e => e.1 :: e.2.1 :: encodeInt e.2.2).getD (k + 4) 0 =
            (es.flatMap fun e => e.1 :: e.2.1 :: encodeInt e.2.2).getD k 0 := by
          intro k
          simp only [List.flatMap_cons, List.cons_append, List.getD_cons_succ]
          rw [List.getD_append_right _ _ _ _ (by omega), hlen_e]
          simp [show k + 2 - 2 = k by omega]
        refine ⟨?_, ?_, ?_⟩
        · rw [show 4 * (i + 1) = 4 * i + 4 by omega, step4]; exact h1
        · rw [show 4 * (i + 1) + 1 = (4 * i + 1) + 4 by omega, step4]; exact h2
        · rw [show 4 * (i + 1) + 2 = (4 * i + 2) + 4 by omega,
            show 4 * (i + 1) + 3 = (4 * i + 3) + 4 by omega, step4, step4]; exact h3
  obtain ⟨h1, h2, h3⟩ := haux G.edges i hi
  unfold Graph.encode
  rw [show 2 + 4 * i = 4 * i + 2 by omega, show 4 * i + 2 + 1 = (4 * i + 1) + 2 by omega,
    show 4 * i + 2 + 2 = (4 * i + 2) + 2 by omega, show 4 * i + 2 + 3 = (4 * i + 3) + 2 by omega]
  simp only [List.getD_cons_succ]
  exact ⟨h1, h2, h3⟩

private theorem encode_getElem_edge {G : Graph} {i : ℕ} (hi : i < G.m) :
    let e := G.edges[i]'hi
    G.encode[2 + 4 * i]'(by rw [encode_length]; omega) = e.1 ∧
    G.encode[2 + 4 * i + 1]'(by rw [encode_length]; omega) = e.2.1 ∧
    [G.encode[2 + 4 * i + 2]'(by rw [encode_length]; omega),
     G.encode[2 + 4 * i + 3]'(by rw [encode_length]; omega)] = encodeInt e.2.2 := by
  obtain ⟨h1, h2, h3⟩ := encode_getD_edge hi
  have hl := encode_length G
  rw [List.getD_eq_getElem _ _ (by omega)] at h1
  rw [List.getD_eq_getElem _ _ (by omega)] at h2
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at h3
  exact ⟨h1, h2, h3⟩

def unpackEncodeSpec (w : ℕ) : Spec Graph where
  pre G args := ⨆ (enc : ℕ) (uAddr : ℕ) (vAddr : ℕ) (wAddr : ℕ),
    ⌜args = [enc, uAddr, vAddr, wAddr, G.m] ∧ 2 < 2 ^ w ∧
      (∀ e ∈ G.edges, encInt e.2.2 < 2 ^ w)⌝ *
      Assn.list enc G.encode *
      Assn.list uAddr (List.replicate G.m 0) *
      Assn.list vAddr (List.replicate G.m 0) *
      Assn.list wAddr (List.replicate G.m 0)
  post G args v := ⨆ (enc : ℕ) (uAddr : ℕ) (vAddr : ℕ) (wAddr : ℕ),
    ⌜args = [enc, uAddr, vAddr, wAddr, G.m] ∧ v = 0⌝ *
      Assn.list enc G.encode *
      Assn.list uAddr (G.edges.map fun e => e.1) *
      Assn.list vAddr (G.edges.map fun e => e.2.1) *
      Assn.list wAddr (G.edges.map fun e => encInt e.2.2)

private theorem set_map_take_edge {α : Type*} (f : α → ℕ) {es : List α} {i : ℕ}
    (hi : i < es.length) :
    ((es.map f).take i ++ List.replicate (es.length - i) 0).set i (f es[i]) =
      (es.map f).take (i + 1) ++ List.replicate (es.length - (i + 1)) 0 := by
  have h1 : (es.map f).take (i + 1) = (es.map f).take i ++ [f es[i]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using hi)]; simp
  have hrem : es.length - i = 1 + (es.length - (i + 1)) := by omega
  rw [h1, hrem, List.replicate_add]
  have hlt : ((es.map f).take i).length = i := by simp; omega
  rw [List.set_append_right _ _ (by omega), hlt, Nat.sub_self]
  simp [List.append_assoc]

theorem unpackEncode_meets {w : ℕ} {p : Program} {f zsmP : ℕ}
    (hp : p.procs[f]? = some (unpackEncode zsmP))
    (hzsm : Meets w p zsmP ((zOfSignMagSpec w).withCost fun _ _ => 15)) :
    Meets w p f ((unpackEncodeSpec w).withCost fun G _ => 80 * G.m + 20) := by
  sep_enter G with hw hwt
  have helen := encode_length G
  have h0u : List.replicate G.m 0 = (G.edges.map fun e => e.1).take 0 ++ List.replicate (G.m - 0) 0 := by simp
  have h0v : List.replicate G.m 0 = (G.edges.map fun e => e.2.1).take 0 ++ List.replicate (G.m - 0) 0 := by simp
  have h0w : List.replicate G.m 0 = (G.edges.map fun e => encInt e.2.2).take 0 ++ List.replicate (G.m - 0) 0 := by simp
  sep_apply (congrArg (Assn.list uAddr) h0u)
  sep_apply (congrArg (Assn.list vAddr) h0v)
  sep_apply (congrArg (Assn.list wAddr) h0w)
  sep_for (fun i (t : ℕ × ℕ × ℕ × ℕ) =>
      ⟨[enc, uAddr, vAddr, wAddr, G.m, i, t.1, t.2.1, t.2.2.1, t.2.2.2],
       i ≤ G.m, 70 * (G.m - i) + 5,
       [Assn.list enc G.encode,
        Assn.list uAddr ((G.edges.map fun e => e.1).take i ++ List.replicate (G.m - i) 0),
        Assn.list vAddr ((G.edges.map fun e => e.2.1).take i ++ List.replicate (G.m - i) 0),
        Assn.list wAddr ((G.edges.map fun e => encInt e.2.2).take i ++ List.replicate (G.m - i) 0)]⟩)
    with ⟨off, s, a, z⟩
  · have hm : i < G.edges.length := hhi
    obtain ⟨hu_e, hv_e, hw_e⟩ := encode_getElem_edge hhi
    have hwf : encInt (G.edges[i]'hm).2.2 < 2 ^ w := hwt _ (List.getElem_mem hm)
    sep_step
    subst hoff_1
    sep_step
    sep_step
    sep_step
    sep_step
    have hs_eq : s_1 = G.encode[2 + 4 * i + 2]'(by rw [helen]; omega) := by
      rw [hs_1]; congr 1; omega
    have ha_eq : a_1 = G.encode[2 + 4 * i + 3]'(by rw [helen]; omega) := by
      rw [ha_1]; congr 1; omega
    have hpair_eq : [s_1, a_1] = encodeInt (G.edges[i]'hm).2.2 := by
      rw [hs_eq, ha_eq]; exact hw_e
    sep_step from (G.edges[i]'hm).2.2
    sep_run
    · have hu_eq : G.encode[i + i + i + i + 2]'(by rw [helen]; omega) = (G.edges[i]'hm).1 :=
        Eq.trans (by congr 1; omega) hu_e
      rw [hu_eq]
      exact set_map_take_edge (fun e => e.1) hm
    · have hv_eq : G.encode[i + i + i + i + 3]'(by rw [helen]; omega) = (G.edges[i]'hm).2.1 :=
        Eq.trans (by congr 1; omega) hv_e
      rw [hv_eq]
      exact set_map_take_edge (fun e => e.2.1) hm
    · rw [hz_1]
      exact set_map_take_edge (fun e => encInt e.2.2) hm
  · sep_run
    all_goals simp [Graph.m]

theorem unpackEncode_meetsO {w : ℕ} {p : Program} {f zsmP : ℕ}
    (hp : p.procs[f]? = some (unpackEncode zsmP))
    (hzsm : p.procs[zsmP]? = some zOfSignMag) :
    MeetsO w p f (unpackEncodeSpec w) fun G _ => G.m + 1 :=
  MeetsO.of_meets (unpackEncode_meets hp (zOfSignMag_meets hzsm))
    ⟨80, fun _ => by dsimp; wr_omega⟩

/-! ### Step 5: Read `G.encode` and build both out- and in-adjacency arrays -/

/-- Space consumed by `buildGraphFromEncode` on a graph of `n` vertices and `m` edges. -/
def buildGraphSpace (n m : ℕ) : ℕ := 2 * n + 2 + 13 * m

/-- Read `G.encode` at `enc` and build both `wadj` of `G` (out-edges) and `wadjIn` of `G`
(in-edges) in the tank starting at `h`, returning the new heap pointer `h + buildGraphSpace n m`.

Layout in the tank starting at `h`:
* `us, vs, ws` at `h, h + m, h + 2 * m` (`3 * m` cells);
* out-edges (`wadj`) via `buildWAdj` at `hOut = h + 3 * m`:
  `oOut = h + 5 * m`, `bOut = h + n + 1 + 6 * m`, `wtOut = h + n + 1 + 7 * m`;
* in-edges (`wadjIn`) via `buildWAdj` at `hIn = h + n + 1 + 8 * m`:
  `oIn = h + n + 1 + 10 * m`, `bIn = h + 2 * n + 2 + 11 * m`, `wtIn = h + 2 * n + 2 + 12 * m`. -/
wram_def buildGraphFromEncode (unpP wadP : ℕ) (enc, h) {
  n := mem[enc]
  m := mem[enc + 1]
  x := unpP(enc, h, h + m, h + m + m, m)
  hOut := h + m + m + m
  hIn := wadP(h, h + m, h + m + m, n, m, hOut)
  hEnd := wadP(h + m, h, h + m + m, n, m, hIn)
  return hEnd
}

def buildGraphFromEncodeSpec (w : ℕ) : Spec (Graph × ℕ) where
  pre := fun (G, r) args => ⨆ (enc : ℕ) (h : ℕ),
    ⌜args = [enc, h] ∧ EdgesValid G ∧ 2 < 2 ^ w ∧
      (∀ e ∈ G.edges, encInt e.2.2 < 2 ^ w) ∧
      h + buildGraphSpace G.n G.m < 2 ^ w⌝ *
      Assn.list enc G.encode * Assn.tank h (buildGraphSpace G.n G.m + r)
  post := fun (G, r) args v => ⨆ (enc : ℕ) (h : ℕ),
    ⌜args = [enc, h] ∧ v = h + buildGraphSpace G.n G.m⌝ *
      Assn.list enc G.encode *
      wadj (h + 5 * G.m) (h + G.n + 1 + 6 * G.m) (h + G.n + 1 + 7 * G.m) G *
      wadjIn (h + G.n + 1 + 10 * G.m) (h + 2 * G.n + 2 + 11 * G.m)
        (h + 2 * G.n + 2 + 12 * G.m) G *
      Assn.tank (h + buildGraphSpace G.n G.m) r

theorem buildGraphFromEncode_meets {w : ℕ} {p : Program} {f unpP wadP : ℕ}
    (hp : p.procs[f]? = some (buildGraphFromEncode unpP wadP))
    (hunp : Meets w p unpP ((unpackEncodeSpec w).withCost fun G _ => 80 * G.m + 20))
    (hwad : Meets w p wadP ((buildWAdjSpec w).withCost fun x _ => buildWAdjCost x.1 x.2.1.length)) :
    Meets w p f ((buildGraphFromEncodeSpec w).withCost fun x _ => 450 * x.1.m + 75 * x.1.n + 500) := by
  sep_enter ⟨G, r⟩ with hG hw hwt hfit
  have helen := encode_length G
  have hsp : buildGraphSpace G.n G.m + r =
      (3 * G.m) + (G.n + 1 + 5 * G.m + (G.n + 1 + 5 * G.m + r)) := by
    unfold buildGraphSpace; omega
  sep_apply (congrArg (Assn.tank h) hsp)
  sep_apply Assn.tank_take h (3 * G.m) (G.n + 1 + 5 * G.m + (G.n + 1 + 5 * G.m + r))
  have h3m : 3 * G.m = G.m + (G.m + G.m) := by omega
  sep_apply (congrArg (fun k => Assn.list h (List.replicate k 0)) h3m)
  sep_apply list_replicate_split h G.m (G.m + G.m)
  sep_apply list_replicate_split (h + G.m) G.m G.m
  have hult : ∀ u ∈ G.edges.map (fun e => e.1), u < G.n := by
    intro u hu; simp only [List.mem_map] at hu; rcases hu with ⟨e, he, rfl⟩; exact (hG e he).1
  have hvlt : ∀ v ∈ G.edges.map (fun e => e.2.1), v < G.n := by
    intro v hv; simp only [List.mem_map] at hv; rcases hv with ⟨e, he, rfl⟩; exact (hG e he).2
  have hG0 : G.encode[0]'(by rw [helen]; omega) = G.n := rfl
  have hG1 : G.encode[1]'(by rw [helen]; omega) = G.m := rfl
  sep_step
  sep_step
  have hn_eq : n = G.n := by rw [hn]; exact hG0
  have hm_eq : m = G.m := by rw [hm]; exact hG1
  subst hn_eq; subst hm_eq
  sep_step from G
  sep_step
  subst hhOut
  have hfit1 : h + G.m + G.m + G.m + G.n + 1 + 5 * (G.edges.map fun e => e.1).length < 2 ^ w := by
    simp only [List.length_map]; unfold buildGraphSpace at hfit; unfold Graph.m at hfit ⊢; omega
  have htank1 : Assn.tank (h + 3 * G.m) (G.n + 1 + 5 * G.m + (G.n + 1 + 5 * G.m + r)) =
      Assn.tank (h + G.m + G.m + G.m)
        (G.n + 1 + 5 * (G.edges.map fun e => e.1).length + (G.n + 1 + 5 * G.m + r)) := by
    congr 1 <;> [omega; (simp [Graph.m])]
  sep_apply htank1
  sep_step from (G.n, G.edges.map fun e => e.1, G.edges.map fun e => e.2.1,
      G.edges.map fun e => encInt e.2.2, G.n + 1 + 5 * G.m + r)
  have hfit2 : hIn + G.n + 1 + 5 * (G.edges.map fun e => e.2.1).length < 2 ^ w := by
    rw [hhIn]; simp only [List.length_map]; unfold buildGraphSpace at hfit; unfold Graph.m at hfit ⊢; omega
  have htank2 : Assn.tank (h + G.m + G.m + G.m + (G.n + 1 + 5 * (G.edges.map fun e => e.1).length))
        (G.n + 1 + 5 * G.m + r) =
      Assn.tank hIn (G.n + 1 + 5 * (G.edges.map fun e => e.2.1).length + r) := by
    congr 1
    · rw [hhIn]; simp [Graph.m]; omega
    · simp [Graph.m]
  sep_apply htank2
  sep_step from (G.n, G.edges.map fun e => e.2.1, G.edges.map fun e => e.1,
      G.edges.map fun e => encInt e.2.2, r)
  have hOut := indexedTails_graph_eq G
  have hIn := indexedTails_graph_eq G.reverse
  have hrev_u : G.reverse.edges.map (fun e => e.1) = G.edges.map (fun e => e.2.1) := by
    simp [Graph.reverse, List.map_map]
  have hrev_v : G.reverse.edges.map (fun e => e.2.1) = G.edges.map (fun e => e.1) := by
    simp [Graph.reverse, List.map_map]
  have hrev_w : G.reverse.edges.map (fun e => encInt e.2.2) = G.edges.map (fun e => encInt e.2.2) := by
    simp [Graph.reverse, List.map_map]
  rw [hrev_u, hrev_v, hrev_w] at hIn
  sep_run
  rw [wadj_eq, wadjIn, wadj_eq, ← hOut.1, ← hOut.2.1, ← hOut.2.2,
    ← hIn.1, ← hIn.2.1, ← hIn.2.2]
  sep_entail
  · unfold buildWAdjCost; simp only [Graph.m, List.length_map]; push_cast; wr_omega
  · simp only [Graph.m, List.length_map]

theorem buildGraphFromEncode_meetsO {w : ℕ} {p : Program} {f unpP wadP : ℕ}
    (hp : p.procs[f]? = some (buildGraphFromEncode unpP wadP))
    (hunp : Meets w p unpP ((unpackEncodeSpec w).withCost fun G _ => 80 * G.m + 20))
    (hwad : Meets w p wadP ((buildWAdjSpec w).withCost fun x _ => buildWAdjCost x.1 x.2.1.length)) :
    MeetsO w p f (buildGraphFromEncodeSpec w) fun x _ => x.1.n + x.1.m + 1 :=
  MeetsO.of_meets (buildGraphFromEncode_meets hp hunp hwad)
    ⟨500, fun _ => by dsimp; wr_omega⟩

/-! ### Module -/

/-- The input-decoding and weighted-CSR-building module. Depends on `signedIntMod` (`zOfSignMag`),
`adjMod` (`adjBuild`), and `arrayMod` (`prefixSums`). -/
def inputBuildMod : Module String := ⟨[
  ("makeIndexedPairs", fun _ => makeIndexedPairs),
  ("scatterPairs", fun _ => scatterPairs),
  ("buildWAdj", fun idx => buildWAdj (idx "makeIndexedPairs") (idx "adjBuild") (idx "scatterPairs")),
  ("unpackEncode", fun idx => unpackEncode (idx "zOfSignMag")),
  ("buildGraphFromEncode", fun idx => buildGraphFromEncode (idx "unpackEncode") (idx "buildWAdj"))
]⟩

theorem inputBuildMod_noRand : inputBuildMod.NoRand := by wram_no_rand

/-- Every procedure of `inputBuildMod` meets its specification in linear time. -/
theorem inputBuildMod_meets {w : ℕ} {p : Program} {idx : String → ℕ} (hw : 1 < 2 ^ w)
    (hp : inputBuildMod.Placed p idx) (hs : signedIntMod.Placed p idx)
    (hadj : adjMod.Placed p idx) (ha : arrayMod.Placed p idx) :
    MeetsO w p (idx "makeIndexedPairs") makeIndexedPairsSpec (fun us _ => us.length + 1) ∧
    MeetsO w p (idx "scatterPairs") scatterPairsSpec (fun x _ => x.1.length + 1) ∧
    MeetsO w p (idx "buildWAdj") (buildWAdjSpec w) (fun x _ => x.1 + x.2.1.length + 1) ∧
    MeetsO w p (idx "unpackEncode") (unpackEncodeSpec w) (fun G _ => G.m + 1) ∧
    MeetsO w p (idx "buildGraphFromEncode") (buildGraphFromEncodeSpec w)
      (fun x _ => x.1.n + x.1.m + 1) := by
  have hpair := hp.get (n := "makeIndexedPairs") (b := fun _ => makeIndexedPairs)
    (by simp [inputBuildMod])
  have hscat := hp.get (n := "scatterPairs") (b := fun _ => scatterPairs)
    (by simp [inputBuildMod])
  have hwad := hp.get (n := "buildWAdj")
    (b := fun idx => buildWAdj (idx "makeIndexedPairs") (idx "adjBuild") (idx "scatterPairs"))
    (by simp [inputBuildMod])
  have hunp := hp.get (n := "unpackEncode") (b := fun idx => unpackEncode (idx "zOfSignMag"))
    (by simp [inputBuildMod])
  have hbg := hp.get (n := "buildGraphFromEncode")
    (b := fun idx => buildGraphFromEncode (idx "unpackEncode") (idx "buildWAdj"))
    (by simp [inputBuildMod])
  have hzsm := hs.get (n := "zOfSignMag") (b := fun _ => zOfSignMag) (by simp [signedIntMod])
  have hcnt := hadj.get (n := "adjCount") (b := fun _ => adjCount) (by simp [adjMod])
  have hpre := arrayMod_get ha (n := "prefixSums") (s := prefixSums) (by simp [arrayMod])
  have hfill := hadj.get (n := "adjFill") (b := fun _ => adjFill) (by simp [adjMod])
  have hadjB := hadj.get (n := "adjBuild")
    (b := fun idx => adjBuild (idx "adjCount") (idx "prefixSums") (idx "adjFill"))
    (by simp [adjMod])
  have hadjM : Meets w p (idx "adjBuild")
      ((adjBuildSpec w).withCost fun x _ => adjBuildCost x.1 x.2.1.length) :=
    adjBuild_meets hadjB (adjCount_meets hw hcnt) (prefixSums_meets hpre) (adjFill_meets hw hfill)
  have hwadM := buildWAdj_meets hwad (makeIndexedPairs_meets hw hpair) hadjM
    (scatterPairs_meets hw hscat)
  have hunpM : Meets w p (idx "unpackEncode")
      ((unpackEncodeSpec w).withCost fun G _ => 80 * G.m + 20) :=
    unpackEncode_meets hunp (zOfSignMag_meets hzsm)
  exact ⟨
    makeIndexedPairs_meetsO hw hpair,
    scatterPairs_meetsO hw hscat,
    MeetsO.of_meets hwadM ⟨200, fun _ => by simp only [buildWAdjCost]; wr_omega⟩,
    MeetsO.of_meets hunpM ⟨80, fun _ => by dsimp; wr_omega⟩,
    buildGraphFromEncode_meetsO hbg hunpM hwadM
  ⟩

end NegSSSP.Wram
