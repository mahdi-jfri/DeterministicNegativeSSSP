module

public import NegSSSP.Wram.Compact

/-!
# Local-time induced subgraph with vertex renumbering (`induceRenumber`)

This file implements `induceRenumber G verts` — the induced subgraph of `G` on a list `verts` of
`k` distinct vertices renumbered `0, …, k - 1` — in **strictly local** time
`O(k + ∑_{u ∈ verts} outDeg_G(u) + 1)` (independent of `G.n` and `G.m`):

* `fillVertexMap (verts, newId, k)`: sets `newId[verts[i]] := i + 1` in `O(k + 1)`.
* `clearVertexMap (verts, newId, k)`: restores `newId[verts[i]] := 0` in `O(k + 1)`.
* `sumOutDegs (o, verts, k)`: returns `mA = ∑_{i < k} outDeg_G(verts[i])` in `O(k + 1)`.
* `graphInduceRenumber (o, b, wt, verts, newId, k, cap, h)`: given a capacity `cap ≥ m'` (typically
  `cap = mA` from `sumOutDegs`) and `k + 1 + 2 * cap` tank cells at `h`, builds
  `wadj h (h + k + 1) (h + k + 1 + cap) (induceRenumber G verts)` and returns
  `m' = (induceRenumber G verts).m`, in `O(k + ∑_{u ∈ verts} outDeg_G(u) + 1)` time.

All procedures are packaged in `induceRenumberMod : Module String`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace NegSSSP.Wram

/-! ### Vertex renumbering map (`vertexMap`) -/

/-- The `n`-element lookup table mapping `verts[i] ↦ i + 1` and all other vertices to `0`. -/
def vertexMap (n : ℕ) (verts : List ℕ) : List ℕ :=
  (List.range n).map fun v => if v ∈ verts then verts.idxOf v + 1 else 0

/-- Partial lookup table during `clearVertexMap`: entries for `verts.drop i` remain set. -/
def vertexMapDrop (n : ℕ) (verts : List ℕ) (i : ℕ) : List ℕ :=
  (List.range n).map fun v => if v ∈ verts.drop i then verts.idxOf v + 1 else 0

theorem length_vertexMap (n : ℕ) (verts : List ℕ) : (vertexMap n verts).length = n := by
  simp [vertexMap]

theorem length_vertexMapDrop (n : ℕ) (verts : List ℕ) (i : ℕ) :
    (vertexMapDrop n verts i).length = n := by
  simp [vertexMapDrop]

theorem vertexMap_nil (n : ℕ) : vertexMap n [] = List.replicate n 0 := by
  apply List.ext_getElem (by simp [vertexMap])
  intro v hv _; simp [vertexMap]

theorem vertexMapDrop_zero (n : ℕ) (verts : List ℕ) :
    vertexMapDrop n verts 0 = vertexMap n verts := rfl

theorem vertexMapDrop_length (n : ℕ) (verts : List ℕ) :
    vertexMapDrop n verts verts.length = List.replicate n 0 := by
  apply List.ext_getElem (by simp [vertexMapDrop])
  intro v hv _; simp [vertexMapDrop]

theorem vertexMap_getElem {n : ℕ} {verts : List ℕ} {v : ℕ} (hv : v < n) :
    (vertexMap n verts)[v]'(by rw [length_vertexMap]; exact hv) =
      if v ∈ verts then verts.idxOf v + 1 else 0 := by
  simp [vertexMap]

private theorem idxOf_append_of_mem {α : Type*} [BEq α] [LawfulBEq α]
    {xs ys : List α} {a : α} (ha : a ∈ xs) :
    (xs ++ ys).idxOf a = xs.idxOf a := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.cons_append, List.idxOf_cons]
    cases h : (x == a)
    · simp only [beq_eq_false_iff_ne, ne_eq] at h
      have ha' : a ∈ xs := by
        rcases List.mem_cons.mp ha with rfl | hmem
        · exact absurd rfl h
        · exact hmem
      simp [ih ha']
    · rfl

private theorem idxOf_append_singleton_of_notMem {α : Type*} [BEq α] [LawfulBEq α]
    {xs : List α} {a : α} (ha : a ∉ xs) :
    (xs ++ [a]).idxOf a = xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hne : x ≠ a := fun h => ha (h ▸ List.mem_cons_self)
    have hnot : a ∉ xs := fun h => ha (List.mem_cons_of_mem x h)
    simp only [List.cons_append, List.idxOf_cons, beq_iff_eq, hne, ↓reduceIte, List.length_cons]
    rw [ih hnot]

private theorem set_vertexMap_take {n : ℕ} {verts : List ℕ} (hnd : verts.Nodup)
    (hbound : ∀ v ∈ verts, v < n) {i : ℕ} (hi : i < verts.length) :
    (vertexMap n (verts.take i)).set (verts[i]'hi) (i + 1) =
      vertexMap n (verts.take (i + 1)) := by
  have hvi_lt : verts[i]'hi < n := hbound _ (List.getElem_mem hi)
  have htake : verts.take (i + 1) = verts.take i ++ [verts[i]'hi] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hi]; simp
  have hnotMem : verts[i]'hi ∉ verts.take i := by
    intro hmem
    rw [List.mem_iff_getElem] at hmem
    rcases hmem with ⟨j, hj, hjeq⟩
    simp only [List.length_take, Nat.min_eq_left hi.le] at hj
    rw [List.getElem_take] at hjeq
    have := (List.Nodup.getElem_inj_iff hnd).mp hjeq
    omega
  apply List.ext_getElem (by simp [length_vertexMap])
  intro v hv _
  rw [List.length_set, length_vertexMap] at hv
  simp only [List.getElem_set]
  by_cases hveq : verts[i]'hi = v
  · subst hveq
    simp only [↓reduceIte, vertexMap, List.getElem_map, List.getElem_range]
    rw [htake]
    simp only [List.mem_append, List.mem_singleton, or_true, ↓reduceIte]
    rw [idxOf_append_singleton_of_notMem hnotMem, List.length_take, Nat.min_eq_left hi.le]
  · simp only [hveq, ↓reduceIte, vertexMap, List.getElem_map, List.getElem_range]
    rw [htake]
    have hmem_iff : v ∈ verts.take i ++ [verts[i]'hi] ↔ v ∈ verts.take i := by
      rw [List.mem_append, List.mem_singleton]
      exact ⟨fun h => h.resolve_right (Ne.symm hveq), Or.inl⟩
    by_cases hm : v ∈ verts.take i
    · have hm' : v ∈ verts.take i ++ [verts[i]'hi] := hmem_iff.mpr hm
      simp only [hm, hm', ↓reduceIte, idxOf_append_of_mem hm]
    · have hm' : v ∉ verts.take i ++ [verts[i]'hi] := mt hmem_iff.mp hm
      simp only [hm, hm', ↓reduceIte]

private theorem set_vertexMapDrop {n : ℕ} {verts : List ℕ} (hnd : verts.Nodup)
    (_hbound : ∀ v ∈ verts, v < n) {i : ℕ} (hi : i < verts.length) :
    (vertexMapDrop n verts i).set (verts[i]'hi) 0 = vertexMapDrop n verts (i + 1) := by
  have hdrop : verts.drop i = verts[i]'hi :: verts.drop (i + 1) :=
    List.drop_eq_getElem_cons hi
  have hnotMem : verts[i]'hi ∉ verts.drop (i + 1) := by
    have hnd_drop : (verts.drop i).Nodup := hnd.drop
    rw [hdrop, List.nodup_cons] at hnd_drop
    exact hnd_drop.1
  apply List.ext_getElem (by simp [length_vertexMapDrop])
  intro v hv _
  rw [List.length_set, length_vertexMapDrop] at hv
  simp only [List.getElem_set]
  by_cases hveq : verts[i]'hi = v
  · subst hveq
    simp only [↓reduceIte, vertexMapDrop, List.getElem_map, List.getElem_range, hnotMem, ↓reduceIte]
  · simp only [hveq, ↓reduceIte, vertexMapDrop, List.getElem_map, List.getElem_range]
    rw [hdrop]
    have hiff : v ∈ verts[i]'hi :: verts.drop (i + 1) ↔ v ∈ verts.drop (i + 1) := by
      rw [List.mem_cons]
      exact ⟨fun h => h.resolve_left (Ne.symm hveq), Or.inr⟩
    simp only [hiff]

/-! ### `fillVertexMap` and `clearVertexMap` (`O(k + 1)`) -/

/-- Fill `newId[verts[i]] := i + 1` for `i ∈ [0, k)` in `O(k + 1)` time. -/
wram_def fillVertexMap (verts, newId, k) {
  for i in 0 .. k {
    u := mem[verts + i]
    mem[newId + u] := i + 1
  }
  return 0
}

def fillVertexMapSpec (w : ℕ) : Spec (ℕ × List ℕ) where
  pre := fun (n, verts) args => ⨆ (vAddr : ℕ) (mAddr : ℕ),
    ⌜args = [vAddr, mAddr, verts.length] ∧ verts.Nodup ∧
      (∀ v ∈ verts, v < n) ∧ verts.length < 2 ^ w⌝ *
      Assn.list vAddr verts * Assn.list mAddr (List.replicate n 0)
  post := fun (n, verts) args v => ⨆ (vAddr : ℕ) (mAddr : ℕ),
    ⌜args = [vAddr, mAddr, verts.length] ∧ v = 0⌝ *
      Assn.list vAddr verts * Assn.list mAddr (vertexMap n verts)

theorem fillVertexMap_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some fillVertexMap) :
    Meets w p f ((fillVertexMapSpec w).withCost fun x _ => 30 * x.2.length + 15) := by
  sep_enter ⟨n, verts⟩ with hnd hbound hk_fit
  sep_apply (congrArg (Assn.list mAddr) (vertexMap_nil n).symm)
  have h0 : vertexMap n [] = vertexMap n (verts.take 0) := rfl
  sep_apply (congrArg (Assn.list mAddr) h0)
  sep_for (fun i (u : ℕ) =>
      ⟨[vAddr, mAddr, verts.length, i, u], i ≤ verts.length, 20 * (verts.length - i) + 5,
       [Assn.list vAddr verts, Assn.list mAddr (vertexMap n (verts.take i))]⟩)
    with u
  · have hvi_lt : verts[i] < n := hbound _ (List.getElem_mem hhi)
    have hmlen : (vertexMap n (verts.take i)).length = n := length_vertexMap n _
    sep_run
    exact set_vertexMap_take hnd hbound hhi
  · sep_run

/-- Clear `newId[verts[i]] := 0` for `i ∈ [0, k)` in `O(k + 1)` time. -/
wram_def clearVertexMap (verts, newId, k) {
  for i in 0 .. k {
    u := mem[verts + i]
    mem[newId + u] := 0
  }
  return 0
}

def clearVertexMapSpec : Spec (ℕ × List ℕ) where
  pre := fun (n, verts) args => ⨆ (vAddr : ℕ) (mAddr : ℕ),
    ⌜args = [vAddr, mAddr, verts.length] ∧ verts.Nodup ∧ (∀ v ∈ verts, v < n)⌝ *
      Assn.list vAddr verts * Assn.list mAddr (vertexMap n verts)
  post := fun (n, verts) args v => ⨆ (vAddr : ℕ) (mAddr : ℕ),
    ⌜args = [vAddr, mAddr, verts.length] ∧ v = 0⌝ *
      Assn.list vAddr verts * Assn.list mAddr (List.replicate n 0)

theorem clearVertexMap_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some clearVertexMap) :
    Meets w p f (clearVertexMapSpec.withCost fun x _ => 30 * x.2.length + 15) := by
  sep_enter ⟨n, verts⟩ with hnd hbound
  sep_apply (congrArg (Assn.list mAddr) (vertexMapDrop_zero n verts).symm)
  sep_for (fun i (u : ℕ) =>
      ⟨[vAddr, mAddr, verts.length, i, u], i ≤ verts.length, 20 * (verts.length - i) + 5,
       [Assn.list vAddr verts, Assn.list mAddr (vertexMapDrop n verts i)]⟩)
    with u
  · have hvi_lt : verts[i] < n := hbound _ (List.getElem_mem hhi)
    have hmlen : (vertexMapDrop n verts i).length = n := length_vertexMapDrop n _ _
    sep_run
    exact set_vertexMapDrop hnd hbound hhi
  · sep_run
    exact vertexMapDrop_length n verts

/-! ### Sum of outgoing degrees `sumOutDeg` (`O(k + 1)`) -/

/-- Sum of outgoing degrees in `G` over a list `verts` of vertices. -/
def sumOutDeg (G : Graph) (verts : List ℕ) : ℕ :=
  (verts.map G.outDeg).sum

theorem sumOutDeg_take_succ (G : Graph) (verts : List ℕ) {i : ℕ} (hi : i < verts.length) :
    sumOutDeg G (verts.take (i + 1)) = sumOutDeg G (verts.take i) + G.outDeg (verts[i]'hi) := by
  unfold sumOutDeg
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some,
    List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]

theorem sumOutDeg_take_mono (G : Graph) (verts : List ℕ) {i j : ℕ} (hij : i ≤ j) :
    sumOutDeg G (verts.take i) ≤ sumOutDeg G (verts.take j) := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst this; exact le_rfl
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · have h1 := ih (by omega)
      by_cases hj : j < verts.length
      · rw [sumOutDeg_take_succ G verts hj]; omega
      · rw [List.take_of_length_le (show verts.length ≤ j + 1 by omega)]
        rw [List.take_of_length_le (show verts.length ≤ j by omega)] at h1
        exact h1

/-- Compute `sumOutDeg G verts = ∑_{i < k} outDeg_G(verts[i])` in `O(k + 1)` time. -/
wram_def sumOutDegs (o, verts, k) {
  s := 0
  for i in 0 .. k {
    u := mem[verts + i]
    lo := mem[o + u]
    hi := mem[o + u + 1]
    s := s + (hi - lo)
  }
  return s
}

def sumOutDegsSpec (w : ℕ) : Spec (Graph × List ℕ) where
  pre := fun (G, verts) args => ⨆ (o : ℕ) (vAddr : ℕ),
    ⌜args = [o, vAddr, verts.length] ∧ (∀ v ∈ verts, v < G.n) ∧
      sumOutDeg G verts < 2 ^ w⌝ *
      Assn.list o (offsets G.n (outAdj G)) * Assn.list vAddr verts
  post := fun (G, verts) args v => ⨆ (o : ℕ) (vAddr : ℕ),
    ⌜args = [o, vAddr, verts.length] ∧ v = sumOutDeg G verts⌝ *
      Assn.list o (offsets G.n (outAdj G)) * Assn.list vAddr verts

theorem sumOutDegs_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some sumOutDegs) :
    Meets w p f ((sumOutDegsSpec w).withCost fun x _ => 45 * x.2.length + 20) := by
  sep_enter ⟨G, verts⟩ with hbound hsum_fit
  sep_step
  sep_for (fun i (t : ℕ × ℕ × ℕ) =>
      ⟨[o, vAddr, verts.length, sumOutDeg G (verts.take i), i, t.1, t.2.1, t.2.2],
       i ≤ verts.length, 35 * (verts.length - i) + 5,
       [Assn.list o (offsets G.n (outAdj G)), Assn.list vAddr verts]⟩)
    with ⟨u, lo, hi⟩
  · have hvi_lt : verts[i] < G.n := hbound _ (List.getElem_mem hhi)
    have hlo_get : (offsets G.n (outAdj G))[verts[i]]'(by simp; omega) = start (outAdj G) verts[i] := by
      simp [offsets]
    have hhi_get : (offsets G.n (outAdj G))[verts[i] + 1]'(by simp; omega) =
        start (outAdj G) (verts[i] + 1) := by
      simp [offsets]
    have hdeg : start (outAdj G) (verts[i] + 1) - start (outAdj G) verts[i] = G.outDeg verts[i] := by
      rw [start_succ, length_outAdj]; omega
    have hmono : start (outAdj G) verts[i] ≤ start (outAdj G) (verts[i] + 1) :=
      start_mono (outAdj G) (by omega)
    have hstep : sumOutDeg G (verts.take i) + G.outDeg verts[i] = sumOutDeg G (verts.take (i + 1)) :=
      (sumOutDeg_take_succ G verts hhi).symm
    have hstep_le : sumOutDeg G (verts.take (i + 1)) ≤ sumOutDeg G verts := by
      have := sumOutDeg_take_mono G verts (show i + 1 ≤ verts.length by omega)
      rwa [List.take_length] at this
    sep_run
  · sep_run

/-! ### CSR identities for `induceRenumber G verts` -/

theorem edgesValid_induceRenumber (G : Graph) (verts : List ℕ) :
    EdgesValid (induceRenumber G verts) := by
  intro e he
  simp only [induceRenumber, List.mem_flatMap, List.mem_range, List.mem_filterMap] at he
  rcases he with ⟨i, hi, vw, _, hsome⟩
  split_ifs at hsome with hmem
  injection hsome with h1; subst h1
  exact ⟨hi, List.idxOf_lt_length_of_mem hmem⟩

theorem outEdges_induceRenumber (G : Graph) (verts : List ℕ) {i : ℕ} (hi : i < verts.length) :
    outEdges (induceRenumber G verts) i =
      (outEdges G (verts.getD i 0)).filterMap fun vw =>
        if vw.1 ∈ verts then some (verts.idxOf vw.1, vw.2) else none := by
  conv_lhs => unfold outEdges; simp only [induceRenumber, List.filter_flatMap]
  have hchunks : ∀ j ∈ List.range verts.length,
      (((outEdges G (verts.getD j 0)).filterMap fun vw =>
        if vw.1 ∈ verts then some (j, verts.idxOf vw.1, vw.2) else none).filter
        fun e => decide (e.1 = i)) =
      if j = i then
        (outEdges G (verts.getD j 0)).filterMap fun vw =>
          if vw.1 ∈ verts then some (j, verts.idxOf vw.1, vw.2) else none
      else [] := by
    intro j _
    split_ifs with hji
    · subst hji
      rw [List.filter_eq_self]
      intro e he
      simp only [List.mem_filterMap] at he
      rcases he with ⟨vw, _, hsome⟩
      split_ifs at hsome with hm
      injection hsome with h1; subst h1; simp
    · rw [List.filter_eq_nil_iff]
      intro e he
      simp only [List.mem_filterMap] at he
      rcases he with ⟨vw, _, hsome⟩
      split_ifs at hsome with hm
      injection hsome with h1; subst h1; simp [hji]
  rw [List.flatMap_congr hchunks]
  have hfm : ∀ k, i < k →
      ((List.range k).flatMap fun j =>
        if j = i then
          (outEdges G (verts.getD j 0)).filterMap fun vw =>
            if vw.1 ∈ verts then some (j, verts.idxOf vw.1, vw.2) else none
        else []) =
      (outEdges G (verts.getD i 0)).filterMap fun vw =>
        if vw.1 ∈ verts then some (i, verts.idxOf vw.1, vw.2) else none := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
      · have hne : k ≠ i := by omega
        rw [ite_eq_right hne, List.append_nil, ih hk]
      · have hnil : ((List.range i).flatMap fun j =>
            if j = i then
              (outEdges G (verts.getD j 0)).filterMap fun vw =>
                if vw.1 ∈ verts then some (j, verts.idxOf vw.1, vw.2) else none
            else []) = [] := by
          rw [List.flatMap_eq_nil_iff]
          intro j hj
          rw [List.mem_range] at hj
          have : j ≠ i := by omega
          simp [this]
        rw [hnil, List.nil_append]; simp
  rw [hfm verts.length hi, List.map_filterMap]
  congr 1; funext vw; split_ifs <;> rfl

/-- Number of edges kept among the first `r` outgoing edges of `verts[i]` in `induceRenumber`. -/
def keptRenumberBefore (G : Graph) (verts : List ℕ) (i r : ℕ) : ℕ :=
  (((outEdges G (verts.getD i 0)).take r).filter fun vw => decide (vw.1 ∈ verts)).length

private theorem keptRenumberBefore_zero (G : Graph) (verts : List ℕ) (i : ℕ) :
    keptRenumberBefore G verts i 0 = 0 := rfl

private theorem length_filterMap_ite {α β : Type*} (xs : List α) (P : α → Prop) [DecidablePred P]
    (f : α → β) :
    (xs.filterMap fun x => if P x then some (f x) else none).length =
      (xs.filter fun x => decide (P x)).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filterMap_cons, List.filter_cons]
    by_cases h : P x <;> simp [h, ih]

private theorem keptRenumberBefore_all (G : Graph) (verts : List ℕ) {i : ℕ} (hi : i < verts.length) :
    keptRenumberBefore G verts i (outEdges G (verts.getD i 0)).length =
      (outAdj (induceRenumber G verts) i).length := by
  unfold keptRenumberBefore
  rw [List.take_length]
  simp only [outAdj, List.length_map, outEdges_induceRenumber G verts hi]
  exact (length_filterMap_ite _ _ _).symm

private theorem keptRenumberBefore_succ (G : Graph) (verts : List ℕ) {i r : ℕ}
    (hr : r < (outEdges G (verts.getD i 0)).length) :
    keptRenumberBefore G verts i (r + 1) = keptRenumberBefore G verts i r +
      if ((outEdges G (verts.getD i 0)).getD r (0, 0)).1 ∈ verts then 1 else 0 := by
  simp only [keptRenumberBefore, List.take_add_one, List.getElem?_eq_getElem hr, Option.toList_some,
    List.filter_append, List.length_append, List.getD_eq_getElem _ _ hr]
  set x := (outEdges G (verts.getD i 0))[r]'hr
  by_cases h : x.1 ∈ verts <;> simp [h]

private theorem keptRenumberBefore_le (G : Graph) (verts : List ℕ) {i : ℕ} (hi : i < verts.length)
    (r : ℕ) :
    keptRenumberBefore G verts i r ≤ (outAdj (induceRenumber G verts) i).length := by
  rw [← keptRenumberBefore_all G verts hi, keptRenumberBefore, keptRenumberBefore, List.take_length]
  exact ((List.take_sublist r _).filter _).length_le

theorem induceRenumber_m_le_sumOutDeg (G : Graph) (verts : List ℕ) :
    (induceRenumber G verts).m ≤ sumOutDeg G verts := by
  have hG' := edgesValid_induceRenumber G verts
  rw [← start_outAdj_n hG']
  change start (outAdj (induceRenumber G verts)) verts.length ≤ sumOutDeg G verts
  have haux : ∀ k, k ≤ verts.length →
      start (outAdj (induceRenumber G verts)) k ≤ sumOutDeg G (verts.take k) := by
    intro k hk
    induction k with
    | zero => simp [start_zero, sumOutDeg]
    | succ k ih =>
      rw [start_succ, sumOutDeg_take_succ G verts (by omega)]
      have hlen : (outAdj (induceRenumber G verts) k).length ≤ G.outDeg (verts[k]'(by omega)) := by
        rw [← keptRenumberBefore_all G verts (by omega), keptRenumberBefore, List.take_length,
          List.getD_eq_getElem _ 0 (by omega)]
        exact (List.length_filter_le _ _).trans (le_of_eq (length_outEdges G _))
      have := ih (by omega)
      omega
  have := haux verts.length le_rfl
  rwa [List.take_length] at this

private theorem keptRenumber_getElem (G : Graph) (verts : List ℕ)
    {i r : ℕ} (hi : i < verts.length) (hr : r < (outEdges G (verts.getD i 0)).length)
    (hmem : ((outEdges G (verts.getD i 0)).getD r (0, 0)).1 ∈ verts) :
    let G' := induceRenumber G verts
    let vw := (outEdges G (verts.getD i 0)).getD r (0, 0)
    let pos := start (outAdj G') i + keptRenumberBefore G verts i r
    pos < G'.m ∧
      (targets G'.n (outAdj G')).getD pos 0 = verts.idxOf vw.1 ∧
      (wTargets G').getD pos 0 = encInt vw.2 := by
  intro G' vw pos
  have hG' := edgesValid_induceRenumber G verts
  set u := verts.getD i 0
  have hsplit : outEdges G u = (outEdges G u).take r ++ vw :: (outEdges G u).drop (r + 1) := by
    rw [show vw = (outEdges G u)[r]'hr from List.getD_eq_getElem _ _ hr,
      ← List.drop_eq_getElem_cons hr, List.take_append_drop]
  have hmem' : vw.1 ∈ verts := hmem
  have hfe : outEdges G' i =
      (((outEdges G u).take r).filterMap fun e =>
        if e.1 ∈ verts then some (verts.idxOf e.1, e.2) else none) ++
      (verts.idxOf vw.1, vw.2) ::
        (((outEdges G u).drop (r + 1)).filterMap fun e =>
          if e.1 ∈ verts then some (verts.idxOf e.1, e.2) else none) := by
    conv_lhs => rw [outEdges_induceRenumber G verts hi, hsplit]
    simp only [List.filterMap_append, List.filterMap_cons, hmem', ↓reduceIte]
  have hpref_len :
      (((outEdges G u).take r).filterMap fun e =>
        if e.1 ∈ verts then some (verts.idxOf e.1, e.2) else none).length =
      keptRenumberBefore G verts i r :=
    length_filterMap_ite _ _ _
  have hkb_lt : keptRenumberBefore G verts i r < (outEdges G' i).length := by
    rw [hfe, List.length_append, hpref_len]; simp
  have hpos_lt : pos < G'.m := by
    have h1 : start (outAdj G') (i + 1) ≤ G'.m := by
      have := start_mono (outAdj G') (show i + 1 ≤ G'.n by exact hi)
      rwa [start_outAdj_n hG'] at this
    rw [start_succ, length_outAdj, ← length_outEdges] at h1
    change start (outAdj G') i + keptRenumberBefore G verts i r < G'.m
    omega
  refine ⟨hpos_lt, ?_, ?_⟩
  · change (targets G'.n (outAdj G')).getD (start (outAdj G') i + keptRenumberBefore G verts i r) 0 = _
    rw [targets_outAdj_getD (G := G') hi hkb_lt, hfe]
    rw [List.getD_append_right _ _ _ _ (le_of_eq hpref_len), hpref_len, Nat.sub_self]; rfl
  · change (wTargets G').getD (start (outAdj G') i + keptRenumberBefore G verts i r) 0 = _
    rw [wTargets_getD (G := G') hi hkb_lt, hfe]
    rw [List.getD_append_right _ _ _ _ (le_of_eq hpref_len), hpref_len, Nat.sub_self]; rfl

/-! ### Local-time `induceRenumber` procedures -/

/-- Inner loop: scan `G`'s outgoing edges `[lo, hi)` of `verts[i]`, appending renumbered edges
whose target lies in `verts` (i.e. `newId[v] ≠ 0`) to `(bOut, wtOut)`. -/
wram_def induceRenumberVertex (b, wt, newId, bOut, wtOut, lo, hi, cur) {
  c := cur
  for k in lo .. hi {
    v := mem[b + k]
    j1 := mem[newId + v]
    if j1 {
      mem[bOut + c] := j1 - 1
      mem[wtOut + c] := mem[wt + k]
      c := c + 1
    }
  }
  return c
}

def induceRenumberVertexSpec (w : ℕ) : Spec (Graph × List ℕ × ℕ × ℕ) where
  pre := fun (G, verts, cap, i) args => ⨆ (b : ℕ) (wt : ℕ) (mAddr : ℕ) (bOut : ℕ) (wtOut : ℕ),
    let u := verts.getD i 0
    let G' := induceRenumber G verts
    ⌜args = [b, wt, mAddr, bOut, wtOut, start (outAdj G) u, start (outAdj G) (u + 1),
        start (outAdj G') i] ∧
      EdgesValid G ∧ (∀ v ∈ verts, v < G.n) ∧ i < verts.length ∧
      G'.m ≤ cap ∧ cap < 2 ^ w⌝ *
      Assn.list b (targets G.n (outAdj G)) *
      Assn.list wt (wTargets G) *
      Assn.list mAddr (vertexMap G.n verts) *
      Assn.list bOut ((targets G'.n (outAdj G')).take (start (outAdj G') i) ++
        List.replicate (cap - start (outAdj G') i) 0) *
      Assn.list wtOut ((wTargets G').take (start (outAdj G') i) ++
        List.replicate (cap - start (outAdj G') i) 0)
  post := fun (G, verts, cap, i) args v => ⨆ (b : ℕ) (wt : ℕ) (mAddr : ℕ) (bOut : ℕ) (wtOut : ℕ),
    let u := verts.getD i 0
    let G' := induceRenumber G verts
    ⌜args = [b, wt, mAddr, bOut, wtOut, start (outAdj G) u, start (outAdj G) (u + 1),
        start (outAdj G') i] ∧
      v = start (outAdj G') (i + 1)⌝ *
      Assn.list b (targets G.n (outAdj G)) *
      Assn.list wt (wTargets G) *
      Assn.list mAddr (vertexMap G.n verts) *
      Assn.list bOut ((targets G'.n (outAdj G')).take (start (outAdj G') (i + 1)) ++
        List.replicate (cap - start (outAdj G') (i + 1)) 0) *
      Assn.list wtOut ((wTargets G').take (start (outAdj G') (i + 1)) ++
        List.replicate (cap - start (outAdj G') (i + 1)) 0)

theorem induceRenumberVertex_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some induceRenumberVertex) :
    Meets w p f ((induceRenumberVertexSpec w).withCost fun x _ =>
      65 * x.1.outDeg (x.2.1.getD x.2.2.2 0) + 25) := by
  sep_enter ⟨G, verts, cap, i⟩ with hG hbound hi hcap hcap_fit
  set u := verts.getD i 0 with hu_def
  set G' := induceRenumber G verts with hG'_def
  have hu : u < G.n := by
    rw [hu_def, List.getD_eq_getElem _ 0 hi]
    exact hbound _ (List.getElem_mem hi)
  have hGn : G'.n = verts.length := rfl
  have hG' : EdgesValid G' := edgesValid_induceRenumber G verts
  have htlen : (targets G.n (outAdj G)).length = G.m := length_targets_outAdj hG
  have hwlen : (wTargets G).length = G.m := length_wTargets_eq hG
  have hmlen : (vertexMap G.n verts).length = G.n := length_vertexMap G.n verts
  have htlen' : (targets G'.n (outAdj G')).length = G'.m := length_targets_outAdj hG'
  have hwlen' : (wTargets G').length = G'.m := length_wTargets_eq hG'
  have hsu1_le : start (outAdj G) (u + 1) ≤ G.m := by
    have := start_mono (outAdj G) (show u + 1 ≤ G.n by omega)
    rwa [start_outAdj_n hG] at this
  have hsu_le : start (outAdj G) u ≤ start (outAdj G) (u + 1) := start_mono (outAdj G) (by omega)
  have hsu1'_le : start (outAdj G') (i + 1) ≤ G'.m := by
    have := start_mono (outAdj G') (show i + 1 ≤ G'.n by exact hi)
    rwa [start_outAdj_n hG'] at this
  have hdeg : start (outAdj G) (u + 1) - start (outAdj G) u = G.outDeg u := by
    rw [start_succ, length_outAdj]; omega
  sep_step
  have h0b : start (outAdj G') i =
      start (outAdj G') i + keptRenumberBefore G verts i (start (outAdj G) u - start (outAdj G) u) := by
    simp [keptRenumberBefore_zero]
  sep_for (fun k (t : ℕ × ℕ) =>
      let pos := start (outAdj G') i + keptRenumberBefore G verts i (k - start (outAdj G) u)
      ⟨[b, wt, mAddr, bOut, wtOut, start (outAdj G) u, start (outAdj G) (u + 1),
        start (outAdj G') i, pos, k, t.1, t.2],
       start (outAdj G) u ≤ k ∧ k ≤ start (outAdj G) (u + 1),
       55 * (start (outAdj G) (u + 1) - k) + 5,
       [Assn.list b (targets G.n (outAdj G)),
        Assn.list wt (wTargets G),
        Assn.list mAddr (vertexMap G.n verts),
        Assn.list bOut ((targets G'.n (outAdj G')).take pos ++ List.replicate (cap - pos) 0),
        Assn.list wtOut ((wTargets G').take pos ++ List.replicate (cap - pos) 0)]⟩)
    with ⟨v, j1⟩
  · set r := k - start (outAdj G) u
    have hr : r < (outEdges G u).length := by
      rw [start_succ, length_outAdj] at hhi; rw [length_outEdges]; omega
    have hkr : start (outAdj G) u + r = k := by omega
    have hr_succ : k + 1 - start (outAdj G) u = r + 1 := by omega
    set vw := (outEdges G u).getD r (0, 0)
    have hmem_e : (u, vw.1, vw.2) ∈ G.edges := by
      rw [← mem_outEdges_iff]; simp only [vw, List.getD_eq_getElem _ _ hr]; exact List.getElem_mem hr
    have hv_lt : vw.1 < G.n := (hG _ hmem_e).2
    have hb_get : (targets G.n (outAdj G))[k]'(by omega) = vw.1 := by
      rw [← List.getD_eq_getElem _ 0 (by omega), ← hkr]; exact targets_outAdj_getD hu hr
    have hw_get : (wTargets G)[k]'(by omega) = encInt vw.2 := by
      rw [← List.getD_eq_getElem _ 0 (by omega), ← hkr]; exact wTargets_getD hu hr
    sep_step
    have hv_eq : v_1 = vw.1 := by rw [hv_1]; exact hb_get
    subst hv_eq
    sep_step
    have hj_get : (vertexMap G.n verts)[vw.1]'(by omega) =
        if vw.1 ∈ verts then verts.idxOf vw.1 + 1 else 0 := vertexMap_getElem hv_lt
    have hj_eq : j1_1 = if vw.1 ∈ verts then verts.idxOf vw.1 + 1 else 0 := by
      rw [hj1_1]; exact hj_get
    by_cases hmem : vw.1 ∈ verts
    · simp only [hmem, ↓reduceIte] at hj_eq
      subst hj_eq
      have hkb_s : keptRenumberBefore G verts i (r + 1) = keptRenumberBefore G verts i r + 1 := by
        rw [keptRenumberBefore_succ G verts hr, ← hu_def, ite_eq_left hmem]
      obtain ⟨hpos_lt, hbt, hwt_eq⟩ := keptRenumber_getElem G verts hi hr hmem
      have hpos_lt' : start (outAdj G') i + keptRenumberBefore G verts i r < G'.m := hpos_lt
      have hbt' : (targets G'.n (outAdj G'))[start (outAdj G') i + keptRenumberBefore G verts i r]'
          (by rw [htlen']; exact hpos_lt') = verts.idxOf vw.1 := by
        rw [← List.getD_eq_getElem _ 0 (by rw [htlen']; exact hpos_lt')]; exact hbt
      have hwt' : (wTargets G')[start (outAdj G') i + keptRenumberBefore G verts i r]'
          (by rw [hwlen']; exact hpos_lt') = encInt vw.2 := by
        rw [← List.getD_eq_getElem _ 0 (by rw [hwlen']; exact hpos_lt')]; exact hwt_eq
      have hblen : start (outAdj G') i + keptRenumberBefore G verts i r <
          ((targets G'.n (outAdj G')).take (start (outAdj G') i + keptRenumberBefore G verts i r) ++
            List.replicate (cap - (start (outAdj G') i + keptRenumberBefore G verts i r)) 0).length := by
        rw [List.length_append, List.length_take, htlen', Nat.min_eq_left hpos_lt'.le,
          List.length_replicate]; omega
      have hwlen_out : start (outAdj G') i + keptRenumberBefore G verts i r <
          ((wTargets G').take (start (outAdj G') i + keptRenumberBefore G verts i r) ++
            List.replicate (cap - (start (outAdj G') i + keptRenumberBefore G verts i r)) 0).length := by
        rw [List.length_append, List.length_take, hwlen', Nat.min_eq_left hpos_lt'.le,
          List.length_replicate]; omega
      have hset_b :
          ((targets G'.n (outAdj G')).take (start (outAdj G') i + keptRenumberBefore G verts i r) ++
            List.replicate (cap - (start (outAdj G') i + keptRenumberBefore G verts i r)) 0).set
              (start (outAdj G') i + keptRenumberBefore G verts i r) (verts.idxOf vw.1) =
          (targets G'.n (outAdj G')).take
              (start (outAdj G') i + keptRenumberBefore G verts i (k + 1 - start (outAdj G) u)) ++
            List.replicate
              (cap - (start (outAdj G') i + keptRenumberBefore G verts i (k + 1 - start (outAdj G) u))) 0 := by
        rw [hr_succ, hkb_s, ← Nat.add_assoc]
        exact set_take_append_rep (by rw [htlen']; omega) (by rw [htlen']; exact hpos_lt') hbt'
      have hset_w :
          ((wTargets G').take (start (outAdj G') i + keptRenumberBefore G verts i r) ++
            List.replicate (cap - (start (outAdj G') i + keptRenumberBefore G verts i r)) 0).set
              (start (outAdj G') i + keptRenumberBefore G verts i r) ((wTargets G)[k]'(by omega)) =
          (wTargets G').take
              (start (outAdj G') i + keptRenumberBefore G verts i (k + 1 - start (outAdj G) u)) ++
            List.replicate
              (cap - (start (outAdj G') i + keptRenumberBefore G verts i (k + 1 - start (outAdj G) u))) 0 := by
        rw [hw_get, hr_succ, hkb_s, ← Nat.add_assoc]
        exact set_take_append_rep (by rw [hwlen']; omega) (by rw [hwlen']; exact hpos_lt') hwt'
      sep_step
      sep_step
      sep_apply (congrArg (Assn.list bOut) hset_b)
      sep_step
      sep_apply (congrArg (Assn.list wtOut) hset_w)
      sep_run
      rw [hr_succ, hkb_s]; omega
    · simp only [hmem, ↓reduceIte] at hj_eq
      subst hj_eq
      have hkb_s : keptRenumberBefore G verts i (r + 1) = keptRenumberBefore G verts i r := by
        rw [keptRenumberBefore_succ G verts hr, ← hu_def, ite_eq_right hmem]; simp
      have hpos_eq : start (outAdj G') i + keptRenumberBefore G verts i (k - start (outAdj G) u) =
          start (outAdj G') i + keptRenumberBefore G verts i (k + 1 - start (outAdj G) u) := by
        rw [hr_succ, hkb_s]
      sep_apply (congrArg (fun p => Assn.list bOut ((targets G'.n (outAdj G')).take p ++
        List.replicate (cap - p) 0)) hpos_eq)
      sep_apply (congrArg (fun p => Assn.list wtOut ((wTargets G').take p ++
        List.replicate (cap - p) 0)) hpos_eq)
      sep_run
  · have hdone : start (outAdj G') i +
        keptRenumberBefore G verts i (start (outAdj G) (u + 1) - start (outAdj G) u) =
        start (outAdj G') (i + 1) := by
      rw [hdeg, ← length_outEdges, keptRenumberBefore_all G verts hi, start_succ]
    sep_apply (congrArg (fun p => Assn.list bOut ((targets G'.n (outAdj G')).take p ++
      List.replicate (cap - p) 0)) hdone)
    sep_apply (congrArg (fun p => Assn.list wtOut ((wTargets G').take p ++
      List.replicate (cap - p) 0)) hdone)
    sep_run
  · rw [← h0b]
  · rw [← h0b]

/-- Core CSR builder for `induceRenumber G verts` writing into pre-zeroed buffers `oOut` (`k + 1`),
`bOut` (`cap`), `wtOut` (`cap`) and returning `m' = (induceRenumber G verts).m`. -/
wram_def induceRenumberCore (vertP : ℕ) (o, b, wt, verts, newId, oOut, bOut, wtOut, k) {
  cur := 0
  for i in 0 .. k {
    mem[oOut + i] := cur
    u := mem[verts + i]
    lo := mem[o + u]
    hi := mem[o + u + 1]
    cur := vertP(b, wt, newId, bOut, wtOut, lo, hi, cur)
  }
  mem[oOut + k] := cur
  return cur
}

def induceRenumberCoreSpec (w : ℕ) : Spec (Graph × List ℕ × ℕ) where
  pre := fun (G, verts, cap) args => ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (vAddr : ℕ) (mAddr : ℕ)
      (oOut : ℕ) (bOut : ℕ) (wtOut : ℕ),
    ⌜args = [o, b, wt, vAddr, mAddr, oOut, bOut, wtOut, verts.length] ∧
      EdgesValid G ∧ (∀ v ∈ verts, v < G.n) ∧
      (induceRenumber G verts).m ≤ cap ∧ cap < 2 ^ w⌝ *
      wadj o b wt G * Assn.list vAddr verts * Assn.list mAddr (vertexMap G.n verts) *
      Assn.list oOut (List.replicate (verts.length + 1) 0) *
      Assn.list bOut (List.replicate cap 0) *
      Assn.list wtOut (List.replicate cap 0)
  post := fun (G, verts, _cap) args v => ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (vAddr : ℕ) (mAddr : ℕ)
      (oOut : ℕ) (bOut : ℕ) (wtOut : ℕ),
    ⌜args = [o, b, wt, vAddr, mAddr, oOut, bOut, wtOut, verts.length] ∧
      v = (induceRenumber G verts).m⌝ *
      wadj o b wt G * Assn.list vAddr verts * Assn.list mAddr (vertexMap G.n verts) *
      wadj oOut bOut wtOut (induceRenumber G verts)

theorem induceRenumberCore_meets {w : ℕ} {p : Program} {f vertP : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some (induceRenumberCore vertP))
    (hvp : Meets w p vertP ((induceRenumberVertexSpec w).withCost fun x _ =>
      65 * x.1.outDeg (x.2.1.getD x.2.2.2 0) + 25)) :
    Meets w p f ((induceRenumberCoreSpec w).withCost fun x _ =>
      70 * sumOutDeg x.1 x.2.1 + 75 * x.2.1.length + 45) := by
  sep_enter ⟨G, verts, cap⟩ with hG hbound hcap hcap_fit
  set G' := induceRenumber G verts with hG'_def
  have hGn : G'.n = verts.length := rfl
  have hG' : EdgesValid G' := edgesValid_induceRenumber G verts
  have htlen' : (targets G'.n (outAdj G')).length = G'.m := length_targets_outAdj hG'
  have hwlen' : (wTargets G').length = G'.m := length_wTargets_eq hG'
  have hwadj : wadj o b wt G =
      Assn.list o (offsets G.n (outAdj G)) * Assn.list b (targets G.n (outAdj G)) *
        Assn.list wt (wTargets G) := rfl
  sep_apply hwadj
  have h0o : List.replicate (verts.length + 1) 0 =
      (offsets G'.n (outAdj G')).take 0 ++ List.replicate (verts.length + 1 - 0) 0 := by simp
  have h0b : List.replicate cap 0 =
      (targets G'.n (outAdj G')).take (start (outAdj G') 0) ++
        List.replicate (cap - start (outAdj G') 0) 0 := by simp [start_zero]
  have h0w : List.replicate cap 0 =
      (wTargets G').take (start (outAdj G') 0) ++
        List.replicate (cap - start (outAdj G') 0) 0 := by simp [start_zero]
  sep_apply (congrArg (Assn.list oOut) h0o)
  sep_apply (congrArg (Assn.list bOut) h0b)
  sep_apply (congrArg (Assn.list wtOut) h0w)
  sep_step
  sep_for (fun i (t : ℕ × ℕ × ℕ) =>
      ⟨[o, b, wt, vAddr, mAddr, oOut, bOut, wtOut, verts.length, start (outAdj G') i, i,
        t.1, t.2.1, t.2.2],
       i ≤ verts.length,
       70 * (sumOutDeg G verts - sumOutDeg G (verts.take i)) + 65 * (verts.length - i) + 15,
       [Assn.list o (offsets G.n (outAdj G)),
        Assn.list b (targets G.n (outAdj G)),
        Assn.list wt (wTargets G),
        Assn.list vAddr verts,
        Assn.list mAddr (vertexMap G.n verts),
        Assn.list oOut ((offsets G'.n (outAdj G')).take i ++ List.replicate (verts.length + 1 - i) 0),
        Assn.list bOut ((targets G'.n (outAdj G')).take (start (outAdj G') i) ++
          List.replicate (cap - start (outAdj G') i) 0),
        Assn.list wtOut ((wTargets G').take (start (outAdj G') i) ++
          List.replicate (cap - start (outAdj G') i) 0)]⟩)
    with ⟨u, lo, hi⟩
  · have hvi_lt : verts[i] < G.n := hbound _ (List.getElem_mem hhi)
    have hvi_get : verts.getD i 0 = verts[i] := List.getD_eq_getElem _ 0 hhi
    have hlo_get : (offsets G.n (outAdj G))[verts[i]]'(by simp; omega) = start (outAdj G) verts[i] := by
      simp [offsets]
    have hhi_get : (offsets G.n (outAdj G))[verts[i] + 1]'(by simp; omega) =
        start (outAdj G) (verts[i] + 1) := by
      simp [offsets]
    have hstep_sum : sumOutDeg G (verts.take (i + 1)) = sumOutDeg G (verts.take i) + G.outDeg verts[i] :=
      sumOutDeg_take_succ G verts hhi
    have hsum_le : sumOutDeg G (verts.take (i + 1)) ≤ sumOutDeg G verts := by
      have := sumOutDeg_take_mono G verts (show i + 1 ≤ verts.length by omega)
      rwa [List.take_length] at this
    have ho_len : i < ((offsets G'.n (outAdj G')).take i ++ List.replicate (verts.length + 1 - i) 0).length := by
      simp [length_offsets, hGn]; omega
    sep_step
    have hset_o := set_offsets_step (G' := G') (u := i) (by exact hhi.le)
    sep_apply (congrArg (Assn.list oOut) hset_o)
    sep_step
    sep_step
    have hlo_eq : lo_1 = start (outAdj G) (verts.getD i 0) := by rw [hlo_1, hvi_get]; exact hlo_get
    subst hlo_eq
    sep_step
    have hhi_eq : hi_1 = start (outAdj G) (verts.getD i 0 + 1) := by rw [hhi_1, hvi_get]; exact hhi_get
    subst hhi_eq
    sep_step from (G, verts, cap, i)
  · have ho_len : verts.length <
        ((offsets G'.n (outAdj G')).take verts.length ++
          List.replicate (verts.length + 1 - verts.length) 0).length := by
      simp [length_offsets, hGn]
    sep_step
    have hset_o := set_offsets_step (G' := G') (u := verts.length) le_rfl
    have hfin_o : (offsets G'.n (outAdj G')).take (verts.length + 1) ++
        List.replicate (verts.length + 1 - (verts.length + 1)) 0 = offsets G'.n (outAdj G') := by
      have hlen_o : (offsets G'.n (outAdj G')).length = verts.length + 1 := length_offsets _ _
      rw [List.take_of_length_le (le_of_eq hlen_o), Nat.sub_self, List.replicate_zero,
        List.append_nil]
    sep_apply (congrArg (Assn.list oOut) (hset_o.trans hfin_o))
    have hstart' : start (outAdj G') verts.length = G'.m := start_outAdj_n hG'
    have hfin_b : Assn.list bOut ((targets G'.n (outAdj G')).take (start (outAdj G') verts.length) ++
          List.replicate (cap - start (outAdj G') verts.length) 0) =
        Assn.list bOut (targets G'.n (outAdj G')) *
          Assn.list (bOut + G'.m) (List.replicate (cap - G'.m) 0) := by
      rw [hstart', List.take_of_length_le (by rw [htlen']), Assn.list_append, htlen']
    have hfin_w : Assn.list wtOut ((wTargets G').take (start (outAdj G') verts.length) ++
          List.replicate (cap - start (outAdj G') verts.length) 0) =
        Assn.list wtOut (wTargets G') *
          Assn.list (wtOut + G'.m) (List.replicate (cap - G'.m) 0) := by
      rw [hstart', List.take_of_length_le (by rw [hwlen']), Assn.list_append, hwlen']
    sep_apply hfin_b
    sep_apply hfin_w
    sep_run
    rw [hwadj, wadj_eq]; sep_entail
    rw [List.take_length]; omega

/-- Space consumed by `graphInduceRenumber` with vertex count `k` and edge buffer capacity `cap`. -/
def induceRenumberSpace (k cap : ℕ) : ℕ := k + 1 + 2 * cap

/-- Tank-allocating builder for `induceRenumber G verts` in `k + 1 + 2 * cap` tank cells at `h`:
* `oOut = h` (`k + 1` cells),
* `bOut = h + k + 1` (`cap` cells),
* `wtOut = h + k + 1 + cap` (`cap` cells),
returning `m' = (induceRenumber G verts).m`. Typically called with `cap = sumOutDeg G verts`. -/
wram_def graphInduceRenumber (coreP : ℕ) (o, b, wt, verts, newId, k, cap, h) {
  m2 := coreP(o, b, wt, verts, newId, h, h + k + 1, h + k + 1 + cap, k)
  return m2
}

def graphInduceRenumberSpec (w : ℕ) : Spec (Graph × List ℕ × ℕ × ℕ) where
  pre := fun (G, verts, cap, r) args => ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (vAddr : ℕ) (mAddr : ℕ) (h : ℕ),
    ⌜args = [o, b, wt, vAddr, mAddr, verts.length, cap, h] ∧
      EdgesValid G ∧ (∀ v ∈ verts, v < G.n) ∧
      (induceRenumber G verts).m ≤ cap ∧
      h + induceRenumberSpace verts.length cap < 2 ^ w⌝ *
      wadj o b wt G * Assn.list vAddr verts * Assn.list mAddr (vertexMap G.n verts) *
      Assn.tank h (induceRenumberSpace verts.length cap + r)
  post := fun (G, verts, cap, r) args v => ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (vAddr : ℕ) (mAddr : ℕ) (h : ℕ),
    ⌜args = [o, b, wt, vAddr, mAddr, verts.length, cap, h] ∧
      v = (induceRenumber G verts).m⌝ *
      wadj o b wt G * Assn.list vAddr verts * Assn.list mAddr (vertexMap G.n verts) *
      wadj h (h + verts.length + 1) (h + verts.length + 1 + cap) (induceRenumber G verts) *
      Assn.tank (h + induceRenumberSpace verts.length cap) r

theorem graphInduceRenumber_meets {w : ℕ} {p : Program} {f coreP : ℕ}
    (hp : p.procs[f]? = some (graphInduceRenumber coreP))
    (hcore : Meets w p coreP ((induceRenumberCoreSpec w).withCost fun x _ =>
      70 * sumOutDeg x.1 x.2.1 + 75 * x.2.1.length + 45)) :
    Meets w p f ((graphInduceRenumberSpec w).withCost fun x _ =>
      70 * sumOutDeg x.1 x.2.1 + 75 * x.2.1.length + 80) := by
  sep_enter ⟨G, verts, cap, r⟩ with hG hbound hcap hfit
  have hsp : induceRenumberSpace verts.length cap + r =
      (verts.length + 1 + (cap + cap)) + r := by
    unfold induceRenumberSpace; omega
  sep_apply (congrArg (Assn.tank h) hsp)
  sep_apply Assn.tank_take h (verts.length + 1 + (cap + cap)) r
  sep_apply list_replicate_split h (verts.length + 1) (cap + cap)
  sep_apply list_replicate_split (h + (verts.length + 1)) cap cap
  have hcap_fit : cap < 2 ^ w := by unfold induceRenumberSpace at hfit; omega
  sep_step from (G, verts, cap)
  sep_run

/-! ### Module -/

/-- The local-time renumbering induced-subgraph module (self-contained, no dependencies). -/
def induceRenumberMod : Module String := ⟨[
  ("fillVertexMap", fun _ => fillVertexMap),
  ("clearVertexMap", fun _ => clearVertexMap),
  ("sumOutDegs", fun _ => sumOutDegs),
  ("induceRenumberVertex", fun _ => induceRenumberVertex),
  ("induceRenumberCore", fun idx => induceRenumberCore (idx "induceRenumberVertex")),
  ("graphInduceRenumber", fun idx => graphInduceRenumber (idx "induceRenumberCore"))
]⟩

theorem induceRenumberMod_noRand : induceRenumberMod.NoRand := by wram_no_rand

/-- Every procedure of `induceRenumberMod` meets its local-time specification. -/
theorem induceRenumberMod_meets {w : ℕ} {p : Program} {idx : String → ℕ} (hw : 1 < 2 ^ w)
    (hp : induceRenumberMod.Placed p idx) :
    MeetsO w p (idx "fillVertexMap") (fillVertexMapSpec w) (fun x _ => x.2.length + 1) ∧
    MeetsO w p (idx "clearVertexMap") clearVertexMapSpec (fun x _ => x.2.length + 1) ∧
    MeetsO w p (idx "sumOutDegs") (sumOutDegsSpec w) (fun x _ => x.2.length + 1) ∧
    MeetsO w p (idx "graphInduceRenumber") (graphInduceRenumberSpec w)
      (fun x _ => x.2.1.length + sumOutDeg x.1 x.2.1 + 1) := by
  have hfill := hp.get (n := "fillVertexMap") (b := fun _ => fillVertexMap)
    (by simp [induceRenumberMod])
  have hclr := hp.get (n := "clearVertexMap") (b := fun _ => clearVertexMap)
    (by simp [induceRenumberMod])
  have hsum := hp.get (n := "sumOutDegs") (b := fun _ => sumOutDegs)
    (by simp [induceRenumberMod])
  have hv := hp.get (n := "induceRenumberVertex") (b := fun _ => induceRenumberVertex)
    (by simp [induceRenumberMod])
  have hc := hp.get (n := "induceRenumberCore")
    (b := fun idx => induceRenumberCore (idx "induceRenumberVertex"))
    (by simp [induceRenumberMod])
  have hg := hp.get (n := "graphInduceRenumber")
    (b := fun idx => graphInduceRenumber (idx "induceRenumberCore"))
    (by simp [induceRenumberMod])
  have hcM := induceRenumberCore_meets hw hc (induceRenumberVertex_meets hw hv)
  exact ⟨
    MeetsO.of_meets (fillVertexMap_meets hw hfill) ⟨30, fun _ => by dsimp; wr_omega⟩,
    MeetsO.of_meets (clearVertexMap_meets hw hclr) ⟨30, fun _ => by dsimp; wr_omega⟩,
    MeetsO.of_meets (sumOutDegs_meets hw hsum) ⟨45, fun _ => by dsimp; wr_omega⟩,
    MeetsO.of_meets (graphInduceRenumber_meets hg hcM) ⟨80, fun _ => by dsimp; wr_omega⟩
  ⟩

end NegSSSP.Wram
