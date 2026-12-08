module

public import WordRAM.Sep.Tactic
public import WordRAM.Sep.CostSpec
public import WordRAM.Std.Adjacency
public import WordRAM.Syntax
public import WordRAM.Module
public import NegSSSP.PathCover.Prog.Layout
public import NegSSSP.PathCover.Prog.SetOps

/-!
# Indexing, representatives, and offset-counting passes for `compactInduce`

This file proves the CSR identities for `compactInduce G S repSet` and implements the first half
of the low-level local-time passes used by `compactInduceProg`:

* `markIndices`: writes `mark[vs[i]] := i + 1` for a duplicate-free list `vs` of length `k`, in
  `O(k + 1)`.
* `buildCompactReps`: scans a representative vertex list `repSet` and writes `(v, mark[v] - 1)`
  for each `v ∈ repSet ∩ S` into `repOut`, returning `(repSet ∩ S).card`, in `O(|repSet| + 1)`.
* `compactCountVertex` & `compactCountOffsets`: computes the CSR offsets array and edge count of
  `compactInduce G S repSet` in `O(|S| + outDegSum G S + 1)`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std NegSSSP.Graph NegSSSP.Wram

namespace NegSSSP.PathCover

/-! ## Index-marking array (`idxMarkArr`) -/

/-- Array of length `n` holding `(vs.take k).idxOf v + 1` on `vs.take k` and `0` elsewhere. -/
def idxMarkArr (n : ℕ) (vs : List ℕ) (k : ℕ) : List ℕ :=
  (List.range n).map fun v => if v ∈ vs.take k then (vs.take k).idxOf v + 1 else 0

@[simp, sep_len] theorem length_idxMarkArr (n : ℕ) (vs : List ℕ) (k : ℕ) :
    (idxMarkArr n vs k).length = n := by
  simp [idxMarkArr]

theorem idxMarkArr_zero (n : ℕ) (vs : List ℕ) :
    idxMarkArr n vs 0 = List.replicate n 0 := by
  refine List.ext_getElem (by simp) fun i _ _ => ?_
  simp [idxMarkArr]

theorem idxMarkArr_getElem {n : ℕ} {vs : List ℕ} {k v : ℕ} (hv : v < (idxMarkArr n vs k).length) :
    (idxMarkArr n vs k)[v] = if v ∈ vs.take k then (vs.take k).idxOf v + 1 else 0 := by
  simp [idxMarkArr]

theorem idxMarkArr_full_getElem {n : ℕ} {vs : List ℕ} {v : ℕ}
    (hv : v < (idxMarkArr n vs vs.length).length) :
    (idxMarkArr n vs vs.length)[v] = if v ∈ vs then vs.idxOf v + 1 else 0 := by
  simp [idxMarkArr]

private theorem idxOf_append_of_mem {α : Type*} [BEq α] [LawfulBEq α] {xs ys : List α} {a : α}
    (h : a ∈ xs) : (xs ++ ys).idxOf a = xs.idxOf a := by
  induction xs with
  | nil => simp at h
  | cons x rest ih =>
    simp only [List.cons_append, List.idxOf_cons]
    by_cases hxa : (x == a) = true
    · simp [hxa]
    · simp only [Bool.not_eq_true] at hxa
      have hne : x ≠ a := fun heq => by subst heq; simp at hxa
      have hmem : a ∈ rest := by
        rcases List.mem_cons.1 h with rfl | h'
        · exact absurd rfl hne
        · exact h'
      simp [hxa, ih hmem]

private theorem idxOf_append_singleton_of_not_mem {α : Type*} [BEq α] [LawfulBEq α] {xs : List α}
    {a : α} (h : a ∉ xs) : (xs ++ [a]).idxOf a = xs.length := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    have hne : x ≠ a := fun heq => h (heq ▸ List.mem_cons_self ..)
    have hbeq : (x == a) = false := beq_false_of_ne hne
    have hnot : a ∉ rest := fun hm => h (List.mem_cons_of_mem x hm)
    simp [List.cons_append, List.idxOf_cons, hbeq, ih hnot]

theorem idxMarkArr_set_succ {n : ℕ} {vs : List ℕ} (hnd : vs.Nodup) {i : ℕ} (hi : i < vs.length) :
    (idxMarkArr n vs i).set vs[i] (i + 1) = idxMarkArr n vs (i + 1) := by
  have hnot : vs[i] ∉ vs.take i := by
    intro hm
    obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hm
    have hjt : j < i := by simp at hj; omega
    have hjl : j < vs.length := by omega
    rw [List.getElem_take] at hjeq
    have hinj := (List.nodup_iff_injective_getElem.1 hnd)
      (a₁ := (⟨j, hjl⟩ : Fin vs.length)) (a₂ := (⟨i, hi⟩ : Fin vs.length)) hjeq
    have : j = i := Fin.mk.inj hinj
    omega
  refine List.ext_getElem (by simp) fun j h₁ _ => ?_
  simp only [List.length_set, length_idxMarkArr] at h₁
  simp only [List.getElem_set, idxMarkArr, List.getElem_map, List.getElem_range]
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some]
  by_cases hxj : vs[i] = j
  · subst hxj
    simp only [↓reduceIte, List.mem_append, List.mem_singleton, or_true]
    rw [idxOf_append_singleton_of_not_mem hnot, List.length_take, Nat.min_eq_left hi.le]
  · have hjx : j ≠ vs[i] := Ne.symm hxj
    simp only [hxj, ↓reduceIte, List.mem_append, List.mem_singleton, hjx, or_false]
    split_ifs with hm
    · rw [idxOf_append_of_mem hm]
    · rfl

/-- Write `mark[pi[i]] := i + 1` for `i = 0, …, k - 1`. -/
wram_def markIndices (pi, k, mark) {
  for i in 0 .. k {
    u := mem[pi + i]
    mem[mark + u] := i + 1
  }
  return 0
}

def markIndicesSpec (w : ℕ) : Spec (ℕ × List ℕ) where
  pre := fun (n, vs) args => ⨆ (pi : ℕ) (mark : ℕ),
    ⌜args = [pi, vs.length, mark] ∧ vs.Nodup ∧ (∀ v ∈ vs, v < n) ∧
      vs.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pi vs * Assn.list mark (List.replicate n 0)
  post := fun (n, vs) args r => ⨆ (pi : ℕ) (mark : ℕ),
    ⌜args = [pi, vs.length, mark] ∧ r = 0⌝ *
      Assn.list pi vs * Assn.list mark (idxMarkArr n vs vs.length)

theorem markIndices_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some markIndices) :
    Meets w p f ((markIndicesSpec w).withCost fun x _ => 28 * x.2.length + 15) := by
  sep_enter ⟨n, vs⟩ with hnd hlt hlen hw1
  sep_apply (congrArg (Assn.list mark) (idxMarkArr_zero n vs).symm)
  sep_for (fun i (u : ℕ) =>
    ⟨[pi, vs.length, mark, i, u], i ≤ vs.length,
     19 * (vs.length - i) + 4,
     [Assn.list pi vs, Assn.list mark (idxMarkArr n vs i)]⟩) with u
  · have hui : vs[i] < n := hlt vs[i] (List.getElem_mem hhi)
    sep_run
    exact idxMarkArr_set_succ hnd hhi
  · sep_run

theorem markIndices_meetsO {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some markIndices) :
    MeetsO w p f (markIndicesSpec w) fun x _ => x.2.length + 1 :=
  MeetsO.of_meets (markIndices_meets hp) (by wram_dominated)

/-! ## Building the representative list of `compactInduce` -/

/-- Representative pair list built by scanning `rs` against `S`. -/
def compactRepList (S : Finset ℕ) (rs : List ℕ) : List (ℕ × ℕ) :=
  rs.filterMap fun v => if v ∈ S then some (v, (S.sort (· ≤ ·)).idxOf v) else none

theorem compactRepList_take_succ (S : Finset ℕ) (rs : List ℕ) {i : ℕ} (hi : i < rs.length) :
    compactRepList S (rs.take (i + 1)) =
      if rs[i] ∈ S then compactRepList S (rs.take i) ++ [(rs[i], (S.sort (· ≤ ·)).idxOf rs[i])]
      else compactRepList S (rs.take i) := by
  unfold compactRepList
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.filterMap_append]
  by_cases hm : rs[i] ∈ S <;> simp [hm]

theorem compactRepList_map_fst (S : Finset ℕ) (rs : List ℕ) :
    (compactRepList S rs).map Prod.fst = rs.filter fun v => decide (v ∈ S) := by
  induction rs with
  | nil => simp [compactRepList]
  | cons v rest ih =>
    simp only [compactRepList, List.filterMap_cons, List.filter_cons, decide_eq_true_eq] at ih ⊢
    by_cases hm : v ∈ S <;> simp [hm, ih]

theorem compactRepList_length_le {S : Finset ℕ} {rs : List ℕ} (hnd : rs.Nodup) :
    (compactRepList S rs).length ≤ S.card := by
  have hmap := compactRepList_map_fst S rs
  have hnd' : ((compactRepList S rs).map Prod.fst).Nodup := by
    rw [hmap]; exact hnd.filter _
  have hsub : ((compactRepList S rs).map Prod.fst).toFinset ⊆ S := by
    intro x hx
    rw [List.mem_toFinset, hmap, List.mem_filter] at hx
    exact of_decide_eq_true hx.2
  calc (compactRepList S rs).length
      = ((compactRepList S rs).map Prod.fst).length := (List.length_map _).symm
    _ = ((compactRepList S rs).map Prod.fst).toFinset.card := (List.toFinset_card_of_nodup hnd').symm
    _ ≤ S.card := Finset.card_le_card hsub

theorem compactRepList_isRepPairs (G : Graph) {S repSet : Finset ℕ} {rs : List ℕ}
    (h : IsVertList repSet rs) :
    IsRepPairs (compactInduce G S repSet) (compactRepList S rs) := by
  refine ⟨?_, ?_⟩
  · rw [compactRepList_map_fst]; exact h.1.filter _
  · intro v x
    simp only [compactRepList, List.mem_filterMap, compactInduce]
    constructor
    · rintro ⟨w, hw, hite⟩
      split_ifs at hite with hm
      simp only [Option.some.injEq, Prod.mk.injEq] at hite
      rcases hite with ⟨rfl, rfl⟩
      have hwr : w ∈ repSet := h.mem_iff.1 hw
      simp [hwr, hm]
    · intro heq
      split_ifs at heq with hcond
      simp only [Option.some.injEq] at heq
      subst heq
      exact ⟨v, h.mem_iff.2 hcond.1, by simp [hcond.2]⟩

/-- Scan `rAddr[0 .. rLen - 1]` and append `(v, mark[v] - 1)` to `repOut` whenever `mark[v] ≠ 0`,
returning the number of pairs written. -/
wram_def buildCompactReps (rAddr, rLen, mark, repOut) {
  k := 0
  for i in 0 .. rLen {
    v := mem[rAddr + i]
    mv := mem[mark + v]
    if mv {
      mem[repOut + k + k] := v
      mem[repOut + k + k + 1] := mv - 1
      k := k + 1
    }
  }
  return k
}

def buildCompactRepsSpec (w : ℕ) : Spec (ℕ × Finset ℕ × List ℕ) where
  pre := fun (n, S, rs) args => ⨆ (rAddr : ℕ) (mark : ℕ) (repOut : ℕ),
    ⌜args = [rAddr, rs.length, mark, repOut] ∧ rs.Nodup ∧ (∀ v ∈ rs, v < n) ∧
      1 < 2 ^ w⌝ *
      Assn.list rAddr rs *
      Assn.list mark (idxMarkArr n (S.sort (· ≤ ·)) S.card) *
      Assn.list repOut (List.replicate (2 * S.card) 0)
  post := fun (n, S, rs) args r => ⨆ (rAddr : ℕ) (mark : ℕ) (repOut : ℕ),
    ⌜args = [rAddr, rs.length, mark, repOut] ∧ r = (compactRepList S rs).length⌝ *
      Assn.list rAddr rs *
      Assn.list mark (idxMarkArr n (S.sort (· ≤ ·)) S.card) *
      Assn.list repOut (repCells (compactRepList S rs) ++
        List.replicate (2 * S.card - 2 * (compactRepList S rs).length) 0)

theorem buildCompactReps_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some buildCompactReps) :
    Meets w p f ((buildCompactRepsSpec w).withCost fun x _ => 55 * x.2.2.length + 20) := by
  sep_enter ⟨n, S, rs⟩ with hnd hlt hw1
  have hslen : (S.sort (· ≤ ·)).length = S.card := Finset.length_sort _
  sep_step
  sep_for (fun i (t : ℕ × ℕ) =>
    let cr := compactRepList S (rs.take i)
    ⟨[rAddr, rs.length, mark, repOut, cr.length, i, t.1, t.2], i ≤ rs.length,
     45 * (rs.length - i) + 4,
     [Assn.list rAddr rs,
      Assn.list mark (idxMarkArr n (S.sort (· ≤ ·)) S.card),
      Assn.list repOut (repCells cr ++ List.replicate (2 * S.card - 2 * cr.length) 0)]⟩)
    with ⟨v, mv⟩
  · have hvi : rs[i] < n := hlt rs[i] (List.getElem_mem hhi)
    have hsucc := compactRepList_take_succ S rs hhi
    have hle_next : (compactRepList S (rs.take (i + 1))).length ≤ S.card :=
      compactRepList_length_le (hnd.sublist (List.take_sublist _ _))
    sep_step
    sep_step
    have hmv : mv_1 = if rs[i] ∈ S then (S.sort (· ≤ ·)).idxOf rs[i] + 1 else 0 := by
      rw [hmv_1, ← hslen, idxMarkArr_full_getElem]; simp only [Finset.mem_sort]
    by_cases hmem : rs[i] ∈ S
    · simp only [hmem, ↓reduceIte] at hmv hsucc
      have hkl : (compactRepList S (rs.take i)).length + 1 ≤ S.card := by
        rw [hsucc] at hle_next; simpa using hle_next
      subst hmv
      sep_run
      rw [hsucc, repCells_append]
      have hsp := set_pair_append_replicate (xs := repCells (compactRepList S (rs.take i)))
        (cap := 2 * S.card) (v := rs[i]) (r := (S.sort (· ≤ ·)).idxOf rs[i])
        (by simp only [length_repCells]; omega)
      simp only [length_repCells] at hsp
      rw [← Nat.two_mul]
      have hlen_succ : (compactRepList S (rs.take i) ++
          [(rs[i], (S.sort (· ≤ ·)).idxOf rs[i])]).length =
          (compactRepList S (rs.take i)).length + 1 := by simp
      rw [hlen_succ]
      simpa [repCells, Nat.mul_add, Nat.add_assoc] using hsp
    · simp only [hmem, ↓reduceIte] at hmv hsucc
      subst hmv
      sep_run
  · sep_run

theorem buildCompactReps_meetsO {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some buildCompactReps) :
    MeetsO w p f (buildCompactRepsSpec w) fun x _ => x.2.2.length + 1 :=
  MeetsO.of_meets (buildCompactReps_meets hp) (by wram_dominated)

/-! ## CSR identities for `compactInduce` -/

/-- The CSR out-edges of vertex `i < S.card` in `compactInduce G S repSet`. -/
theorem outEdges_compactInduce (G : Graph) (S repSet : Finset ℕ) {i : ℕ} (hi : i < S.card) :
    outEdges (compactInduce G S repSet).graph i =
      (outEdges G ((S.sort (· ≤ ·)).getD i 0)).filterMap fun vw =>
        if vw.1 ∈ S then some ((S.sort (· ≤ ·)).idxOf vw.1, vw.2) else none := by
  set vs := S.sort (· ≤ ·)
  have hlen : vs.length = S.card := Finset.length_sort _
  have hi' : i < vs.length := by omega
  unfold outEdges compactInduce
  simp only [List.filter_flatMap]
  have hflt : (List.range vs.length).flatMap (fun j =>
      (G.edges.filterMap fun e =>
        if e.1 = vs.getD j 0 ∧ e.2.1 ∈ S then some (j, vs.idxOf e.2.1, e.2.2) else none).filter
        fun e => decide (e.1 = i)) =
      G.edges.filterMap fun e =>
        if e.1 = vs.getD i 0 ∧ e.2.1 ∈ S then some (i, vs.idxOf e.2.1, e.2.2) else none := by
    have hsplit : List.range vs.length = List.range i ++ i :: List.range' (i + 1) (vs.length - (i + 1)) := by
      rw [List.range_eq_range', List.range_eq_range']
      have := List.range'_append (s := 0) (m := i) (n := vs.length - i) (step := 1)
      simp only [Nat.zero_add, Nat.one_mul] at this
      rw [show i + (vs.length - i) = vs.length by omega] at this
      rw [← this]
      congr 1
      have hpos : vs.length - i = (vs.length - (i + 1)) + 1 := by omega
      rw [hpos, List.range'_succ]
    have hnil : ∀ j, j ≠ i →
        (G.edges.filterMap fun e =>
          if e.1 = vs.getD j 0 ∧ e.2.1 ∈ S then some (j, vs.idxOf e.2.1, e.2.2) else none).filter
          (fun e => decide (e.1 = i)) = [] := by
      intro j hji
      rw [List.filter_eq_nil_iff]
      intro e he
      rw [List.mem_filterMap] at he
      obtain ⟨e', _, hite⟩ := he
      split_ifs at hite
      simp only [Option.some.injEq] at hite
      subst hite; simp [hji]
    have hself : (G.edges.filterMap fun e =>
        if e.1 = vs.getD i 0 ∧ e.2.1 ∈ S then some (i, vs.idxOf e.2.1, e.2.2) else none).filter
        (fun e => decide (e.1 = i)) =
        G.edges.filterMap fun e =>
          if e.1 = vs.getD i 0 ∧ e.2.1 ∈ S then some (i, vs.idxOf e.2.1, e.2.2) else none := by
      rw [List.filter_eq_self]
      intro e he
      rw [List.mem_filterMap] at he
      obtain ⟨e', _, hite⟩ := he
      split_ifs at hite
      simp only [Option.some.injEq] at hite
      subst hite; simp
    rw [hsplit, List.flatMap_append, List.flatMap_cons]
    have h1 : (List.range i).flatMap (fun j =>
        (G.edges.filterMap fun e =>
          if e.1 = vs.getD j 0 ∧ e.2.1 ∈ S then some (j, vs.idxOf e.2.1, e.2.2) else none).filter
          fun e => decide (e.1 = i)) = [] := by
      rw [List.flatMap_eq_nil_iff]
      intro j hj; exact hnil j (by rw [List.mem_range] at hj; omega)
    have h2 : (List.range' (i + 1) (vs.length - (i + 1))).flatMap (fun j =>
        (G.edges.filterMap fun e =>
          if e.1 = vs.getD j 0 ∧ e.2.1 ∈ S then some (j, vs.idxOf e.2.1, e.2.2) else none).filter
          fun e => decide (e.1 = i)) = [] := by
      rw [List.flatMap_eq_nil_iff]
      intro j hj; exact hnil j (by rw [List.mem_range'_1] at hj; omega)
    rw [h1, h2, hself, List.nil_append, List.append_nil]
  rw [hflt, List.map_filterMap, List.filterMap_map, List.filterMap_filter]
  apply List.filterMap_congr; intro e _
  by_cases h1 : e.1 = vs.getD i 0 <;> by_cases h2 : e.2.1 ∈ S <;> simp [h1, h2]

theorem edgesValid_compactInduce (G : Graph) (S repSet : Finset ℕ) :
    EdgesValid (compactInduce G S repSet).graph := by
  intro e he
  rcases e with ⟨i, j, c⟩
  rw [compactInduce_mem_edges_iff] at he
  exact ⟨by rw [compactInduce_n]; exact he.1, by rw [compactInduce_n]; exact he.2.1⟩

/-- Number of edges among the first `r` outgoing edges of `u` whose head lies in `S`. -/
def ciKept (G : Graph) (S : Finset ℕ) (u r : ℕ) : ℕ :=
  (((outEdges G u).take r).filter fun vw => decide (vw.1 ∈ S)).length

theorem ciKept_zero (G : Graph) (S : Finset ℕ) (u : ℕ) : ciKept G S u 0 = 0 := rfl

theorem ciKept_succ (G : Graph) (S : Finset ℕ) {u r : ℕ} (hr : r < (outEdges G u).length) :
    ciKept G S u (r + 1) = ciKept G S u r +
      if ((outEdges G u).getD r (0, 0)).1 ∈ S then 1 else 0 := by
  simp only [ciKept, List.take_add_one, List.getElem?_eq_getElem hr, Option.toList_some,
    List.filter_append, List.length_append, List.getD_eq_getElem _ _ hr]
  by_cases hm : ((outEdges G u)[r]'hr).1 ∈ S <;> simp [hm]

theorem length_filterMap_ite_eq_length_filter {α β : Type*} (l : List α) (p : α → Prop)
    [DecidablePred p] (f : α → β) :
    (l.filterMap fun x => if p x then some (f x) else none).length =
      (l.filter fun x => decide (p x)).length := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    by_cases h : p a <;> simp [h, ih]

theorem ciKept_all (G : Graph) (S repSet : Finset ℕ) {i : ℕ} (hi : i < S.card) :
    ciKept G S ((S.sort (· ≤ ·)).getD i 0) (outEdges G ((S.sort (· ≤ ·)).getD i 0)).length =
      (outAdj (compactInduce G S repSet).graph i).length := by
  unfold ciKept
  rw [List.take_length, outAdj, List.length_map, outEdges_compactInduce G S repSet hi]
  exact (length_filterMap_ite_eq_length_filter _ _ _).symm

theorem ciKept_le (G : Graph) (S repSet : Finset ℕ) {i : ℕ} (hi : i < S.card) (r : ℕ) :
    ciKept G S ((S.sort (· ≤ ·)).getD i 0) r ≤ (outAdj (compactInduce G S repSet).graph i).length := by
  rw [← ciKept_all G S repSet hi]
  unfold ciKept
  rw [List.take_length]
  exact ((List.take_sublist r _).filter _).length_le

/-- Sum of `G.outDeg` over the suffix `vs.drop i`. -/
def outDegRem (G : Graph) (vs : List ℕ) (i : ℕ) : ℕ :=
  ((vs.drop i).map G.outDeg).sum

theorem outDegRem_zero_sort (G : Graph) (S : Finset ℕ) :
    outDegRem G (S.sort (· ≤ ·)) 0 = outDegSum G S := by
  unfold outDegRem outDegSum
  rw [List.drop_zero, ← List.sum_toFinset _ (Finset.sort_nodup _ _)]
  congr 1; ext x; simp

theorem outDegRem_step (G : Graph) (vs : List ℕ) {i : ℕ} (hi : i < vs.length) :
    outDegRem G vs i = G.outDeg vs[i] + outDegRem G vs (i + 1) := by
  unfold outDegRem
  rw [List.drop_eq_getElem_cons hi, List.map_cons, List.sum_cons]

theorem outDegRem_end (G : Graph) (vs : List ℕ) :
    outDegRem G vs vs.length = 0 := by
  simp [outDegRem]

theorem compactInduce_m_le_outDegSum (G : Graph) (S repSet : Finset ℕ) :
    (compactInduce G S repSet).graph.m ≤ outDegSum G S := by
  have hvalid := edgesValid_compactInduce G S repSet
  rw [← start_outAdj_n hvalid, compactInduce_n, ← outDegRem_zero_sort G S]
  set vs := S.sort (· ≤ ·)
  have hlen : vs.length = S.card := Finset.length_sort _
  suffices ∀ k ≤ S.card, start (outAdj (compactInduce G S repSet).graph) k + outDegRem G vs k ≤
      outDegRem G vs 0 by
    have h := this S.card le_rfl
    have he : outDegRem G vs S.card = 0 := by rw [← hlen]; exact outDegRem_end G vs
    omega
  intro k hk
  induction k with
  | zero => simp [start]
  | succ k ih =>
    have hlt : k < S.card := by omega
    have hdeg_le : (outAdj (compactInduce G S repSet).graph k).length ≤ G.outDeg (vs.getD k 0) := by
      rw [← ciKept_all G S repSet hlt]
      unfold ciKept
      rw [List.take_length]
      exact (List.length_filter_le _ _).trans (by rw [length_outEdges])
    have hrem := outDegRem_step G vs (i := k) (by omega)
    rw [List.getD_eq_getElem _ _ (by omega)] at hdeg_le
    rw [start_succ]
    have := ih (by omega)
    omega

/-! ## Counting offsets of `compactInduce` -/

/-- Count edges out of `u` (at `b[lo .. hi - 1]`) whose head has `mark[v] ≠ 0`. -/
wram_def compactCountVertex (b, mark, lo, hi, cur) {
  c := cur
  for e in lo .. hi {
    v := mem[b + e]
    if mem[mark + v] {
      c := c + 1
    }
  }
  return c
}

def compactCountVertexSpec (w : ℕ) : Spec (Graph × Finset ℕ × Finset ℕ × ℕ) where
  pre := fun (G, S, repSet, i) args => ⨆ (b : ℕ) (mark : ℕ),
    let u := (S.sort (· ≤ ·)).getD i 0
    let G' := (compactInduce G S repSet).graph
    ⌜args = [b, mark, start (outAdj G) u, start (outAdj G) (u + 1), start (outAdj G') i] ∧
      EdgesValid G ∧ i < S.card ∧ u < G.n ∧ G'.m < 2 ^ w⌝ *
      Assn.list b (targets G.n (outAdj G)) *
      Assn.list mark (idxMarkArr G.n (S.sort (· ≤ ·)) S.card)
  post := fun (G, S, repSet, i) args r => ⨆ (b : ℕ) (mark : ℕ),
    let u := (S.sort (· ≤ ·)).getD i 0
    let G' := (compactInduce G S repSet).graph
    ⌜args = [b, mark, start (outAdj G) u, start (outAdj G) (u + 1), start (outAdj G') i] ∧
      r = start (outAdj G') (i + 1)⌝ *
      Assn.list b (targets G.n (outAdj G)) *
      Assn.list mark (idxMarkArr G.n (S.sort (· ≤ ·)) S.card)

theorem compactCountVertex_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some compactCountVertex) :
    Meets w p f ((compactCountVertexSpec w).withCost fun x _ =>
      38 * x.1.outDeg ((x.2.1.sort (· ≤ ·)).getD x.2.2.2 0) + 20) := by
  sep_enter ⟨G, S, repSet, i⟩ with hG hi hu hm'w
  set u := (S.sort (· ≤ ·)).getD i 0
  set G' := (compactInduce G S repSet).graph
  have hslen : (S.sort (· ≤ ·)).length = S.card := Finset.length_sort _
  have hvalid' : EdgesValid G' := edgesValid_compactInduce G S repSet
  have hn' : G'.n = S.card := compactInduce_n G S repSet
  have hsi1_le : start (outAdj G') (i + 1) ≤ G'.m := by
    have := start_mono (outAdj G') (show i + 1 ≤ G'.n by omega)
    rwa [start_outAdj_n hvalid'] at this
  have htlen : (targets G.n (outAdj G)).length = G.m := length_targets_outAdj hG
  have hsu1 : start (outAdj G) (u + 1) ≤ G.m := by
    have := start_mono (outAdj G) (show u + 1 ≤ G.n by omega)
    rwa [start_outAdj_n hG] at this
  have hsu : start (outAdj G) u ≤ start (outAdj G) (u + 1) := start_mono (outAdj G) (by omega)
  have hdeg : start (outAdj G) (u + 1) - start (outAdj G) u = G.outDeg u := by
    rw [start_succ, length_outAdj]; omega
  sep_step
  subst hc
  sep_for (fun e (v : ℕ) =>
    let pos := start (outAdj G') i + ciKept G S u (e - start (outAdj G) u)
    ⟨[b, mark, start (outAdj G) u, start (outAdj G) (u + 1), start (outAdj G') i, pos, e, v],
     start (outAdj G) u ≤ e ∧ e ≤ start (outAdj G) (u + 1),
     28 * (start (outAdj G) (u + 1) - e) + 4,
     [Assn.list b (targets G.n (outAdj G)),
      Assn.list mark (idxMarkArr G.n (S.sort (· ≤ ·)) S.card)]⟩) with v
  · set r := e - start (outAdj G) u
    have hr : r < (outEdges G u).length := by
      rw [start_succ, length_outAdj] at hhi; rw [length_outEdges]; omega
    have her : start (outAdj G) u + r = e := by omega
    have hr_succ : e + 1 - start (outAdj G) u = r + 1 := by omega
    have hve : (targets G.n (outAdj G))[e]'(by omega) = ((outEdges G u).getD r (0, 0)).1 := by
      rw [← List.getD_eq_getElem _ 0 (by omega), ← her]
      exact targets_outAdj_getD hu hr
    have hvlt : ((outEdges G u).getD r (0, 0)).1 < G.n := by
      rw [← hve]; exact targets_outAdj_lt hG (List.getElem_mem _)
    sep_step
    have hveq : v_1 = ((outEdges G u).getD r (0, 0)).1 := by rw [hv_1, hve]
    have hmv : (idxMarkArr G.n (S.sort (· ≤ ·)) S.card)[v_1]'(by simp; omega) =
        if ((outEdges G u).getD r (0, 0)).1 ∈ S then
          (S.sort (· ≤ ·)).idxOf ((outEdges G u).getD r (0, 0)).1 + 1 else 0 := by
      rw [← hslen, idxMarkArr_full_getElem, hveq]; simp only [Finset.mem_sort]
    by_cases hmem : ((outEdges G u).getD r (0, 0)).1 ∈ S
    · have hks : ciKept G S u (r + 1) = ciKept G S u r + 1 := by
        rw [ciKept_succ G S hr]; simp only [hmem, ↓reduceIte]
      have hpos_lt : start (outAdj G') i + ciKept G S u r + 1 < 2 ^ w := by
        have hkle : ciKept G S u (r + 1) ≤ (outAdj G' i).length := ciKept_le G S repSet hi (r + 1)
        have hss := start_succ (outAdj G') i
        omega
      have hnz : (idxMarkArr G.n (S.sort (· ≤ ·)) S.card)[v_1]'(by simp; omega) ≠ 0 := by
        rw [hmv]; simp only [hmem, ↓reduceIte]; omega
      sep_run
      rw [hr_succ, hks]; omega
    · have hks : ciKept G S u (r + 1) = ciKept G S u r := by
        rw [ciKept_succ G S hr]; simp only [hmem, ↓reduceIte]; omega
      have hz : (idxMarkArr G.n (S.sort (· ≤ ·)) S.card)[v_1]'(by simp; omega) = 0 := by
        rw [hmv]; simp only [hmem, ↓reduceIte]
      sep_run
  · sep_run
    rw [hdeg, ← length_outEdges, ciKept_all G S repSet hi, start_succ]
  · simp [ciKept_zero]

/-- Compute the CSR offsets of `compactInduce G S repSet` into `oOut[0 .. k]`, returning `m'`. -/
wram_def compactCountOffsets (cntV : ℕ) (o, b, pi, mark, oOut, k) {
  cur := 0
  mem[oOut] := 0
  for i in 0 .. k {
    u := mem[pi + i]
    lo := mem[o + u]
    hi := mem[o + u + 1]
    cur := cntV(b, mark, lo, hi, cur)
    mem[oOut + i + 1] := cur
  }
  return cur
}

def compactCountOffsetsSpec (w : ℕ) : Spec (Graph × Finset ℕ × Finset ℕ) where
  pre := fun (G, S, repSet) args => ⨆ (o : ℕ) (b : ℕ) (pi : ℕ) (mark : ℕ) (oOut : ℕ),
    ⌜args = [o, b, pi, mark, oOut, S.card] ∧ EdgesValid G ∧ S ⊆ Finset.range G.n ∧
      (compactInduce G S repSet).graph.m < 2 ^ w⌝ *
      Assn.adj o b G.n (outAdj G) *
      Assn.list pi (S.sort (· ≤ ·)) *
      Assn.list mark (idxMarkArr G.n (S.sort (· ≤ ·)) S.card) *
      Assn.list oOut (List.replicate (S.card + 1) 0)
  post := fun (G, S, repSet) args r => ⨆ (o : ℕ) (b : ℕ) (pi : ℕ) (mark : ℕ) (oOut : ℕ),
    let G' := (compactInduce G S repSet).graph
    ⌜args = [o, b, pi, mark, oOut, S.card] ∧ r = G'.m⌝ *
      Assn.adj o b G.n (outAdj G) *
      Assn.list pi (S.sort (· ≤ ·)) *
      Assn.list mark (idxMarkArr G.n (S.sort (· ≤ ·)) S.card) *
      Assn.list oOut (offsets S.card (outAdj G'))

private theorem set_offsets_take_succ (n : ℕ) (adj : ℕ → List ℕ) {i : ℕ} (hi : i < n) :
    ((offsets n adj).take (i + 1) ++ List.replicate (n - i) 0).set (i + 1) (start adj (i + 1)) =
      (offsets n adj).take (i + 2) ++ List.replicate (n - (i + 1)) 0 := by
  have h1 : (offsets n adj).take (i + 2) = (offsets n adj).take (i + 1) ++ [start adj (i + 1)] := by
    rw [List.take_add_one, List.getElem?_eq_getElem (by simp [offsets]; omega)]
    simp [offsets]
  have hrem : n - i = 1 + (n - (i + 1)) := by omega
  have htk : ((offsets n adj).take (i + 1)).length = i + 1 := by
    simp [offsets]; omega
  rw [h1, hrem, List.replicate_add, List.set_append_right _ _ (by omega), htk, Nat.sub_self]
  simp [List.append_assoc]

theorem compactCountOffsets_meets {w : ℕ} {p : Program} {f cntV : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some (compactCountOffsets cntV))
    (hcnt : Meets w p cntV ((compactCountVertexSpec w).withCost fun x _ =>
      38 * x.1.outDeg ((x.2.1.sort (· ≤ ·)).getD x.2.2.2 0) + 20)) :
    Meets w p f ((compactCountOffsetsSpec w).withCost fun x _ =>
      38 * outDegSum x.1 x.2.1 + 75 * x.2.1.card + 35) := by
  sep_enter ⟨G, S, repSet⟩ with hG hSn hm'w
  set vs := S.sort (· ≤ ·)
  set G' := (compactInduce G S repSet).graph
  have hlen : vs.length = S.card := Finset.length_sort _
  have hvalid' : EdgesValid G' := edgesValid_compactInduce G S repSet
  have hadj : Assn.adj o b G.n (outAdj G) =
      Assn.list o (offsets G.n (outAdj G)) * Assn.list b (targets G.n (outAdj G)) := rfl
  sep_apply hadj
  sep_step
  sep_step
  have h0 : (List.replicate (S.card + 1) 0).set 0 0 =
      (offsets S.card (outAdj G')).take 1 ++ List.replicate S.card 0 := by
    have ht1 : (offsets S.card (outAdj G')).take 1 = [0] := by
      unfold offsets
      rw [List.range_succ_eq_map]
      simp [start_zero]
    rw [ht1, show S.card + 1 = 1 + S.card by omega, List.replicate_add]
    simp
  sep_apply (congrArg (Assn.list oOut) h0)
  have hrem0 : outDegRem G vs 0 = outDegSum G S := outDegRem_zero_sort G S
  sep_for (fun i (t : ℕ × ℕ × ℕ) =>
    ⟨[o, b, pi, mark, oOut, S.card, start (outAdj G') i, i, t.1, t.2.1, t.2.2],
     i ≤ S.card,
     38 * outDegRem G vs i + 64 * (S.card - i) + 4,
     [Assn.list o (offsets G.n (outAdj G)), Assn.list b (targets G.n (outAdj G)),
      Assn.list pi vs, Assn.list mark (idxMarkArr G.n vs S.card),
      Assn.list oOut ((offsets S.card (outAdj G')).take (i + 1) ++
        List.replicate (S.card - i) 0)]⟩) with ⟨u, lo, hi⟩
  · have hui_mem : vs[i]'(by omega) ∈ S := (Finset.mem_sort _).1 (List.getElem_mem _)
    have hui_lt : vs[i]'(by omega) < G.n := Finset.mem_range.1 (hSn hui_mem)
    have hgetD : vs.getD i 0 = vs[i]'(by omega) := List.getD_eq_getElem _ _ (by omega)
    have hrem_s : outDegRem G vs i = G.outDeg (vs[i]'(by omega)) + outDegRem G vs (i + 1) :=
      outDegRem_step G vs (by omega)
    sep_step
    sep_step
    sep_step
    have hlo_eq : lo_1 = start (outAdj G) (vs.getD i 0) := by
      rw [hlo_1, ← List.getD_eq_getElem _ 0 (by simp; omega), offsets_getD _ (by omega), hgetD]
    have hhi_eq : hi_1 = start (outAdj G) (vs.getD i 0 + 1) := by
      rw [hhi_1, ← List.getD_eq_getElem _ 0 (by simp; omega), offsets_getD _ (by omega), hgetD]
    have hu_lt : (S.sort (· ≤ ·)).getD i 0 < G.n := by rw [hgetD]; exact hui_lt
    sep_step from (G, S, repSet, i) with hcur
    subst hcur
    have hoOut_len : ((offsets S.card (outAdj G')).take (i + 1) ++
        List.replicate (S.card - i) 0).length = S.card + 1 := by
      simp [offsets]; omega
    sep_run
    · exact set_offsets_take_succ S.card (outAdj G') hhi
    · rw [hrem_s, hgetD]; omega
  · sep_apply hadj.symm
    sep_run
    · rw [List.take_of_length_le (by simp [offsets])]; simp; rfl
    · rw [← compactInduce_n G S repSet, start_outAdj_n hvalid']

end NegSSSP.PathCover
