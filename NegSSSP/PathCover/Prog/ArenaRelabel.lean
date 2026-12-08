module

public import NegSSSP.PathCover.Prog.Arena
public import NegSSSP.PathCover.Prog.ArenaLayer
public import NegSSSP.PathCover.Prog.ArenaMid
public import NegSSSP.PathCover.Prog.IntTests
public import NegSSSP.PathCover.Relabel
public import NegSSSP.PathCover.Size.Theorem45
public import NegSSSP.PathCover.Size.Calls
public import NegSSSP.Spec.Programs
import Mathlib.Tactic.Linarith

/-!
# Arena-to-`RepProj` relabeling bridge

This file bridges the flat arena representation (`pis`, `buckets`, `reps`, `edges`) maintained by
`pcRec` to the recursive model `pathCoverAt` via `RepProj.IsRelabeling` and `IsPathCoverOutput`.

Main results:
* `ArenaSlice`: the recursive invariant relating an arena slice `[n0, n0 + P.graph.n)` to a model
  `RepProj` `P` via a bijection `σ` on `{0, …, P.graph.n - 1}`.
* `arenaSlice_empty`, `arenaSlice_baseOne`: base cases `|A| = 0` and `|A| = 1`.
* `midGraph_arena_spec`: bridges `arenaBuildMid` (`midAllEdges`, `midBuckets`, `midRepsArr`) to
  `compactInduce G Vmid M`.
* `interFwdEdges_perm_layer2`, `interRangeEdges_perm_layer2`, `interRangeEdges_perm_layer3`:
  exact permutation equivalences between the program's inter-layer passes and `layeredInterEdges`.
* `arenaSlice_layer2_swap`, `arenaSlice_layer3_rev`: composing child slices into 2- and 3-layer
  `layeredProj` outputs.
* `pathCoverAt_clampD`, `arenaSlice_to_isPathCoverOutput`: top-level bridge from `ArenaSlice` at
  `n0 = 0`, `A = Finset.range G.n`, `dEff = clampD G d` to `IsPathCoverOutput 100`.
* Degree/size helper inequalities for bounding local work and tank allocations.
-/

namespace NegSSSP.PathCover

open NegSSSP.Graph NegSSSP.Wram NegSSSP.Spec

/-! ## `ArenaSlice` invariant and block bijections -/

@[expose] public section

/-- Recursive arena invariant for a call on vertex subset `A ⊆ Finset.range G.n` starting at
arena vertex index `n0`:
- `newPis` has length `P.graph.n` and agrees with `P.proj` through the bijection `σ`,
- `newEdges` (with weights cast to `ℤ`) is a permutation of `P.graph.edges` mapped by `n0 + σ ·`,
- `buckets1` holds the exact `Nodup` copy lists of `P` on `A` and agrees with `buckets0` outside `A`,
- `reps1` has length `G.n`, holds `n0 + σ x` whenever `P.rep v = some x`, and agrees with `reps0`
  whenever `P.rep v = none`. -/
def ArenaSlice (G : Graph) (A : Finset ℕ) (n0 : ℕ) (newPis : List ℕ)
    (newEdges : List (ℕ × ℕ × ℕ)) (buckets0 buckets1 : ℕ → List ℕ)
    (reps0 reps1 : List ℕ) (P : RepProj) (σ : ℕ → ℕ) : Prop :=
  newPis.length = P.graph.n ∧
  IsVertexBij P.graph.n σ ∧
  (∀ x < P.graph.n, newPis.getD (σ x) 0 = P.proj x) ∧
  (newEdges.map fun e => (e.1, e.2.1, (e.2.2 : ℤ))).Perm
    (P.graph.edges.map fun e => (n0 + σ e.1, n0 + σ e.2.1, e.2.2)) ∧
  (∀ v ∈ A, (buckets1 v).Nodup ∧
    ∀ z, z ∈ buckets1 v ↔ ∃ x < P.graph.n, P.proj x = v ∧ z = n0 + σ x) ∧
  (∀ v, v ∉ A → buckets1 v = buckets0 v) ∧
  reps1.length = G.n ∧
  (∀ v < G.n, match P.rep v with
    | some x => reps1.getD v 0 = n0 + σ x
    | none => reps1.getD v 0 = reps0.getD v 0)

/-- Swap-block bijection for `layeredProj _ [P1, P2]` when `P2` is allocated before `P1`. -/
def swapBij (n1 n2 : ℕ) (σ1 σ2 : ℕ → ℕ) (x : ℕ) : ℕ :=
  if x < n1 then n2 + σ1 x else σ2 (x - n1)

/-- Reverse-3-block bijection for `layeredProj _ [P1, P2, P3]` when `P3`, `P2`, `P1` are
allocated in that order. -/
def rev3Bij (n1 n2 n3 : ℕ) (σ1 σ2 σ3 : ℕ → ℕ) (x : ℕ) : ℕ :=
  if x < n1 then n3 + n2 + σ1 x
  else if x < n1 + n2 then n3 + σ2 (x - n1)
  else σ3 (x - (n1 + n2))

/-- Cast a `ℕ`-weighted edge list to `ℤ`-weighted edges. -/
def castEdges (es : List (ℕ × ℕ × ℕ)) : List (ℕ × ℕ × ℤ) :=
  es.map fun e => (e.1, e.2.1, (e.2.2 : ℤ))

/-- Map endpoints of a `ℤ`-weighted edge list by `f`. -/
def mapEdgeEnds (f : ℕ → ℕ) (es : List (ℕ × ℕ × ℤ)) : List (ℕ × ℕ × ℤ) :=
  es.map fun e => (f e.1, f e.2.1, e.2.2)

end

/-! ## Basic properties of `ArenaSlice` and block bijections -/

public section

theorem ArenaSlice.edges_length {G : Graph} {A : Finset ℕ} {n0 : ℕ} {newPis : List ℕ}
    {newEdges : List (ℕ × ℕ × ℕ)} {b0 b1 : ℕ → List ℕ} {r0 r1 : List ℕ} {P : RepProj} {σ : ℕ → ℕ}
    (h : ArenaSlice G A n0 newPis newEdges b0 b1 r0 r1 P σ) :
    newEdges.length = P.graph.m := by
  have hp := h.2.2.2.1.length_eq
  simp only [List.length_map] at hp
  exact hp

theorem swapBij_isVertexBij {n1 n2 : ℕ} {σ1 σ2 : ℕ → ℕ}
    (h1 : IsVertexBij n1 σ1) (h2 : IsVertexBij n2 σ2) :
    IsVertexBij (n1 + n2) (swapBij n1 n2 σ1 σ2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    unfold swapBij
    split_ifs with hlt
    · have := h1.1 x hlt; omega
    · have := h2.1 (x - n1) (by omega); omega
  · intro x hx y hy heq
    unfold swapBij at heq
    split_ifs at heq with hx1 hy1 hy1
    · exact h1.2.1 x hx1 y hy1 (by omega)
    · have := h2.1 (y - n1) (by omega); omega
    · have := h2.1 (x - n1) (by omega); omega
    · have := h2.2.1 (x - n1) (by omega) (y - n1) (by omega) heq; omega
  · intro y hy
    by_cases hlt : y < n2
    · obtain ⟨x, hx, rfl⟩ := h2.2.2 y hlt
      refine ⟨n1 + x, by omega, ?_⟩
      unfold swapBij
      have hnot : ¬ (n1 + x < n1) := by omega
      simp [hnot]
    · obtain ⟨x, hx, hxe⟩ := h1.2.2 (y - n2) (by omega)
      refine ⟨x, by omega, ?_⟩
      unfold swapBij
      simp [hx, hxe]; omega

theorem rev3Bij_isVertexBij {n1 n2 n3 : ℕ} {σ1 σ2 σ3 : ℕ → ℕ}
    (h1 : IsVertexBij n1 σ1) (h2 : IsVertexBij n2 σ2) (h3 : IsVertexBij n3 σ3) :
    IsVertexBij (n1 + n2 + n3) (rev3Bij n1 n2 n3 σ1 σ2 σ3) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    unfold rev3Bij
    split_ifs with hlt1 hlt2
    · have := h1.1 x hlt1; omega
    · have := h2.1 (x - n1) (by omega); omega
    · have := h3.1 (x - (n1 + n2)) (by omega); omega
  · intro x hx y hy heq
    unfold rev3Bij at heq
    split_ifs at heq with hx1 hy1 hy2 hx2 hy1' hy2' hx2' hy1''
    · exact h1.2.1 x hx1 y hy1 (by omega)
    · have := h2.1 (y - n1) (by omega); omega
    · have := h3.1 (y - (n1 + n2)) (by omega); omega
    · have := h2.1 (x - n1) (by omega); omega
    · have := h2.2.1 (x - n1) (by omega) (y - n1) (by omega) (by omega); omega
    · have := h3.1 (y - (n1 + n2)) (by omega); omega
    · have := h3.1 (x - (n1 + n2)) (by omega); omega
    · have := h3.1 (x - (n1 + n2)) (by omega); omega
    · have := h3.2.1 (x - (n1 + n2)) (by omega) (y - (n1 + n2)) (by omega) heq; omega
  · intro y hy
    by_cases hy3 : y < n3
    · obtain ⟨x, hx, rfl⟩ := h3.2.2 y hy3
      refine ⟨n1 + n2 + x, by omega, ?_⟩
      unfold rev3Bij
      have h1' : ¬ (n1 + n2 + x < n1) := by omega
      have h2' : ¬ (n1 + n2 + x < n1 + n2) := by omega
      simp [h1', h2']
    · by_cases hy23 : y < n3 + n2
      · obtain ⟨x, hx, hxe⟩ := h2.2.2 (y - n3) (by omega)
        refine ⟨n1 + x, by omega, ?_⟩
        unfold rev3Bij
        have h1' : ¬ (n1 + x < n1) := by omega
        have h2' : n1 + x < n1 + n2 := by omega
        simp [h1', h2', hxe]; omega
      · obtain ⟨x, hx, hxe⟩ := h1.2.2 (y - (n3 + n2)) (by omega)
        refine ⟨x, by omega, ?_⟩
        unfold rev3Bij
        simp [hx, hxe]; omega

/-! ## Base cases: empty and singleton -/

theorem arenaSlice_empty (G : Graph) (n0 : ℕ) (buckets0 : ℕ → List ℕ)
    {reps0 : List ℕ} (hrl : reps0.length = G.n) :
    ArenaSlice G ∅ n0 [] [] buckets0 buckets0 reps0 reps0 (compactInduce G ∅ ∅) id := by
  refine ⟨by simp [compactInduce], IsVertexBij.refl _, fun x hx => by simp [compactInduce] at hx,
    by simp [compactInduce], fun v hv => by simp at hv, fun _ _ => rfl, hrl, fun v _ => by
      simp [compactInduce]⟩

theorem arenaSlice_baseOne {G : Graph} (hv : G.IsValid) (hnn : G.IsNonneg)
    {v n0 : ℕ} (hv_lt : v < G.n) {buckets0 : ℕ → List ℕ} (hbv : buckets0 v = [])
    {reps0 : List ℕ} (hrl : reps0.length = G.n) :
    ArenaSlice G {v} n0 [v] (selfLoopEdges G v n0 (G.outDeg v))
      buckets0 (Function.update buckets0 v [n0]) reps0 (reps0.set v n0)
      (compactInduce G {v} {v}) id := by
  have hsort : ({v} : Finset ℕ).sort (· ≤ ·) = [v] := by simp
  have hP_n : (compactInduce G {v} {v}).graph.n = 1 := by simp [compactInduce, hsort]
  refine ⟨by simp [compactInduce, hsort], IsVertexBij.refl _, ?_, ?_, ?_, ?_, by simp [hrl], ?_⟩
  · intro x hx
    rw [hP_n] at hx
    have hx0 : x = 0 := by omega
    subst hx0
    simp [compactInduce, hsort]
  · have hperm_sl := (selfLoopEdges_full_perm (x := n0) hv hnn hv_lt).map
      fun e => (e.1, e.2.1, (e.2.2 : ℤ))
    rw [List.map_map] at hperm_sl
    have hmap_eq : ((compactInduce G {v} {v}).graph.edges.map
          ((fun e : ℕ × ℕ × ℕ => (e.1, e.2.1, (e.2.2 : ℤ))) ∘
           fun e => (n0 + e.1, n0 + e.2.1, e.2.2.toNat))) =
        (compactInduce G {v} {v}).graph.edges.map fun e => (n0 + id e.1, n0 + id e.2.1, e.2.2) := by
      refine List.map_congr_left fun e he => ?_
      have hval := RepProj.isValid_of_induce (compactInduce_valid (repSet := {v}) hv
        (Finset.Subset.refl _) (Finset.singleton_subset_iff.2 (Finset.mem_range.2 hv_lt)))
      have ⟨_, hwt⟩ := hval.2.1.2 e he
      have hcnn : 0 ≤ e.2.2 := hwt ▸ wt_nonneg_of_isNonneg hnn _ _
      simp [Int.toNat_of_nonneg hcnn]
    rwa [hmap_eq] at hperm_sl
  · intro u hu
    simp only [Finset.mem_singleton] at hu
    subst hu
    simp only [Function.update_self, List.nodup_singleton, true_and, List.mem_singleton]
    intro z
    constructor
    · rintro rfl
      refine ⟨0, by rw [hP_n]; omega, ?_, by simp⟩
      simp [compactInduce, hsort]
    · rintro ⟨x, hx, _, rfl⟩
      rw [hP_n] at hx
      have hx0 : x = 0 := by omega
      subst hx0; simp
  · intro u hu
    simp only [Finset.mem_singleton] at hu
    exact Function.update_of_ne hu _ _
  · intro u hu
    simp only [compactInduce, Finset.mem_singleton, and_self, hsort]
    by_cases huv : u = v
    · subst huv
      simp only [↓reduceIte, List.idxOf_cons_self, id_eq, add_zero]
      rw [List.getD_eq_getElem _ 0 (by simp [hrl, hu]), List.getElem_set_self]
    · simp only [huv, ↓reduceIte]
      rw [List.getD_eq_getElem _ 0 (by simp [hrl, hu]),
        List.getD_eq_getElem _ 0 (by omega), List.getElem_set_ne (Ne.symm huv)]

/-! ## Mid-graph arena bridge (`arenaBuildMid` ↔ `compactInduce G Vmid M`) -/

private theorem outEdges_mem_iff {G : Graph} {a b : ℕ} {c : ℤ} :
    (b, c) ∈ outEdges G a ↔ (a, b, c) ∈ G.edges := by
  unfold outEdges
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨x, y, z⟩, ⟨he, rfl⟩, heq⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    exact he
  · intro he
    exact ⟨(a, b, c), ⟨he, rfl⟩, rfl⟩

private theorem outEdges_nodup_fst {G : Graph} (hv : G.IsValid) (a : ℕ) :
    ((outEdges G a).map Prod.fst).Nodup := by
  unfold outEdges
  rw [List.map_map]
  have hnd : ((G.edges.filter fun e => decide (e.1 = a)).map fun e => (e.1, e.2.1)).Nodup := by
    have hsub := List.filter_sublist (p := fun e : ℕ × ℕ × ℤ => decide (e.1 = a)) (l := G.edges)
    exact hv.2.sublist (hsub.map _)
  refine List.Nodup.of_map (f := fun b => (a, b)) ?_
  rw [List.map_map]
  have heq : (G.edges.filter fun e => decide (e.1 = a)).map
      ((fun b => (a, b)) ∘ Prod.fst ∘ fun e => (e.2.1, e.2.2)) =
      (G.edges.filter fun e => decide (e.1 = a)).map fun e => (e.1, e.2.1) := by
    refine List.map_congr_left fun e he => ?_
    simp only [List.mem_filter, decide_eq_true_eq] at he
    simp [he.2]
  rw [heq]; exact hnd

private theorem midVertEdges_mem_iff {G : Graph} (hnn : G.IsNonneg) {n0 : ℕ} {midVerts : List ℕ}
    (hnd : midVerts.Nodup) {v u' : ℕ} {e : ℕ × ℕ × ℕ} :
    e ∈ midVertEdges G n0 midVerts v u' (G.outDeg v) ↔
      ∃ w k, ∃ hk : k < midVerts.length, midVerts[k]'hk = w ∧
        (v, w, (e.2.2 : ℤ)) ∈ G.edges ∧ e.1 = u' ∧ e.2.1 = n0 + k := by
  unfold midVertEdges
  rw [show G.outDeg v = (outEdges G v).length from (length_outEdges G v).symm, List.take_length,
    List.mem_filterMap]
  constructor
  · rintro ⟨⟨w, c⟩, hmem, he_ite⟩
    have hedge := outEdges_mem_iff.1 hmem
    have hcnn : 0 ≤ c := hnn _ hedge
    split_ifs at he_ite with hw_mem
    simp only [Option.some.injEq] at he_ite
    subst he_ite
    obtain ⟨k, hk, hkw⟩ := List.getElem_of_mem hw_mem
    have hidx : midVerts.idxOf w = k := by
      have hi : midVerts.idxOf w < midVerts.length := List.idxOf_lt_length_iff.2 hw_mem
      have hge : midVerts[midVerts.idxOf w]'hi = midVerts[k]'hk := by
        rw [List.getElem_idxOf hi, hkw]
      exact Fin.mk.inj ((List.nodup_iff_injective_getElem.1 hnd) (a₁ := ⟨_, hi⟩) (a₂ := ⟨k, hk⟩) hge)
    exact ⟨w, k, hk, hkw, by simpa [Int.toNat_of_nonneg hcnn] using hedge, rfl, by rw [hidx]⟩
  · rintro ⟨w, k, hk, hkw, hedge, he1, he2⟩
    have hw_mem : w ∈ midVerts := hkw ▸ List.getElem_mem hk
    have hidx : midVerts.idxOf w = k := by
      have hi : midVerts.idxOf w < midVerts.length := List.idxOf_lt_length_iff.2 hw_mem
      have hge : midVerts[midVerts.idxOf w]'hi = midVerts[k]'hk := by
        rw [List.getElem_idxOf hi, hkw]
      exact Fin.mk.inj ((List.nodup_iff_injective_getElem.1 hnd) (a₁ := ⟨_, hi⟩) (a₂ := ⟨k, hk⟩) hge)
    refine ⟨(w, (e.2.2 : ℤ)), outEdges_mem_iff.2 hedge, ?_⟩
    simp only [hw_mem, ↓reduceIte, hidx, Option.some.injEq]
    rcases e with ⟨e1, e2, e3⟩
    simp only at he1 he2 ⊢
    exact Prod.ext he1.symm (Prod.ext he2.symm (by simp))

private theorem midAllEdges_nodup_pairs {G : Graph} (hv : G.IsValid) (hnn : G.IsNonneg)
    {n0 : ℕ} {midVerts : List ℕ} (hnd : midVerts.Nodup) :
    ((midAllEdges G n0 midVerts midVerts.length).map fun e => (e.1, e.2.1)).Nodup := by
  have hnd_step : ∀ (k : ℕ) (hk : k < midVerts.length),
      ((midVertEdges G n0 midVerts (midVerts[k]'hk) (n0 + k) (G.outDeg (midVerts[k]'hk))).map
        fun e => (e.1, e.2.1)).Nodup := by
    intro k hk
    unfold midVertEdges
    rw [show G.outDeg (midVerts[k]'hk) = (outEdges G (midVerts[k]'hk)).length from (length_outEdges ..).symm,
      List.take_length, List.map_filterMap]
    have hfm := nodup_map_filterMap (l := outEdges G (midVerts[k]'hk)) (k := Prod.fst)
      (f := fun p => Option.map (fun e : ℕ × ℕ × ℕ => (e.1, e.2.1))
        (if p.1 ∈ midVerts then some (n0 + k, n0 + midVerts.idxOf p.1, p.2.toNat) else none))
      (g := id) (outEdges_nodup_fst hv (midVerts[k]'hk))
    rw [List.map_id] at hfm
    refine hfm fun p1 _ p2 _ x1 x2 hx1 hx2 heq => ?_
    split_ifs at hx1 with h1m; swap; · simp at hx1
    split_ifs at hx2 with h2m; swap; · simp at hx2
    simp only [Option.map_some, Option.some.injEq] at hx1 hx2
    subst hx1; subst hx2
    have hidx_eq : midVerts.idxOf p1.1 = midVerts.idxOf p2.1 := by
      have := congrArg Prod.snd heq; dsimp at this; omega
    have hi1 : midVerts.idxOf p1.1 < midVerts.length := List.idxOf_lt_length_iff.2 h1m
    have hi2 : midVerts.idxOf p2.1 < midVerts.length := List.idxOf_lt_length_iff.2 h2m
    calc p1.1 = midVerts[midVerts.idxOf p1.1]'hi1 := (List.getElem_idxOf hi1).symm
      _ = midVerts[midVerts.idxOf p2.1]'hi2 := by simp [hidx_eq]
      _ = p2.1 := List.getElem_idxOf hi2
  have haux : ∀ j ≤ midVerts.length,
      ((midAllEdges G n0 midVerts j).map fun e => (e.1, e.2.1)).Nodup ∧
      ∀ e ∈ midAllEdges G n0 midVerts j, e.1 < n0 + j := by
    intro j hj
    induction j with
    | zero => simp [midAllEdges]
    | succ j ih =>
      obtain ⟨ih_nd, ih_lt⟩ := ih (by omega)
      have hstep : midAllEdges G n0 midVerts (j + 1) =
          midAllEdges G n0 midVerts j ++
            midVertEdges G n0 midVerts (midVerts[j]'hj) (n0 + j) (G.outDeg (midVerts[j]'hj)) := by
        unfold midAllEdges
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.getD_eq_getElem _ _ hj]
      rw [hstep, List.map_append]
      refine ⟨List.nodup_append.2 ⟨ih_nd, hnd_step j hj, ?_⟩, ?_⟩
      · intro p hp1 p2 hp2 heq
        subst heq
        simp only [List.mem_map] at hp1 hp2
        obtain ⟨e1, he1, rfl⟩ := hp1
        obtain ⟨e2, he2, heq2⟩ := hp2
        have h1 := ih_lt e1 he1
        obtain ⟨_, _, _, _, _, he21, _⟩ := (midVertEdges_mem_iff hnn hnd).1 he2
        have hfst := congrArg Prod.fst heq2
        omega
      · intro e he
        rw [List.mem_append] at he
        rcases he with he | he
        · have := ih_lt e he; omega
        · obtain ⟨_, _, _, _, _, he1, _⟩ := (midVertEdges_mem_iff hnn hnd).1 he
          omega
  exact (haux midVerts.length le_rfl).1

/-- Full arena specification of `arenaBuildMid` relative to `compactInduce G Vmid M`:
defines the explicit bijection `σ_mid x := midVerts.idxOf ((Vmid.sort (· ≤ ·)).getD x 0)`
and proves vertex count, bijection, projection agreement, edge permutation, bucket update,
and representative update. -/
theorem midGraph_arena_spec {G : Graph} (hv : G.IsValid) (hnn : G.IsNonneg)
    {Vmid M : Finset ℕ} {midVerts mVerts : List ℕ}
    (hnd : midVerts.Nodup) (hset : midVerts.toFinset = Vmid)
    (_hndM : mVerts.Nodup) (hsetM : mVerts.toFinset = M)
    (hMsub : M ⊆ Vmid) (hVsub : Vmid ⊆ Finset.range G.n)
    (n0 : ℕ) (buckets0 : ℕ → List ℕ) {reps0 : List ℕ} (hrl : reps0.length = G.n) :
    let Pmid := compactInduce G Vmid M
    let vs := Vmid.sort (· ≤ ·)
    let σ_mid := fun x => midVerts.idxOf (vs.getD x 0)
    midVerts.length = Pmid.graph.n ∧
    IsVertexBij Pmid.graph.n σ_mid ∧
    (∀ x < Pmid.graph.n, midVerts.getD (σ_mid x) 0 = Pmid.proj x) ∧
    (castEdges (midAllEdges G n0 midVerts midVerts.length)).Perm
      (mapEdgeEnds (fun x => n0 + σ_mid x) Pmid.graph.edges) ∧
    (∀ v < G.n, midBuckets n0 midVerts buckets0 midVerts.length v =
      if v ∈ Vmid then buckets0 v ++ [n0 + midVerts.idxOf v] else buckets0 v) ∧
    (∀ v ∈ Vmid, σ_mid (vs.idxOf v) = midVerts.idxOf v) ∧
    (midRepsArr reps0 n0 midVerts mVerts mVerts.length).length = G.n ∧
    (∀ v < G.n, match Pmid.rep v with
      | some x => (midRepsArr reps0 n0 midVerts mVerts mVerts.length).getD v 0 = n0 + σ_mid x
      | none => (midRepsArr reps0 n0 midVerts mVerts mVerts.length).getD v 0 = reps0.getD v 0) := by
  intro Pmid vs σ_mid
  have hlt : ∀ x ∈ midVerts, x < G.n := fun x hx =>
    Finset.mem_range.1 (hVsub (hset ▸ List.mem_toFinset.2 hx))
  have hmem_mid : ∀ v, v ∈ midVerts ↔ v ∈ Vmid := fun v => by
    rw [← hset, List.mem_toFinset]
  have hmem_vs : ∀ v, v ∈ vs ↔ v ∈ Vmid := fun v => Finset.mem_sort _
  have hvs_nd : vs.Nodup := Finset.sort_nodup _ _
  have hlen_mid : midVerts.length = Vmid.card := by
    rw [← hset, List.toFinset_card_of_nodup hnd]
  have hlen_vs : vs.length = Vmid.card := Finset.length_sort _
  have hPn : Pmid.graph.n = Vmid.card := hlen_vs
  have hvs_getD_mem : ∀ x < Vmid.card, vs.getD x 0 ∈ Vmid := fun x hx => by
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact (hmem_vs _).1 (List.getElem_mem (by omega))
  have hσ_getD : ∀ x < Vmid.card, midVerts.getD (σ_mid x) 0 = vs.getD x 0 := fun x hx => by
    have hm : vs.getD x 0 ∈ midVerts := (hmem_mid _).2 (hvs_getD_mem x hx)
    have hidx : midVerts.idxOf (vs.getD x 0) < midVerts.length := List.idxOf_lt_length_iff.2 hm
    rw [List.getD_eq_getElem _ _ hidx]
    exact List.getElem_idxOf hidx
  have hσ_vs_idx : ∀ v ∈ Vmid, σ_mid (vs.idxOf v) = midVerts.idxOf v := fun v hv' => by
    have hidx : vs.idxOf v < vs.length := List.idxOf_lt_length_iff.2 ((hmem_vs v).2 hv')
    simp only [σ_mid, List.getD_eq_getElem _ _ hidx, List.getElem_idxOf hidx]
  have hbij : IsVertexBij Pmid.graph.n σ_mid := by
    rw [hPn]
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rw [← hlen_mid]
      exact List.idxOf_lt_length_iff.2 ((hmem_mid _).2 (hvs_getD_mem x hx))
    · intro x hx y hy heq
      have h1 := hσ_getD x hx
      have h2 := hσ_getD y hy
      rw [heq] at h1
      have hv_eq : vs.getD x 0 = vs.getD y 0 := h1.symm.trans h2
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at hv_eq
      exact Fin.mk.inj ((List.nodup_iff_injective_getElem.1 hvs_nd) (a₁ := ⟨x, by omega⟩) (a₂ := ⟨y, by omega⟩) hv_eq)
    · intro y hy
      have hyl : y < midVerts.length := by omega
      have hvm : midVerts[y] ∈ Vmid := (hmem_mid _).1 (List.getElem_mem hyl)
      refine ⟨vs.idxOf midVerts[y], ?_, ?_⟩
      · rw [← hlen_vs]; exact List.idxOf_lt_length_iff.2 ((hmem_vs _).2 hvm)
      · rw [hσ_vs_idx _ hvm]
        have hidx : midVerts.idxOf midVerts[y] < midVerts.length :=
          List.idxOf_lt_length_iff.2 (List.getElem_mem hyl)
        exact Fin.mk.inj ((List.nodup_iff_injective_getElem.1 hnd) (a₁ := ⟨_, hidx⟩) (a₂ := ⟨y, hyl⟩)
          (List.getElem_idxOf hidx))
  have hPmid_valid : Pmid.IsValid G :=
    RepProj.isValid_of_induce (compactInduce_valid hv (Finset.Subset.refl _) hVsub)
  have hperm_edges : (castEdges (midAllEdges G n0 midVerts midVerts.length)).Perm
      (mapEdgeEnds (fun x => n0 + σ_mid x) Pmid.graph.edges) := by
    have hndL : (castEdges (midAllEdges G n0 midVerts midVerts.length)).Nodup := by
      refine List.Nodup.of_map (fun e => (e.1, e.2.1)) ?_
      have h1 := midAllEdges_nodup_pairs hv hnn (n0 := n0) hnd
      simpa [castEdges, List.map_map, Function.comp_def] using h1
    have hndR : (mapEdgeEnds (fun x => n0 + σ_mid x) Pmid.graph.edges).Nodup := by
      have hndP : Pmid.graph.edges.Nodup := List.Nodup.of_map (fun e => (e.1, e.2.1)) hPmid_valid.1.2
      refine hndP.map_on fun e1 he1 e2 he2 heq => ?_
      have h1 := hPmid_valid.1.1 e1 he1
      have h2 := hPmid_valid.1.1 e2 he2
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext (hbij.2.1 _ h1.1 _ h2.1 (by omega))
        (Prod.ext (hbij.2.1 _ h1.2 _ h2.2 (by omega)) heq.2.2)
    rw [List.perm_ext_iff_of_nodup hndL hndR]
    rintro ⟨a, b, c⟩
    simp only [castEdges, mapEdgeEnds, List.mem_map]
    constructor
    · rintro ⟨⟨a', b', c'⟩, hmem, heq⟩
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl, rfl⟩
      unfold midAllEdges at hmem
      rw [List.mem_flatMap] at hmem
      obtain ⟨k, hk_r, hve⟩ := hmem
      have hk : k < midVerts.length := List.mem_range.1 hk_r
      rw [List.getD_eq_getElem _ _ hk] at hve
      obtain ⟨w, j, hj, hjw, hedge, ha', hb'⟩ := (midVertEdges_mem_iff hnn hnd).1 hve
      have hu_mem : midVerts[k] ∈ Vmid := (hmem_mid _).1 (List.getElem_mem hk)
      have hw_mem : w ∈ Vmid := (hmem_mid _).1 (hjw ▸ List.getElem_mem hj)
      refine ⟨(vs.idxOf midVerts[k], vs.idxOf w, (c' : ℤ)), ?_, ?_⟩
      · dsimp only [Pmid, compactInduce]
        simp only [List.mem_flatMap, List.mem_range, List.mem_filterMap]
        refine ⟨vs.idxOf midVerts[k], List.idxOf_lt_length_iff.2 ((hmem_vs _).2 hu_mem),
          (midVerts[k], w, (c' : ℤ)), hedge, ?_⟩
        have hgd : (Vmid.sort (· ≤ ·)).getD (vs.idxOf midVerts[k]) 0 = midVerts[k] := by
          have hi := List.idxOf_lt_length_iff.2 ((hmem_vs _).2 hu_mem)
          rw [List.getD_eq_getElem _ _ hi, List.getElem_idxOf hi]
        rw [hgd]
        simp only [hw_mem, and_self, ↓reduceIte]; rfl
      · simp only [Prod.mk.injEq, and_true]
        have hidx_eq : ∀ (j : ℕ) (hj : j < midVerts.length), midVerts.idxOf (midVerts[j]'hj) = j := fun j hj => by
          have hi : midVerts.idxOf (midVerts[j]'hj) < midVerts.length :=
            List.idxOf_lt_length_iff.2 (List.getElem_mem hj)
          exact Fin.mk.inj ((List.nodup_iff_injective_getElem.1 hnd) (a₁ := ⟨_, hi⟩) (a₂ := ⟨j, hj⟩)
            (List.getElem_idxOf hi))
        refine ⟨?_, ?_⟩
        · rw [hσ_vs_idx _ hu_mem, hidx_eq k hk, ← ha']
        · rw [hσ_vs_idx _ hw_mem, ← hjw, hidx_eq j hj, ← hb']
    · rintro ⟨⟨x, y, c'⟩, hmem, heq⟩
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl, rfl⟩
      simp only [Pmid, compactInduce, List.mem_flatMap, List.mem_range, List.mem_filterMap] at hmem
      obtain ⟨i, hi, ⟨u, w, c''⟩, hedge, hite⟩ := hmem
      split_ifs at hite with hcond
      simp only [Option.some.injEq, Prod.mk.injEq] at hite
      rcases hite with ⟨rfl, rfl, rfl⟩
      have hc_nn : 0 ≤ c'' := hnn _ hedge
      have hi_c : i < Vmid.card := by rwa [Finset.length_sort] at hi
      have hu_eq : u = vs.getD i 0 := hcond.1
      have hw_mem : w ∈ Vmid := hcond.2
      have hk : σ_mid i < midVerts.length := by
        rw [hlen_mid]; exact hPn ▸ hbij.1 i (hPn.symm ▸ hi_c)
      have hj : σ_mid (vs.idxOf w) < midVerts.length := by
        rw [hσ_vs_idx w hw_mem]; exact List.idxOf_lt_length_iff.2 ((hmem_mid _).2 hw_mem)
      refine ⟨(n0 + σ_mid i, n0 + σ_mid (vs.idxOf w), c''.toNat), ?_, ?_⟩
      · unfold midAllEdges
        rw [List.mem_flatMap]
        refine ⟨σ_mid i, List.mem_range.2 hk, ?_⟩
        rw [List.getD_eq_getElem _ _ hk]
        rw [midVertEdges_mem_iff hnn hnd]
        have hmk : midVerts[σ_mid i] = u := by
          rw [← List.getD_eq_getElem _ 0 hk, hσ_getD i hi_c, hu_eq]
        have hmj : midVerts[σ_mid (vs.idxOf w)] = w := by
          have hiw := List.idxOf_lt_length_iff.2 ((hmem_mid _).2 hw_mem)
          simp only [hσ_vs_idx w hw_mem]
          exact List.getElem_idxOf hiw
        refine ⟨w, σ_mid (vs.idxOf w), hj, hmj, ?_, rfl, rfl⟩
        rw [hmk, Int.toNat_of_nonneg hc_nn]
        exact hedge
      · simp [vs, Int.toNat_of_nonneg hc_nn]
  have hbuck : ∀ v < G.n, midBuckets n0 midVerts buckets0 midVerts.length v =
      if v ∈ Vmid then buckets0 v ++ [n0 + midVerts.idxOf v] else buckets0 v := by
    intro v _
    rw [midBuckets_eq hnd buckets0 le_rfl, List.take_length]
    by_cases hvm : v ∈ Vmid
    · simp only [hvm, (hmem_mid v).2 hvm, ↓reduceIte]
    · simp only [hvm, (hmem_mid v).not.2 hvm, ↓reduceIte]
  have hreps_len : (midRepsArr reps0 n0 midVerts mVerts mVerts.length).length = G.n := by
    rw [length_midRepsArr, hrl]
  have hreps_val : ∀ v < G.n, match Pmid.rep v with
      | some x => (midRepsArr reps0 n0 midVerts mVerts mVerts.length).getD v 0 = n0 + σ_mid x
      | none => (midRepsArr reps0 n0 midVerts mVerts mVerts.length).getD v 0 = reps0.getD v 0 := by
    intro v hv_lt
    have hv_r : v < reps0.length := by omega
    have hgd : (midRepsArr reps0 n0 midVerts mVerts mVerts.length).getD v 0 =
        if v ∈ mVerts then n0 + midVerts.idxOf v else reps0.getD v 0 := by
      rw [List.getD_eq_getElem _ _ (by rw [length_midRepsArr]; exact hv_r)]
      simp [midRepsArr, List.take_length]
    simp only [Pmid, compactInduce]
    by_cases hvM : v ∈ M
    · have hvV : v ∈ Vmid := hMsub hvM
      have hvm : v ∈ mVerts := by rwa [← List.mem_toFinset, hsetM]
      have hidx := hσ_vs_idx v hvV
      dsimp only [vs] at hidx
      simp only [hvM, hvV, and_self, ↓reduceIte, hgd, hvm, hidx]
    · have hnot : ¬ (v ∈ M ∧ v ∈ Vmid) := fun h => hvM h.1
      have hvm : v ∉ mVerts := by rwa [← List.mem_toFinset, hsetM]
      simp only [hnot, ↓reduceIte, hgd, hvm]
  exact ⟨by omega, hbij, fun x hx => hσ_getD x (hPn ▸ hx), hperm_edges, hbuck, hσ_vs_idx,
    hreps_len, hreps_val⟩

/-! ## Inter-layer edge permutation lemmas -/

/-- Reverse-graph out-edges equal forward-graph in-edges. -/
private theorem outEdges_reverse_mem_iff {G : Graph} {b a : ℕ} {c : ℤ} :
    (a, c) ∈ outEdges G.reverse b ↔ (a, b, c) ∈ G.edges := by
  rw [outEdges_mem_iff]
  unfold Graph.reverse
  simp only [List.mem_map]
  constructor
  · rintro ⟨⟨x, y, z⟩, he, heq⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl, rfl⟩
    exact he
  · intro he; exact ⟨(a, b, c), he, rfl⟩

/-- `interFwdEdges` on `G.reverse` emits a permutation of `(layeredInterEdges (G.induce A) [P1, P2])`
mapped through `n0 + swapBij P1.graph.n P2.graph.n σ1 σ2 ·`.
Used for BOTH Case 1 forward (`[HoutBar, Hout]`) and Case 2 backward outer (`[HoutBar, Hout]`). -/
theorem interFwdEdges_perm_layer2 {G : Graph} (hv : G.IsValid) (hnn : G.IsNonneg)
    {A B1 : Finset ℕ} (_hA : A ⊆ Finset.range G.n) (_hB1A : B1 ⊆ A)
    {P1 P2 : RepProj} (hP1 : P1.IsValid (G.induce A)) (hP2 : P2.IsValid (G.induce A))
    (hP1_in : P1.ProjIn B1) (hP1_rep : ∀ v, (P1.rep v).isSome ↔ v ∈ B1)
    (hP2_rep : ∀ v ∈ A \ B1, (P2.rep v).isSome)
    {n0 : ℕ} {σ1 σ2 : ℕ → ℕ}
    (hσ1 : IsVertexBij P1.graph.n σ1) (hσ2 : IsVertexBij P2.graph.n σ2)
    {buckets : ℕ → List ℕ}
    (hbuck : ∀ a ∈ A, (buckets a).Nodup ∧
      ∀ z, z ∈ buckets a ↔ ∃ x < P1.graph.n, P1.proj x = a ∧ z = n0 + P2.graph.n + σ1 x)
    {reps : List ℕ}
    (hreps : ∀ v ∈ A \ B1, ∀ y, P2.rep v = some y → reps.getD v 0 = n0 + σ2 y)
    {prevs : List ℕ} (hprev_nd : prevs.Nodup) (hprev_set : prevs.toFinset = A \ B1) :
    let σ := swapBij P1.graph.n P2.graph.n σ1 σ2
    (castEdges (interFwdEdges G.reverse buckets A reps prevs prevs.length)).Perm
      (mapEdgeEnds (fun x => n0 + σ x) (layeredInterEdges (G.induce A) [P1, P2])) := by
  intro σ
  have hσ_bij : IsVertexBij (P1.graph.n + P2.graph.n) σ := swapBij_isVertexBij hσ1 hσ2
  have hLA : (layeredProj (G.induce A) [P1, P2]).IsValid (G.induce A) :=
    layeredProj_valid (hv.induce A) fun P hP => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
      rcases hP with rfl | rfl <;> assumption
  have hN_eq : (layeredProj (G.induce A) [P1, P2]).graph.n = P1.graph.n + P2.graph.n := by
    simp [layeredProj, layeredN]
  have hndR : (mapEdgeEnds (fun x => n0 + σ x) (layeredInterEdges (G.induce A) [P1, P2])).Nodup := by
    have hnd_all : (layeredProj (G.induce A) [P1, P2]).graph.edges.Nodup :=
      List.Nodup.of_map (fun e => (e.1, e.2.1)) hLA.1.2
    have hnd_inter : (layeredInterEdges (G.induce A) [P1, P2]).Nodup :=
      (List.nodup_append.1 hnd_all).2.1
    refine hnd_inter.map_on fun e1 he1 e2 he2 heq => ?_
    have h1 := hLA.1.1 e1 (List.mem_append_right _ he1)
    have h2 := hLA.1.1 e2 (List.mem_append_right _ he2)
    rw [hN_eq] at h1 h2
    simp only [Prod.mk.injEq] at heq
    exact Prod.ext (hσ_bij.2.1 _ h1.1 _ h2.1 (by omega))
      (Prod.ext (hσ_bij.2.1 _ h1.2 _ h2.2 (by omega)) heq.2.2)
  have hmem_prev : ∀ v, v ∈ prevs ↔ v ∈ A \ B1 := fun v => by
    rw [← hprev_set, List.mem_toFinset]
  have hrep_inj : ∀ v1 ∈ A \ B1, ∀ v2 ∈ A \ B1, reps.getD v1 0 = reps.getD v2 0 → v1 = v2 := by
    intro v1 hv1 v2 hv2 heq
    obtain ⟨y1, hy1⟩ := Option.isSome_iff_exists.1 (hP2_rep v1 hv1)
    obtain ⟨y2, hy2⟩ := Option.isSome_iff_exists.1 (hP2_rep v2 hv2)
    have hr1 := hreps v1 hv1 y1 hy1
    have hr2 := hreps v2 hv2 y2 hy2
    have hy1_v := hP2.2.2 v1 y1 hy1
    have hy2_v := hP2.2.2 v2 y2 hy2
    have hy_eq : y1 = y2 := hσ2.2.1 y1 hy1_v.1 y2 hy2_v.1 (by omega)
    rw [← hy1_v.2, ← hy2_v.2, hy_eq]
  have hndL : (castEdges (interFwdEdges G.reverse buckets A reps prevs prevs.length)).Nodup := by
    refine List.Nodup.of_map (fun e => (e.1, e.2.1)) ?_
    have hflat_eq : ((castEdges (interFwdEdges G.reverse buckets A reps prevs prevs.length)).map
        fun e => (e.1, e.2.1)) =
        prevs.flatMap fun v =>
          (outEdges G.reverse v).flatMap fun p =>
            if p.1 ∈ A then (buckets p.1).map fun u' => (u', reps.getD v 0) else [] := by
      unfold castEdges interFwdEdges interVertexEdges
      rw [List.take_length, List.map_map, List.map_flatMap]
      refine List.flatMap_congr fun v _ => ?_
      rw [show G.reverse.outDeg v = (outEdges G.reverse v).length from (length_outEdges ..).symm,
        List.take_length, List.map_flatMap]
      refine List.flatMap_congr fun p _ => ?_
      split_ifs <;> simp [chainEdges, List.map_map, Function.comp_def]
    rw [hflat_eq, List.nodup_flatMap]
    refine ⟨fun v hv_p => ?_, ?_⟩
    · rw [List.nodup_flatMap]
      refine ⟨fun p hp => ?_, ?_⟩
      · split_ifs with hpA
        · exact (hbuck p.1 hpA).1.map fun _ _ h => (Prod.mk.inj h).1
        · exact List.nodup_nil
      · refine (List.pairwise_map.1 (outEdges_nodup_fst hv.reverse v)).imp fun {p1 p2} hne e he1 he2 => ?_
        dsimp only at he1 he2
        split_ifs at he1 with h1A
        · split_ifs at he2 with h2A
          · simp only [List.mem_map] at he1 he2
            obtain ⟨u1, hu1, rfl⟩ := he1
            obtain ⟨u2, hu2, heq⟩ := he2
            have hu12 : u1 = u2 := (Prod.mk.inj heq).1.symm
            subst hu12
            obtain ⟨x1, hx1, hp1_eq, rfl⟩ := (hbuck p1.1 h1A).2 u1 |>.1 hu1
            obtain ⟨x2, hx2, hp2_eq, heqx⟩ := (hbuck p2.1 h2A).2 _ |>.1 hu2
            have hx12 : x1 = x2 := hσ1.2.1 x1 hx1 x2 hx2 (by omega)
            subst hx12
            exact hne (hp1_eq.symm.trans hp2_eq)
          · simp at he2
        · simp at he1
    · refine hprev_nd.imp_of_mem fun {v1 v2} hv1 hv2 hne e he1 he2 => ?_
      simp only [List.mem_flatMap] at he1 he2
      obtain ⟨p1, _, he1⟩ := he1
      obtain ⟨p2, _, he2⟩ := he2
      split_ifs at he1 with h1A; swap; · simp at he1
      split_ifs at he2 with h2A; swap; · simp at he2
      simp only [List.mem_map] at he1 he2
      obtain ⟨u1, _, rfl⟩ := he1
      obtain ⟨u2, _, heq⟩ := he2
      have hrv : reps.getD v1 0 = reps.getD v2 0 := (Prod.mk.inj heq).2.symm
      exact hne (hrep_inj v1 ((hmem_prev v1).1 hv1) v2 ((hmem_prev v2).1 hv2) hrv)
  rw [List.perm_ext_iff_of_nodup hndL hndR]
  rintro ⟨a, b, c⟩
  simp only [castEdges, mapEdgeEnds, List.mem_map]
  constructor
  · rintro ⟨⟨a', b', c'⟩, hmem, heq⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl, rfl⟩
    unfold interFwdEdges interVertexEdges at hmem
    rw [List.take_length, List.mem_flatMap] at hmem
    obtain ⟨v, hv_p, hmem⟩ := hmem
    have hv_diff : v ∈ A \ B1 := (hmem_prev v).1 hv_p
    have hvA : v ∈ A := (Finset.mem_sdiff.1 hv_diff).1
    have hvB1 : v ∉ B1 := (Finset.mem_sdiff.1 hv_diff).2
    rw [show G.reverse.outDeg v = (outEdges G.reverse v).length from (length_outEdges ..).symm,
      List.take_length, List.mem_flatMap] at hmem
    obtain ⟨⟨u, c0⟩, hp_mem, he_ite⟩ := hmem
    split_ifs at he_ite with huA; swap; · simp at he_ite
    simp only [chainEdges, List.mem_map] at he_ite
    obtain ⟨z, hz_b, hzeq⟩ := he_ite
    simp only [Prod.mk.injEq] at hzeq
    rcases hzeq with ⟨rfl, rfl, rfl⟩
    have hedgeG : (u, v, c0) ∈ G.edges := outEdges_reverse_mem_iff.1 hp_mem
    have hc0_nn : 0 ≤ c0 := hnn _ hedgeG
    obtain ⟨x, hx, hpx, rfl⟩ := (hbuck u huA).2 z |>.1 hz_b
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (hP2_rep v hv_diff)
    have hrv : reps.getD v 0 = n0 + σ2 y := hreps v hv_diff y hy
    have hrep1_none : P1.rep v = none := Option.not_isSome_iff_eq_none.1 (fun hs => hvB1 ((hP1_rep v).1 hs))
    have hlay_rep : layeredRep [P1, P2] v = some (P1.graph.n + y) := by
      simp [layeredRep, hrep1_none, hy, Nat.add_comm]
    refine ⟨(x, P1.graph.n + y, c0), ?_, ?_⟩
    · rw [mem_layeredInterEdges_iff]
      refine ⟨0, by simp, x, v, by simpa using hx, ?_, hlay_rep, by simp, by simp⟩
      simp only [List.getElem_cons_zero, hpx, Graph.induce, List.mem_filter, decide_eq_true_eq]
      exact ⟨hedgeG, huA, hvA⟩
    · simp only [Prod.mk.injEq, σ, swapBij, hx, ↓reduceIte,
        show ¬ (P1.graph.n + y < P1.graph.n) by omega, Nat.add_sub_cancel_left]
      exact ⟨by omega, hrv.symm, (Int.toNat_of_nonneg hc0_nn).symm⟩
  · rintro ⟨⟨x, y_full, c'⟩, hmem, heq⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl, rfl⟩
    rw [mem_layeredInterEdges_iff] at hmem
    obtain ⟨i, hi, u', v, hu', hedge_ind, hlay_rep, hle, rfl⟩ := hmem
    simp only [List.length_cons, List.length_nil] at hi
    have hi0 : i = 0 := by
      by_contra hne
      have hi1 : i = 1 := by omega
      subst hi1
      simp only [layerOffset, List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, List.getElem_cons_succ, List.getElem_cons_zero] at hle
      have hylt := (layeredRep_valid (fun P hP => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
        rcases hP with rfl | rfl <;> assumption) hlay_rep).1
      simp only [layeredN, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hylt
      omega
    subst hi0
    simp only [layerOffset_zero, zero_add, List.getElem_cons_zero] at hu' hedge_ind hle ⊢
    simp only [Graph.induce, List.mem_filter, decide_eq_true_eq] at hedge_ind
    obtain ⟨hedgeG, huA, hvA⟩ := hedge_ind
    have hc'_nn : 0 ≤ c' := hnn _ hedgeG
    simp only [layeredRep] at hlay_rep
    cases hr1 : P1.rep v with
    | some x1 =>
      rw [hr1] at hlay_rep
      simp only [Option.some.injEq] at hlay_rep
      have hx1_lt := (hP1.2.2 v x1 hr1).1
      omega
    | none =>
      rw [hr1] at hlay_rep
      cases hr2 : P2.rep v with
      | none => simp [hr2] at hlay_rep
      | some y =>
        rw [hr2] at hlay_rep
        simp only [Option.map_some, Option.some.injEq] at hlay_rep
        subst hlay_rep
        have hvB1 : v ∉ B1 := fun hm => by
          have := (hP1_rep v).2 hm; rw [hr1] at this; simp at this
        have hv_diff : v ∈ A \ B1 := Finset.mem_sdiff.2 ⟨hvA, hvB1⟩
        have hrv : reps.getD v 0 = n0 + σ2 y := hreps v hv_diff y hr2
        refine ⟨(n0 + σ u', n0 + σ (y + P1.graph.n), c'.toNat), ?_, by simp [Int.toNat_of_nonneg hc'_nn]⟩
        unfold interFwdEdges interVertexEdges
        rw [List.take_length, List.mem_flatMap]
        refine ⟨v, (hmem_prev v).2 hv_diff, ?_⟩
        rw [show G.reverse.outDeg v = (outEdges G.reverse v).length from (length_outEdges ..).symm,
          List.take_length, List.mem_flatMap]
        refine ⟨(P1.proj u', c'), outEdges_reverse_mem_iff.2 hedgeG, ?_⟩
        simp only [huA, ↓reduceIte, chainEdges, List.mem_map]
        refine ⟨n0 + P2.graph.n + σ1 u', (hbuck (P1.proj u') huA).2 _ |>.2 ⟨u', hu', rfl, rfl⟩, ?_⟩
        simp only [Prod.mk.injEq, and_true, σ, swapBij, hu', ↓reduceIte,
          show ¬ (y + P1.graph.n < P1.graph.n) by omega, Nat.add_sub_cancel]
        exact ⟨by omega, hrv⟩

/-- `interRangeEdges` over a single layer `[n1, n1 + P1.graph.n)` emits a permutation of
`(layeredInterEdges (G.induce A) [P1, P2])` mapped through `n0 + swapBij P1.graph.n P2.graph.n σ1 σ2`.
Used for BOTH Case 1 backward (`[Hin, HinBar]`, `allow = A, forbid = Bin`) and
Case 2 backward inner (`[Hmid, HinTilde]`, `allow = Bout, forbid = Bin`). -/
theorem interRangeEdges_perm_layer2 {G : Graph} (hv : G.IsValid) (hnn : G.IsNonneg)
    {A allow forbid : Finset ℕ}
    {P1 P2 : RepProj} (hP1 : P1.IsValid (G.induce A)) (hP2 : P2.IsValid (G.induce A))
    (hP1_in : P1.ProjIn A)
    (hallow_iff : ∀ v < G.n, (v ∈ allow ∧ v ∉ forbid) ↔ v ∈ A ∧ P1.rep v = none ∧ (P2.rep v).isSome)
    {n0 : ℕ} {σ1 σ2 : ℕ → ℕ}
    (hσ1 : IsVertexBij P1.graph.n σ1) (hσ2 : IsVertexBij P2.graph.n σ2)
    {pis reps : List ℕ}
    (hpis : ∀ x < P1.graph.n, pis.getD (n0 + P2.graph.n + σ1 x) 0 = P1.proj x)
    (hreps : ∀ v ∈ allow, v ∉ forbid → ∀ y, P2.rep v = some y → reps.getD v 0 = n0 + σ2 y) :
    let σ := swapBij P1.graph.n P2.graph.n σ1 σ2
    (castEdges (interRangeEdges G pis reps allow forbid (n0 + P2.graph.n) P1.graph.n)).Perm
      (mapEdgeEnds (fun x => n0 + σ x) (layeredInterEdges (G.induce A) [P1, P2])) := by
  intro σ
  have hσ_bij : IsVertexBij (P1.graph.n + P2.graph.n) σ := swapBij_isVertexBij hσ1 hσ2
  have hLA : (layeredProj (G.induce A) [P1, P2]).IsValid (G.induce A) :=
    layeredProj_valid (hv.induce A) fun P hP => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
      rcases hP with rfl | rfl <;> assumption
  have hN_eq : (layeredProj (G.induce A) [P1, P2]).graph.n = P1.graph.n + P2.graph.n := by
    simp [layeredProj, layeredN]
  have hndR : (mapEdgeEnds (fun x => n0 + σ x) (layeredInterEdges (G.induce A) [P1, P2])).Nodup := by
    have hnd_all : (layeredProj (G.induce A) [P1, P2]).graph.edges.Nodup :=
      List.Nodup.of_map (fun e => (e.1, e.2.1)) hLA.1.2
    have hnd_inter : (layeredInterEdges (G.induce A) [P1, P2]).Nodup :=
      (List.nodup_append.1 hnd_all).2.1
    refine hnd_inter.map_on fun e1 he1 e2 he2 heq => ?_
    have h1 := hLA.1.1 e1 (List.mem_append_right _ he1)
    have h2 := hLA.1.1 e2 (List.mem_append_right _ he2)
    rw [hN_eq] at h1 h2
    simp only [Prod.mk.injEq] at heq
    exact Prod.ext (hσ_bij.2.1 _ h1.1 _ h2.1 (by omega))
      (Prod.ext (hσ_bij.2.1 _ h1.2 _ h2.2 (by omega)) heq.2.2)
  have hrep_inj : ∀ v1 < G.n, ∀ v2 < G.n,
      (v1 ∈ allow ∧ v1 ∉ forbid) → (v2 ∈ allow ∧ v2 ∉ forbid) →
      reps.getD v1 0 = reps.getD v2 0 → v1 = v2 := by
    intro v1 hv1 v2 hv2 h1 h2 heq
    obtain ⟨_, _, hs1⟩ := (hallow_iff v1 hv1).1 h1
    obtain ⟨_, _, hs2⟩ := (hallow_iff v2 hv2).1 h2
    obtain ⟨y1, hy1⟩ := Option.isSome_iff_exists.1 hs1
    obtain ⟨y2, hy2⟩ := Option.isSome_iff_exists.1 hs2
    have hr1 := hreps v1 h1.1 h1.2 y1 hy1
    have hr2 := hreps v2 h2.1 h2.2 y2 hy2
    have hy1_v := hP2.2.2 v1 y1 hy1
    have hy2_v := hP2.2.2 v2 y2 hy2
    have hy_eq : y1 = y2 := hσ2.2.1 y1 hy1_v.1 y2 hy2_v.1 (by omega)
    rw [← hy1_v.2, ← hy2_v.2, hy_eq]
  have hndL : (castEdges (interRangeEdges G pis reps allow forbid (n0 + P2.graph.n) P1.graph.n)).Nodup := by
    refine List.Nodup.of_map (fun e => (e.1, e.2.1)) ?_
    have hflat_eq : ((castEdges (interRangeEdges G pis reps allow forbid (n0 + P2.graph.n) P1.graph.n)).map
        fun e => (e.1, e.2.1)) =
        (List.range P1.graph.n).flatMap fun k =>
          let u' := n0 + P2.graph.n + k
          let a := pis.getD u' 0
          (outEdges G a).filterMap fun p =>
            if p.1 ∈ allow ∧ p.1 ∉ forbid then some (u', reps.getD p.1 0) else none := by
      unfold castEdges interRangeEdges interOutVertEdges
      rw [List.map_map, List.map_flatMap]
      refine List.flatMap_congr fun k _ => ?_
      rw [show G.outDeg (pis.getD (n0 + P2.graph.n + k) 0) =
            (outEdges G (pis.getD (n0 + P2.graph.n + k) 0)).length from (length_outEdges ..).symm,
        List.take_length, List.map_filterMap]
      refine List.filterMap_congr fun p _ => ?_
      split_ifs <;> rfl
    rw [hflat_eq, List.nodup_flatMap]
    refine ⟨fun k _ => ?_, ?_⟩
    · have hfm := nodup_map_filterMap (l := outEdges G (pis.getD (n0 + P2.graph.n + k) 0))
        (k := Prod.fst)
        (f := fun p => if p.1 ∈ allow ∧ p.1 ∉ forbid then some (n0 + P2.graph.n + k, reps.getD p.1 0) else none)
        (g := id) (outEdges_nodup_fst hv _)
      rw [List.map_id] at hfm
      refine hfm fun p1 hp1 p2 hp2 x1 x2 hx1 hx2 heq => ?_
      split_ifs at hx1 with h1
      split_ifs at hx2 with h2
      simp only [Option.some.injEq] at hx1 hx2
      subst hx1; subst hx2
      have h1lt : p1.1 < G.n := (hv.1 _ (outEdges_mem_iff.1 hp1)).2
      have h2lt : p2.1 < G.n := (hv.1 _ (outEdges_mem_iff.1 hp2)).2
      exact hrep_inj p1.1 h1lt p2.1 h2lt h1 h2 (Prod.mk.inj heq).2
    · refine List.nodup_range.imp fun {k1 k2} hne e he1 he2 => ?_
      simp only [List.mem_filterMap] at he1 he2
      obtain ⟨p1, _, h1⟩ := he1
      obtain ⟨p2, _, h2⟩ := he2
      split_ifs at h1; simp only [Option.some.injEq] at h1
      split_ifs at h2; simp only [Option.some.injEq] at h2
      have hfst : n0 + P2.graph.n + k1 = n0 + P2.graph.n + k2 := by
        rw [← h1] at h2; exact (Prod.mk.inj h2).1.symm
      omega
  rw [List.perm_ext_iff_of_nodup hndL hndR]
  rintro ⟨a, b, c⟩
  simp only [castEdges, mapEdgeEnds, List.mem_map]
  constructor
  · rintro ⟨⟨a', b', c'⟩, hmem, heq⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl, rfl⟩
    unfold interRangeEdges interOutVertEdges at hmem
    rw [List.mem_flatMap] at hmem
    obtain ⟨k, hk_r, hmem⟩ := hmem
    have hk : k < P1.graph.n := List.mem_range.1 hk_r
    obtain ⟨x, hx, rfl⟩ := hσ1.2.2 k hk
    rw [hpis x hx] at hmem
    rw [show G.outDeg (P1.proj x) = (outEdges G (P1.proj x)).length from (length_outEdges ..).symm,
      List.take_length, List.mem_filterMap] at hmem
    obtain ⟨⟨v, c0⟩, hp_mem, he_ite⟩ := hmem
    split_ifs at he_ite with hcond
    simp only [Option.some.injEq, Prod.mk.injEq] at he_ite
    rcases he_ite with ⟨rfl, rfl, rfl⟩
    have hedgeG : (P1.proj x, v, c0) ∈ G.edges := outEdges_mem_iff.1 hp_mem
    have hc0_nn : 0 ≤ c0 := hnn _ hedgeG
    have hv_lt : v < G.n := (hv.1 _ hedgeG).2
    obtain ⟨hvA, hr1_none, hr2_some⟩ := (hallow_iff v hv_lt).1 hcond
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hr2_some
    have hrv : reps.getD v 0 = n0 + σ2 y := hreps v hcond.1 hcond.2 y hy
    have hlay_rep : layeredRep [P1, P2] v = some (P1.graph.n + y) := by
      simp [layeredRep, hr1_none, hy, Nat.add_comm]
    refine ⟨(x, P1.graph.n + y, c0), ?_, ?_⟩
    · rw [mem_layeredInterEdges_iff]
      refine ⟨0, by simp, x, v, by simpa using hx, ?_, hlay_rep, by simp, by simp⟩
      simp only [List.getElem_cons_zero, Graph.induce, List.mem_filter, decide_eq_true_eq]
      exact ⟨hedgeG, hP1_in x hx, hvA⟩
    · simp only [Prod.mk.injEq, σ, swapBij, hx, ↓reduceIte,
        show ¬ (P1.graph.n + y < P1.graph.n) by omega, Nat.add_sub_cancel_left]
      exact ⟨by omega, hrv.symm, (Int.toNat_of_nonneg hc0_nn).symm⟩
  · rintro ⟨⟨x, y_full, c'⟩, hmem, heq⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl, rfl⟩
    rw [mem_layeredInterEdges_iff] at hmem
    obtain ⟨i, hi, u', v, hu', hedge_ind, hlay_rep, hle, rfl⟩ := hmem
    simp only [List.length_cons, List.length_nil] at hi
    have hi0 : i = 0 := by
      by_contra hne
      have hi1 : i = 1 := by omega
      subst hi1
      simp only [layerOffset, List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, List.getElem_cons_succ, List.getElem_cons_zero] at hle
      have hylt := (layeredRep_valid (fun P hP => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
        rcases hP with rfl | rfl <;> assumption) hlay_rep).1
      simp only [layeredN, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hylt
      omega
    subst hi0
    simp only [layerOffset_zero, zero_add, List.getElem_cons_zero] at hu' hedge_ind hle ⊢
    simp only [Graph.induce, List.mem_filter, decide_eq_true_eq] at hedge_ind
    obtain ⟨hedgeG, _, hvA⟩ := hedge_ind
    have hc'_nn : 0 ≤ c' := hnn _ hedgeG
    have hv_lt : v < G.n := (hv.1 _ hedgeG).2
    simp only [layeredRep] at hlay_rep
    cases hr1 : P1.rep v with
    | some x1 =>
      rw [hr1] at hlay_rep
      simp only [Option.some.injEq] at hlay_rep
      have hx1_lt := (hP1.2.2 v x1 hr1).1
      omega
    | none =>
      rw [hr1] at hlay_rep
      cases hr2 : P2.rep v with
      | none => simp [hr2] at hlay_rep
      | some y =>
        rw [hr2] at hlay_rep
        simp only [Option.map_some, Option.some.injEq] at hlay_rep
        subst hlay_rep
        have hcond : v ∈ allow ∧ v ∉ forbid := (hallow_iff v hv_lt).2 ⟨hvA, hr1, by simp [hr2]⟩
        have hrv : reps.getD v 0 = n0 + σ2 y := hreps v hcond.1 hcond.2 y hr2
        refine ⟨(n0 + σ u', n0 + σ (y + P1.graph.n), c'.toNat), ?_, by simp [Int.toNat_of_nonneg hc'_nn]⟩
        unfold interRangeEdges interOutVertEdges
        rw [List.mem_flatMap]
        refine ⟨σ1 u', List.mem_range.2 (hσ1.1 u' hu'), ?_⟩
        rw [hpis u' hu',
          show G.outDeg (P1.proj u') = (outEdges G (P1.proj u')).length from (length_outEdges ..).symm,
          List.take_length, List.mem_filterMap]
        refine ⟨(v, c'), outEdges_mem_iff.2 hedgeG, ?_⟩
        simp only [hcond.1, hcond.2, not_false_eq_true, and_self, ↓reduceIte, Option.some.injEq,
          Prod.mk.injEq, and_true, σ, swapBij, hu',
          show ¬ (y + P1.graph.n < P1.graph.n) by omega, Nat.add_sub_cancel]
        exact ⟨by omega, hrv⟩

/-- Two `interRangeEdges` passes (over layer 0 `P1` and layer 1 `P2`) emit a permutation of
`(layeredInterEdges (G.induce A) [P1, P2, P3])` mapped through `n0 + rev3Bij n1 n2 n3 σ1 σ2 σ3`.
Used for Case 2 forward (`[HoutTilde, Hmid, HinBar]`). -/
theorem interRangeEdges_perm_layer3 {G : Graph} (hv : G.IsValid) (hnn : G.IsNonneg)
    {A S1 Bin : Finset ℕ}
    {P1 P2 P3 : RepProj}
    (hP1 : P1.IsValid (G.induce A)) (hP2 : P2.IsValid (G.induce A)) (hP3 : P3.IsValid (G.induce A))
    (hP1_in : P1.ProjIn A) (hP2_in : P2.ProjIn A)
    (h1_iff : ∀ v < G.n, (v ∈ A ∧ v ∉ S1) ↔
      v ∈ A ∧ P1.rep v = none ∧ ((P2.rep v).isSome ∨ (P3.rep v).isSome))
    (h2_iff : ∀ v < G.n, (v ∈ A ∧ v ∉ Bin) ↔
      v ∈ A ∧ P1.rep v = none ∧ P2.rep v = none ∧ (P3.rep v).isSome)
    {n0 : ℕ} {σ1 σ2 σ3 : ℕ → ℕ}
    (hσ1 : IsVertexBij P1.graph.n σ1) (hσ2 : IsVertexBij P2.graph.n σ2)
    (hσ3 : IsVertexBij P3.graph.n σ3)
    {pis reps : List ℕ}
    (hpis1 : ∀ x < P1.graph.n, pis.getD (n0 + P3.graph.n + P2.graph.n + σ1 x) 0 = P1.proj x)
    (hpis2 : ∀ x < P2.graph.n, pis.getD (n0 + P3.graph.n + σ2 x) 0 = P2.proj x)
    (hreps : ∀ v < G.n, ∀ y, layeredRep [P1, P2, P3] v = some y →
      reps.getD v 0 = n0 + rev3Bij P1.graph.n P2.graph.n P3.graph.n σ1 σ2 σ3 y) :
    let σ := rev3Bij P1.graph.n P2.graph.n P3.graph.n σ1 σ2 σ3
    let e0 := interRangeEdges G pis reps A S1 (n0 + P3.graph.n + P2.graph.n) P1.graph.n
    let e1 := interRangeEdges G pis reps A Bin (n0 + P3.graph.n) P2.graph.n
    (castEdges (e0 ++ e1)).Perm
      (mapEdgeEnds (fun x => n0 + σ x) (layeredInterEdges (G.induce A) [P1, P2, P3])) := by
  intro σ e0 e1
  have hσ_bij : IsVertexBij (P1.graph.n + P2.graph.n + P3.graph.n) σ :=
    rev3Bij_isVertexBij hσ1 hσ2 hσ3
  have hPs : ∀ P ∈ ([P1, P2, P3] : List RepProj), P.IsValid (G.induce A) := fun P hP => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl <;> assumption
  have hLA : (layeredProj (G.induce A) [P1, P2, P3]).IsValid (G.induce A) :=
    layeredProj_valid (hv.induce A) hPs
  have hN_eq : (layeredProj (G.induce A) [P1, P2, P3]).graph.n = P1.graph.n + P2.graph.n + P3.graph.n := by
    simp [layeredProj, layeredN]; omega
  have hndR : (mapEdgeEnds (fun x => n0 + σ x) (layeredInterEdges (G.induce A) [P1, P2, P3])).Nodup := by
    have hnd_all : (layeredProj (G.induce A) [P1, P2, P3]).graph.edges.Nodup :=
      List.Nodup.of_map (fun e => (e.1, e.2.1)) hLA.1.2
    have hnd_inter : (layeredInterEdges (G.induce A) [P1, P2, P3]).Nodup :=
      (List.nodup_append.1 hnd_all).2.1
    refine hnd_inter.map_on fun ea hea eb heb heq => ?_
    have h1 := hLA.1.1 ea (List.mem_append_right _ hea)
    have h2 := hLA.1.1 eb (List.mem_append_right _ heb)
    rw [hN_eq] at h1 h2
    simp only [Prod.mk.injEq] at heq
    exact Prod.ext (hσ_bij.2.1 _ h1.1 _ h2.1 (by omega))
      (Prod.ext (hσ_bij.2.1 _ h1.2 _ h2.2 (by omega)) heq.2.2)
  have hlay_isSome : ∀ v, (P1.rep v = none ∧ ((P2.rep v).isSome ∨ (P3.rep v).isSome)) →
      (layeredRep [P1, P2, P3] v).isSome := by
    rintro v ⟨hr1, hr2 | hr3⟩
    · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hr2
      simp [layeredRep, hr1, hy]
    · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hr3
      cases hr2 : P2.rep v <;> simp [layeredRep, hr1, hr2, hy]
  have hrep_inj_lay : ∀ v1 < G.n, ∀ v2 < G.n,
      (layeredRep [P1, P2, P3] v1).isSome → (layeredRep [P1, P2, P3] v2).isSome →
      reps.getD v1 0 = reps.getD v2 0 → v1 = v2 := by
    intro v1 hv1 v2 hv2 hs1 hs2 heq
    obtain ⟨y1, hy1⟩ := Option.isSome_iff_exists.1 hs1
    obtain ⟨y2, hy2⟩ := Option.isSome_iff_exists.1 hs2
    have hr1 : reps.getD v1 0 = n0 + σ y1 := hreps v1 hv1 y1 hy1
    have hr2 : reps.getD v2 0 = n0 + σ y2 := hreps v2 hv2 y2 hy2
    have hy1_v := layeredRep_valid hPs hy1
    have hy2_v := layeredRep_valid hPs hy2
    rw [show layeredN [P1, P2, P3] = P1.graph.n + P2.graph.n + P3.graph.n by
      simp [layeredN]; omega] at hy1_v hy2_v
    have hy_eq : y1 = y2 := hσ_bij.2.1 y1 hy1_v.1 y2 hy2_v.1 (by omega)
    rw [← hy1_v.2, ← hy2_v.2, hy_eq]
  have hnd_range : ∀ (forb : Finset ℕ) (base len : ℕ),
      (∀ v < G.n, v ∈ A ∧ v ∉ forb → (layeredRep [P1, P2, P3] v).isSome) →
      ((castEdges (interRangeEdges G pis reps A forb base len)).map fun e => (e.1, e.2.1)).Nodup := by
    intro forb base len hforb_some
    have hflat_eq : ((castEdges (interRangeEdges G pis reps A forb base len)).map fun e => (e.1, e.2.1)) =
        (List.range len).flatMap fun k =>
          let u' := base + k
          let a := pis.getD u' 0
          (outEdges G a).filterMap fun p =>
            if p.1 ∈ A ∧ p.1 ∉ forb then some (u', reps.getD p.1 0) else none := by
      unfold castEdges interRangeEdges interOutVertEdges
      rw [List.map_map, List.map_flatMap]
      refine List.flatMap_congr fun k _ => ?_
      rw [show G.outDeg (pis.getD (base + k) 0) =
            (outEdges G (pis.getD (base + k) 0)).length from (length_outEdges ..).symm,
        List.take_length, List.map_filterMap]
      refine List.filterMap_congr fun p _ => ?_
      split_ifs <;> rfl
    rw [hflat_eq, List.nodup_flatMap]
    refine ⟨fun k _ => ?_, ?_⟩
    · have hfm := nodup_map_filterMap (l := outEdges G (pis.getD (base + k) 0))
        (k := Prod.fst)
        (f := fun p => if p.1 ∈ A ∧ p.1 ∉ forb then some (base + k, reps.getD p.1 0) else none)
        (g := id) (outEdges_nodup_fst hv _)
      rw [List.map_id] at hfm
      refine hfm fun p1 hp1 p2 hp2 x1 x2 hx1 hx2 heq => ?_
      split_ifs at hx1 with h1
      split_ifs at hx2 with h2
      simp only [Option.some.injEq] at hx1 hx2
      subst hx1; subst hx2
      have h1lt : p1.1 < G.n := (hv.1 _ (outEdges_mem_iff.1 hp1)).2
      have h2lt : p2.1 < G.n := (hv.1 _ (outEdges_mem_iff.1 hp2)).2
      exact hrep_inj_lay p1.1 h1lt p2.1 h2lt (hforb_some _ h1lt h1) (hforb_some _ h2lt h2)
        (Prod.mk.inj heq).2
    · refine List.nodup_range.imp fun {k1 k2} hne e he1 he2 => ?_
      simp only [List.mem_filterMap] at he1 he2
      obtain ⟨p1, _, h1⟩ := he1
      obtain ⟨p2, _, h2⟩ := he2
      split_ifs at h1; simp only [Option.some.injEq] at h1
      split_ifs at h2; simp only [Option.some.injEq] at h2
      have hfst : base + k1 = base + k2 := by rw [← h1] at h2; exact (Prod.mk.inj h2).1.symm
      omega
  have hndL : (castEdges (e0 ++ e1)).Nodup := by
    refine List.Nodup.of_map (fun e => (e.1, e.2.1)) ?_
    simp only [castEdges, List.map_append]
    rw [List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · exact hnd_range S1 (n0 + P3.graph.n + P2.graph.n) P1.graph.n fun v hv_lt hc =>
        hlay_isSome v ((h1_iff v hv_lt).1 hc).2
    · exact hnd_range Bin (n0 + P3.graph.n) P2.graph.n fun v hv_lt hc =>
        let ⟨_, hr1, _, hr3⟩ := (h2_iff v hv_lt).1 hc
        hlay_isSome v ⟨hr1, Or.inr hr3⟩
    · intro p hp0 p' hp1 heq
      subst heq
      simp only [List.mem_map] at hp0 hp1
      obtain ⟨ea, hea, rfl⟩ := hp0
      obtain ⟨eb, heb, heq2⟩ := hp1
      obtain ⟨a, hea, rfl⟩ := hea
      obtain ⟨b, heb, rfl⟩ := heb
      unfold e0 interRangeEdges interOutVertEdges at hea
      rw [List.mem_flatMap] at hea
      obtain ⟨k0, hk0, hea⟩ := hea
      rw [List.mem_filterMap] at hea
      obtain ⟨_, _, hea⟩ := hea
      split_ifs at hea; simp only [Option.some.injEq] at hea
      unfold e1 interRangeEdges interOutVertEdges at heb
      rw [List.mem_flatMap] at heb
      obtain ⟨k1, hk1, heb⟩ := heb
      rw [List.mem_filterMap] at heb
      obtain ⟨_, _, heb⟩ := heb
      split_ifs at heb; simp only [Option.some.injEq] at heb
      subst hea; subst heb
      have hk1_lt : k1 < P2.graph.n := List.mem_range.1 hk1
      have hfst := congrArg Prod.fst heq2
      simp only at hfst
      omega
  rw [List.perm_ext_iff_of_nodup hndL hndR]
  rintro ⟨a, b, c⟩
  simp only [castEdges, mapEdgeEnds, List.map_append, List.mem_append, List.mem_map]
  constructor
  · rintro (⟨⟨a', b', c'⟩, hmem, heq⟩ | ⟨⟨a', b', c'⟩, hmem, heq⟩)
    · -- From `e0` (layer 0 `P1`)
      simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl⟩
      unfold e0 interRangeEdges interOutVertEdges at hmem
      rw [List.mem_flatMap] at hmem
      obtain ⟨k, hk_r, hmem⟩ := hmem
      have hk : k < P1.graph.n := List.mem_range.1 hk_r
      obtain ⟨x, hx, rfl⟩ := hσ1.2.2 k hk
      rw [hpis1 x hx] at hmem
      rw [show G.outDeg (P1.proj x) = (outEdges G (P1.proj x)).length from (length_outEdges ..).symm,
        List.take_length, List.mem_filterMap] at hmem
      obtain ⟨⟨v, c0⟩, hp_mem, he_ite⟩ := hmem
      split_ifs at he_ite with hcond
      simp only [Option.some.injEq, Prod.mk.injEq] at he_ite
      rcases he_ite with ⟨rfl, rfl, rfl⟩
      have hedgeG : (P1.proj x, v, c0) ∈ G.edges := outEdges_mem_iff.1 hp_mem
      have hc0_nn : 0 ≤ c0 := hnn _ hedgeG
      have hv_lt : v < G.n := (hv.1 _ hedgeG).2
      obtain ⟨hvA, hr1, hr23⟩ := (h1_iff v hv_lt).1 hcond
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (hlay_isSome v ⟨hr1, hr23⟩)
      have hy_ge : P1.graph.n ≤ y := by
        simp only [layeredRep, hr1] at hy
        cases hr2 : P2.rep v <;> rw [hr2] at hy
        · cases hr3 : P3.rep v <;> simp [hr3] at hy
          omega
        · simp at hy; omega
      have hrv := hreps v hv_lt y hy
      refine ⟨(x, y, c0), ?_, ?_⟩
      · rw [mem_layeredInterEdges_iff]
        refine ⟨0, by simp, x, v, by simpa using hx, ?_, hy, by simpa using hy_ge, by simp⟩
        simp only [List.getElem_cons_zero, Graph.induce, List.mem_filter, decide_eq_true_eq]
        exact ⟨hedgeG, hP1_in x hx, hvA⟩
      · simp only [Prod.mk.injEq, σ, rev3Bij, hx, ↓reduceIte]
        exact ⟨by omega, hrv.symm, (Int.toNat_of_nonneg hc0_nn).symm⟩
    · -- From `e1` (layer 1 `P2`)
      simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl⟩
      unfold e1 interRangeEdges interOutVertEdges at hmem
      rw [List.mem_flatMap] at hmem
      obtain ⟨k, hk_r, hmem⟩ := hmem
      have hk : k < P2.graph.n := List.mem_range.1 hk_r
      obtain ⟨x, hx, rfl⟩ := hσ2.2.2 k hk
      rw [hpis2 x hx] at hmem
      rw [show G.outDeg (P2.proj x) = (outEdges G (P2.proj x)).length from (length_outEdges ..).symm,
        List.take_length, List.mem_filterMap] at hmem
      obtain ⟨⟨v, c0⟩, hp_mem, he_ite⟩ := hmem
      split_ifs at he_ite with hcond
      simp only [Option.some.injEq, Prod.mk.injEq] at he_ite
      rcases he_ite with ⟨rfl, rfl, rfl⟩
      have hedgeG : (P2.proj x, v, c0) ∈ G.edges := outEdges_mem_iff.1 hp_mem
      have hc0_nn : 0 ≤ c0 := hnn _ hedgeG
      have hv_lt : v < G.n := (hv.1 _ hedgeG).2
      obtain ⟨hvA, hr1, hr2, hr3_some⟩ := (h2_iff v hv_lt).1 hcond
      obtain ⟨y3, hy3⟩ := Option.isSome_iff_exists.1 hr3_some
      have hy : layeredRep [P1, P2, P3] v = some (y3 + P2.graph.n + P1.graph.n) := by
        simp [layeredRep, hr1, hr2, hy3]
      have hrv := hreps v hv_lt _ hy
      refine ⟨(P1.graph.n + x, y3 + P2.graph.n + P1.graph.n, c0), ?_, ?_⟩
      · rw [mem_layeredInterEdges_iff]
        refine ⟨1, by simp, x, v, by simpa using hx, ?_, hy, ?_, by simp [layerOffset]⟩
        · simp only [List.getElem_cons_succ, List.getElem_cons_zero, Graph.induce,
            List.mem_filter, decide_eq_true_eq]
          exact ⟨hedgeG, hP2_in x hx, hvA⟩
        · simp only [layerOffset, List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil,
            List.sum_cons, List.sum_nil, add_zero, List.getElem_cons_succ, List.getElem_cons_zero]
          omega
      · simp only [Prod.mk.injEq, σ, rev3Bij, show ¬ (P1.graph.n + x < P1.graph.n) by omega,
          show P1.graph.n + x < P1.graph.n + P2.graph.n by omega, ↓reduceIte,
          Nat.add_sub_cancel_left]
        exact ⟨by omega, hrv.symm, (Int.toNat_of_nonneg hc0_nn).symm⟩
  · rintro ⟨⟨x, y, c'⟩, hmem, heq⟩
    simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl⟩
    rw [mem_layeredInterEdges_iff] at hmem
    obtain ⟨i, hi, u', v, hu', hedge_ind, hlay_rep, hle, rfl⟩ := hmem
    simp only [List.length_cons, List.length_nil] at hi
    have hi01 : i = 0 ∨ i = 1 := by
      by_contra hnot
      have hi2 : i = 2 := by omega
      subst hi2
      simp only [layerOffset, List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, List.getElem_cons_succ, List.getElem_cons_zero] at hle
      have hylt := (layeredRep_valid hPs hlay_rep).1
      simp only [layeredN, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hylt
      omega
    rcases hi01 with rfl | rfl
    · -- Layer 0 → `e0`
      left
      simp only [layerOffset_zero, zero_add, List.getElem_cons_zero] at hu' hedge_ind hle ⊢
      simp only [Graph.induce, List.mem_filter, decide_eq_true_eq] at hedge_ind
      obtain ⟨hedgeG, _, hvA⟩ := hedge_ind
      have hc'_nn : 0 ≤ c' := hnn _ hedgeG
      have hv_lt : v < G.n := (hv.1 _ hedgeG).2
      have hr1 : P1.rep v = none := by
        cases h : P1.rep v with
        | none => rfl
        | some x1 =>
          simp [layeredRep, h] at hlay_rep
          have := (hP1.2.2 v x1 h).1; omega
      have hr23 : (P2.rep v).isSome ∨ (P3.rep v).isSome := by
        simp only [layeredRep, hr1] at hlay_rep
        cases h2 : P2.rep v with
        | some _ => exact Or.inl (by simp)
        | none =>
          rw [h2] at hlay_rep
          cases h3 : P3.rep v with
          | some _ => exact Or.inr (by simp)
          | none => simp [h3] at hlay_rep
      have hcond : v ∈ A ∧ v ∉ S1 := (h1_iff v hv_lt).2 ⟨hvA, hr1, hr23⟩
      have hrv := hreps v hv_lt y hlay_rep
      refine ⟨(n0 + σ u', n0 + σ y, c'.toNat), ?_, by simp [Int.toNat_of_nonneg hc'_nn]⟩
      unfold e0 interRangeEdges interOutVertEdges
      rw [List.mem_flatMap]
      refine ⟨σ1 u', List.mem_range.2 (hσ1.1 u' hu'), ?_⟩
      rw [hpis1 u' hu',
        show G.outDeg (P1.proj u') = (outEdges G (P1.proj u')).length from (length_outEdges ..).symm,
        List.take_length, List.mem_filterMap]
      refine ⟨(v, c'), outEdges_mem_iff.2 hedgeG, ?_⟩
      simp only [hcond.1, hcond.2, not_false_eq_true, and_self, ↓reduceIte, Option.some.injEq,
        Prod.mk.injEq, and_true, σ, rev3Bij, hu']
      exact ⟨by omega, hrv⟩
    · -- Layer 1 → `e1`
      right
      simp only [layerOffset, List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, List.getElem_cons_succ, List.getElem_cons_zero] at hu' hedge_ind hle ⊢
      simp only [Graph.induce, List.mem_filter, decide_eq_true_eq] at hedge_ind
      obtain ⟨hedgeG, _, hvA⟩ := hedge_ind
      have hc'_nn : 0 ≤ c' := hnn _ hedgeG
      have hv_lt : v < G.n := (hv.1 _ hedgeG).2
      have hr1 : P1.rep v = none := by
        cases h : P1.rep v with
        | none => rfl
        | some x1 =>
          simp [layeredRep, h] at hlay_rep
          have := (hP1.2.2 v x1 h).1; omega
      have hr2 : P2.rep v = none := by
        cases h : P2.rep v with
        | none => rfl
        | some x2 =>
          simp [layeredRep, hr1, h] at hlay_rep
          have := (hP2.2.2 v x2 h).1; omega
      have hr3 : (P3.rep v).isSome := by
        simp only [layeredRep, hr1, hr2] at hlay_rep
        cases h3 : P3.rep v with
        | some _ => simp
        | none => simp [h3] at hlay_rep
      have hcond : v ∈ A ∧ v ∉ Bin := (h2_iff v hv_lt).2 ⟨hvA, hr1, hr2, hr3⟩
      have hrv := hreps v hv_lt y hlay_rep
      refine ⟨(n0 + σ (P1.graph.n + u'), n0 + σ y, c'.toNat), ?_, by simp [Int.toNat_of_nonneg hc'_nn]⟩
      unfold e1 interRangeEdges interOutVertEdges
      rw [List.mem_flatMap]
      refine ⟨σ2 u', List.mem_range.2 (hσ2.1 u' hu'), ?_⟩
      rw [hpis2 u' hu',
        show G.outDeg (P2.proj u') = (outEdges G (P2.proj u')).length from (length_outEdges ..).symm,
        List.take_length, List.mem_filterMap]
      refine ⟨(v, c'), outEdges_mem_iff.2 hedgeG, ?_⟩
      simp only [hcond.1, hcond.2, not_false_eq_true, and_self, ↓reduceIte, Option.some.injEq,
        Prod.mk.injEq, and_true, σ, rev3Bij,
        show ¬ (P1.graph.n + u' < P1.graph.n) by omega,
        show P1.graph.n + u' < P1.graph.n + P2.graph.n by omega, Nat.add_sub_cancel_left]
      exact ⟨by omega, hrv⟩

/-! ## 2-layer and 3-layer `ArenaSlice` composition -/

private theorem layeredIntraEdges_two (P1 P2 : RepProj) :
    layeredIntraEdges [P1, P2] =
      P1.graph.edges ++ P2.graph.edges.map fun e => (P1.graph.n + e.1, P1.graph.n + e.2.1, e.2.2) := by
  simp [layeredIntraEdges, layerOffset, List.range_succ]

private theorem layeredIntraEdges_three (P1 P2 P3 : RepProj) :
    layeredIntraEdges [P1, P2, P3] =
      P1.graph.edges ++
      (P2.graph.edges.map fun e => (P1.graph.n + e.1, P1.graph.n + e.2.1, e.2.2)) ++
      (P3.graph.edges.map fun e => (P1.graph.n + P2.graph.n + e.1, P1.graph.n + P2.graph.n + e.2.1, e.2.2)) := by
  simp [layeredIntraEdges, layerOffset, List.range_succ, List.append_assoc]

/-- Compose two child arena slices (`P2` at `[n0, n0 + n2)`, `P1` at `[n0 + n2, n0 + n2 + n1)`)
plus inter-layer edges matching `layeredInterEdges` into an `ArenaSlice` for
`layeredProj (G.induce A) [P1, P2]`. -/
theorem arenaSlice_layer2_swap {G : Graph} {A : Finset ℕ} {n0 : ℕ}
    {P1 P2 : RepProj} (hP1 : P1.IsValid (G.induce A)) (_hP2 : P2.IsValid (G.induce A))
    {pis1 pis2 : List ℕ} {e1 e2 eInter : List (ℕ × ℕ × ℕ)}
    {b0 bEnd : ℕ → List ℕ} {r0 rEnd : List ℕ} {σ1 σ2 : ℕ → ℕ}
    (hpis1_len : pis1.length = P1.graph.n) (hpis2_len : pis2.length = P2.graph.n)
    (hσ1 : IsVertexBij P1.graph.n σ1) (hσ2 : IsVertexBij P2.graph.n σ2)
    (hproj1 : ∀ x < P1.graph.n, pis1.getD (σ1 x) 0 = P1.proj x)
    (hproj2 : ∀ x < P2.graph.n, pis2.getD (σ2 x) 0 = P2.proj x)
    (he1 : (castEdges e1).Perm (mapEdgeEnds (fun x => n0 + P2.graph.n + σ1 x) P1.graph.edges))
    (he2 : (castEdges e2).Perm (mapEdgeEnds (fun x => n0 + σ2 x) P2.graph.edges))
    (heI : (castEdges eInter).Perm
      (mapEdgeEnds (fun x => n0 + swapBij P1.graph.n P2.graph.n σ1 σ2 x)
        (layeredInterEdges (G.induce A) [P1, P2])))
    (hb_in : ∀ v ∈ A, (bEnd v).Nodup ∧
      ∀ z, z ∈ bEnd v ↔
        (∃ x < P1.graph.n, P1.proj x = v ∧ z = n0 + P2.graph.n + σ1 x) ∨
        (∃ x < P2.graph.n, P2.proj x = v ∧ z = n0 + σ2 x))
    (hb_out : ∀ v, v ∉ A → bEnd v = b0 v)
    (hr_len : rEnd.length = G.n)
    (hr_val : ∀ v < G.n, match layeredRep [P1, P2] v with
      | some x => rEnd.getD v 0 = n0 + swapBij P1.graph.n P2.graph.n σ1 σ2 x
      | none => rEnd.getD v 0 = r0.getD v 0) :
    ArenaSlice G A n0 (pis2 ++ pis1) (e2 ++ e1 ++ eInter) b0 bEnd r0 rEnd
      (layeredProj (G.induce A) [P1, P2]) (swapBij P1.graph.n P2.graph.n σ1 σ2) := by
  set σ := swapBij P1.graph.n P2.graph.n σ1 σ2
  have hN : (layeredProj (G.induce A) [P1, P2]).graph.n = P1.graph.n + P2.graph.n := by
    simp [layeredProj, layeredN]
  refine ⟨by rw [hN, List.length_append, hpis1_len, hpis2_len]; omega,
    hN ▸ swapBij_isVertexBij hσ1 hσ2, ?_, ?_, ?_, hb_out, hr_len, hr_val⟩
  · intro x hx
    rw [hN] at hx
    simp only [layeredProj, layeredProjMap, σ, swapBij]
    by_cases hx1 : x < P1.graph.n
    · simp only [hx1, ↓reduceIte]
      have hlt : σ1 x < pis1.length := hpis1_len.symm ▸ hσ1.1 x hx1
      rw [List.getD_eq_getElem _ _ (by rw [List.length_append, hpis2_len]; omega),
        List.getElem_append_right (by rw [hpis2_len]; omega)]
      simp only [hpis2_len, Nat.add_sub_cancel_left]
      rw [← List.getD_eq_getElem _ 0 hlt, hproj1 x hx1]
    · simp only [hx1, ↓reduceIte]
      have hx2 : x - P1.graph.n < P2.graph.n := by omega
      have hlt : σ2 (x - P1.graph.n) < pis2.length := hpis2_len.symm ▸ hσ2.1 _ hx2
      rw [List.getD_eq_getElem _ _ (by rw [List.length_append]; omega),
        List.getElem_append_left hlt, ← List.getD_eq_getElem _ 0 hlt,
        hproj2 _ hx2]
      simp [hx2]
  · change (castEdges (e2 ++ e1 ++ eInter)).Perm
      (mapEdgeEnds (fun x => n0 + σ x) (layeredIntraEdges [P1, P2] ++ layeredInterEdges (G.induce A) [P1, P2]))
    rw [layeredIntraEdges_two]
    simp only [castEdges, mapEdgeEnds, List.map_append]
    have hmap1 : P1.graph.edges.map (fun e => (n0 + σ e.1, n0 + σ e.2.1, e.2.2)) =
        P1.graph.edges.map (fun e => (n0 + P2.graph.n + σ1 e.1, n0 + P2.graph.n + σ1 e.2.1, e.2.2)) := by
      refine List.map_congr_left fun e he => ?_
      have hlt := hP1.1.1 e he
      simp only [σ, swapBij, hlt.1, hlt.2, ↓reduceIte, Prod.mk.injEq, and_true]
      exact ⟨by omega, by omega⟩
    have hmap2 : (P2.graph.edges.map fun e => (P1.graph.n + e.1, P1.graph.n + e.2.1, e.2.2)).map
          (fun e => (n0 + σ e.1, n0 + σ e.2.1, e.2.2)) =
        P2.graph.edges.map (fun e => (n0 + σ2 e.1, n0 + σ2 e.2.1, e.2.2)) := by
      rw [List.map_map]
      refine List.map_congr_left fun e he => ?_
      simp only [Function.comp_def, σ, swapBij, show ¬ (P1.graph.n + e.1 < P1.graph.n) by omega,
        show ¬ (P1.graph.n + e.2.1 < P1.graph.n) by omega, ↓reduceIte, Nat.add_sub_cancel_left]
    rw [hmap1, hmap2]
    have h12 : (castEdges e2 ++ castEdges e1).Perm
        (mapEdgeEnds (fun x => n0 + P2.graph.n + σ1 x) P1.graph.edges ++
         mapEdgeEnds (fun x => n0 + σ2 x) P2.graph.edges) :=
      (List.perm_append_comm).trans (he1.append he2)
    have h12' : (e2.map (fun e => (e.1, e.2.1, (e.2.2 : ℤ))) ++ e1.map (fun e => (e.1, e.2.1, (e.2.2 : ℤ)))).Perm
        (P1.graph.edges.map (fun e => (n0 + P2.graph.n + σ1 e.1, n0 + P2.graph.n + σ1 e.2.1, e.2.2)) ++
         P2.graph.edges.map (fun e => (n0 + σ2 e.1, n0 + σ2 e.2.1, e.2.2))) := h12
    exact h12'.append heI
  · intro v hvA
    obtain ⟨hnd, hiff⟩ := hb_in v hvA
    refine ⟨hnd, fun z => (hiff z).trans ?_⟩
    constructor
    · rintro (⟨x, hx, hpx, rfl⟩ | ⟨x, hx, hpx, rfl⟩)
      · refine ⟨x, by rw [hN]; omega, ?_, ?_⟩
        · simp [layeredProj, layeredProjMap, hx, hpx]
        · simp [σ, swapBij, hx]; omega
      · refine ⟨P1.graph.n + x, by rw [hN]; omega, ?_, ?_⟩
        · simp [layeredProj, layeredProjMap, show ¬ (P1.graph.n + x < P1.graph.n) by omega, hx, hpx]
        · simp [σ, swapBij, show ¬ (P1.graph.n + x < P1.graph.n) by omega]
    · rintro ⟨x, hx, hpx, rfl⟩
      rw [hN] at hx
      by_cases hx1 : x < P1.graph.n
      · left
        refine ⟨x, hx1, ?_, ?_⟩
        · simpa [layeredProj, layeredProjMap, hx1] using hpx
        · simp [σ, swapBij, hx1]; omega
      · right
        have hx2 : x - P1.graph.n < P2.graph.n := by omega
        refine ⟨x - P1.graph.n, hx2, ?_, ?_⟩
        · simpa [layeredProj, layeredProjMap, hx1, hx2] using hpx
        · simp [σ, swapBij, hx1]

/-- Compose three child arena slices (`P3` at `[n0, n0 + n3)`, `P2` at `[n0 + n3, n0 + n3 + n2)`,
`P1` at `[n0 + n3 + n2, n0 + n3 + n2 + n1)`) plus inter-layer edges into an `ArenaSlice` for
`layeredProj (G.induce A) [P1, P2, P3]`. -/
theorem arenaSlice_layer3_rev {G : Graph} {A : Finset ℕ} {n0 : ℕ}
    {P1 P2 P3 : RepProj}
    (hP1 : P1.IsValid (G.induce A)) (hP2 : P2.IsValid (G.induce A)) (_hP3 : P3.IsValid (G.induce A))
    {pis1 pis2 pis3 : List ℕ} {e1 e2 e3 eInter : List (ℕ × ℕ × ℕ)}
    {b0 bEnd : ℕ → List ℕ} {r0 rEnd : List ℕ} {σ1 σ2 σ3 : ℕ → ℕ}
    (hpis1_len : pis1.length = P1.graph.n) (hpis2_len : pis2.length = P2.graph.n)
    (hpis3_len : pis3.length = P3.graph.n)
    (hσ1 : IsVertexBij P1.graph.n σ1) (hσ2 : IsVertexBij P2.graph.n σ2)
    (hσ3 : IsVertexBij P3.graph.n σ3)
    (hproj1 : ∀ x < P1.graph.n, pis1.getD (σ1 x) 0 = P1.proj x)
    (hproj2 : ∀ x < P2.graph.n, pis2.getD (σ2 x) 0 = P2.proj x)
    (hproj3 : ∀ x < P3.graph.n, pis3.getD (σ3 x) 0 = P3.proj x)
    (he1 : (castEdges e1).Perm
      (mapEdgeEnds (fun x => n0 + P3.graph.n + P2.graph.n + σ1 x) P1.graph.edges))
    (he2 : (castEdges e2).Perm
      (mapEdgeEnds (fun x => n0 + P3.graph.n + σ2 x) P2.graph.edges))
    (he3 : (castEdges e3).Perm (mapEdgeEnds (fun x => n0 + σ3 x) P3.graph.edges))
    (heI : (castEdges eInter).Perm
      (mapEdgeEnds (fun x => n0 + rev3Bij P1.graph.n P2.graph.n P3.graph.n σ1 σ2 σ3 x)
        (layeredInterEdges (G.induce A) [P1, P2, P3])))
    (hb_in : ∀ v ∈ A, (bEnd v).Nodup ∧
      ∀ z, z ∈ bEnd v ↔
        (∃ x < P1.graph.n, P1.proj x = v ∧ z = n0 + P3.graph.n + P2.graph.n + σ1 x) ∨
        (∃ x < P2.graph.n, P2.proj x = v ∧ z = n0 + P3.graph.n + σ2 x) ∨
        (∃ x < P3.graph.n, P3.proj x = v ∧ z = n0 + σ3 x))
    (hb_out : ∀ v, v ∉ A → bEnd v = b0 v)
    (hr_len : rEnd.length = G.n)
    (hr_val : ∀ v < G.n, match layeredRep [P1, P2, P3] v with
      | some x => rEnd.getD v 0 = n0 + rev3Bij P1.graph.n P2.graph.n P3.graph.n σ1 σ2 σ3 x
      | none => rEnd.getD v 0 = r0.getD v 0) :
    ArenaSlice G A n0 (pis3 ++ pis2 ++ pis1) (e3 ++ e2 ++ e1 ++ eInter) b0 bEnd r0 rEnd
      (layeredProj (G.induce A) [P1, P2, P3]) (rev3Bij P1.graph.n P2.graph.n P3.graph.n σ1 σ2 σ3) := by
  set σ := rev3Bij P1.graph.n P2.graph.n P3.graph.n σ1 σ2 σ3
  have hN : (layeredProj (G.induce A) [P1, P2, P3]).graph.n = P1.graph.n + P2.graph.n + P3.graph.n := by
    simp [layeredProj, layeredN]; omega
  refine ⟨by rw [hN, List.length_append, List.length_append, hpis1_len, hpis2_len, hpis3_len]; omega,
    hN ▸ rev3Bij_isVertexBij hσ1 hσ2 hσ3, ?_, ?_, ?_, hb_out, hr_len, hr_val⟩
  · intro x hx
    rw [hN] at hx
    simp only [layeredProj, layeredProjMap, σ, rev3Bij]
    by_cases hx1 : x < P1.graph.n
    · simp only [hx1, ↓reduceIte]
      have hlt : σ1 x < pis1.length := hpis1_len.symm ▸ hσ1.1 x hx1
      rw [List.getD_eq_getElem _ _ (by simp [hpis1_len, hpis2_len, hpis3_len]; omega),
        List.getElem_append_right (by simp [hpis2_len, hpis3_len])]
      simp only [List.length_append, hpis2_len, hpis3_len, Nat.add_sub_cancel_left]
      rw [← List.getD_eq_getElem _ 0 hlt, hproj1 x hx1]
    · by_cases hx2 : x < P1.graph.n + P2.graph.n
      · have hx2' : x - P1.graph.n < P2.graph.n := by omega
        simp only [hx1, hx2, hx2', ↓reduceIte]
        have hlt : σ2 (x - P1.graph.n) < pis2.length := hpis2_len.symm ▸ hσ2.1 _ hx2'
        rw [List.getD_eq_getElem _ _ (by simp [hpis1_len, hpis2_len, hpis3_len]; omega),
          List.getElem_append_left (by simp [hpis2_len, hpis3_len]; omega),
          List.getElem_append_right (by rw [hpis3_len]; omega)]
        simp only [hpis3_len, Nat.add_sub_cancel_left]
        rw [← List.getD_eq_getElem _ 0 hlt, hproj2 _ hx2']
      · have hx2' : ¬ (x - P1.graph.n < P2.graph.n) := by omega
        have hx3 : x - (P1.graph.n + P2.graph.n) < P3.graph.n := by omega
        have hsub : x - P1.graph.n - P2.graph.n = x - (P1.graph.n + P2.graph.n) := by omega
        simp only [hx1, hx2, hx2', hsub, hx3, ↓reduceIte]
        have hlt : σ3 (x - (P1.graph.n + P2.graph.n)) < pis3.length := hpis3_len.symm ▸ hσ3.1 _ hx3
        rw [List.getD_eq_getElem _ _ (by simp [hpis1_len, hpis2_len, hpis3_len]; omega),
          List.getElem_append_left (by simp [hpis2_len, hpis3_len]; omega),
          List.getElem_append_left hlt, ← List.getD_eq_getElem _ 0 hlt, hproj3 _ hx3]
  · change (castEdges (e3 ++ e2 ++ e1 ++ eInter)).Perm
      (mapEdgeEnds (fun x => n0 + σ x)
        (layeredIntraEdges [P1, P2, P3] ++ layeredInterEdges (G.induce A) [P1, P2, P3]))
    rw [layeredIntraEdges_three]
    simp only [castEdges, mapEdgeEnds, List.map_append]
    have hmap1 : P1.graph.edges.map (fun e => (n0 + σ e.1, n0 + σ e.2.1, e.2.2)) =
        P1.graph.edges.map (fun e =>
          (n0 + P3.graph.n + P2.graph.n + σ1 e.1, n0 + P3.graph.n + P2.graph.n + σ1 e.2.1, e.2.2)) := by
      refine List.map_congr_left fun e he => ?_
      have hlt := hP1.1.1 e he
      simp only [σ, rev3Bij, hlt.1, hlt.2, ↓reduceIte, Prod.mk.injEq, and_true]
      exact ⟨by omega, by omega⟩
    have hmap2 : (P2.graph.edges.map fun e => (P1.graph.n + e.1, P1.graph.n + e.2.1, e.2.2)).map
          (fun e => (n0 + σ e.1, n0 + σ e.2.1, e.2.2)) =
        P2.graph.edges.map (fun e => (n0 + P3.graph.n + σ2 e.1, n0 + P3.graph.n + σ2 e.2.1, e.2.2)) := by
      rw [List.map_map]
      refine List.map_congr_left fun e he => ?_
      have hlt := hP2.1.1 e he
      simp only [Function.comp_def, σ, rev3Bij,
        show ¬ (P1.graph.n + e.1 < P1.graph.n) by omega,
        show ¬ (P1.graph.n + e.2.1 < P1.graph.n) by omega,
        show P1.graph.n + e.1 < P1.graph.n + P2.graph.n by omega,
        show P1.graph.n + e.2.1 < P1.graph.n + P2.graph.n by omega,
        ↓reduceIte, Nat.add_sub_cancel_left, Prod.mk.injEq, and_true]
      exact ⟨by omega, by omega⟩
    have hmap3 : (P3.graph.edges.map fun e =>
            (P1.graph.n + P2.graph.n + e.1, P1.graph.n + P2.graph.n + e.2.1, e.2.2)).map
          (fun e => (n0 + σ e.1, n0 + σ e.2.1, e.2.2)) =
        P3.graph.edges.map (fun e => (n0 + σ3 e.1, n0 + σ3 e.2.1, e.2.2)) := by
      rw [List.map_map]
      refine List.map_congr_left fun e _ => ?_
      simp only [Function.comp_def, σ, rev3Bij,
        show ¬ (P1.graph.n + P2.graph.n + e.1 < P1.graph.n) by omega,
        show ¬ (P1.graph.n + P2.graph.n + e.2.1 < P1.graph.n) by omega,
        show ¬ (P1.graph.n + P2.graph.n + e.1 < P1.graph.n + P2.graph.n) by omega,
        show ¬ (P1.graph.n + P2.graph.n + e.2.1 < P1.graph.n + P2.graph.n) by omega,
        ↓reduceIte, Nat.add_sub_cancel_left]
    rw [hmap1, hmap2, hmap3]
    have h321 : (castEdges e3 ++ castEdges e2 ++ castEdges e1).Perm
        (mapEdgeEnds (fun x => n0 + P3.graph.n + P2.graph.n + σ1 x) P1.graph.edges ++
         mapEdgeEnds (fun x => n0 + P3.graph.n + σ2 x) P2.graph.edges ++
         mapEdgeEnds (fun x => n0 + σ3 x) P3.graph.edges) := by
      have hswap1 : (castEdges e3 ++ castEdges e2 ++ castEdges e1).Perm
          (castEdges e1 ++ (castEdges e2 ++ castEdges e3)) :=
        List.perm_append_comm.trans (List.Perm.append_left _ List.perm_append_comm)
      have hswap2 : (castEdges e1 ++ (castEdges e2 ++ castEdges e3)).Perm
          (mapEdgeEnds (fun x => n0 + P3.graph.n + P2.graph.n + σ1 x) P1.graph.edges ++
           (mapEdgeEnds (fun x => n0 + P3.graph.n + σ2 x) P2.graph.edges ++
            mapEdgeEnds (fun x => n0 + σ3 x) P3.graph.edges)) :=
        he1.append (he2.append he3)
      simpa [List.append_assoc] using hswap1.trans hswap2
    have h321' : (e3.map (fun e => (e.1, e.2.1, (e.2.2 : ℤ))) ++
          e2.map (fun e => (e.1, e.2.1, (e.2.2 : ℤ))) ++
          e1.map (fun e => (e.1, e.2.1, (e.2.2 : ℤ)))).Perm
        (P1.graph.edges.map (fun e => (n0 + P3.graph.n + P2.graph.n + σ1 e.1, n0 + P3.graph.n + P2.graph.n + σ1 e.2.1, e.2.2)) ++
         P2.graph.edges.map (fun e => (n0 + P3.graph.n + σ2 e.1, n0 + P3.graph.n + σ2 e.2.1, e.2.2)) ++
         P3.graph.edges.map (fun e => (n0 + σ3 e.1, n0 + σ3 e.2.1, e.2.2))) := h321
    exact h321'.append heI
  · intro v hvA
    obtain ⟨hnd, hiff⟩ := hb_in v hvA
    refine ⟨hnd, fun z => (hiff z).trans ?_⟩
    constructor
    · rintro (⟨x, hx, hpx, rfl⟩ | ⟨x, hx, hpx, rfl⟩ | ⟨x, hx, hpx, rfl⟩)
      · refine ⟨x, by rw [hN]; omega, ?_, ?_⟩
        · simp [layeredProj, layeredProjMap, hx, hpx]
        · simp [σ, rev3Bij, hx]; omega
      · refine ⟨P1.graph.n + x, by rw [hN]; omega, ?_, ?_⟩
        · simp [layeredProj, layeredProjMap, show ¬ (P1.graph.n + x < P1.graph.n) by omega, hx, hpx]
        · simp [σ, rev3Bij, show ¬ (P1.graph.n + x < P1.graph.n) by omega,
            show P1.graph.n + x < P1.graph.n + P2.graph.n by omega]; omega
      · refine ⟨P1.graph.n + P2.graph.n + x, by rw [hN]; omega, ?_, ?_⟩
        · have hsub : P1.graph.n + P2.graph.n + x - P1.graph.n - P2.graph.n = x := by omega
          simp [layeredProj, layeredProjMap, show ¬ (P1.graph.n + P2.graph.n + x < P1.graph.n) by omega,
            show ¬ (P1.graph.n + P2.graph.n + x - P1.graph.n < P2.graph.n) by omega, hsub, hx, hpx]
        · simp [σ, rev3Bij, show ¬ (P1.graph.n + P2.graph.n + x < P1.graph.n) by omega,
            show ¬ (P1.graph.n + P2.graph.n + x < P1.graph.n + P2.graph.n) by omega]
    · rintro ⟨x, hx, hpx, rfl⟩
      rw [hN] at hx
      by_cases hx1 : x < P1.graph.n
      · left
        refine ⟨x, hx1, by simpa [layeredProj, layeredProjMap, hx1] using hpx, ?_⟩
        simp [σ, rev3Bij, hx1]; omega
      · by_cases hx2 : x < P1.graph.n + P2.graph.n
        · right; left
          have hx2' : x - P1.graph.n < P2.graph.n := by omega
          refine ⟨x - P1.graph.n, hx2', by simpa [layeredProj, layeredProjMap, hx1, hx2'] using hpx, ?_⟩
          simp [σ, rev3Bij, hx1, hx2]; omega
        · right; right
          have hx2' : ¬ (x - P1.graph.n < P2.graph.n) := by omega
          have hx3 : x - (P1.graph.n + P2.graph.n) < P3.graph.n := by omega
          have hsub : x - P1.graph.n - P2.graph.n = x - (P1.graph.n + P2.graph.n) := by omega
          refine ⟨x - (P1.graph.n + P2.graph.n), hx3, ?_, ?_⟩
          · simpa [layeredProj, layeredProjMap, hx1, hx2', hsub, hx3] using hpx
          · simp [σ, rev3Bij, hx1, hx2]

/-! ## `clampD` bridge and top-level `IsPathCoverOutput` -/

/-- Lift a `PathCoverChoices` at `clampD G d` to `d` with identical pivot and SPTs. -/
def PathCoverChoices.unclamp {G : Graph} (hv : G.IsValid) (hnn : G.IsNonneg) {d : ℕ} {lam : ℝ}
    (ch : PathCoverChoices G (clampD G d : ℝ) lam) : PathCoverChoices G (d : ℝ) lam where
  pivot := ch.pivot
  pivot_mem := ch.pivot_mem
  parOut := ch.parOut
  parOut_spt := fun A hA hsub => by
    rw [← iOut_clampD hnn A (ch.pivot A) d lam, ← outBall_clampD hnn]
    exact ch.parOut_spt A hA hsub
  parIn := ch.parIn
  parIn_spt := fun A hA hsub => by
    rw [← iIn_clampD hv hnn A (ch.pivot A) d lam, ← inBall_clampD hv hnn]
    exact ch.parIn_spt A hA hsub

theorem pathCoverAt_clampD {G : Graph} (hv : G.IsValid) (hnn : G.IsNonneg) {d : ℕ} {lam : ℝ}
    (chs : List ℕ → PathCoverChoices G (clampD G d : ℝ) lam) (pos : List ℕ) (A : Finset ℕ) :
    pathCoverAt G (clampD G d : ℝ) lam chs pos A =
      pathCoverAt G (d : ℝ) lam (fun q => (chs q).unclamp hv hnn) pos A := by
  induction hcard : A.card using Nat.strong_induction_on generalizing A pos with
  | ind m ih =>
    conv_lhs => rw [pathCoverAt]
    conv_rhs => rw [pathCoverAt]
    by_cases h0 : A.card = 0
    · simp [h0]
    · by_cases h1 : A.card = 1
      · simp [h1]
      · dsimp only [PathCoverChoices.unclamp]
        simp only [h0, h1, ↓reduceIte,
          iOut_clampD hnn, iIn_clampD hv hnn, outBall_clampD hnn, inBall_clampD hv hnn]
        have hc : ∀ (j : ℕ) (B : Finset ℕ), B.card < A.card →
            pathCoverAt G (clampD G d : ℝ) lam chs (pos ++ [j]) B =
              pathCoverAt G (d : ℝ) lam (fun q => (chs q).unclamp hv hnn) (pos ++ [j]) B :=
          fun j B hlt => ih B.card (hcard ▸ hlt) (pos ++ [j]) B rfl
        split_ifs
        all_goals
          first
          | rfl
          | (rw [hc _ _ (by assumption), hc _ _ (by assumption)]; rfl)
          | (rw [hc _ _ (by assumption)]; rfl)

theorem pathCoverScanWorkAt_clampD {G : Graph} (hv : G.IsValid) (hnn : G.IsNonneg) {d : ℕ} {lam : ℝ}
    (chs : List ℕ → PathCoverChoices G (clampD G d : ℝ) lam) (pos : List ℕ) (A : Finset ℕ) :
    pathCoverScanWorkAt G (clampD G d : ℝ) lam chs pos A =
      pathCoverScanWorkAt G (d : ℝ) lam (fun q => (chs q).unclamp hv hnn) pos A := by
  induction hcard : A.card using Nat.strong_induction_on generalizing A pos with
  | ind m ih =>
    conv_lhs => rw [pathCoverScanWorkAt]
    conv_rhs => rw [pathCoverScanWorkAt]
    by_cases h0 : A.card = 0
    · simp [h0]
    · by_cases h1 : A.card = 1
      · simp [h1]
      · dsimp only [PathCoverChoices.unclamp]
        simp only [h0, h1, ↓reduceIte,
          iOut_clampD hnn, iIn_clampD hv hnn, outBall_clampD hnn, inBall_clampD hv hnn]
        have hc : ∀ (j : ℕ) (B : Finset ℕ), B.card < A.card →
            pathCoverScanWorkAt G (clampD G d : ℝ) lam chs (pos ++ [j]) B =
              pathCoverScanWorkAt G (d : ℝ) lam (fun q => (chs q).unclamp hv hnn) (pos ++ [j]) B :=
          fun j B hlt => ih B.card (hcard ▸ hlt) (pos ++ [j]) B rfl
        split_ifs
        all_goals
          first
          | rfl
          | (rw [pathCoverAt_clampD hv hnn, hc _ _ (by assumption), hc _ _ (by assumption)]; rfl)
          | (rw [pathCoverAt_clampD hv hnn, hc _ _ (by assumption)]; rfl)
          | (rw [hc _ _ (by assumption), hc _ _ (by assumption)]; rfl)
          | (rw [hc _ _ (by assumption)]; rfl)

theorem pathCoverInterWorkAt_clampD {G : Graph} (hv : G.IsValid) (hnn : G.IsNonneg) {d : ℕ} {lam : ℝ}
    (chs : List ℕ → PathCoverChoices G (clampD G d : ℝ) lam) (pos : List ℕ) (A : Finset ℕ) :
    pathCoverInterWorkAt G (clampD G d : ℝ) lam chs pos A =
      pathCoverInterWorkAt G (d : ℝ) lam (fun q => (chs q).unclamp hv hnn) pos A := by
  induction hcard : A.card using Nat.strong_induction_on generalizing A pos with
  | ind m ih =>
    conv_lhs => rw [pathCoverInterWorkAt]
    conv_rhs => rw [pathCoverInterWorkAt]
    by_cases h0 : A.card = 0
    · simp [h0]
    · by_cases h1 : A.card = 1
      · simp [h1]
      · dsimp only [PathCoverChoices.unclamp]
        simp only [h0, h1, ↓reduceIte,
          iOut_clampD hnn, iIn_clampD hv hnn, outBall_clampD hnn, inBall_clampD hv hnn]
        have hc : ∀ (j : ℕ) (B : Finset ℕ), B.card < A.card →
            pathCoverInterWorkAt G (clampD G d : ℝ) lam chs (pos ++ [j]) B =
              pathCoverInterWorkAt G (d : ℝ) lam (fun q => (chs q).unclamp hv hnn) (pos ++ [j]) B :=
          fun j B hlt => ih B.card (hcard ▸ hlt) (pos ++ [j]) B rfl
        split_ifs
        · simp only [pathCoverAt_clampD hv hnn]; rw [hc _ _ (by assumption), hc _ _ (by assumption)]; rfl
        all_goals simp only [pathCoverAt_clampD hv hnn]
        all_goals
          first
            | rw [hc _ _ (by assumption), hc _ _ (by assumption)]
            | rw [hc _ _ (by assumption)]
        all_goals rfl

theorem pathCoverWorkAt_clampD {G : Graph} (hv : G.IsValid) (hnn : G.IsNonneg) {d : ℕ} {lam : ℝ}
    (chs : List ℕ → PathCoverChoices G (clampD G d : ℝ) lam) (pos : List ℕ) (A : Finset ℕ) :
    pathCoverWorkAt G (clampD G d : ℝ) lam chs pos A =
      pathCoverWorkAt G (d : ℝ) lam (fun q => (chs q).unclamp hv hnn) pos A := by
  unfold pathCoverWorkAt
  rw [pathCoverScanWorkAt_clampD hv hnn, pathCoverInterWorkAt_clampD hv hnn]

theorem pathCoverCallsAt_clampD {G : Graph} (hv : G.IsValid) (hnn : G.IsNonneg) {d : ℕ} {lam : ℝ}
    (chs : List ℕ → PathCoverChoices G (clampD G d : ℝ) lam) (pos : List ℕ) (A : Finset ℕ) :
    pathCoverCallsAt G (clampD G d : ℝ) lam chs pos A =
      pathCoverCallsAt G (d : ℝ) lam (fun q => (chs q).unclamp hv hnn) pos A := by
  induction hcard : A.card using Nat.strong_induction_on generalizing A pos with
  | ind m ih =>
    conv_lhs => rw [pathCoverCallsAt]
    conv_rhs => rw [pathCoverCallsAt]
    by_cases h0 : A.card = 0
    · simp [h0]
    · by_cases h1 : A.card = 1
      · simp [h1]
      · dsimp only [PathCoverChoices.unclamp]
        simp only [h0, h1, ↓reduceIte,
          iOut_clampD hnn, iIn_clampD hv hnn, outBall_clampD hnn, inBall_clampD hv hnn]
        have hc : ∀ (j : ℕ) (B : Finset ℕ), B.card < A.card →
            pathCoverCallsAt G (clampD G d : ℝ) lam chs (pos ++ [j]) B =
              pathCoverCallsAt G (d : ℝ) lam (fun q => (chs q).unclamp hv hnn) (pos ++ [j]) B :=
          fun j B hlt => ih B.card (hcard ▸ hlt) (pos ++ [j]) B rfl
        split_ifs
        all_goals
          first
          | rfl
          | (rw [hc _ _ (by assumption), hc _ _ (by assumption)]; rfl)
          | (rw [hc _ _ (by assumption)]; rfl)

/-- Top-level bridge: an `ArenaSlice` at `n0 = 0`, `A = Finset.range G.n` for `pathCoverAt` at
`clampD G d` yields `IsPathCoverOutput 100` at the original `d`. -/
theorem arenaSlice_to_isPathCoverOutput {G : Graph} (hv : G.IsValid) (hnn : G.IsNonneg)
    {d lam : ℕ} (hlam : 10000 * Real.logb 2 ((G.n : ℝ) + 2) ^ 4 ≤ (lam : ℝ))
    {chs : List ℕ → PathCoverChoices G (clampD G d : ℝ) (lam : ℝ)}
    {pis : List ℕ} {edges : List (ℕ × ℕ × ℕ)} {b0 b1 : ℕ → List ℕ} {r0 r1 : List ℕ} {σ : ℕ → ℕ}
    (hslice : ArenaSlice G (Finset.range G.n) 0 pis edges b0 b1 r0 r1
      (pathCoverAt G (clampD G d : ℝ) (lam : ℝ) chs [] (Finset.range G.n)) σ) :
    let G' : Graph := ⟨pis.length, castEdges edges⟩
    G'.IsNonneg ∧
      IsPathCoverOutput 100 G G' (fun x => pis.getD x 0) (fun x => r1.getD x 0) d lam := by
  intro G'
  have hG'_nn : G'.IsNonneg := by
    intro e he
    simp only [G', castEdges, List.mem_map] at he
    obtain ⟨_, _, rfl⟩ := he
    exact Int.natCast_nonneg _
  let chs' := fun q => (chs q).unclamp hv hnn
  have hP_eq : pathCoverAt G (clampD G d : ℝ) (lam : ℝ) chs [] (Finset.range G.n) =
      pathCoverAt G (d : ℝ) (lam : ℝ) chs' [] (Finset.range G.n) :=
    pathCoverAt_clampD hv hnn chs [] (Finset.range G.n)
  set P := pathCoverAt G (d : ℝ) (lam : ℝ) chs' [] (Finset.range G.n)
  rw [hP_eq] at hslice
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hlam_pos : (0 : ℝ) < (lam : ℝ) := by
    have ⟨h10000, _⟩ := slack_n_of_add_two G.n hlam; linarith
  have hthm := theorem_4_5_at hv hnn hd_nn hlam chs' []
  have hinv := pathCoverAt_invariants hv hnn hd_nn hlam_pos chs' [] (Finset.range G.n)
    (Finset.Subset.refl _)
  let P'' : RepProj := {
    graph := G'
    proj := fun x => pis.getD x 0
    rep := fun v => if v < G.n then some (r1.getD v 0) else none
  }
  have hrel : P.IsRelabeling P'' σ := by
    refine ⟨⟨hslice.1, hslice.2.1, ?_⟩, hslice.2.2.1, ?_⟩
    · simpa [P'', G', castEdges] using hslice.2.2.2.1
    · intro v
      by_cases hv_lt : v < G.n
      · have hsome : (P.rep v).isSome := (hinv.2.2 v).2 (Finset.mem_range.2 hv_lt)
        obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hsome
        have hr := hslice.2.2.2.2.2.2.2 v hv_lt
        rw [hx] at hr
        simpa [P'', hv_lt, hx] using hr
      · have hnone : P.rep v = none := Option.not_isSome_iff_eq_none.1 fun hs =>
          hv_lt (Finset.mem_range.1 ((hinv.2.2 v).1 hs))
        simp [P'', hv_lt, hnone]
  have hG'_val : G'.IsValid := hrel.1.isValid hthm.1
  have hrep_some : ∀ v < G.n, (P.rep v).isSome := fun v hv_lt =>
    (hinv.2.2 v).2 (Finset.mem_range.2 hv_lt)
  have hcov : G.IsRepPathCover G' (fun x => pis.getD x 0) (fun x => r1.getD x 0) (d : ℝ) (lam : ℝ) := by
    have h1 := hrel.isRepPathCover hthm.1 hrep_some hthm.2.1
    have hrf : ∀ v < G.n, P''.repFun v = r1.getD v 0 := fun v hv_lt => by
      simp [RepProj.repFun, P'', hv_lt]
    refine ⟨h1.1, fun v hv_lt => ?_, fun p hp hwt => ?_⟩
    · have := h1.2.1 v hv_lt
      rwa [hrf v hv_lt] at this
    · obtain ⟨p', hp', hmap, hhd⟩ := h1.2.2 p hp hwt
      refine ⟨p', hp', hmap, ?_⟩
      cases p with
      | nil => exact hhd
      | cons v rest =>
        have hv_lt : v < G.n := hp.1.2.1 v (by simp)
        simpa [hrf v hv_lt] using hhd
  have hm_eq : G'.m = P.graph.m := hrel.1.m_eq
  have hdeg_eq : ∑ v ∈ Finset.range G'.n, G.deg (pis.getD v 0) =
      ∑ v ∈ Finset.range P.graph.n, G.deg (P.proj v) :=
    hrel.1.sum_proj_eq hslice.2.2.1 G.deg
  refine ⟨hG'_nn, hG'_val, hcov, ?_, ?_⟩
  · rw [hm_eq]; exact hthm.2.2.1
  · rw [hdeg_eq]; exact hthm.2.2.2.1

/-! ## Degree and ball-size helper bounds -/

/-- Every vertex `v ∈ outBall G A u d i` other than `u` has an incoming edge in `G`, so
`G.deg v ≥ 1`; hence `(outBall G A u d i).card ≤ G.degSum (outBall G A u d i) + 1`. -/
theorem card_outBall_le_degSum_add_one {G : Graph} (_hv : G.IsValid) {A : Finset ℕ} {u : ℕ}
    {d : ℝ} {i : ℕ} :
    (outBall G A u d i).card ≤ G.degSum (outBall G A u d i) + 1 := by
  set B := outBall G A u d i
  have hle : (B.erase u).card ≤ G.degSum B := by
    calc (B.erase u).card
        = ∑ _v ∈ B.erase u, 1 := by simp
      _ ≤ ∑ v ∈ B.erase u, G.deg v := by
          refine Finset.sum_le_sum fun v hv_e => ?_
          have ⟨hne, hvB⟩ := Finset.mem_erase.1 hv_e
          have hdist := (Graph.mem_ballOut_iff.1 hvB).2
          have hreach : (G.induce A).Reaches u v :=
            Graph.dist_lt_top_iff.1 (lt_of_le_of_lt hdist (EReal.coe_lt_top _))
          obtain ⟨p, hp, hhd, hlast⟩ := hreach
          cases p with
          | nil => exact absurd rfl hp.1
          | cons a rest =>
            cases rest with
            | nil =>
              simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hhd hlast
              exact absurd (hlast.symm.trans hhd) hne
            | cons b tail =>
              -- The last edge of `a :: b :: tail` enters `v`.
              have hlen2 : 2 ≤ (a :: b :: tail).length := by simp
              have hlast_eq : (a :: b :: tail)[(a :: b :: tail).length - 1]'(by omega) = v := by
                rw [List.getLast?_eq_getElem?] at hlast
                rw [List.getElem?_eq_getElem (by omega)] at hlast
                exact Option.some.inj hlast
              have hchain := List.isChain_iff_getElem.1 hp.2.2
              have hadj_ind := hchain ((a :: b :: tail).length - 2) (by omega)
              simp only [show (a :: b :: tail).length - 2 + 1 = (a :: b :: tail).length - 1 by omega,
                hlast_eq] at hadj_ind
              have hadjG : G.Adj _ v := (adj_induce.1 hadj_ind).1
              obtain ⟨c, hc⟩ := hadjG
              have hin : 1 ≤ G.inDeg v := by
                unfold Graph.inDeg
                exact List.length_pos_of_mem (List.mem_filter.2 ⟨hc, by simp⟩)
              unfold Graph.deg; omega
      _ ≤ ∑ v ∈ B, G.deg v := Finset.sum_le_sum_of_subset (Finset.erase_subset u B)
  have hcard : B.card ≤ (B.erase u).card + 1 := by
    by_cases hu : u ∈ B
    · rw [Finset.card_erase_of_mem hu]; have := Finset.card_pos.2 ⟨u, hu⟩; omega
    · rw [Finset.erase_eq_of_notMem hu]; omega
  omega

/-- Symmetric bound for `inBall`. -/
theorem card_inBall_le_degSum_add_one {G : Graph} (hv : G.IsValid) {A : Finset ℕ} {u : ℕ}
    {d : ℝ} {i : ℕ} :
    (inBall G A u d i).card ≤ G.degSum (inBall G A u d i) + 1 := by
  rw [← NegSSSP.Dijkstra.outBall_reverse hv]
  have h1 := card_outBall_le_degSum_add_one hv.reverse (A := A) (u := u) (d := d) (i := i)
  have hdeg_rev : ∀ S : Finset ℕ, G.reverse.degSum S = G.degSum S := fun S => by
    unfold Graph.degSum Graph.deg
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [outDeg_reverse, inDeg_reverse]; omega
  rwa [hdeg_rev] at h1

theorem revDegPrefix_le_degSum {G : Graph} {prevs : List ℕ} {B : Finset ℕ}
    (hnd : prevs.Nodup) (hsub : prevs.toFinset ⊆ B) :
    revDegPrefix G.reverse prevs prevs.length ≤ G.degSum B := by
  unfold revDegPrefix Graph.degSum
  rw [List.take_length, ← List.sum_toFinset _ hnd]
  calc ∑ v ∈ prevs.toFinset, G.reverse.outDeg v
      = ∑ v ∈ prevs.toFinset, G.inDeg v := Finset.sum_congr rfl fun v _ => outDeg_reverse G v
    _ ≤ ∑ v ∈ prevs.toFinset, G.deg v := Finset.sum_le_sum fun v _ => by unfold Graph.deg; omega
    _ ≤ ∑ v ∈ B, G.deg v := Finset.sum_le_sum_of_subset hsub

theorem midDegPrefix_le_degSum {G : Graph} {midVerts : List ℕ} {B : Finset ℕ}
    (hnd : midVerts.Nodup) (hsub : midVerts.toFinset ⊆ B) :
    midDegPrefix G midVerts midVerts.length ≤ G.degSum B := by
  unfold midDegPrefix Graph.degSum
  rw [List.take_length, ← List.sum_toFinset _ hnd]
  calc ∑ v ∈ midVerts.toFinset, G.outDeg v
      ≤ ∑ v ∈ midVerts.toFinset, G.deg v := Finset.sum_le_sum fun v _ => by unfold Graph.deg; omega
    _ ≤ ∑ v ∈ B, G.deg v := Finset.sum_le_sum_of_subset hsub

theorem rangeOutDegSum_le_sum_deg {G : Graph} {pis : List ℕ} {nLo : ℕ} {P : RepProj} {σ : ℕ → ℕ}
    (hσ : IsVertexBij P.graph.n σ)
    (hpis : ∀ x < P.graph.n, pis.getD (nLo + σ x) 0 = P.proj x) :
    rangeOutDegSum G pis nLo P.graph.n ≤ ∑ x ∈ Finset.range P.graph.n, G.deg (P.proj x) := by
  unfold rangeOutDegSum
  have hsum : ∀ m (f : ℕ → ℕ), ((List.range m).map f).sum = ∑ k ∈ Finset.range m, f k := by
    intro m f
    induction m with
    | zero => simp
    | succ m ih => rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton, Finset.sum_range_succ, ih]
  rw [hsum, hσ.sum_range (fun k => G.outDeg (pis.getD (nLo + k) 0))]
  refine Finset.sum_le_sum fun x hx => ?_
  rw [hpis x (Finset.mem_range.1 hx)]
  unfold Graph.deg; omega

end

end NegSSSP.PathCover

