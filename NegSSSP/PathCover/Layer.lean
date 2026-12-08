module

public import NegSSSP.PathCover.Compact

/-!
# Layered projections (Definition 4.7)

This file defines the layered projection `Layer((G_1, …, G_z) → G)` of Definition 4.7
(Section 4.2 of arXiv:2511.08551v1) and proves its basic properties.

> **Definition 4.7 (Layered Projection).** Let `G_i` be projections onto `G` with representatives
> for `i = 1, …, z`. A layered projection `G' = Layer((G_1, …, G_z) → G)` induced from
> `(G_1, …, G_z)` onto `G` with representatives is constructed as follows. First, initialize `G'`
> as a disjoint union of `G_1, …, G_z` with the same projection map on vertices. For every
> `v ∈ V(G)`, suppose `v` is present in `G_i` where `i` is the smallest such index, select the
> representative `rep_{G'}(v)` to be `rep_{G_i}(v)`. Then, for every two vertices `u' ∈ V(G_i)` and
> `v' ∈ V(G_j)`, if `i < j`, `(π_{G_i}(u'), π_{G_j}(v')) ∈ E` and `v'` is a representative in `G'`,
> we add the edge `(u', v')` to `G'` with weight `w(π_{G_i}(u'), π_{G_j}(v'))`.

Departure from the paper: `RepProj.rep` is a partial function `ℕ → Option ℕ`, and `layeredRep`
selects the representative from the first layer `G_i` in which `v` has a representative. When every
`G_i` satisfies `RepProj.HasFullReps`, this coincides with Definition 4.7 word for word. Allowing a
subset of present vertices to be representatives is used for `H^mid` in Case 2 of `PathCover`
(see `corrections/paper.md`, entry 3).

Main results:
* `layeredProj_valid`: `Layer((G_1, …, G_z) → G)` is a valid projection onto `G` with
  representatives whenever each `G_i` is.
* `layeredProj_adj_layer_le`, `layeredProj_reaches_layer_le`: edges go only from layer `i` to
  layer `j ≥ i`, so every SCC lies within a single layer.
* `layeredProj_isClustered`: `Layer` preserves `D`-clustering.
* `layeredProj_lift_path`, `layeredProj_inter_adj`, `layeredProj_join_lifts`: lifting paths
  inside a layer and concatenating lifted paths across inter-layer edges to representatives.
-/

namespace NegSSSP.PathCover

open NegSSSP.Graph

/-! ## Definition 4.7: Layered projections -/

@[expose] public section

/-- The vertex offset of layer `i` in `layeredProj G Ps`: the sum of `P.graph.n` for the first `i`
layers. -/
def layerOffset (Ps : List RepProj) (i : ℕ) : ℕ :=
  ((Ps.take i).map (·.graph.n)).sum

/-- Total number of vertices in `layeredProj G Ps`. -/
def layeredN (Ps : List RepProj) : ℕ :=
  (Ps.map (·.graph.n)).sum

/-- Projection map of `layeredProj G Ps`: vertex `layerOffset Ps i + x` maps to `Ps[i].proj x`. -/
def layeredProjMap : List RepProj → ℕ → ℕ
  | [], _ => 0
  | P :: rest, x =>
    if x < P.graph.n then P.proj x
    else layeredProjMap rest (x - P.graph.n)

/-- Representative map of `layeredProj G Ps`: takes the representative of `v` from the first layer
in `Ps` that assigns one, shifted by that layer's offset. -/
def layeredRep : List RepProj → ℕ → Option ℕ
  | [], _ => none
  | P :: rest, v =>
    match P.rep v with
    | some x => some x
    | none => (layeredRep rest v).map (· + P.graph.n)

/-- The index of the layer containing vertex `x` in `layeredProj G Ps`. -/
def layerOf : List RepProj → ℕ → ℕ
  | [], _ => 0
  | P :: rest, x =>
    if x < P.graph.n then 0
    else 1 + layerOf rest (x - P.graph.n)

/-- The intra-layer edges of `layeredProj G Ps`: the edges of each layer `Ps[i]`, shifted by
`layerOffset Ps i`. -/
def layeredIntraEdges (Ps : List RepProj) : List (ℕ × ℕ × ℤ) :=
  (List.range Ps.length).flatMap fun i =>
    match Ps[i]? with
    | none => []
    | some P =>
      let off := layerOffset Ps i
      P.graph.edges.map fun e => (off + e.1, off + e.2.1, e.2.2)

/-- The inter-layer edges of `layeredProj G Ps`: for each layer `i`, each vertex `u'` of `Ps[i]`,
and each edge `(Ps[i].proj u', b, c)` of `G` whose representative `y = layeredRep Ps b` lies in a
strictly later layer (`layerOffset Ps i + Ps[i].graph.n ≤ y`), the edge `(off + u', y, c)`. -/
def layeredInterEdges (G : Graph) (Ps : List RepProj) : List (ℕ × ℕ × ℤ) :=
  let rep := layeredRep Ps
  (List.range Ps.length).flatMap fun i =>
    match Ps[i]? with
    | none => []
    | some P =>
      let off := layerOffset Ps i
      let nextOff := off + P.graph.n
      (List.range P.graph.n).flatMap fun u' =>
        let u := P.proj u'
        G.edges.filterMap fun e =>
          if e.1 = u then
            match rep e.2.1 with
            | some y => if nextOff ≤ y then some (off + u', y, e.2.2) else none
            | none => none
          else none

/-- **Definition 4.7** (Layered Projection, Section 4.2). `layeredProj G Ps` builds
`Layer((G_1, …, G_z) → G)`: the disjoint union of `Ps` with renumbered vertices, representatives
taken from the first layer in which a vertex has a representative, and inter-layer edges from
earlier layers to representatives in strictly later layers. -/
def layeredProj (G : Graph) (Ps : List RepProj) : RepProj where
  graph := ⟨layeredN Ps, layeredIntraEdges Ps ++ layeredInterEdges G Ps⟩
  proj := layeredProjMap Ps
  rep := layeredRep Ps

end

/-! ## Offsets, layers and representatives -/

public section

/-- `layerOffset Ps 0 = 0`. -/
@[simp]
theorem layerOffset_zero (Ps : List RepProj) : layerOffset Ps 0 = 0 := by
  simp [layerOffset]

/-- `layerOffset (P :: rest) (i + 1) = P.graph.n + layerOffset rest i`. -/
theorem layerOffset_cons_succ (P : RepProj) (rest : List RepProj) (i : ℕ) :
    layerOffset (P :: rest) (i + 1) = P.graph.n + layerOffset rest i := by
  simp [layerOffset]

/-- `layerOffset Ps (i + 1) = layerOffset Ps i + Ps[i].graph.n` for `i < Ps.length`. -/
theorem layerOffset_succ {Ps : List RepProj} {i : ℕ} (hi : i < Ps.length) :
    layerOffset Ps (i + 1) = layerOffset Ps i + Ps[i].graph.n := by
  induction Ps generalizing i with
  | nil => simp at hi
  | cons P rest ih =>
    cases i with
    | zero => simp [layerOffset]
    | succ i =>
      simp only [layerOffset_cons_succ]
      have hi' : i < rest.length := by simpa using hi
      rw [ih hi']
      simp only [List.getElem_cons_succ]
      omega

/-- `layerOffset Ps i` is monotone in `i`. -/
theorem layerOffset_mono {Ps : List RepProj} {i j : ℕ} (hij : i ≤ j) :
    layerOffset Ps i ≤ layerOffset Ps j := by
  induction Ps generalizing i j with
  | nil => simp [layerOffset]
  | cons P rest ih =>
    cases i with
    | zero => simp [layerOffset]
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        simp only [layerOffset_cons_succ]
        exact Nat.add_le_add_left (ih (by omega)) _

/-- For `i < j`, `layerOffset Ps i + Ps[i].graph.n ≤ layerOffset Ps j`. -/
theorem layerOffset_add_le_of_lt {Ps : List RepProj} {i j : ℕ} (hi : i < Ps.length) (hij : i < j) :
    layerOffset Ps i + Ps[i].graph.n ≤ layerOffset Ps j := by
  rw [← layerOffset_succ hi]
  exact layerOffset_mono (by omega)

/-- For `i < Ps.length`, `layerOffset Ps i + Ps[i].graph.n ≤ layeredN Ps`. -/
theorem layerOffset_add_le_layeredN {Ps : List RepProj} {i : ℕ} (hi : i < Ps.length) :
    layerOffset Ps i + Ps[i].graph.n ≤ layeredN Ps := by
  have h1 : layerOffset Ps (i + 1) ≤ layerOffset Ps Ps.length := layerOffset_mono (by omega)
  rw [layerOffset_succ hi] at h1
  have h2 : layerOffset Ps Ps.length = layeredN Ps := by
    simp [layerOffset, layeredN]
  omega

/-- For `i < Ps.length` and `x < Ps[i].graph.n`, `layerOffset Ps i + x < layeredN Ps`. -/
theorem layerOffset_add_lt_layeredN {Ps : List RepProj} {i x : ℕ} (hi : i < Ps.length)
    (hx : x < Ps[i].graph.n) : layerOffset Ps i + x < layeredN Ps :=
  lt_of_lt_of_le (Nat.add_lt_add_left hx _) (layerOffset_add_le_layeredN hi)

/-- `layerOf Ps (layerOffset Ps i + x) = i` for `i < Ps.length` and `x < Ps[i].graph.n`. -/
theorem layerOf_offset {Ps : List RepProj} {i x : ℕ} (hi : i < Ps.length)
    (hx : x < Ps[i].graph.n) : layerOf Ps (layerOffset Ps i + x) = i := by
  induction Ps generalizing i with
  | nil => simp at hi
  | cons P rest ih =>
    cases i with
    | zero =>
      simp only [layerOffset_zero, zero_add, layerOf]
      simp only [List.getElem_cons_zero] at hx
      simp [hx]
    | succ i =>
      simp only [layerOffset_cons_succ, layerOf]
      have hnot : ¬ (P.graph.n + layerOffset rest i + x < P.graph.n) := by omega
      simp only [hnot, ↓reduceIte]
      have hsub : P.graph.n + layerOffset rest i + x - P.graph.n = layerOffset rest i + x := by omega
      rw [hsub, ih (by simpa using hi) (by simpa using hx)]
      omega

/-- `layeredProjMap Ps (layerOffset Ps i + x) = Ps[i].proj x`. -/
theorem layeredProjMap_offset {Ps : List RepProj} {i x : ℕ} (hi : i < Ps.length)
    (hx : x < Ps[i].graph.n) : layeredProjMap Ps (layerOffset Ps i + x) = Ps[i].proj x := by
  induction Ps generalizing i with
  | nil => simp at hi
  | cons P rest ih =>
    cases i with
    | zero =>
      simp only [layerOffset_zero, zero_add, layeredProjMap]
      simp only [List.getElem_cons_zero] at hx
      simp [hx]
    | succ i =>
      simp only [layerOffset_cons_succ, layeredProjMap]
      have hnot : ¬ (P.graph.n + layerOffset rest i + x < P.graph.n) := by omega
      simp only [hnot, ↓reduceIte]
      have hsub : P.graph.n + layerOffset rest i + x - P.graph.n = layerOffset rest i + x := by omega
      rw [hsub, ih (by simpa using hi) (by simpa using hx)]
      simp

/-- Every vertex `y < layeredN Ps` decomposes into a layer index `i < Ps.length` and a local
vertex `x < Ps[i].graph.n` with `y = layerOffset Ps i + x`. -/
theorem exists_layer_of_lt {Ps : List RepProj} {y : ℕ} (hy : y < layeredN Ps) :
    ∃ (i : ℕ) (hi : i < Ps.length) (x : ℕ), x < Ps[i].graph.n ∧ y = layerOffset Ps i + x := by
  induction Ps generalizing y with
  | nil => simp [layeredN] at hy
  | cons P rest ih =>
    simp only [layeredN, List.map_cons, List.sum_cons] at hy
    by_cases hlt : y < P.graph.n
    · exact ⟨0, by simp, y, hlt, by simp⟩
    · obtain ⟨i, hi, x, hx, heq⟩ := ih (y := y - P.graph.n) (by unfold layeredN; omega)
      refine ⟨i + 1, by simpa using hi, x, by simpa using hx, ?_⟩
      rw [layerOffset_cons_succ]
      omega

/-- Uniqueness of the `(i, x)` decomposition. -/
theorem offset_add_inj {Ps : List RepProj} {i j x y : ℕ}
    (hi : i < Ps.length) (hj : j < Ps.length) (hx : x < Ps[i].graph.n) (hy : y < Ps[j].graph.n)
    (heq : layerOffset Ps i + x = layerOffset Ps j + y) : i = j ∧ x = y := by
  have hlay : i = j := by
    rw [← layerOf_offset hi hx, ← layerOf_offset hj hy, heq]
  subst hlay
  exact ⟨rfl, by omega⟩

/-- Exact characterization of `layeredRep Ps v = some y`: `i` is the smallest layer index in which
`v` has a representative `x`, and `y = layerOffset Ps i + x`. -/
theorem layeredRep_eq_some_iff {Ps : List RepProj} {v y : ℕ} :
    layeredRep Ps v = some y ↔
      ∃ (i : ℕ) (hi : i < Ps.length) (x : ℕ),
        Ps[i].rep v = some x ∧ (∀ (k : ℕ) (hk : k < i), Ps[k].rep v = none) ∧
          y = layerOffset Ps i + x := by
  induction Ps generalizing y with
  | nil => simp [layeredRep]
  | cons P rest ih =>
    simp only [layeredRep]
    cases hP : P.rep v with
    | some x =>
      simp only [Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨0, by simp, x, by simpa using hP, fun k hk => by omega, by simp⟩
      · rintro ⟨i, hi, x', hx', hnone, rfl⟩
        cases i with
        | zero =>
          simp only [List.getElem_cons_zero] at hx'
          rw [hP] at hx'
          cases hx'
          simp
        | succ i =>
          have h0 := hnone 0 (Nat.zero_lt_succ i)
          simp only [List.getElem_cons_zero] at h0
          rw [hP] at h0
          cases h0
    | none =>
      simp only [Option.map_eq_some_iff]
      constructor
      · rintro ⟨y', hy', rfl⟩
        obtain ⟨i, hi, x, hx, hnone, rfl⟩ := ih.1 hy'
        refine ⟨i + 1, by simpa using hi, x, by simpa using hx, ?_, ?_⟩
        · intro k hk
          cases k with
          | zero => simpa using hP
          | succ k => exact hnone k (by omega)
        · rw [layerOffset_cons_succ]; omega
      · rintro ⟨i, hi, x, hx, hnone, rfl⟩
        cases i with
        | zero =>
          simp only [List.getElem_cons_zero] at hx
          rw [hP] at hx
          cases hx
        | succ i =>
          refine ⟨layerOffset rest i + x, ih.2 ⟨i, by simpa using hi, x, by simpa using hx,
            fun k hk => hnone (k + 1) (by omega), rfl⟩, ?_⟩
          rw [layerOffset_cons_succ]; omega

/-- `layeredRep Ps v = none` if and only if no layer in `Ps` assigns a representative to `v`. -/
theorem layeredRep_eq_none_iff {Ps : List RepProj} {v : ℕ} :
    layeredRep Ps v = none ↔ ∀ P ∈ Ps, P.rep v = none := by
  induction Ps with
  | nil => simp [layeredRep]
  | cons P rest ih =>
    simp only [layeredRep, List.mem_cons, forall_eq_or_imp]
    cases hP : P.rep v with
    | some x => simp
    | none => simp [ih]

/-! ## Edge characterization, validity and projection -/

/-- Characterization of intra-layer edges in `layeredProj G Ps`. -/
theorem mem_layeredIntraEdges_iff {Ps : List RepProj} {a b : ℕ} {c : ℤ} :
    (a, b, c) ∈ layeredIntraEdges Ps ↔
      ∃ (i : ℕ) (hi : i < Ps.length) (u' v' : ℕ),
        (u', v', c) ∈ Ps[i].graph.edges ∧ a = layerOffset Ps i + u' ∧ b = layerOffset Ps i + v' := by
  simp only [layeredIntraEdges, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨i, hi, hmem⟩
    rw [List.getElem?_eq_getElem hi] at hmem
    simp only [List.mem_map] at hmem
    obtain ⟨⟨u', v', c'⟩, he, heq⟩ := hmem
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl, rfl⟩
    exact ⟨i, hi, u', v', he, rfl, rfl⟩
  · rintro ⟨i, hi, u', v', he, rfl, rfl⟩
    refine ⟨i, hi, ?_⟩
    rw [List.getElem?_eq_getElem hi]
    simp only [List.mem_map]
    exact ⟨(u', v', c), he, rfl⟩

/-- Characterization of inter-layer edges in `layeredProj G Ps`. -/
theorem mem_layeredInterEdges_iff {G : Graph} {Ps : List RepProj} {a b : ℕ} {c : ℤ} :
    (a, b, c) ∈ layeredInterEdges G Ps ↔
      ∃ (i : ℕ) (hi : i < Ps.length) (u' : ℕ) (v : ℕ),
        u' < Ps[i].graph.n ∧ (Ps[i].proj u', v, c) ∈ G.edges ∧
          layeredRep Ps v = some b ∧ layerOffset Ps i + Ps[i].graph.n ≤ b ∧
          a = layerOffset Ps i + u' := by
  simp only [layeredInterEdges, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨i, hi, hmem⟩
    rw [List.getElem?_eq_getElem hi] at hmem
    simp only [List.mem_flatMap, List.mem_range, List.mem_filterMap] at hmem
    obtain ⟨u', hu', e, he, hite⟩ := hmem
    split_ifs at hite with h1
    cases hrep : layeredRep Ps e.2.1 with
    | none => rw [hrep] at hite; cases hite
    | some y =>
      rw [hrep] at hite
      dsimp only at hite
      split_ifs at hite with hle
      simp only [Option.some.injEq, Prod.mk.injEq] at hite
      rcases hite with ⟨rfl, rfl, rfl⟩
      refine ⟨i, hi, u', e.2.1, hu', ?_, hrep, hle, rfl⟩
      rcases e with ⟨e1, e2, e3⟩
      simp only at h1 ⊢
      subst h1
      exact he
  · rintro ⟨i, hi, u', v, hu', he, hrep, hle, rfl⟩
    refine ⟨i, hi, ?_⟩
    rw [List.getElem?_eq_getElem hi]
    simp only [List.mem_flatMap, List.mem_range, List.mem_filterMap]
    refine ⟨u', hu', (Ps[i].proj u', v, c), he, ?_⟩
    simp only [↓reduceIte, hrep, hle]

/-- Every vertex of `layeredProj G Ps` maps into `A` if every layer does. -/
theorem layeredProj_projIn {G : Graph} {Ps : List RepProj} {A : Finset ℕ}
    (hA : ∀ P ∈ Ps, P.ProjIn A) : (layeredProj G Ps).ProjIn A := by
  intro x hx
  obtain ⟨i, hi, x', hx', rfl⟩ := exists_layer_of_lt hx
  simp only [layeredProj]
  rw [layeredProjMap_offset hi hx']
  exact hA Ps[i] (List.getElem_mem hi) x' hx'

/-- If `P` is valid for every `P ∈ Ps`, then `layeredRep Ps v = some y` implies `y < layeredN Ps`
and `layeredProjMap Ps y = v`. -/
theorem layeredRep_valid {G : Graph} {Ps : List RepProj} (hPs : ∀ P ∈ Ps, P.IsValid G)
    {v y : ℕ} (hrep : layeredRep Ps v = some y) :
    y < layeredN Ps ∧ layeredProjMap Ps y = v := by
  obtain ⟨i, hi, x, hx, -, rfl⟩ := layeredRep_eq_some_iff.1 hrep
  have hvalid := (hPs Ps[i] (List.getElem_mem hi)).2.2 v x hx
  exact ⟨layerOffset_add_lt_layeredN hi hvalid.1,
    by rw [layeredProjMap_offset hi hvalid.1, hvalid.2]⟩

/-- **Definition 4.7 (validity and projection).** If `G` is valid and each `P ∈ Ps` is a valid
projection onto `G` with representatives, then `layeredProj G Ps` is a valid projection onto `G`
with representatives. -/
theorem layeredProj_valid {G : Graph} (hG : G.IsValid) {Ps : List RepProj}
    (hPs : ∀ P ∈ Ps, P.IsValid G) : (layeredProj G Ps).IsValid G := by
  have hrep_v : ∀ v y, layeredRep Ps v = some y → y < layeredN Ps ∧ layeredProjMap Ps y = v :=
    fun _ _ h => layeredRep_valid hPs h
  have hgv : (layeredProj G Ps).graph.IsValid := by
    refine ⟨?_, ?_⟩
    · intro e he
      rcases e with ⟨a, b, c⟩
      simp only [layeredProj, List.mem_append] at he
      rcases he with he | he
      · obtain ⟨i, hi, u', v', he', rfl, rfl⟩ := mem_layeredIntraEdges_iff.1 he
        have hPi := (hPs Ps[i] (List.getElem_mem hi)).1
        exact ⟨layerOffset_add_lt_layeredN hi (hPi.fst_lt he'),
          layerOffset_add_lt_layeredN hi (hPi.snd_lt he')⟩
      · obtain ⟨i, hi, u', v, hu', -, hrep, -, rfl⟩ := mem_layeredInterEdges_iff.1 he
        exact ⟨layerOffset_add_lt_layeredN hi hu', (hrep_v v b hrep).1⟩
    · simp only [layeredProj, List.map_append, List.nodup_append]
      refine ⟨?_, ?_, ?_⟩
      · simp only [layeredIntraEdges, List.map_flatMap, List.nodup_flatMap]
        refine ⟨?_, ?_⟩
        · intro i hi
          rw [List.mem_range] at hi
          rw [List.getElem?_eq_getElem hi, List.map_map]
          have hPi := (hPs Ps[i] (List.getElem_mem hi)).1
          have heq : ((fun e : ℕ × ℕ × ℤ => (e.1, e.2.1)) ∘
              fun e : ℕ × ℕ × ℤ => (layerOffset Ps i + e.1, layerOffset Ps i + e.2.1, e.2.2)) =
              (fun p : ℕ × ℕ => (layerOffset Ps i + p.1, layerOffset Ps i + p.2)) ∘
              fun e : ℕ × ℕ × ℤ => (e.1, e.2.1) := rfl
          rw [heq, ← List.map_map]
          exact hPi.2.map fun p q hpq =>
            Prod.ext (by have := (Prod.mk.inj hpq).1; omega)
              (by have := (Prod.mk.inj hpq).2; omega)
        · refine List.nodup_range.imp_of_mem fun {i j} hi hj hij => ?_
          rw [List.mem_range] at hi hj
          simp only [Function.onFun]
          rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj]
          simp only [List.disjoint_iff_ne, List.mem_map]
          rintro _ ⟨_, ⟨e₁, he₁, rfl⟩, rfl⟩ _ ⟨_, ⟨e₂, he₂, rfl⟩, rfl⟩
          intro heq
          have hPi := (hPs Ps[i] (List.getElem_mem hi)).1
          have hPj := (hPs Ps[j] (List.getElem_mem hj)).1
          exact hij (offset_add_inj hi hj (hPi.fst_lt he₁) (hPj.fst_lt he₂) (Prod.mk.inj heq).1).1
      · simp only [layeredInterEdges, List.map_flatMap, List.nodup_flatMap]
        refine ⟨?_, ?_⟩
        · intro i hi
          rw [List.mem_range] at hi
          rw [List.getElem?_eq_getElem hi, List.map_flatMap, List.nodup_flatMap]
          refine ⟨?_, ?_⟩
          · intro u' _
            refine nodup_map_filterMap hG.2 ?_
            intro e₁ _ e₂ _ x y hfa hfb hxy
            split_ifs at hfa with h1
            split_ifs at hfb with h2
            cases hr₁ : layeredRep Ps e₁.2.1 with
            | none => rw [hr₁] at hfa; cases hfa
            | some y₁ =>
              rw [hr₁] at hfa
              cases hr₂ : layeredRep Ps e₂.2.1 with
              | none => rw [hr₂] at hfb; cases hfb
              | some y₂ =>
                rw [hr₂] at hfb
                dsimp only at hfa hfb
                split_ifs at hfa; split_ifs at hfb
                simp only [Option.some.injEq] at hfa hfb
                subst hfa; subst hfb
                have hy : y₁ = y₂ := (Prod.mk.inj hxy).2
                have hv : e₁.2.1 = e₂.2.1 := by
                  rw [← (hrep_v e₁.2.1 y₁ hr₁).2, ← (hrep_v e₂.2.1 y₂ hr₂).2, hy]
                exact Prod.ext (h1.trans h2.symm) hv
          · refine List.nodup_range.imp_of_mem fun {u₁ u₂} _ _ hu => ?_
            simp only [Function.onFun, List.disjoint_iff_ne, List.mem_map, List.mem_filterMap]
            rintro _ ⟨_, ⟨e₁, _, h₁⟩, rfl⟩ _ ⟨_, ⟨e₂, _, h₂⟩, rfl⟩
            split_ifs at h₁; split_ifs at h₂
            cases hr₁ : layeredRep Ps e₁.2.1 with
            | none => rw [hr₁] at h₁; cases h₁
            | some y₁ =>
              rw [hr₁] at h₁
              cases hr₂ : layeredRep Ps e₂.2.1 with
              | none => rw [hr₂] at h₂; cases h₂
              | some y₂ =>
                rw [hr₂] at h₂
                dsimp only at h₁ h₂
                split_ifs at h₁; split_ifs at h₂
                simp only [Option.some.injEq] at h₁ h₂
                subst h₁; subst h₂
                intro heq
                have := (Prod.mk.inj heq).1
                exact hu (by omega)
        · refine List.nodup_range.imp_of_mem fun {i j} hi hj hij => ?_
          rw [List.mem_range] at hi hj
          simp only [Function.onFun]
          rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj]
          simp only [List.disjoint_iff_ne, List.mem_map, List.mem_flatMap, List.mem_range,
            List.mem_filterMap]
          rintro _ ⟨_, ⟨u₁, hu₁, e₁, _, h₁⟩, rfl⟩ _ ⟨_, ⟨u₂, hu₂, e₂, _, h₂⟩, rfl⟩
          split_ifs at h₁; split_ifs at h₂
          cases hr₁ : layeredRep Ps e₁.2.1 with
          | none => rw [hr₁] at h₁; cases h₁
          | some y₁ =>
            rw [hr₁] at h₁
            cases hr₂ : layeredRep Ps e₂.2.1 with
            | none => rw [hr₂] at h₂; cases h₂
            | some y₂ =>
              rw [hr₂] at h₂
              dsimp only at h₁ h₂
              split_ifs at h₁; split_ifs at h₂
              simp only [Option.some.injEq] at h₁ h₂
              subst h₁; subst h₂
              intro heq
              exact hij (offset_add_inj hi hj hu₁ hu₂ (Prod.mk.inj heq).1).1
      · intro p₁ hp_intra p₂ hp_inter heq
        simp only [List.mem_map] at hp_intra hp_inter
        obtain ⟨⟨a, b, c₁⟩, he₁, rfl⟩ := hp_intra
        obtain ⟨⟨a', b', c₂⟩, he₂, rfl⟩ := hp_inter
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        obtain ⟨i, hi, u₁, v₁, he₁', rfl, rfl⟩ := mem_layeredIntraEdges_iff.1 he₁
        obtain ⟨j, hj, u₂, v₂, hu₂, -, -, hle, ha⟩ := mem_layeredInterEdges_iff.1 he₂
        have hPi := (hPs Ps[i] (List.getElem_mem hi)).1
        have hij := (offset_add_inj hi hj (hPi.fst_lt he₁') hu₂ ha).1
        subst hij
        have hv₁ : v₁ < Ps[i].graph.n := hPi.snd_lt he₁'
        omega
  refine ⟨hgv, ⟨?_, ?_⟩, hrep_v⟩
  · intro x hx
    obtain ⟨i, hi, x', hx', rfl⟩ := exists_layer_of_lt hx
    simp only [layeredProj]
    rw [layeredProjMap_offset hi hx']
    exact (hPs Ps[i] (List.getElem_mem hi)).2.1.1 x' hx'
  · intro e he
    rcases e with ⟨a, b, c⟩
    simp only [layeredProj, List.mem_append] at he
    rcases he with he | he
    · obtain ⟨i, hi, u', v', he', rfl, rfl⟩ := mem_layeredIntraEdges_iff.1 he
      have hPi := hPs Ps[i] (List.getElem_mem hi)
      simp only [layeredProj]
      rw [layeredProjMap_offset hi (hPi.1.fst_lt he'),
        layeredProjMap_offset hi (hPi.1.snd_lt he')]
      exact hPi.2.1.2 (u', v', c) he'
    · obtain ⟨i, hi, u', v, hu', he', hrep, -, rfl⟩ := mem_layeredInterEdges_iff.1 he
      simp only [layeredProj]
      rw [layeredProjMap_offset hi hu', (hrep_v v b hrep).2]
      exact ⟨⟨c, he'⟩, (hG.wt_eq_of_mem he').symm⟩

/-! ## Layer monotonicity, SCCs and clustering -/

/-- Every edge of `layeredProj G Ps` goes from layer `i` to layer `j` with `i ≤ j`. -/
theorem layeredProj_adj_layer_le {G : Graph} {Ps : List RepProj}
    (hPs : ∀ P ∈ Ps, P.IsValid G) {x y : ℕ} (hadj : (layeredProj G Ps).graph.Adj x y) :
    layerOf Ps x ≤ layerOf Ps y := by
  obtain ⟨c, he⟩ := hadj
  simp only [layeredProj, List.mem_append] at he
  rcases he with he | he
  · obtain ⟨i, hi, u', v', he', rfl, rfl⟩ := mem_layeredIntraEdges_iff.1 he
    have hPi := (hPs Ps[i] (List.getElem_mem hi)).1
    rw [layerOf_offset hi (hPi.fst_lt he'), layerOf_offset hi (hPi.snd_lt he')]
  · obtain ⟨i, hi, u', v, hu', -, hrep, hle, rfl⟩ := mem_layeredInterEdges_iff.1 he
    obtain ⟨j, hj, v', hv', -, rfl⟩ := layeredRep_eq_some_iff.1 hrep
    have hPj := (hPs Ps[j] (List.getElem_mem hj)).2.2 v v' hv'
    rw [layerOf_offset hi hu', layerOf_offset hj hPj.1]
    by_contra hlt
    have hji : j < i := by omega
    have hbd := layerOffset_add_le_of_lt hj hji
    omega

/-- If `x` reaches `y` in `layeredProj G Ps`, then `layerOf Ps x ≤ layerOf Ps y`. -/
theorem layeredProj_reaches_layer_le {G : Graph} {Ps : List RepProj}
    (hPs : ∀ P ∈ Ps, P.IsValid G) {x y : ℕ} (hr : (layeredProj G Ps).graph.Reaches x y) :
    layerOf Ps x ≤ layerOf Ps y := by
  obtain ⟨p, hp, hhead, hlast⟩ := hr
  induction p generalizing x with
  | nil => exact absurd rfl hp.1
  | cons a rest ih =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast; exact le_rfl
    | cons b rest =>
      have ⟨_, hadj, hrest⟩ := isPath_cons_cons.1 hp
      have h1 := layeredProj_adj_layer_le hPs hadj
      have h2 := ih hrest rfl (by simpa using hlast)
      exact le_trans h1 h2

/-- An edge of `layeredProj G Ps` between two vertices in the same layer `i` comes from an edge of
`Ps[i]`. -/
theorem layeredProj_adj_same_layer {G : Graph} {Ps : List RepProj}
    (hPs : ∀ P ∈ Ps, P.IsValid G) {i : ℕ} (hi : i < Ps.length) {u' v' : ℕ}
    (hu' : u' < Ps[i].graph.n) (hv' : v' < Ps[i].graph.n)
    (hadj : (layeredProj G Ps).graph.Adj (layerOffset Ps i + u') (layerOffset Ps i + v')) :
    Ps[i].graph.Adj u' v' := by
  obtain ⟨c, he⟩ := hadj
  simp only [layeredProj, List.mem_append] at he
  rcases he with he | he
  · obtain ⟨j, hj, a', b', he', ha, hb⟩ := mem_layeredIntraEdges_iff.1 he
    have hPj := (hPs Ps[j] (List.getElem_mem hj)).1
    have ⟨hij, hua⟩ := offset_add_inj hi hj hu' (hPj.fst_lt he') ha
    subst hij
    have hvb : v' = b' := by omega
    subst hua; subst hvb
    exact ⟨c, he'⟩
  · obtain ⟨j, hj, a', -, ha', -, -, hle, ha⟩ := mem_layeredInterEdges_iff.1 he
    have hij := (offset_add_inj hi hj hu' ha' ha).1
    subst hij
    omega

private theorem layeredProj_weight_lift {G : Graph} (hG : G.IsValid) {Ps : List RepProj}
    (hPs : ∀ P ∈ Ps, P.IsValid G) {i : ℕ} (hi : i < Ps.length) (p' : List ℕ)
    (hp' : Ps[i].graph.IsPath p') :
    (layeredProj G Ps).graph.weight (p'.map (layerOffset Ps i + ·)) = Ps[i].graph.weight p' := by
  have hLv := (layeredProj_valid hG hPs).1
  have hPi := (hPs Ps[i] (List.getElem_mem hi)).1
  induction p' with
  | nil => simp
  | cons a rest ih =>
    cases rest with
    | nil => simp
    | cons b rest =>
      have ⟨_, hadj, hrest⟩ := isPath_cons_cons.1 hp'
      obtain ⟨c, hc⟩ := hadj
      have hcL : (layerOffset Ps i + a, layerOffset Ps i + b, c) ∈ (layeredProj G Ps).graph.edges :=
        List.mem_append_left _ (mem_layeredIntraEdges_iff.2 ⟨i, hi, a, b, hc, rfl, rfl⟩)
      simp only [List.map_cons, weight_cons_cons]
      rw [hLv.wt_eq_of_mem hcL, hPi.wt_eq_of_mem hc]
      exact congrArg (c + ·) (ih hrest)

/-- Lifting a path of layer `Ps[i]` into `layeredProj G Ps`. -/
theorem layeredProj_lift_path {G : Graph} (hG : G.IsValid) {Ps : List RepProj}
    (hPs : ∀ P ∈ Ps, P.IsValid G) {i : ℕ} (hi : i < Ps.length) {p' : List ℕ}
    (hp' : Ps[i].graph.IsPath p') :
    let L := layeredProj G Ps
    let q := p'.map (layerOffset Ps i + ·)
    L.graph.IsPath q ∧ q.map L.proj = p'.map Ps[i].proj ∧ L.graph.weight q = Ps[i].graph.weight p' := by
  intro L q
  have hpath : L.graph.IsPath q := by
    refine ⟨by simp [q, hp'.1], ?_, ?_⟩
    · intro x hx
      simp only [q, List.mem_map] at hx
      obtain ⟨v, hv, rfl⟩ := hx
      exact layerOffset_add_lt_layeredN hi (hp'.lt_n hv)
    · rw [List.isChain_iff_getElem]
      intro k hk
      simp only [q, List.length_map] at hk
      simp only [q, List.getElem_map]
      obtain ⟨c, hc⟩ := hp'.adj_getElem hk
      exact ⟨c, List.mem_append_left _ (mem_layeredIntraEdges_iff.2 ⟨i, hi, _, _, hc, rfl, rfl⟩)⟩
  have hmap : q.map L.proj = p'.map Ps[i].proj := by
    simp only [q, List.map_map]
    refine List.map_congr_left fun v hv => ?_
    exact layeredProjMap_offset hi (hp'.lt_n hv)
  exact ⟨hpath, hmap, layeredProj_weight_lift hG hPs hi p' hp'⟩

private theorem layeredProj_unlift_path {G : Graph} {Ps : List RepProj}
    (hPs : ∀ P ∈ Ps, P.IsValid G) {i : ℕ} (hi : i < Ps.length) {s₀ t₀ : ℕ}
    (hs₀ : s₀ < Ps[i].graph.n) (ht₀ : t₀ < Ps[i].graph.n) {p : List ℕ}
    (hp : (layeredProj G Ps).graph.IsPathFromTo (layerOffset Ps i + s₀) (layerOffset Ps i + t₀) p) :
    Ps[i].graph.IsPathFromTo s₀ t₀ (p.map (· - layerOffset Ps i)) := by
  have hall : ∀ v ∈ p, ∃ v' < Ps[i].graph.n, v = layerOffset Ps i + v' := by
    intro v hv
    obtain ⟨p₁, p₂, heq⟩ := List.append_of_mem hv
    have hp' : (layeredProj G Ps).graph.IsPathFromTo (layerOffset Ps i + s₀)
        (layerOffset Ps i + t₀) (p₁ ++ [v] ++ p₂) := by simpa [heq] using hp
    have ⟨h1, h2⟩ := isPathFromTo_split_at hp'
    have hle1 := layeredProj_reaches_layer_le hPs ⟨p₁ ++ [v], h1⟩
    have hle2 := layeredProj_reaches_layer_le hPs ⟨v :: p₂, h2⟩
    rw [layerOf_offset hi hs₀] at hle1
    rw [layerOf_offset hi ht₀] at hle2
    have hlay : layerOf Ps v = i := by omega
    obtain ⟨j, hj, v', hv', rfl⟩ := exists_layer_of_lt (hp.1.lt_n hv)
    rw [layerOf_offset hj hv'] at hlay
    subst hlay
    exact ⟨v', hv', rfl⟩
  refine ⟨⟨by simp [hp.1.1], ?_, ?_⟩, ?_, ?_⟩
  · intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨v, hv, rfl⟩ := hx
    obtain ⟨v', hv', rfl⟩ := hall v hv
    omega
  · rw [List.isChain_iff_getElem]
    intro k hk
    simp only [List.length_map] at hk
    simp only [List.getElem_map]
    obtain ⟨a', ha', ha⟩ := hall p[k] (List.getElem_mem _)
    obtain ⟨b', hb', hb⟩ := hall p[k + 1] (List.getElem_mem _)
    have hadj := hp.1.adj_getElem hk
    rw [ha, hb] at hadj
    have hsub1 : layerOffset Ps i + a' - layerOffset Ps i = a' := by omega
    have hsub2 : layerOffset Ps i + b' - layerOffset Ps i = b' := by omega
    rw [ha, hb, hsub1, hsub2]
    exact layeredProj_adj_same_layer hPs hi ha' hb' hadj
  · rw [List.head?_map, hp.2.1, Option.map_some]
    congr 1; omega
  · rw [List.getLast?_map, hp.2.2, Option.map_some]
    congr 1; omega

/-- **Definition 4.7 (clustering).** If every layer `P ∈ Ps` is `D`-clustered, then
`layeredProj G Ps` is `D`-clustered (since edges never go from a later layer to an earlier one,
every SCC lies inside a single layer). -/
theorem layeredProj_isClustered {G : Graph} (hG : G.IsValid) {Ps : List RepProj}
    (hPs : ∀ P ∈ Ps, P.IsValid G) {D : ℝ} (hclust : ∀ P ∈ Ps, P.graph.IsClustered D) :
    (layeredProj G Ps).graph.IsClustered D := by
  set L := layeredProj G Ps
  intro u s hs t ht
  have hu_lt : u < layeredN Ps := by
    obtain ⟨p, hp⟩ := hs.1; exact hp.head_lt
  obtain ⟨i, hi, u₀, hu₀, rfl⟩ := exists_layer_of_lt hu_lt
  have hlay_s : layerOf Ps s = i := by
    have h1 := layeredProj_reaches_layer_le hPs hs.1
    have h2 := layeredProj_reaches_layer_le hPs hs.2
    rw [layerOf_offset hi hu₀] at h1 h2; omega
  have hlay_t : layerOf Ps t = i := by
    have h1 := layeredProj_reaches_layer_le hPs ht.1
    have h2 := layeredProj_reaches_layer_le hPs ht.2
    rw [layerOf_offset hi hu₀] at h1 h2; omega
  have hs_lt : s < layeredN Ps := by obtain ⟨p, hp⟩ := hs.1; exact hp.last_lt
  have ht_lt : t < layeredN Ps := by obtain ⟨p, hp⟩ := ht.1; exact hp.last_lt
  obtain ⟨is, his, s₀, hs₀, rfl⟩ := exists_layer_of_lt hs_lt
  obtain ⟨it, hit, t₀, ht₀, rfl⟩ := exists_layer_of_lt ht_lt
  rw [layerOf_offset his hs₀] at hlay_s
  rw [layerOf_offset hit ht₀] at hlay_t
  rcases hlay_s.symm with rfl
  rcases hlay_t.symm with rfl
  have hs_scc : s₀ ∈ Ps[i].graph.scc u₀ := by
    obtain ⟨p₁, hp₁⟩ := hs.1
    obtain ⟨p₂, hp₂⟩ := hs.2
    exact ⟨⟨_, layeredProj_unlift_path hPs hi hu₀ hs₀ hp₁⟩,
      ⟨_, layeredProj_unlift_path hPs hi hs₀ hu₀ hp₂⟩⟩
  have ht_scc : t₀ ∈ Ps[i].graph.scc u₀ := by
    obtain ⟨p₁, hp₁⟩ := ht.1
    obtain ⟨p₂, hp₂⟩ := ht.2
    exact ⟨⟨_, layeredProj_unlift_path hPs hi hu₀ ht₀ hp₁⟩,
      ⟨_, layeredProj_unlift_path hPs hi ht₀ hu₀ hp₂⟩⟩
  have hle : L.graph.distIn (L.graph.scc (layerOffset Ps i + u₀))
      (layerOffset Ps i + s₀) (layerOffset Ps i + t₀) ≤
      Ps[i].graph.distIn (Ps[i].graph.scc u₀) s₀ t₀ := by
    refine le_iInf₂ fun q ⟨hq, hqscc⟩ => ?_
    obtain ⟨hqL, -, hwt⟩ := layeredProj_lift_path hG hPs hi hq.1
    have hqL_ft : L.graph.IsPathFromTo (layerOffset Ps i + s₀) (layerOffset Ps i + t₀)
        (q.map (layerOffset Ps i + ·)) := by
      refine ⟨hqL, ?_, ?_⟩
      · rw [List.head?_map, hq.2.1, Option.map_some]
      · rw [List.getLast?_map, hq.2.2, Option.map_some]
    have hqL_scc : ∀ v ∈ q.map (layerOffset Ps i + ·), v ∈ L.graph.scc (layerOffset Ps i + u₀) := by
      intro v hv
      simp only [List.mem_map] at hv
      obtain ⟨w, hw, rfl⟩ := hv
      obtain ⟨⟨p₁, hp₁⟩, ⟨p₂, hp₂⟩⟩ := hqscc w hw
      obtain ⟨hp₁L, -, -⟩ := layeredProj_lift_path hG hPs hi hp₁.1
      obtain ⟨hp₂L, -, -⟩ := layeredProj_lift_path hG hPs hi hp₂.1
      refine ⟨⟨_, hp₁L, by rw [List.head?_map, hp₁.2.1, Option.map_some],
        by rw [List.getLast?_map, hp₁.2.2, Option.map_some]⟩,
        ⟨_, hp₂L, by rw [List.head?_map, hp₂.2.1, Option.map_some],
        by rw [List.getLast?_map, hp₂.2.2, Option.map_some]⟩⟩
    calc L.graph.distIn (L.graph.scc (layerOffset Ps i + u₀))
          (layerOffset Ps i + s₀) (layerOffset Ps i + t₀)
        ≤ (((L.graph.weight (q.map (layerOffset Ps i + ·)) : ℤ) : ℝ) : EReal) :=
          iInf₂_le _ ⟨hqL_ft, hqL_scc⟩
      _ = (((Ps[i].graph.weight q : ℤ) : ℝ) : EReal) := by rw [hwt]
  exact le_trans hle (hclust Ps[i] (List.getElem_mem hi) u₀ s₀ hs_scc t₀ ht_scc)

/-- **Definition 4.7 (inter-layer edges).** If `i < j`, `u'` is a vertex of `Ps[i]`, `v'` is a
vertex of `Ps[j]`, `(Ps[i].proj u', Ps[j].proj v')` is an edge of `G`, and `layerOffset Ps j + v'`
is the representative of `Ps[j].proj v'` in `layeredProj G Ps`, then there is an edge from
`layerOffset Ps i + u'` to `layerOffset Ps j + v'` in `layeredProj G Ps`. -/
theorem layeredProj_inter_adj {G : Graph} (hG : G.IsValid) {Ps : List RepProj}
    {i j : ℕ} (hi : i < Ps.length) (hj : j < Ps.length) (hij : i < j)
    {u' v' : ℕ} (hu' : u' < Ps[i].graph.n)
    (hadj : G.Adj (Ps[i].proj u') (Ps[j].proj v'))
    (hrep : layeredRep Ps (Ps[j].proj v') = some (layerOffset Ps j + v')) :
    (layeredProj G Ps).graph.Adj (layerOffset Ps i + u') (layerOffset Ps j + v') := by
  have hmem := hG.mem_edges_of_adj hadj
  have hle : layerOffset Ps i + Ps[i].graph.n ≤ layerOffset Ps j + v' :=
    le_trans (layerOffset_add_le_of_lt hi hij) (Nat.le_add_right _ _)
  exact ⟨G.wt (Ps[i].proj u') (Ps[j].proj v'),
    List.mem_append_right _ (mem_layeredInterEdges_iff.2
      ⟨i, hi, u', Ps[j].proj v', hu', hmem, hrep, hle, rfl⟩)⟩

/-- Joining a lifted path in layer `i` and a lifted path in layer `j` (`i < j`) when the second
path starts at the representative in `layeredProj G Ps` of its projected start vertex. -/
theorem layeredProj_join_lifts {G : Graph} (hG : G.IsValid) {Ps : List RepProj}
    (hPs : ∀ P ∈ Ps, P.IsValid G) {i j : ℕ} (hi : i < Ps.length) (hj : j < Ps.length)
    (hij : i < j) {p₁ p₂ p₁' p₂' : List ℕ} {u v : ℕ}
    (hp₁' : Ps[i].graph.IsPath p₁') (hmap₁ : p₁'.map Ps[i].proj = p₁)
    (hp₂' : Ps[j].graph.IsPath p₂') (hmap₂ : p₂'.map Ps[j].proj = p₂)
    (hlast₁ : p₁.getLast? = some u) (hhead₂ : p₂.head? = some v)
    (hadj : G.Adj u v)
    (hstart₂ : p₂'.head?.map (layerOffset Ps j + ·) = layeredRep Ps v) :
    let L := layeredProj G Ps
    let q := p₁'.map (layerOffset Ps i + ·) ++ p₂'.map (layerOffset Ps j + ·)
    L.graph.IsPath q ∧ q.map L.proj = p₁ ++ p₂ ∧
      q.head? = p₁'.head?.map (layerOffset Ps i + ·) := by
  intro L q
  obtain ⟨hq₁, hqm₁, -⟩ := layeredProj_lift_path hG hPs hi hp₁'
  obtain ⟨hq₂, hqm₂, -⟩ := layeredProj_lift_path hG hPs hj hp₂'
  cases hp₁_last : p₁'.getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.1 hp₁_last) hp₁'.1
  | some u' =>
    cases hp₂_head : p₂'.head? with
    | none => exact absurd (List.head?_eq_none_iff.1 hp₂_head) hp₂'.1
    | some v' =>
      have hu' : u' < Ps[i].graph.n := hp₁'.lt_n (List.mem_of_getLast? hp₁_last)
      have hpu : Ps[i].proj u' = u := by
        have := congrArg List.getLast? hmap₁
        rw [List.getLast?_map, hp₁_last, Option.map_some, hlast₁] at this
        exact Option.some.inj this
      have hpv : Ps[j].proj v' = v := by
        have := congrArg List.head? hmap₂
        rw [List.head?_map, hp₂_head, Option.map_some, hhead₂] at this
        exact Option.some.inj this
      have hrep_v : layeredRep Ps (Ps[j].proj v') = some (layerOffset Ps j + v') := by
        rw [hpv, ← hstart₂, hp₂_head, Option.map_some]
      have hadj' : G.Adj (Ps[i].proj u') (Ps[j].proj v') := by rwa [hpu, hpv]
      have hEdge := layeredProj_inter_adj hG hi hj hij hu' hadj' hrep_v
      have hlast_q₁ : (p₁'.map (layerOffset Ps i + ·)).getLast? = some (layerOffset Ps i + u') := by
        rw [List.getLast?_map, hp₁_last, Option.map_some]
      have hhead_q₂ : (p₂'.map (layerOffset Ps j + ·)).head? = some (layerOffset Ps j + v') := by
        rw [List.head?_map, hp₂_head, Option.map_some]
      refine ⟨isPath_append hq₁ hq₂ hlast_q₁ hhead_q₂ hEdge, ?_, ?_⟩
      · rw [List.map_append, hqm₁, hqm₂, hmap₁, hmap₂]
      · rw [List.head?_append_of_ne_nil _ hq₁.1, List.head?_map]

end

end NegSSSP.PathCover
