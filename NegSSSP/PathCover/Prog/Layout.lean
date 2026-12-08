module

public import WordRAM.Sep.Tactic
public import WordRAM.Sep.CostSpec
public import WordRAM.Std.Adjacency
public import WordRAM.Std.Sort
public import NegSSSP.PathCover.Model
public import NegSSSP.Wram.GraphLayout

/-!
# Memory layouts for `PathCover` vertex sets and projections

This file defines the word-RAM memory layouts shared by the graph-building procedures of
`PathCover` (Section 4.2 of arXiv:2511.08551v1):

* **Vertex sets (`vset`)**: a vertex set `A ⊆ V(G)` is stored as a duplicate-free list `vs` of its
  vertices at address `a` (`Assn.list a vs` with `IsVertList A vs`). Membership tests and vertex
  lookups use caller-owned scratch arrays of size `G.n` (`Assn.list mark (List.replicate G.n 0)`),
  reset on every touched vertex so procedures pay only for touched entries.
* **Projections with partial representatives (`repProj`)**: a `RepProj` `P` is stored behind an
  8-word header at `hdr`:
  `[n', m', o', b', wt', pi', repLen, repPtr]`
  where:
  - `n' = P.graph.n`, `m' = P.graph.m`,
  - `wadjNat o' b' wt' G'` stores a graph `G'` with `SameGraph G' P.graph` (CSR layout with
    nonnegative `ℕ` weights),
  - `Assn.list pi' (projList P)` stores `π(0), …, π(n' - 1)`,
  - `Assn.list repPtr (repCells reps)` stores the representative pairs `(v, rep v)` as `2 * repLen`
    words `[v_0, r_0, v_1, r_1, …]` over the vertices `v` that have a representative in `P` (not
    an array of size `n`).
  The existential witness is bundled in a single `structure RepProjRaw` so `repProj` uses one `⨆`
  binder.

The file also provides reusable list, tank, degree-sum, and projection helper lemmas used by
`SetOps`, `CompactInduce`, `MidGraph`, and `Layer`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std NegSSSP.Graph NegSSSP.Wram

namespace NegSSSP.PathCover

/-! ## Vertex-set layout -/

/-- `vs` is a duplicate-free list representing the finite vertex set `A`. -/
def IsVertList (A : Finset ℕ) (vs : List ℕ) : Prop :=
  vs.Nodup ∧ vs.toFinset = A

/-- Ownership of a vertex set `A` stored as a duplicate-free vertex list at address `a`. -/
def vset (a : ℕ) (A : Finset ℕ) : Assn :=
  ⨆ vs : List ℕ, ⌜IsVertList A vs⌝ * Assn.list a vs

instance instAffine_vset (a : ℕ) (A : Finset ℕ) : Affine (vset a A) := by
  unfold vset; infer_instance

theorem list_le_vset {a : ℕ} {A : Finset ℕ} {vs : List ℕ} (h : IsVertList A vs) :
    Assn.list a vs ≤ vset a A :=
  Assn.le_iSup_of vs (Assn.le_pure_mul h le_rfl)

theorem IsVertList.length_eq {A : Finset ℕ} {vs : List ℕ} (h : IsVertList A vs) :
    vs.length = A.card := by
  rw [← h.2, List.toFinset_card_of_nodup h.1]

theorem IsVertList.mem_iff {A : Finset ℕ} {vs : List ℕ} (h : IsVertList A vs) {v : ℕ} :
    v ∈ vs ↔ v ∈ A := by
  rw [← h.2, List.mem_toFinset]

theorem IsVertList.lt_of_subset_range {A : Finset ℕ} {vs : List ℕ} {n : ℕ}
    (h : IsVertList A vs) (hA : A ⊆ Finset.range n) {v : ℕ} (hv : v ∈ vs) : v < n :=
  Finset.mem_range.1 (hA (h.mem_iff.1 hv))

/-- Sorting a duplicate-free vertex list for `A` produces `A.sort (· ≤ ·)`. -/
theorem IsVertList.mergeSort_eq_sort {A : Finset ℕ} {vs : List ℕ} (h : IsVertList A vs) :
    vs.mergeSort = A.sort (· ≤ ·) := by
  obtain ⟨hpair, hperm⟩ := mergeSort_sorted_perm vs
  have hnd : vs.mergeSort.Nodup := hperm.nodup_iff.2 h.1
  have hlt : vs.mergeSort.Pairwise (· < ·) :=
    (hpair.and hnd).imp fun ⟨hle, hne⟩ => lt_of_le_of_ne hle hne
  have hlt2 : (A.sort (· ≤ ·)).Pairwise (· < ·) :=
    ((Finset.pairwise_sort A (· ≤ ·)).and (Finset.sort_nodup _ _)).imp
      fun ⟨hle, hne⟩ => lt_of_le_of_ne hle hne
  have hmem : ∀ x, x ∈ vs.mergeSort ↔ x ∈ A.sort (· ≤ ·) := fun x => by
    rw [hperm.mem_iff, Finset.mem_sort, h.mem_iff]
  clear hpair hperm hnd h
  generalize vs.mergeSort = l₁ at hlt hmem
  generalize A.sort (· ≤ ·) = l₂ at hlt2 hmem
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons y ys => exact absurd ((hmem y).2 (List.mem_cons_self ..)) (by simp)
  | cons x xs ih =>
    cases l₂ with
    | nil => exact absurd ((hmem x).1 (List.mem_cons_self ..)) (by simp)
    | cons y ys =>
      rw [List.pairwise_cons] at hlt hlt2
      have hxy : x = y := by
        have hx : x ∈ y :: ys := (hmem x).1 (List.mem_cons_self ..)
        have hy : y ∈ x :: xs := (hmem y).2 (List.mem_cons_self ..)
        rcases List.mem_cons.1 hx with rfl | hx'
        · rfl
        · rcases List.mem_cons.1 hy with rfl | hy'
          · rfl
          · have := hlt.1 y hy'
            have := hlt2.1 x hx'
            omega
      subst hxy
      congr 1
      refine ih hlt.2 ys hlt2.2 fun z => ?_
      have hz := hmem z
      simp only [List.mem_cons] at hz
      constructor
      · intro hzx
        have hne : z ≠ x := ne_of_gt (hlt.1 z hzx)
        rcases hz.1 (Or.inr hzx) with rfl | hzy
        · exact absurd rfl hne
        · exact hzy
      · intro hzy
        have hne : z ≠ x := ne_of_gt (hlt2.1 z hzy)
        rcases hz.2 (Or.inr hzy) with rfl | hzx
        · exact absurd rfl hne
        · exact hzx

/-! ## Projection-with-representatives layout (`repProj`) -/

/-- The array of projection values `[P.proj 0, …, P.proj (P.graph.n - 1)]`. -/
def projList (P : RepProj) : List ℕ :=
  (List.range P.graph.n).map P.proj

@[simp, sep_len] theorem length_projList (P : RepProj) : (projList P).length = P.graph.n := by
  simp [projList]

theorem projList_getElem (P : RepProj) {i : ℕ} (hi : i < (projList P).length) :
    (projList P)[i] = P.proj i := by
  simp [projList]

theorem projList_getD (P : RepProj) {i : ℕ} (hi : i < P.graph.n) :
    (projList P).getD i 0 = P.proj i := by
  rw [List.getD_eq_getElem _ _ (by simp [hi]), projList_getElem]

/-- `reps` is a duplicate-free list of `(v, rep v)` pairs enumerating the domain of `P.rep`. -/
def IsRepPairs (P : RepProj) (reps : List (ℕ × ℕ)) : Prop :=
  (reps.map Prod.fst).Nodup ∧ ∀ v x, (v, x) ∈ reps ↔ P.rep v = some x

/-- Flattened cell encoding `[v_0, r_0, v_1, r_1, …]` of a representative pair list. -/
def repCells (reps : List (ℕ × ℕ)) : List ℕ :=
  reps.flatMap fun p => [p.1, p.2]

@[simp, sep_len] theorem length_repCells (reps : List (ℕ × ℕ)) :
    (repCells reps).length = 2 * reps.length := by
  induction reps with
  | nil => simp [repCells]
  | cons p rest ih => simp [repCells, List.flatMap_cons] at ih ⊢; omega

theorem repCells_append (r₁ r₂ : List (ℕ × ℕ)) :
    repCells (r₁ ++ r₂) = repCells r₁ ++ repCells r₂ :=
  List.flatMap_append

theorem repCells_getD {reps : List (ℕ × ℕ)} {i : ℕ} (hi : i < reps.length) :
    (repCells reps).getD (2 * i) 0 = (reps.getD i (0, 0)).1 ∧
      (repCells reps).getD (2 * i + 1) 0 = (reps.getD i (0, 0)).2 := by
  induction reps generalizing i with
  | nil => simp at hi
  | cons p rest ih =>
    simp only [repCells, List.flatMap_cons] at ih ⊢
    cases i with
    | zero => simp
    | succ i =>
      have := ih (by simpa using hi)
      rw [show 2 * (i + 1) = 2 * i + 2 by omega, show 2 * i + 2 + 1 = (2 * i + 1) + 2 by omega]
      simpa using this

theorem repCells_getElem_fst {reps : List (ℕ × ℕ)} {i : ℕ} (hi : i < reps.length)
    (h : 2 * i < (repCells reps).length) :
    (repCells reps)[2 * i] = (reps.getD i (0, 0)).1 := by
  rw [← List.getD_eq_getElem _ 0 h]; exact (repCells_getD hi).1

theorem repCells_getElem_snd {reps : List (ℕ × ℕ)} {i : ℕ} (hi : i < reps.length)
    (h : 2 * i + 1 < (repCells reps).length) :
    (repCells reps)[2 * i + 1] = (reps.getD i (0, 0)).2 := by
  rw [← List.getD_eq_getElem _ 0 h]; exact (repCells_getD hi).2

/-- For a valid projection `P`, the number of representatives is at most `P.graph.n`. -/
theorem IsRepPairs.length_le {G : Graph} {P : RepProj} {reps : List (ℕ × ℕ)}
    (hP : P.IsValid G) (hr : IsRepPairs P reps) : reps.length ≤ P.graph.n := by
  have hnd_snd : (reps.map Prod.snd).Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    have hi : i.1 < reps.length := by simpa using i.2
    have hj : j.1 < reps.length := by simpa using j.2
    simp only [List.getElem_map] at hij
    have hri := (hr.2 reps[i.1].1 reps[i.1].2).1 (List.getElem_mem hi)
    have hrj := (hr.2 reps[j.1].1 reps[j.1].2).1 (List.getElem_mem hj)
    have hpi := (hP.2.2 _ _ hri).2
    have hpj := (hP.2.2 _ _ hrj).2
    have hfst : reps[i.1].1 = reps[j.1].1 := by rw [← hpi, ← hpj, hij]
    have hinj := (List.nodup_iff_injective_getElem.1 hr.1)
      (a₁ := (⟨i.1, by simpa using hi⟩ : Fin (reps.map Prod.fst).length))
      (a₂ := (⟨j.1, by simpa using hj⟩ : Fin (reps.map Prod.fst).length))
      (by simpa using hfst)
    exact Fin.ext (Fin.mk.inj hinj)
  have hsub : (reps.map Prod.snd).toFinset ⊆ Finset.range P.graph.n := by
    intro x hx
    rw [List.mem_toFinset, List.mem_map] at hx
    obtain ⟨⟨v, r⟩, hmem, rfl⟩ := hx
    exact Finset.mem_range.2 (hP.2.2 v r ((hr.2 v r).1 hmem)).1
  calc reps.length = (reps.map Prod.snd).length := (List.length_map _).symm
    _ = (reps.map Prod.snd).toFinset.card := (List.toFinset_card_of_nodup hnd_snd).symm
    _ ≤ (Finset.range P.graph.n).card := Finset.card_le_card hsub
    _ = P.graph.n := Finset.card_range _

/-- Bundled memory witness for `repProj hdr P`, keeping `repProj` to a single `⨆` binder. -/
structure RepProjRaw where
  /-- Concrete CSR graph in memory (equivalent to `P.graph` up to `SameGraph`). -/
  G' : Graph
  /-- Offsets array address. -/
  o : ℕ
  /-- Targets array address. -/
  b : ℕ
  /-- Nonnegative weights array address. -/
  wt : ℕ
  /-- Projection array `π` address. -/
  pi : ℕ
  /-- Representative pair list address. -/
  repPtr : ℕ
  /-- Representative pair list. -/
  reps : List (ℕ × ℕ)

/-- Concrete separation-logic assertion for `P : RepProj` at header address `hdr` with witness
`raw`. The 8-word header at `hdr` holds `[n', m', o', b', wt', pi', repLen, repPtr]`. -/
def repProjAt (hdr : ℕ) (P : RepProj) (raw : RepProjRaw) : Assn :=
  ⌜SameGraph raw.G' P.graph ∧ IsRepPairs P raw.reps⌝ *
    Assn.list hdr
      [P.graph.n, P.graph.m, raw.o, raw.b, raw.wt, raw.pi, raw.reps.length, raw.repPtr] *
    wadjNat raw.o raw.b raw.wt raw.G' *
    Assn.list raw.pi (projList P) *
    Assn.list raw.repPtr (repCells raw.reps)

/-- Ownership of a `RepProj` `P` in memory at header address `hdr`. -/
def repProj (hdr : ℕ) (P : RepProj) : Assn :=
  ⨆ raw : RepProjRaw, repProjAt hdr P raw

instance instAffine_repProjAt (hdr : ℕ) (P : RepProj) (raw : RepProjRaw) :
    Affine (repProjAt hdr P raw) := by
  unfold repProjAt; infer_instance

instance instAffine_repProj (hdr : ℕ) (P : RepProj) : Affine (repProj hdr P) := by
  unfold repProj; infer_instance

theorem repProjAt_le_repProj (hdr : ℕ) (P : RepProj) (raw : RepProjRaw) :
    repProjAt hdr P raw ≤ repProj hdr P :=
  Assn.le_iSup_of raw le_rfl

/-! ## Local degree sums -/

/-- Sum of out-degrees in `G` over vertex set `S`. -/
def outDegSum (G : Graph) (S : Finset ℕ) : ℕ :=
  ∑ v ∈ S, G.outDeg v

/-- Sum of out-degrees in `G` of `π(u')` over all vertices `u' < P.graph.n`. -/
def projOutDegSum (G : Graph) (P : RepProj) : ℕ :=
  ∑ u' ∈ Finset.range P.graph.n, G.outDeg (P.proj u')

/-- Sum of total degrees in `G` of `π(u')` over all vertices `u' < P.graph.n`. -/
def projDegSum (G : Graph) (P : RepProj) : ℕ :=
  ∑ u' ∈ Finset.range P.graph.n, G.deg (P.proj u')

theorem outDegSum_le_degSum (G : Graph) (S : Finset ℕ) : outDegSum G S ≤ G.degSum S := by
  unfold outDegSum Graph.degSum Graph.deg
  exact Finset.sum_le_sum fun v _ => Nat.le_add_right _ _

theorem projOutDegSum_le_projDegSum (G : Graph) (P : RepProj) :
    projOutDegSum G P ≤ projDegSum G P := by
  unfold projOutDegSum projDegSum Graph.deg
  exact Finset.sum_le_sum fun _ _ => Nat.le_add_right _ _

/-! ## Reusable separation-logic and list helpers -/

/-- Take `used ≤ space` zero cells from `Assn.tank h (space + r)`. -/
theorem tank_take_le (h used space r : ℕ) (hle : used ≤ space) :
    Assn.tank h (space + r) ≤
      Assn.list h (List.replicate used 0) * Assn.tank (h + used) (space - used + r) * Assn.gc := by
  have heq : space + r = used + (space - used + r) := by omega
  rw [heq]
  exact Assn.tank_take h used (space - used + r)

/-- Shrink a tank by dropping `k` cells from the right (keeping the same base pointer). -/
theorem tank_shrink (h a b : ℕ) (hab : a ≤ b) :
    Assn.tank h b ≤ Assn.tank h a * Assn.gc := by
  have heq : b = (b - a) + a := by omega
  rw [heq]
  calc Assn.tank h ((b - a) + a)
      ≤ $ ((b - a : ℕ) : ℤ) * Assn.tank h a * Assn.gc := Assn.tank_pay h (b - a) a
    _ = Assn.tank h a * ($ ((b - a : ℕ) : ℤ) * Assn.gc) := by ac_rfl
    _ ≤ Assn.tank h a * (Assn.gc * Assn.gc) :=
        Assn.mul_le_mul_of_le le_rfl
          (Assn.mul_le_mul_of_le (Assn.credits_le_gc (Int.natCast_nonneg _)) le_rfl)
    _ = Assn.tank h a * Assn.gc := by rw [Assn.gc_mul_gc]

/-- `Assn.list a (xs ++ ys)` split without changing the order. -/
theorem list_append_eq (a : ℕ) (xs ys : List ℕ) :
    Assn.list a (xs ++ ys) = Assn.list a xs * Assn.list (a + xs.length) ys :=
  Assn.list_append a xs ys

/-- Write an element at the end of a filled prefix inside a zero-padded buffer. -/
theorem set_append_replicate {xs : List ℕ} {cap v : ℕ} (h : xs.length < cap) :
    (xs ++ List.replicate (cap - xs.length) 0).set xs.length v =
      (xs ++ [v]) ++ List.replicate (cap - (xs.length + 1)) 0 := by
  have hrem : cap - xs.length = 1 + (cap - (xs.length + 1)) := by omega
  rw [hrem, List.replicate_add, List.set_append_right _ _ le_rfl, Nat.sub_self]
  simp [List.append_assoc]

/-- Write a pair `(v, r)` at positions `2 * k` and `2 * k + 1` of a zero-padded buffer. -/
theorem set_pair_append_replicate {xs : List ℕ} {cap v r : ℕ} (h : xs.length + 2 ≤ cap) :
    ((xs ++ List.replicate (cap - xs.length) 0).set xs.length v).set (xs.length + 1) r =
      (xs ++ [v, r]) ++ List.replicate (cap - (xs.length + 2)) 0 := by
  rw [set_append_replicate (by omega)]
  have hl : (xs ++ [v]).length = xs.length + 1 := by simp
  have h2 := set_append_replicate (xs := xs ++ [v]) (cap := cap) (v := r) (by omega)
  rw [hl] at h2
  simpa [List.append_assoc] using h2

/-! ## `layeredProj (G.induce A) Ps = layeredProj G Ps` when layers project into `A` -/

/-- When every layer in `Ps` projects into `A` and has valid representatives, the inter-layer edges
of `layeredProj (G.induce A) Ps` are identical to those of `layeredProj G Ps`. -/
theorem layeredInterEdges_induce_eq {G : Graph} {A : Finset ℕ} {Ps : List RepProj}
    (hProj : ∀ P ∈ Ps, P.ProjIn A)
    (hRep : ∀ P ∈ Ps, ∀ v x, P.rep v = some x → x < P.graph.n ∧ P.proj x = v) :
    layeredInterEdges (G.induce A) Ps = layeredInterEdges G Ps := by
  unfold layeredInterEdges
  apply List.flatMap_congr; intro i hi
  rw [List.mem_range] at hi
  rw [List.getElem?_eq_getElem hi]
  apply List.flatMap_congr; intro u' hu'
  rw [List.mem_range] at hu'
  simp only [Graph.induce, List.filterMap_filter]
  apply List.filterMap_congr; intro e _
  by_cases h1 : e.1 = Ps[i].proj u'
  · have huA : Ps[i].proj u' ∈ A := hProj Ps[i] (List.getElem_mem hi) u' hu'
    cases hrep : layeredRep Ps e.2.1 with
    | none => simp [h1]
    | some y =>
      obtain ⟨j, hj, x, hx, -, -⟩ := layeredRep_eq_some_iff.1 hrep
      have hvalid := hRep Ps[j] (List.getElem_mem hj) e.2.1 x hx
      have hvA : e.2.1 ∈ A := hvalid.2 ▸ hProj Ps[j] (List.getElem_mem hj) x hvalid.1
      simp [h1, huA, hvA]
  · simp [h1]

/-- When every layer in `Ps` projects into `A` and has valid representatives,
`layeredProj (G.induce A) Ps = layeredProj G Ps`. -/
theorem layeredProj_induce_eq {G : Graph} {A : Finset ℕ} {Ps : List RepProj}
    (hProj : ∀ P ∈ Ps, P.ProjIn A)
    (hRep : ∀ P ∈ Ps, ∀ v x, P.rep v = some x → x < P.graph.n ∧ P.proj x = v) :
    layeredProj (G.induce A) Ps = layeredProj G Ps := by
  unfold layeredProj
  rw [layeredInterEdges_induce_eq hProj hRep]

/-- Lift a `Meets` whose specification carries an extra witness `y : β` to a specification over `α`
that hides `y` existentially (used to lift concrete `Assn.list`/`repProjAt` specs to `vset`/`repProj`). -/
theorem meets_of_exists_witness {α β : Type*} {w : ℕ} {p : Program} {f : ℕ}
    {S₁ : Spec (α × β)} {S₂ : Spec α}
    (hpre : ∀ x args, S₂.pre x args ≤ (⨆ y : β, S₁.pre (x, y) args) * Assn.gc)
    (hpost : ∀ x y args v, S₁.post (x, y) args v ≤ S₂.post x args v * Assn.gc)
    (hm : Meets w p f S₁) : Meets w p f S₂ := by
  obtain ⟨body, hproc, ht⟩ := hm
  refine ⟨body, hproc, fun x args => ?_⟩
  refine (Tri.exists_pre fun y => (ht (x, y) args).conseq (fun _ => Assn.le_mul_gc _)
    fun o _ => hpost x y args o.value).conseq (fun ρ => ?_) (fun _ _ => Assn.le_mul_gc _)
  calc ⌜ρ = argRegs args⌝ * S₂.pre x args
      ≤ ⌜ρ = argRegs args⌝ * ((⨆ y : β, S₁.pre (x, y) args) * Assn.gc) :=
        Assn.mul_le_mul_of_le le_rfl (hpre x args)
    _ = (⨆ y : β, ⌜ρ = argRegs args⌝ * S₁.pre (x, y) args) * Assn.gc := by
        rw [← mul_assoc, Assn.mul_iSup]

/-- Write the 8-word header `[n', m', o', b', wt', pi', repLen, repPtr]` of a `RepProj` at `hdr`. -/
wram_def writeRepProjHeader (hdr, n', m', o', b', wt', pi', repLen, repPtr) {
  mem[hdr] := n'
  mem[hdr + 1] := m'
  mem[hdr + 2] := o'
  mem[hdr + 3] := b'
  mem[hdr + 4] := wt'
  mem[hdr + 5] := pi'
  mem[hdr + 6] := repLen
  mem[hdr + 7] := repPtr
  return 0
}

def writeRepProjHeaderSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (n', m', o', b', wt', pi', repLen, repPtr) args => ⨆ hdr : ℕ,
    ⌜args = [hdr, n', m', o', b', wt', pi', repLen, repPtr] ∧
      n' < 2 ^ w ∧ m' < 2 ^ w ∧ o' < 2 ^ w ∧ b' < 2 ^ w ∧
      wt' < 2 ^ w ∧ pi' < 2 ^ w ∧ repLen < 2 ^ w ∧ repPtr < 2 ^ w ∧ 8 < 2 ^ w⌝ *
      Assn.list hdr (List.replicate 8 0)
  post := fun (n', m', o', b', wt', pi', repLen, repPtr) args r => ⨆ hdr : ℕ,
    ⌜args = [hdr, n', m', o', b', wt', pi', repLen, repPtr] ∧ r = 0⌝ *
      Assn.list hdr [n', m', o', b', wt', pi', repLen, repPtr]

theorem writeRepProjHeader_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some writeRepProjHeader) :
    Meets w p f ((writeRepProjHeaderSpec w).withCost fun _ _ => 90) := by
  sep_enter ⟨n', m', o', b', wt', pi', repLen, repPtr⟩
  sep_run

theorem writeRepProjHeader_meetsO {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some writeRepProjHeader) :
    MeetsO w p f (writeRepProjHeaderSpec w) fun _ _ => 1 :=
  MeetsO.of_meets (writeRepProjHeader_meets hp) (by wram_dominated)

end NegSSSP.PathCover
