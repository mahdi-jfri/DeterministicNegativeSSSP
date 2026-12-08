module

public import WordRAM.Sep.Tactic
public import WordRAM.Sep.CostSpec
public import WordRAM.Syntax
public import WordRAM.Module
public import NegSSSP.PathCover.Prog.Layout

/-!
# Shared output arena and per-vertex copy chains for `PathCover`

This file defines the incremental output arena used by `PathCover` (Section 4.2 of
arXiv:2511.08551v1) so that Case 1 avoids copying the larger recursive cover (see
`corrections/paper.md`, entry 6):

* `Chain nexts h t xs`: 1-indexed singly-linked list with head `h` and tail `t` (`0` = empty)
  stored in `nextArr`, enabling `O(1)` append (`arenaAddVert`), `O(1)` bucket concatenation
  (`arenaMerge`), and `O(|xs| + 1)` traversal (`addInterFwd` in `ArenaLayer.lean`).
* `arenaAddVert`: allocates one output vertex projecting to `v`, appends it to `v`'s copy chain,
  and increments `curN`, in `O(1)` time.
* `arenaAddEdge`: appends one weighted edge `(u', v', w)` and increments `curM`, in `O(1)` time.
* `arenaDetach`: saves `(head[v], tail[v])` for every `v` in a duplicate-free list `xs` and zeroes
  those buckets, in `O(|xs| + 1)` time.
* `arenaMerge`: concatenates saved chains back onto `(head[v], tail[v])` for `v ∈ xs`, in
  `O(|xs| + 1)` time.
* `arenaBaseOne`: handles the base case `|A| = 1`, `A = {v}` directly in the arena in
  `O(G.outDeg v + 1)` time.

All procedures are collected in `arenaMod : Module String` with `arenaMod_meetsO`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std NegSSSP.Graph NegSSSP.Wram

namespace NegSSSP.PathCover

/-! ## Singly-linked copy chains (`Chain`) -/

/-- `Chain nexts h t xs` asserts that `xs` is the exact singly-linked list of vertices starting at
head pointer `h` and ending at tail pointer `t` (`0` = null, `x + 1` = vertex `x`) in `nexts`. -/
def Chain (nexts : List ℕ) (h t : ℕ) : List ℕ → Prop
  | [] => h = 0 ∧ t = 0
  | [x] => x < nexts.length ∧ h = x + 1 ∧ t = x + 1 ∧ nexts.getD x 0 = 0
  | x :: y :: rest =>
      x < nexts.length ∧ h = x + 1 ∧ nexts.getD x 0 = y + 1 ∧
        Chain nexts (y + 1) t (y :: rest)

theorem Chain.nil_iff {nexts : List ℕ} {h t : ℕ} :
    Chain nexts h t [] ↔ h = 0 ∧ t = 0 := Iff.rfl

theorem Chain.mem_lt {nexts : List ℕ} {h t : ℕ} {xs : List ℕ}
    (hc : Chain nexts h t xs) : ∀ x ∈ xs, x < nexts.length := by
  induction xs generalizing h with
  | nil => intro _ hx; simp at hx
  | cons x rest ih =>
    cases rest with
    | nil =>
      intro z hz; simp only [List.mem_singleton] at hz; subst hz; exact hc.1
    | cons y rest' =>
      intro z hz
      rcases List.mem_cons.1 hz with rfl | hz'
      · exact hc.1
      · exact ih hc.2.2.2 z hz'

theorem Chain.head_eq_zero_iff {nexts : List ℕ} {h t : ℕ} {xs : List ℕ}
    (hc : Chain nexts h t xs) : h = 0 ↔ xs = [] := by
  cases xs with
  | nil => simp [hc.1]
  | cons x rest =>
    cases rest with
    | nil => have := hc.2.1; constructor <;> intro h0 <;> simp_all
    | cons y rest' => have := hc.2.1; constructor <;> intro h0 <;> simp_all

theorem Chain.tail_eq_zero_iff {nexts : List ℕ} {h t : ℕ} {xs : List ℕ}
    (hc : Chain nexts h t xs) : t = 0 ↔ xs = [] := by
  induction xs generalizing h with
  | nil => simp [hc.2]
  | cons x rest ih =>
    cases rest with
    | nil => have := hc.2.2.1; constructor <;> intro h0 <;> simp_all
    | cons y rest' =>
      have := ih hc.2.2.2
      constructor
      · intro ht; exact absurd (this.1 ht) (by simp)
      · intro hnil; simp at hnil

theorem Chain.tail_pos_mem {nexts : List ℕ} {h t : ℕ} {xs : List ℕ}
    (hc : Chain nexts h t xs) (ht : t ≠ 0) :
    1 ≤ t ∧ t - 1 ∈ xs ∧ t - 1 < nexts.length ∧ nexts.getD (t - 1) 0 = 0 := by
  induction xs generalizing h with
  | nil => exact absurd hc.2 ht
  | cons x rest ih =>
    cases rest with
    | nil =>
      obtain ⟨hx, _, rfl, hnxt⟩ := hc
      exact ⟨by omega, by simp, by omega, by simpa using hnxt⟩
    | cons y rest' =>
      obtain ⟨h1, hmem, hlt, hnxt⟩ := ih hc.2.2.2
      exact ⟨h1, List.mem_cons_of_mem x hmem, hlt, hnxt⟩

theorem Chain.mono {nexts nexts' : List ℕ} {h t : ℕ} {xs : List ℕ}
    (hc : Chain nexts h t xs) (hlen : nexts'.length = nexts.length)
    (heq : ∀ x ∈ xs, nexts'.getD x 0 = nexts.getD x 0) :
    Chain nexts' h t xs := by
  induction xs generalizing h with
  | nil => exact hc
  | cons x rest ih =>
    cases rest with
    | nil =>
      refine ⟨by have := hc.1; omega, hc.2.1, hc.2.2.1, ?_⟩
      rw [heq x (by simp), hc.2.2.2]
    | cons y rest' =>
      refine ⟨by have := hc.1; omega, hc.2.1, ?_, ih hc.2.2.2 fun z hz => heq z (List.mem_cons_of_mem x hz)⟩
      rw [heq x (by simp), hc.2.2.1]

private theorem getD_set_nat {l : List ℕ} {k v j : ℕ} (hk : k < l.length) (hj : j < l.length) :
    (l.set k v).getD j 0 = if j = k then v else l.getD j 0 := by
  rw [List.getD_eq_getElem _ _ (by simp [hj])]
  by_cases hjk : j = k
  · subst hjk; simp [List.getElem_set_self]
  · simp only [hjk, ↓reduceIte]
    rw [List.getElem_set_ne (Ne.symm hjk), List.getD_eq_getElem _ _ hj]

/-- Concatenating two disjoint chains `xs1` and `xs2` by setting `nexts[t1 - 1] := h2`
(when both are nonempty). -/
theorem Chain.concat {nexts : List ℕ} {h1 t1 h2 t2 : ℕ} {xs1 xs2 : List ℕ}
    (hc1 : Chain nexts h1 t1 xs1) (hc2 : Chain nexts h2 t2 xs2)
    (hnd1 : xs1.Nodup) (hdisj : ∀ a ∈ xs1, a ∉ xs2)
    (ht1 : t1 ≠ 0) (hh2 : h2 ≠ 0) :
    Chain (nexts.set (t1 - 1) h2) h1 t2 (xs1 ++ xs2) := by
  have hlen : (nexts.set (t1 - 1) h2).length = nexts.length := List.length_set
  have ⟨_, ht1_mem, ht1_lt, _⟩ := hc1.tail_pos_mem ht1
  have hc2' : Chain (nexts.set (t1 - 1) h2) h2 t2 xs2 := by
    refine hc2.mono hlen fun z hz => ?_
    have hzne : z ≠ t1 - 1 := fun heq => hdisj (t1 - 1) ht1_mem (heq ▸ hz)
    rw [getD_set_nat ht1_lt (hc2.mem_lt z hz)]; simp [hzne]
  induction xs1 generalizing h1 with
  | nil => exact absurd hc1.2 ht1
  | cons x rest ih =>
    cases rest with
    | nil =>
      obtain ⟨hx, hh1, ht1_eq, _⟩ := hc1
      cases xs2 with
      | nil => exact absurd hc2.1 hh2
      | cons y rest2 =>
        have hh2_eq : h2 = y + 1 := by
          cases rest2 with
          | nil => exact hc2.2.1
          | cons _ _ => exact hc2.2.1
        refine ⟨by omega, hh1, ?_, hh2_eq ▸ hc2'⟩
        have ht1_x : t1 - 1 = x := by omega
        rw [ht1_x, getD_set_nat hx hx]; simp [hh2_eq]
    | cons y rest' =>
      obtain ⟨hx_not, hnd_rest⟩ := List.nodup_cons.1 hnd1
      have hdisj' : ∀ a ∈ y :: rest', a ∉ xs2 := fun a ha => hdisj a (List.mem_cons_of_mem x ha)
      have ⟨_, ht1_mem_r, _, _⟩ := hc1.2.2.2.tail_pos_mem ht1
      have hx_ne_t1 : x ≠ t1 - 1 := fun heq => hx_not (heq ▸ ht1_mem_r)
      refine ⟨by have := hc1.1; omega, hc1.2.1, ?_,
        ih hc1.2.2.2 hnd_rest hdisj' ht1_mem_r⟩
      rw [getD_set_nat ht1_lt hc1.1]; simp only [hx_ne_t1, ↓reduceIte]; exact hc1.2.2.1

/-- Appending a fresh singleton `[x]` to a chain `xs` (`x ∉ xs`, `x < nexts.length`). -/
theorem Chain.append_singleton {nexts : List ℕ} {h t x : ℕ} {xs : List ℕ}
    (hc : Chain nexts h t xs) (hnd : xs.Nodup) (hx_lt : x < nexts.length) (hx_not : x ∉ xs) :
    let nexts1 := nexts.set x 0
    if t = 0 then
      Chain nexts1 (x + 1) (x + 1) (xs ++ [x])
    else
      Chain (nexts1.set (t - 1) (x + 1)) h (x + 1) (xs ++ [x]) := by
  intro nexts1
  have hlen1 : nexts1.length = nexts.length := List.length_set
  have hsing : Chain nexts1 (x + 1) (x + 1) [x] := by
    refine ⟨by omega, rfl, rfl, ?_⟩
    dsimp only [nexts1]; rw [getD_set_nat hx_lt hx_lt]; simp
  split_ifs with ht0
  · have hxs : xs = [] := hc.tail_eq_zero_iff.1 ht0
    subst hxs; simpa using hsing
  · have hc1 : Chain nexts1 h t xs := by
      refine hc.mono hlen1 fun z hz => ?_
      have hne : z ≠ x := fun heq => hx_not (heq ▸ hz)
      dsimp only [nexts1]; rw [getD_set_nat hx_lt (hc.mem_lt z hz)]; simp [hne]
    exact hc1.concat hsing hnd (fun a ha hmem => by
      simp only [List.mem_singleton] at hmem; subst hmem; exact hx_not ha) ht0 (by omega)

/-- Stepping one node forward along a nonempty chain (for `while cur != 0` loops). -/
theorem Chain.step {nexts : List ℕ} {h t x : ℕ} {rest : List ℕ}
    (hc : Chain nexts h t (x :: rest)) :
    h = x + 1 ∧ x < nexts.length ∧
      Chain nexts (nexts.getD x 0) (if rest = [] then 0 else t) rest := by
  cases rest with
  | nil =>
    obtain ⟨hx, hh, _, hnxt⟩ := hc
    exact ⟨hh, hx, by simp only [↓reduceIte]; exact ⟨hnxt, rfl⟩⟩
  | cons y rest' =>
    obtain ⟨hx, hh, hnxt, hrest⟩ := hc
    refine ⟨hh, hx, ?_⟩
    simp only [List.cons_ne_nil, ↓reduceIte, hnxt]
    exact hrest

/-- Every bucket `v < n` of `(heads, tails)` in `nexts` represents `buckets v`. -/
def ValidBuckets (n : ℕ) (nexts heads tails : List ℕ) (buckets : ℕ → List ℕ) : Prop :=
  heads.length = n ∧ tails.length = n ∧
  (∀ v < n, Chain nexts (heads.getD v 0) (tails.getD v 0) (buckets v) ∧ (buckets v).Nodup) ∧
  (∀ v₁ < n, ∀ v₂ < n, v₁ ≠ v₂ → ∀ x ∈ buckets v₁, x ∉ buckets v₂)

/-! ## `arenaAddVert` (`O(1)`) -/

/-- Allocate one vertex projecting to `v`, append it to `v`'s copy chain, increment `state[0]`,
and return the new vertex ID `curN`. -/
wram_def arenaAddVert (piArr, nextArr, headArr, tailArr, state, v) {
  x := mem[state]
  mem[piArr + x] := v
  mem[nextArr + x] := 0
  mem[state] := x + 1
  t := mem[tailArr + v]
  if t == 0 {
    mem[headArr + v] := x + 1
    mem[tailArr + v] := x + 1
  } else {
    tm1 := t - 1
    mem[nextArr + tm1] := x + 1
    mem[tailArr + v] := x + 1
  }
  return x
}

/-- Pure post-state of `arenaAddVert`. -/
def addVertNexts (nexts : List ℕ) (t x : ℕ) : List ℕ :=
  if t = 0 then nexts.set x 0 else (nexts.set x 0).set (t - 1) (x + 1)

@[simp, sep_len] theorem length_addVertNexts (nexts : List ℕ) (t x : ℕ) :
    (addVertNexts nexts t x).length = nexts.length := by
  unfold addVertNexts; split_ifs <;> simp

def arenaAddVertSpec (w : ℕ) :
    Spec (ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ × (ℕ → List ℕ) × ℕ × ℕ × ℕ) where
  pre := fun (n, nCap, pis, nexts, heads, tails, buckets, curM, tankPtr, v) args =>
    ⨆ (piArr : ℕ) (nextArr : ℕ) (headArr : ℕ) (tailArr : ℕ) (state : ℕ),
      ⌜args = [piArr, nextArr, headArr, tailArr, state, v] ∧
        v < n ∧ pis.length < nCap ∧ nexts.length = nCap ∧
        ValidBuckets n nexts heads tails buckets ∧
        (∀ u < n, ∀ z ∈ buckets u, z < pis.length) ∧
        nCap < 2 ^ w ∧ 1 < 2 ^ w⌝ *
        Assn.list piArr (pis ++ List.replicate (nCap - pis.length) 0) *
        Assn.list nextArr nexts *
        Assn.list headArr heads *
        Assn.list tailArr tails *
        Assn.list state [pis.length, curM, tankPtr]
  post := fun (n, nCap, pis, nexts, heads, tails, buckets, curM, tankPtr, v) args r =>
    ⨆ (piArr : ℕ) (nextArr : ℕ) (headArr : ℕ) (tailArr : ℕ) (state : ℕ),
      let x := pis.length
      let t := tails.getD v 0
      let nexts' := addVertNexts nexts t x
      let heads' := if t = 0 then heads.set v (x + 1) else heads
      let tails' := tails.set v (x + 1)
      let buckets' := Function.update buckets v (buckets v ++ [x])
      ⌜args = [piArr, nextArr, headArr, tailArr, state, v] ∧ r = x ∧
        ValidBuckets n nexts' heads' tails' buckets' ∧
        (∀ u < n, ∀ z ∈ buckets' u, z < x + 1) ∧
        (∀ z < x, (∀ y ∈ buckets v, z ≠ y) → nexts'.getD z 0 = nexts.getD z 0)⌝ *
        Assn.list piArr ((pis ++ [v]) ++ List.replicate (nCap - (x + 1)) 0) *
        Assn.list nextArr nexts' *
        Assn.list headArr heads' *
        Assn.list tailArr tails' *
        Assn.list state [x + 1, curM, tankPtr]

private theorem validBuckets_addVert {n nCap : ℕ} {pis nexts heads tails : List ℕ}
    {buckets : ℕ → List ℕ} {v : ℕ}
    (hv : v < n) (hx : pis.length < nCap) (hnl : nexts.length = nCap)
    (hvb : ValidBuckets n nexts heads tails buckets)
    (hlt : ∀ u < n, ∀ z ∈ buckets u, z < pis.length) :
    let x := pis.length
    let t := tails.getD v 0
    let nexts' := addVertNexts nexts t x
    let heads' := if t = 0 then heads.set v (x + 1) else heads
    let tails' := tails.set v (x + 1)
    let buckets' := Function.update buckets v (buckets v ++ [x])
    ValidBuckets n nexts' heads' tails' buckets' ∧
      (∀ u < n, ∀ z ∈ buckets' u, z < x + 1) ∧
      (∀ z < x, (∀ y ∈ buckets v, z ≠ y) → nexts'.getD z 0 = nexts.getD z 0) := by
  intro x t nexts' heads' tails' buckets'
  have hhl : heads.length = n := hvb.1
  have htl : tails.length = n := hvb.2.1
  have hx_not : ∀ u < n, x ∉ buckets u := fun u hu hmem => by
    have := hlt u hu x hmem; omega
  have hchain_v := (hvb.2.2.1 v hv).1
  have hnd_v := (hvb.2.2.1 v hv).2
  have hnexts'_len : nexts'.length = nCap := by rw [length_addVertNexts, hnl]
  have hpres : ∀ z < x, (∀ y ∈ buckets v, z ≠ y) → nexts'.getD z 0 = nexts.getD z 0 := by
    intro z hz hne
    dsimp only [nexts', addVertNexts]
    split_ifs with ht0
    · rw [getD_set_nat (by omega) (by omega)]; simp [show z ≠ x by omega]
    · have ⟨_, ht_mem, ht_lt, _⟩ := hchain_v.tail_pos_mem ht0
      have hz_ne_t : z ≠ t - 1 := hne (t - 1) ht_mem
      rw [getD_set_nat (by simp [hnl]; omega) (by simp [hnl]; omega)]
      simp only [hz_ne_t, ↓reduceIte]
      rw [getD_set_nat (by omega) (by omega)]; simp [show z ≠ x by omega]
  refine ⟨⟨by dsimp [heads']; split_ifs <;> simp [hhl], by simp [tails', htl], ?_, ?_⟩, ?_, hpres⟩
  · intro u hu
    by_cases huv : u = v
    · subst huv
      have hbu : buckets' u = buckets u ++ [x] := Function.update_self _ _ _
      rw [hbu]
      have hnd' : (buckets u ++ [x]).Nodup := by
        rw [List.nodup_append]
        refine ⟨hnd_v, List.nodup_singleton x, fun a ha b hb => ?_⟩
        simp only [List.mem_singleton] at hb; subst hb
        intro heq; subst heq; exact hx_not u hu ha
      refine ⟨?_, hnd'⟩
      have happ := hchain_v.append_singleton hnd_v (by omega) (hx_not u hu)
      dsimp only [heads', tails', nexts', addVertNexts]
      rw [getD_set_nat (by omega) (by omega)]; simp only [↓reduceIte]
      by_cases ht0 : t = 0
      · have ht0' : tails.getD u 0 = 0 := ht0
        simp only [ht0, ht0', ↓reduceIte] at happ ⊢
        rw [getD_set_nat (by omega) (by omega)]; simp only [↓reduceIte]
        exact happ
      · have ht0' : tails.getD u 0 ≠ 0 := ht0
        simp only [ht0, ht0', ↓reduceIte] at happ ⊢
        exact happ
    · have hbu : buckets' u = buckets u := Function.update_of_ne huv _ _
      rw [hbu]
      have hhd_eq : heads'.getD u 0 = heads.getD u 0 := by
        dsimp only [heads']; split_ifs
        · rw [getD_set_nat (by omega) (by omega)]; simp [huv]
        · rfl
      have htl_eq : tails'.getD u 0 = tails.getD u 0 := by
        dsimp only [tails']; rw [getD_set_nat (by omega) (by omega)]; simp [huv]
      rw [hhd_eq, htl_eq]
      refine ⟨(hvb.2.2.1 u hu).1.mono (by omega) fun z hz => ?_, (hvb.2.2.1 u hu).2⟩
      exact hpres z (hlt u hu z hz) fun y hy heq => hvb.2.2.2 u hu v hv huv z hz (heq ▸ hy)
  · intro v₁ hv₁ v₂ hv₂ hne z hz₁ hz₂
    dsimp only [buckets'] at hz₁ hz₂
    by_cases h1 : v₁ = v
    · subst h1
      rw [Function.update_self] at hz₁
      rw [Function.update_of_ne (Ne.symm hne)] at hz₂
      rcases List.mem_append.1 hz₁ with hmem | hsing
      · exact hvb.2.2.2 v₁ hv₁ v₂ hv₂ hne z hmem hz₂
      · simp only [List.mem_singleton] at hsing; subst hsing
        exact hx_not v₂ hv₂ hz₂
    · rw [Function.update_of_ne h1] at hz₁
      by_cases h2 : v₂ = v
      · subst h2
        rw [Function.update_self] at hz₂
        rcases List.mem_append.1 hz₂ with hmem | hsing
        · exact hvb.2.2.2 v₁ hv₁ v₂ hv₂ hne z hz₁ hmem
        · simp only [List.mem_singleton] at hsing; subst hsing
          exact hx_not v₁ hv₁ hz₁
      · rw [Function.update_of_ne h2] at hz₂
        exact hvb.2.2.2 v₁ hv₁ v₂ hv₂ hne z hz₁ hz₂
  · intro u hu z hz
    dsimp only [buckets'] at hz
    by_cases huv : u = v
    · subst huv
      rw [Function.update_self] at hz
      rcases List.mem_append.1 hz with hmem | hsing
      · have := hlt u hu z hmem; omega
      · simp only [List.mem_singleton] at hsing; omega
    · rw [Function.update_of_ne huv] at hz
      have := hlt u hu z hz; omega

theorem arenaAddVert_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some arenaAddVert) :
    Meets w p f ((arenaAddVertSpec w).withCost fun _ _ => 110) := by
  sep_enter ⟨n, nCap, pis, nexts, heads, tails, buckets, curM, tankPtr, v⟩
    with hv hx hnl hvb hlt hncap hw1
  have hhl : heads.length = n := hvb.1
  have htl : tails.length = n := hvb.2.1
  have hpost := validBuckets_addVert hv hx hnl hvb hlt
  have hpi_len : (pis ++ List.replicate (nCap - pis.length) 0).length = nCap := by simp; omega
  have ht_eq : tails[v]'(by omega) = tails.getD v 0 := (List.getD_eq_getElem _ _ (by omega)).symm
  sep_step
  have hx_val : x = pis.length := by simpa using hx_1
  subst hx_val
  sep_step; sep_step; sep_step; sep_step; sep_step
  · have ht0 : tails.getD v 0 = 0 := by rw [← ht_eq]; exact hcond
    sep_run
    · exact set_append_replicate hx
    · simp only [addVertNexts, ht0, ↓reduceIte]
    · simp only [ht0, ↓reduceIte]
    · exact hpost.1
    · exact hpost.2.1
    · exact hpost.2.2
  · have ht_ne : tails.getD v 0 ≠ 0 := by rw [← ht_eq]; exact hcond
    have ⟨ht_ge1, _, ht_lt, _⟩ := (hvb.2.2.1 v hv).1.tail_pos_mem ht_ne
    have ht_lt_len : tails[v] - 1 < (nexts.set pis.length 0).length := by
      rw [ht_eq, List.length_set]; exact ht_lt
    sep_run
    · exact set_append_replicate hx
    · subst htm1; rw [ht_eq]; simp only [addVertNexts, ht_ne, ↓reduceIte]
    · simp only [ht_ne, ↓reduceIte]
    · exact hpost.1
    · exact hpost.2.1
    · exact hpost.2.2

theorem arenaAddVert_meetsO {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some arenaAddVert) :
    MeetsO w p f (arenaAddVertSpec w) fun _ _ => 1 :=
  MeetsO.of_meets (arenaAddVert_meets hp) (by wram_dominated)

/-! ## `arenaAddEdge` (`O(1)`) -/

/-- Append weighted edge `(u', v', wt)` to the global edge arrays and increment `state[1]`. -/
wram_def arenaAddEdge (edgeU, edgeV, edgeW, state, u', v', wt) {
  m := mem[state + 1]
  mem[edgeU + m] := u'
  mem[edgeV + m] := v'
  mem[edgeW + m] := wt
  mem[state + 1] := m + 1
  return 0
}

def arenaAddEdgeSpec (w : ℕ) :
    Spec (ℕ × ℕ × List (ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (mCap, curN, edges, tankPtr, u', v', wt) args =>
    ⨆ (edgeU : ℕ) (edgeV : ℕ) (edgeW : ℕ) (state : ℕ),
      ⌜args = [edgeU, edgeV, edgeW, state, u', v', wt] ∧
        edges.length < mCap ∧ mCap < 2 ^ w ∧
        u' < 2 ^ w ∧ v' < 2 ^ w ∧ wt < 2 ^ w ∧ 1 < 2 ^ w⌝ *
        Assn.list edgeU (edges.map (·.1) ++ List.replicate (mCap - edges.length) 0) *
        Assn.list edgeV (edges.map (·.2.1) ++ List.replicate (mCap - edges.length) 0) *
        Assn.list edgeW (edges.map (·.2.2) ++ List.replicate (mCap - edges.length) 0) *
        Assn.list state [curN, edges.length, tankPtr]
  post := fun (mCap, curN, edges, tankPtr, u', v', wt) args r =>
    ⨆ (edgeU : ℕ) (edgeV : ℕ) (edgeW : ℕ) (state : ℕ),
      let edges' := edges ++ [(u', v', wt)]
      ⌜args = [edgeU, edgeV, edgeW, state, u', v', wt] ∧ r = 0⌝ *
        Assn.list edgeU (edges'.map (·.1) ++ List.replicate (mCap - edges'.length) 0) *
        Assn.list edgeV (edges'.map (·.2.1) ++ List.replicate (mCap - edges'.length) 0) *
        Assn.list edgeW (edges'.map (·.2.2) ++ List.replicate (mCap - edges'.length) 0) *
        Assn.list state [curN, edges'.length, tankPtr]

theorem arenaAddEdge_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some arenaAddEdge) :
    Meets w p f ((arenaAddEdgeSpec w).withCost fun _ _ => 70) := by
  sep_enter ⟨mCap, curN, edges, tankPtr, u', v', wt⟩ with hm hmcap hu hv hwt hw1
  have hl1 : (edges.map (fun e : ℕ × ℕ × ℕ => e.1) ++ List.replicate (mCap - edges.length) 0).length = mCap := by simp; omega
  have hl2 : (edges.map (fun e : ℕ × ℕ × ℕ => e.2.1) ++ List.replicate (mCap - edges.length) 0).length = mCap := by simp; omega
  have hl3 : (edges.map (fun e : ℕ × ℕ × ℕ => e.2.2) ++ List.replicate (mCap - edges.length) 0).length = mCap := by simp; omega
  sep_step
  have hm_val : m = edges.length := by simpa using hm_1
  subst hm_val
  sep_run
  · have h1 := set_append_replicate (xs := edges.map (fun e : ℕ × ℕ × ℕ => e.1)) (cap := mCap) (v := u') (by simp; omega)
    simpa [List.length_map] using h1
  · have h2 := set_append_replicate (xs := edges.map (fun e : ℕ × ℕ × ℕ => e.2.1)) (cap := mCap) (v := v') (by simp; omega)
    simpa [List.length_map] using h2
  · have h3 := set_append_replicate (xs := edges.map (fun e : ℕ × ℕ × ℕ => e.2.2)) (cap := mCap) (v := wt) (by simp; omega)
    simpa [List.length_map] using h3

theorem arenaAddEdge_meetsO {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some arenaAddEdge) :
    MeetsO w p f (arenaAddEdgeSpec w) fun _ _ => 1 :=
  MeetsO.of_meets (arenaAddEdge_meets hp) (by wram_dominated)

/-! ## `arenaDetach` and `arenaMerge` (`O(|xs| + 1)`) -/

/-- Save `(head[v], tail[v])` into `(savedH[k], savedT[k])` and zero `head[v], tail[v]`
for every `v = xs[k]` (`0 ≤ k < len`). -/
wram_def arenaDetach (headArr, tailArr, xs, len, savedH, savedT) {
  for k in 0 .. len {
    v := mem[xs + k]
    mem[savedH + k] := mem[headArr + v]
    mem[savedT + k] := mem[tailArr + v]
    mem[headArr + v] := 0
    mem[tailArr + v] := 0
  }
  return 0
}

private def detachPrefixArr (arr xs : List ℕ) (k : ℕ) : List ℕ :=
  (List.range arr.length).map fun v => if v ∈ xs.take k then 0 else arr.getD v 0

@[simp, sep_len] private theorem length_detachPrefixArr (arr xs : List ℕ) (k : ℕ) :
    (detachPrefixArr arr xs k).length = arr.length := by
  simp [detachPrefixArr]

private theorem detachPrefixArr_zero (arr xs : List ℕ) : detachPrefixArr arr xs 0 = arr := by
  refine List.ext_getElem (by simp) fun j _ h2 => ?_
  simp only [detachPrefixArr, List.take_zero, List.not_mem_nil, ↓reduceIte,
    List.getElem_map, List.getElem_range]
  exact List.getD_eq_getElem arr 0 h2

private theorem detachPrefixArr_getElem_fresh {arr xs : List ℕ} (hnd : xs.Nodup)
    {k : ℕ} (hk : k < xs.length) (hvk : xs[k] < arr.length) :
    (detachPrefixArr arr xs k)[xs[k]]'(by simp [hvk]) = arr.getD xs[k] 0 := by
  have hnot : xs[k] ∉ xs.take k := by
    intro hmem
    obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hmem
    have hj_lt : j < k := by simp at hj; omega
    rw [List.getElem_take] at hget
    have := (List.nodup_iff_injective_getElem.1 hnd) (a₁ := ⟨j, by omega⟩) (a₂ := ⟨k, hk⟩) hget
    have : j = k := Fin.mk.inj this
    omega
  simp [detachPrefixArr, hnot]

private theorem detachPrefixArr_set {arr xs : List ℕ} {k : ℕ} (hk : k < xs.length) :
    (detachPrefixArr arr xs k).set xs[k] 0 = detachPrefixArr arr xs (k + 1) := by
  refine List.ext_getElem (by simp) fun j hj1 _ => ?_
  simp only [List.length_set, length_detachPrefixArr] at hj1
  simp only [List.getElem_set, detachPrefixArr, List.getElem_map, List.getElem_range,
    List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.mem_append,
    List.mem_singleton]
  by_cases hxj : xs[k] = j
  · subst hxj; simp
  · have hjx : j ≠ xs[k] := Ne.symm hxj
    simp [hxj, hjx]

private def savedPrefixArr (arr xs : List ℕ) (k : ℕ) : List ℕ :=
  (xs.take k).map (fun v => arr.getD v 0) ++ List.replicate (xs.length - k) 0

@[simp, sep_len] private theorem length_savedPrefixArr (arr xs : List ℕ) {k : ℕ} (hk : k ≤ xs.length) :
    (savedPrefixArr arr xs k).length = xs.length := by
  simp [savedPrefixArr]; omega

private theorem savedPrefixArr_zero (arr xs : List ℕ) :
    savedPrefixArr arr xs 0 = List.replicate xs.length 0 := by
  simp [savedPrefixArr]

private theorem savedPrefixArr_set {arr xs : List ℕ} {k : ℕ} (hk : k < xs.length) :
    (savedPrefixArr arr xs k).set k (arr.getD xs[k] 0) = savedPrefixArr arr xs (k + 1) := by
  have h1 := set_append_replicate (xs := (xs.take k).map fun v => arr.getD v 0)
    (cap := xs.length) (v := arr.getD xs[k] 0) (by simp; omega)
  have hlen : ((xs.take k).map fun v => arr.getD v 0).length = k := by simp; omega
  rw [hlen] at h1
  unfold savedPrefixArr
  rw [h1, List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.map_append]
  simp

def arenaDetachSpec (w : ℕ) : Spec (ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (n, heads, tails, xs) args =>
    ⨆ (headArr : ℕ) (tailArr : ℕ) (xsPtr : ℕ) (savedH : ℕ) (savedT : ℕ),
      ⌜args = [headArr, tailArr, xsPtr, xs.length, savedH, savedT] ∧
        heads.length = n ∧ tails.length = n ∧ xs.Nodup ∧ (∀ v ∈ xs, v < n) ∧ 1 < 2 ^ w⌝ *
        Assn.list headArr heads *
        Assn.list tailArr tails *
        Assn.list xsPtr xs *
        Assn.list savedH (List.replicate xs.length 0) *
        Assn.list savedT (List.replicate xs.length 0)
  post := fun (n, heads, tails, xs) args r =>
    ⨆ (headArr : ℕ) (tailArr : ℕ) (xsPtr : ℕ) (savedH : ℕ) (savedT : ℕ),
      let heads' := (List.range n).map fun v => if v ∈ xs then 0 else heads.getD v 0
      let tails' := (List.range n).map fun v => if v ∈ xs then 0 else tails.getD v 0
      let sH := xs.map fun v => heads.getD v 0
      let sT := xs.map fun v => tails.getD v 0
      ⌜args = [headArr, tailArr, xsPtr, xs.length, savedH, savedT] ∧ r = 0⌝ *
        Assn.list headArr heads' *
        Assn.list tailArr tails' *
        Assn.list xsPtr xs *
        Assn.list savedH sH *
        Assn.list savedT sT

theorem arenaDetach_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some arenaDetach) :
    Meets w p f ((arenaDetachSpec w).withCost fun x _ => 60 * x.2.2.2.length + 20) := by
  sep_enter ⟨n, heads, tails, xs⟩ with hhl htl hnd hlt hw1
  sep_apply (congrArg (Assn.list headArr) (detachPrefixArr_zero heads xs).symm)
  sep_apply (congrArg (Assn.list tailArr) (detachPrefixArr_zero tails xs).symm)
  sep_apply (congrArg (Assn.list savedH) (savedPrefixArr_zero heads xs).symm)
  sep_apply (congrArg (Assn.list savedT) (savedPrefixArr_zero tails xs).symm)
  sep_for (fun k (v : ℕ) =>
    ⟨[headArr, tailArr, xsPtr, xs.length, savedH, savedT, k, v],
     k ≤ xs.length, 50 * (xs.length - k) + 5,
     [Assn.list headArr (detachPrefixArr heads xs k),
      Assn.list tailArr (detachPrefixArr tails xs k),
      Assn.list xsPtr xs,
      Assn.list savedH (savedPrefixArr heads xs k),
      Assn.list savedT (savedPrefixArr tails xs k)]⟩) with v
  · have hvk : xs[k] < n := hlt xs[k] (List.getElem_mem hhi)
    have hsHl : (savedPrefixArr heads xs k).length = xs.length := length_savedPrefixArr _ _ (le_of_lt hhi)
    have hsTl : (savedPrefixArr tails xs k).length = xs.length := length_savedPrefixArr _ _ (le_of_lt hhi)
    have hgh := detachPrefixArr_getElem_fresh (arr := heads) hnd hhi (by omega)
    have hgt := detachPrefixArr_getElem_fresh (arr := tails) hnd hhi (by omega)
    sep_run
    · exact detachPrefixArr_set hhi
    · exact detachPrefixArr_set hhi
    · rw [hgh]; exact savedPrefixArr_set hhi
    · rw [hgt]; exact savedPrefixArr_set hhi
  · sep_run
    · simp [detachPrefixArr, hhl]
    · simp [detachPrefixArr, htl]
    · simp [savedPrefixArr]
    · simp [savedPrefixArr]

theorem arenaDetach_meetsO {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some arenaDetach) :
    MeetsO w p f (arenaDetachSpec w) fun x _ => x.2.2.2.length + 1 :=
  MeetsO.of_meets (arenaDetach_meets hp) (by wram_dominated)

/-- Helper: detaching `xs` preserves `ValidBuckets` on the remaining buckets and keeps saved
chains valid in `nexts`. -/
theorem validBuckets_detach {n : ℕ} {nexts heads tails xs : List ℕ} {buckets : ℕ → List ℕ}
    (hvb : ValidBuckets n nexts heads tails buckets) :
    let heads' := (List.range n).map fun v => if v ∈ xs then 0 else heads.getD v 0
    let tails' := (List.range n).map fun v => if v ∈ xs then 0 else tails.getD v 0
    let buckets' := fun v => if v ∈ xs then [] else buckets v
    ValidBuckets n nexts heads' tails' buckets' ∧
      (∀ k < xs.length, xs.getD k 0 < n →
        Chain nexts ((xs.map fun v => heads.getD v 0).getD k 0)
          ((xs.map fun v => tails.getD v 0).getD k 0) (buckets (xs.getD k 0))) := by
  intro heads' tails' buckets'
  refine ⟨⟨by simp [heads'], by simp [tails'], ?_, ?_⟩, ?_⟩
  · intro v hv
    have hhv : heads'.getD v 0 = if v ∈ xs then 0 else heads.getD v 0 := by
      rw [List.getD_eq_getElem _ _ (by simp [heads', hv])]; simp [heads']
    have htv : tails'.getD v 0 = if v ∈ xs then 0 else tails.getD v 0 := by
      rw [List.getD_eq_getElem _ _ (by simp [tails', hv])]; simp [tails']
    rw [hhv, htv]; dsimp only [buckets']
    split_ifs
    · exact ⟨⟨rfl, rfl⟩, List.nodup_nil⟩
    · exact hvb.2.2.1 v hv
  · intro v₁ hv₁ v₂ hv₂ hne x hx₁ hx₂
    dsimp only [buckets'] at hx₁ hx₂
    split_ifs at hx₁ hx₂
    · simp at hx₁
    · simp at hx₁
    · simp at hx₂
    · exact hvb.2.2.2 v₁ hv₁ v₂ hv₂ hne x hx₁ hx₂
  · intro k hk hlt
    rw [List.getD_eq_getElem _ _ (by simp [hk]), List.getD_eq_getElem _ _ (by simp [hk]),
      List.getElem_map, List.getElem_map, ← List.getD_eq_getElem xs 0 hk]
    exact (hvb.2.2.1 _ hlt).1

/-! ## `arenaMerge` (`O(|xs| + 1)`) -/

/-- Concatenate each saved chain `(savedH[k], savedT[k])` onto `(head[xs[k]], tail[xs[k]])`
for `k = 0 .. len - 1`. -/
wram_def arenaMerge (nextArr, headArr, tailArr, xs, len, savedH, savedT) {
  for k in 0 .. len {
    v := mem[xs + k]
    h2 := mem[savedH + k]
    t2 := mem[savedT + k]
    if h2 {
      t1 := mem[tailArr + v]
      if t1 == 0 {
        mem[headArr + v] := h2
        mem[tailArr + v] := t2
      } else {
        tm1 := t1 - 1
        mem[nextArr + tm1] := h2
        mem[tailArr + v] := t2
      }
    }
  }
  return 0
}

/-- Bundled post-state of `arenaMerge` (single existential witness). -/
structure MergeRes where
  nexts : List ℕ
  heads : List ℕ
  tails : List ℕ

/-- Invariant relating `(nexts, heads, tails)` after merging the first `k` entries of `xs`. -/
def MergeStateInv (n nCap : ℕ) (nexts0 : List ℕ) (xs sH sT : List ℕ)
    (b1 b2 : ℕ → List ℕ) (k : ℕ) (res : MergeRes) : Prop :=
  res.nexts.length = nCap ∧
  ValidBuckets n res.nexts res.heads res.tails
    (fun v => if v ∈ xs.take k then b1 v ++ b2 v else b1 v) ∧
  (∀ j, k ≤ j → j < xs.length →
    Chain res.nexts (sH.getD j 0) (sT.getD j 0) (b2 (xs.getD j 0))) ∧
  (∀ z < nCap, (∀ v ∈ xs.take k, z ∉ b1 v) → res.nexts.getD z 0 = nexts0.getD z 0)

def arenaMergeSpec (w : ℕ) :
    Spec (ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ ×
      (ℕ → List ℕ) × (ℕ → List ℕ)) where
  pre := fun (n, nCap, nexts0, heads0, tails0, xs, sH, sT, b1, b2) args =>
    ⨆ (nextArr : ℕ) (headArr : ℕ) (tailArr : ℕ) (xsPtr : ℕ) (savedH : ℕ) (savedT : ℕ),
      ⌜args = [nextArr, headArr, tailArr, xsPtr, xs.length, savedH, savedT] ∧
        nexts0.length = nCap ∧ xs.Nodup ∧ (∀ v ∈ xs, v < n) ∧
        sH.length = xs.length ∧ sT.length = xs.length ∧
        ValidBuckets n nexts0 heads0 tails0 b1 ∧
        (∀ j < xs.length,
          Chain nexts0 (sH.getD j 0) (sT.getD j 0) (b2 (xs.getD j 0)) ∧
          (b2 (xs.getD j 0)).Nodup) ∧
        (∀ u < n, ∀ v ∈ xs, ∀ z ∈ b1 u, z ∉ b2 v) ∧
        (∀ v₁ ∈ xs, ∀ v₂ ∈ xs, v₁ ≠ v₂ → ∀ z ∈ b2 v₁, z ∉ b2 v₂) ∧
        1 < 2 ^ w⌝ *
        Assn.list nextArr nexts0 *
        Assn.list headArr heads0 *
        Assn.list tailArr tails0 *
        Assn.list xsPtr xs *
        Assn.list savedH sH *
        Assn.list savedT sT
  post := fun (n, nCap, nexts0, _heads0, _tails0, xs, sH, sT, b1, b2) args r =>
    ⨆ (nextArr : ℕ) (headArr : ℕ) (tailArr : ℕ) (xsPtr : ℕ) (savedH : ℕ) (savedT : ℕ)
      (res : MergeRes),
      ⌜args = [nextArr, headArr, tailArr, xsPtr, xs.length, savedH, savedT] ∧ r = 0 ∧
        res.nexts.length = nCap ∧
        ValidBuckets n res.nexts res.heads res.tails
          (fun v => if v ∈ xs then b1 v ++ b2 v else b1 v) ∧
        (∀ z < nCap, (∀ v ∈ xs, z ∉ b1 v) → res.nexts.getD z 0 = nexts0.getD z 0)⌝ *
        Assn.list nextArr res.nexts *
        Assn.list headArr res.heads *
        Assn.list tailArr res.tails *
        Assn.list xsPtr xs *
        Assn.list savedH sH *
        Assn.list savedT sT

private theorem mergeStateInv_step_zero {n nCap : ℕ} {nexts0 xs sH sT : List ℕ}
    {b1 b2 : ℕ → List ℕ} {k : ℕ} {res : MergeRes}
    (hinv : MergeStateInv n nCap nexts0 xs sH sT b1 b2 k res)
    (hk : k < xs.length) (hh2 : sH.getD k 0 = 0) :
    MergeStateInv n nCap nexts0 xs sH sT b1 b2 (k + 1) res := by
  have hch := hinv.2.2.1 k le_rfl hk
  have hb2_nil : b2 (xs.getD k 0) = [] := hch.head_eq_zero_iff.1 hh2
  have hget : xs.getD k 0 = xs[k] := List.getD_eq_getElem xs 0 hk
  rw [hget] at hb2_nil
  have hfun_eq : (fun v => if v ∈ xs.take (k + 1) then b1 v ++ b2 v else b1 v) =
      (fun v => if v ∈ xs.take k then b1 v ++ b2 v else b1 v) := by
    funext v
    have hmem_iff : v ∈ xs.take (k + 1) ↔ v ∈ xs.take k ∨ v = xs[k] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.mem_append,
        List.mem_singleton]
    by_cases hv : v ∈ xs.take k
    · have hv1 : v ∈ xs.take (k + 1) := hmem_iff.2 (Or.inl hv)
      simp [hv, hv1]
    · by_cases hvk : v = xs[k]
      · subst hvk
        have hv1 : xs[k] ∈ xs.take (k + 1) := hmem_iff.2 (Or.inr rfl)
        simp [hv, hv1, hb2_nil]
      · have hv1 : v ∉ xs.take (k + 1) := fun h => (hmem_iff.1 h).elim hv hvk
        simp [hv, hv1]
  refine ⟨hinv.1, hfun_eq ▸ hinv.2.1, fun j hj hjl => hinv.2.2.1 j (by omega) hjl,
    fun z hz hnot => hinv.2.2.2 z hz fun v hv => hnot v ?_⟩
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.mem_append]
  exact Or.inl hv

private theorem mergeStateInv_step_empty1 {n nCap : ℕ} {nexts0 xs sH sT : List ℕ}
    {b1 b2 : ℕ → List ℕ} {k : ℕ} {res : MergeRes}
    (hinv : MergeStateInv n nCap nexts0 xs sH sT b1 b2 k res)
    (hnd : xs.Nodup) (hlt : ∀ v ∈ xs, v < n)
    (hnd2 : (b2 (xs.getD k 0)).Nodup)
    (hdisj12 : ∀ u < n, ∀ v ∈ xs, ∀ z ∈ b1 u, z ∉ b2 v)
    (hdisj22 : ∀ v₁ ∈ xs, ∀ v₂ ∈ xs, v₁ ≠ v₂ → ∀ z ∈ b2 v₁, z ∉ b2 v₂)
    (hk : k < xs.length) (ht1 : res.tails.getD xs[k] 0 = 0) :
    MergeStateInv n nCap nexts0 xs sH sT b1 b2 (k + 1)
      ⟨res.nexts, res.heads.set xs[k] (sH.getD k 0), res.tails.set xs[k] (sT.getD k 0)⟩ := by
  have hvk : xs[k] < n := hlt xs[k] (List.getElem_mem hk)
  have hget : xs.getD k 0 = xs[k] := List.getD_eq_getElem xs 0 hk
  rw [hget] at hnd2
  have hnot_tk : xs[k] ∉ xs.take k := by
    intro hmem
    obtain ⟨j, hj, hgj⟩ := List.getElem_of_mem hmem
    have hj_lt : j < k := by simp at hj; omega
    rw [List.getElem_take] at hgj
    have := (List.nodup_iff_injective_getElem.1 hnd) (a₁ := ⟨j, by omega⟩) (a₂ := ⟨k, hk⟩) hgj
    have : j = k := Fin.mk.inj this; omega
  have hb1_nil : b1 xs[k] = [] := by
    have hch1 := (hinv.2.1.2.2.1 xs[k] hvk).1
    simp only [hnot_tk, ↓reduceIte] at hch1
    exact hch1.tail_eq_zero_iff.1 ht1
  have hhl : res.heads.length = n := hinv.2.1.1
  have htl : res.tails.length = n := hinv.2.1.2.1
  have hch2 := hinv.2.2.1 k le_rfl hk
  rw [hget] at hch2
  refine ⟨hinv.1, ⟨by simp [hhl], by simp [htl], ?_, ?_⟩,
    fun j hj hjl => hinv.2.2.1 j (by omega) hjl,
    fun z hz hnot => hinv.2.2.2 z hz fun v hv => hnot v (by
      rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.mem_append]
      exact Or.inl hv)⟩
  · intro u hu
    rw [getD_set_nat (by omega) (by omega), getD_set_nat (by omega) (by omega)]
    have hmem_iff : u ∈ xs.take (k + 1) ↔ u ∈ xs.take k ∨ u = xs[k] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.mem_append,
        List.mem_singleton]
    by_cases huk : u = xs[k]
    · subst huk
      have hv1 : xs[k] ∈ xs.take (k + 1) := hmem_iff.2 (Or.inr rfl)
      simp only [hv1, ↓reduceIte, hb1_nil, List.nil_append]
      exact ⟨hch2, hnd2⟩
    · have hiff : u ∈ xs.take (k + 1) ↔ u ∈ xs.take k := by simp [hmem_iff, huk]
      simp only [huk, ↓reduceIte, hiff]
      exact hinv.2.1.2.2.1 u hu
  · intro v₁ hv₁ v₂ hv₂ hne z hz₁ hz₂
    have hmem_case : ∀ v < n,
        z ∈ (if v ∈ xs.take (k + 1) then b1 v ++ b2 v else b1 v) →
        (z ∈ b1 v) ∨ (v ∈ xs ∧ z ∈ b2 v) := by
      intro v _ hz
      split_ifs at hz with htk
      · rcases List.mem_append.1 hz with h1 | h2
        · exact Or.inl h1
        · exact Or.inr ⟨List.mem_of_mem_take htk, h2⟩
      · exact Or.inl hz
    rcases hmem_case v₁ hv₁ hz₁ with h1 | ⟨hm1, h2⟩ <;>
    rcases hmem_case v₂ hv₂ hz₂ with h3 | ⟨hm2, h4⟩
    · have hvb1 : ∀ v < n, z ∈ b1 v → z ∈ (if v ∈ xs.take k then b1 v ++ b2 v else b1 v) := by
        intro v _ hz; split_ifs <;> simp [hz]
      exact hinv.2.1.2.2.2 v₁ hv₁ v₂ hv₂ hne z (hvb1 v₁ hv₁ h1) (hvb1 v₂ hv₂ h3)
    · exact hdisj12 v₁ hv₁ v₂ hm2 z h1 h4
    · exact hdisj12 v₂ hv₂ v₁ hm1 z h3 h2
    · exact hdisj22 v₁ hm1 v₂ hm2 hne z h2 h4

private theorem mergeStateInv_step_nonempty {n nCap : ℕ} {nexts0 xs sH sT : List ℕ}
    {b1 b2 : ℕ → List ℕ} {k : ℕ} {res : MergeRes}
    (hinv : MergeStateInv n nCap nexts0 xs sH sT b1 b2 k res)
    (hnd : xs.Nodup) (hlt : ∀ v ∈ xs, v < n)
    (hnd2 : (b2 (xs.getD k 0)).Nodup)
    (hdisj12 : ∀ u < n, ∀ v ∈ xs, ∀ z ∈ b1 u, z ∉ b2 v)
    (hdisj22 : ∀ v₁ ∈ xs, ∀ v₂ ∈ xs, v₁ ≠ v₂ → ∀ z ∈ b2 v₁, z ∉ b2 v₂)
    (hk : k < xs.length) (hh2 : sH.getD k 0 ≠ 0) (ht1 : res.tails.getD xs[k] 0 ≠ 0) :
    let t1 := res.tails.getD xs[k] 0
    MergeStateInv n nCap nexts0 xs sH sT b1 b2 (k + 1)
      ⟨res.nexts.set (t1 - 1) (sH.getD k 0), res.heads, res.tails.set xs[k] (sT.getD k 0)⟩ := by
  intro t1
  have hvk : xs[k] < n := hlt xs[k] (List.getElem_mem hk)
  have hget : xs.getD k 0 = xs[k] := List.getD_eq_getElem xs 0 hk
  rw [hget] at hnd2
  have hnot_tk : xs[k] ∉ xs.take k := by
    intro hmem
    obtain ⟨j, hj, hgj⟩ := List.getElem_of_mem hmem
    have hj_lt : j < k := by simp at hj; omega
    rw [List.getElem_take] at hgj
    have := (List.nodup_iff_injective_getElem.1 hnd) (a₁ := ⟨j, by omega⟩) (a₂ := ⟨k, hk⟩) hgj
    have : j = k := Fin.mk.inj this; omega
  have hhl : res.heads.length = n := hinv.2.1.1
  have htl : res.tails.length = n := hinv.2.1.2.1
  have hch1 := (hinv.2.1.2.2.1 xs[k] hvk).1
  have hnd1 := (hinv.2.1.2.2.1 xs[k] hvk).2
  simp only [hnot_tk, ↓reduceIte] at hch1 hnd1
  have ⟨_, ht1_mem, ht1_lt, _⟩ := hch1.tail_pos_mem ht1
  change t1 - 1 ∈ b1 xs[k] at ht1_mem
  change t1 - 1 < res.nexts.length at ht1_lt
  have hch2 := hinv.2.2.1 k le_rfl hk
  rw [hget] at hch2
  have hdisj_k : ∀ a ∈ b1 xs[k], a ∉ b2 xs[k] :=
    hdisj12 xs[k] hvk xs[k] (List.getElem_mem hk)
  have hconcat := hch1.concat hch2 hnd1 hdisj_k ht1 hh2
  have hnd_app : (b1 xs[k] ++ b2 xs[k]).Nodup := by
    rw [List.nodup_append]
    exact ⟨hnd1, hnd2, fun a ha b hb heq => hdisj_k a ha (heq ▸ hb)⟩
  refine ⟨by simp [hinv.1], ⟨hhl, by simp [htl], ?_, ?_⟩, ?_, ?_⟩
  · intro u hu
    rw [getD_set_nat (by omega) (by omega)]
    have hmem_iff : u ∈ xs.take (k + 1) ↔ u ∈ xs.take k ∨ u = xs[k] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.mem_append,
        List.mem_singleton]
    by_cases huk : u = xs[k]
    · subst huk
      have hv1 : xs[k] ∈ xs.take (k + 1) := hmem_iff.2 (Or.inr rfl)
      simp only [hv1, ↓reduceIte]
      exact ⟨hconcat, hnd_app⟩
    · have hiff : u ∈ xs.take (k + 1) ↔ u ∈ xs.take k := by simp [hmem_iff, huk]
      simp only [huk, ↓reduceIte, hiff]
      have hchu := (hinv.2.1.2.2.1 u hu).1
      refine ⟨hchu.mono (by simp) fun z hz => ?_, (hinv.2.1.2.2.1 u hu).2⟩
      have hzne : z ≠ t1 - 1 := by
        intro heq; subst heq
        have ht1_in : t1 - 1 ∈ (if xs[k] ∈ xs.take k then b1 xs[k] ++ b2 xs[k] else b1 xs[k]) := by
          simp [hnot_tk, ht1_mem]
        exact hinv.2.1.2.2.2 u hu xs[k] hvk huk (t1 - 1) hz ht1_in
      rw [getD_set_nat ht1_lt (hchu.mem_lt z hz)]; simp only [hzne, ↓reduceIte]
  · intro v₁ hv₁ v₂ hv₂ hne z hz₁ hz₂
    have hmem_case : ∀ v < n,
        z ∈ (if v ∈ xs.take (k + 1) then b1 v ++ b2 v else b1 v) →
        (z ∈ b1 v) ∨ (v ∈ xs ∧ z ∈ b2 v) := by
      intro v _ hz
      split_ifs at hz with htk
      · rcases List.mem_append.1 hz with h1 | h2
        · exact Or.inl h1
        · exact Or.inr ⟨List.mem_of_mem_take htk, h2⟩
      · exact Or.inl hz
    rcases hmem_case v₁ hv₁ hz₁ with h1 | ⟨hm1, h2⟩ <;>
    rcases hmem_case v₂ hv₂ hz₂ with h3 | ⟨hm2, h4⟩
    · have hvb1 : ∀ v < n, z ∈ b1 v → z ∈ (if v ∈ xs.take k then b1 v ++ b2 v else b1 v) := by
        intro v _ hz; split_ifs <;> simp [hz]
      exact hinv.2.1.2.2.2 v₁ hv₁ v₂ hv₂ hne z (hvb1 v₁ hv₁ h1) (hvb1 v₂ hv₂ h3)
    · exact hdisj12 v₁ hv₁ v₂ hm2 z h1 h4
    · exact hdisj12 v₂ hv₂ v₁ hm1 z h3 h2
    · exact hdisj22 v₁ hm1 v₂ hm2 hne z h2 h4
  · intro j hj hjl
    have hcj := hinv.2.2.1 j (by omega) hjl
    refine hcj.mono (by simp) fun z hz => ?_
    have hzne : z ≠ t1 - 1 := by
      intro heq; subst heq
      have hxj_mem : xs.getD j 0 ∈ xs := by
        rw [List.getD_eq_getElem xs 0 hjl]; exact List.getElem_mem hjl
      exact hdisj12 xs[k] hvk (xs.getD j 0) hxj_mem (t1 - 1) ht1_mem hz
    rw [getD_set_nat ht1_lt (hcj.mem_lt z hz)]; simp only [hzne, ↓reduceIte]
  · intro z hz hnot
    have hnl' : res.nexts.length = nCap := hinv.1
    have hzne : z ≠ t1 - 1 := fun heq => hnot xs[k] (by
      rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.mem_append,
        List.mem_singleton]; exact Or.inr rfl) (heq ▸ ht1_mem)
    rw [getD_set_nat ht1_lt (by omega)]; simp only [hzne, ↓reduceIte]
    exact hinv.2.2.2 z hz fun v hv => hnot v (by
      rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.mem_append]
      exact Or.inl hv)

theorem arenaMerge_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some arenaMerge) :
    Meets w p f ((arenaMergeSpec w).withCost fun x _ => 100 * x.2.2.2.2.2.1.length + 25) := by
  sep_enter ⟨n, nCap, nexts0, heads0, tails0, xs, sH, sT, b1, b2⟩
    with hnl hnd hlt hsH hsT hvb hch2 hdisj12 hdisj22 hw1
  have hinv0 : MergeStateInv n nCap nexts0 xs sH sT b1 b2 0 ⟨nexts0, heads0, tails0⟩ :=
    ⟨hnl, by simpa using hvb, fun j _ hj => (hch2 j hj).1, fun _ _ _ => rfl⟩
  sep_for (fun k (s : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ) =>
    ⟨[nextArr, headArr, tailArr, xsPtr, xs.length, savedH, savedT, k, s.1, s.2.1, s.2.2.1,
      s.2.2.2.1, s.2.2.2.2.1],
     k ≤ xs.length ∧
       MergeStateInv n nCap nexts0 xs sH sT b1 b2 k ⟨s.2.2.2.2.2.1, s.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2⟩,
     85 * (xs.length - k) + 5,
     [Assn.list nextArr s.2.2.2.2.2.1,
      Assn.list headArr s.2.2.2.2.2.2.1,
      Assn.list tailArr s.2.2.2.2.2.2.2,
      Assn.list xsPtr xs,
      Assn.list savedH sH,
      Assn.list savedT sT]⟩) with ⟨v, h2, t2, t1, tm1, nxt, hds, tls⟩
  · have hvk : xs[k] < n := hlt xs[k] (List.getElem_mem hhi)
    have hhl : hds.length = n := hinv_1.2.1.1
    have htl : tls.length = n := hinv_1.2.1.2.1
    have hrl : nxt.length = nCap := hinv_1.1
    have hsHk : sH[k]'(by omega) = sH.getD k 0 := (List.getD_eq_getElem _ _ (by omega)).symm
    have hsTk : sT[k]'(by omega) = sT.getD k 0 := (List.getD_eq_getElem _ _ (by omega)).symm
    sep_step; sep_step; sep_step; sep_step
    · -- `h2 != 0`
      have hh2_ne : sH.getD k 0 ≠ 0 := by rw [← hsHk]; exact hcond
      sep_step
      have ht1_eq : tls[xs[k]]'(by omega) = tls.getD xs[k] 0 :=
        (List.getD_eq_getElem _ _ (by omega)).symm
      sep_step
      · -- `t1 == 0`
        have ht1_0 : tls.getD xs[k] 0 = 0 := by rw [← ht1_eq, ← ht1_1]; exact hcond_1
        have hstep := mergeStateInv_step_empty1 (res := ⟨nxt, hds, tls⟩) hinv_1 hnd hlt
          (hch2 k hhi).2 hdisj12 hdisj22 hhi ht1_0
        sep_run
        rw [hsHk, hsTk]
        exact hstep
      · -- `t1 != 0`
        have ht1_ne : tls.getD xs[k] 0 ≠ 0 := by rw [← ht1_eq, ← ht1_1]; exact hcond_1
        have hnot_tk : xs[k] ∉ xs.take k := by
          intro hmem
          obtain ⟨j, hj, hgj⟩ := List.getElem_of_mem hmem
          have hj_lt : j < k := by simp at hj; omega
          rw [List.getElem_take] at hgj
          have := (List.nodup_iff_injective_getElem.1 hnd) (a₁ := ⟨j, by omega⟩) (a₂ := ⟨k, hhi⟩) hgj
          have : j = k := Fin.mk.inj this; omega
        have hch1 := (hinv_1.2.1.2.2.1 xs[k] hvk).1
        simp only [hnot_tk, ↓reduceIte] at hch1
        have ⟨ht1_ge1, _, ht1_lt, _⟩ := hch1.tail_pos_mem ht1_ne
        have ht1_lt' : t1_1 - 1 < nxt.length := by rw [ht1_1, ht1_eq]; exact ht1_lt
        have hstep := mergeStateInv_step_nonempty (res := ⟨nxt, hds, tls⟩) hinv_1 hnd hlt
          (hch2 k hhi).2 hdisj12 hdisj22 hhi hh2_ne ht1_ne
        sep_run
        rw [ht1_1, ht1_eq, hsHk, hsTk]
        exact hstep
    · -- `h2 == 0`
      have hh2_0 : sH.getD k 0 = 0 := by rw [← hsHk]; exact hcond
      have hstep := mergeStateInv_step_zero (res := ⟨nxt, hds, tls⟩) hinv_1 hhi hh2_0
      sep_run
  · sep_step
    sep_exists nextArr, headArr, tailArr, xsPtr, savedH, savedT, (⟨nxt, hds, tls⟩ : MergeRes)
    · exact hinv_1.1
    · simpa using hinv_1.2.1
    · simpa using hinv_1.2.2.2

theorem arenaMerge_meetsO {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some arenaMerge) :
    MeetsO w p f (arenaMergeSpec w) fun x _ => x.2.2.2.2.2.1.length + 1 :=
  MeetsO.of_meets (arenaMerge_meets hp) (by wram_dominated)

/-! ## Base case `|A| = 1`: `arenaBaseOne` (`O(G.outDeg v + 1)`) -/

/-- Base case `A = {v}`: allocate one vertex `x` projecting to `v`, set `repArr[v] := x`,
and scan `G.outEdges v` to emit `(x, x, w)` for any self-loop `(v, v, w) ∈ E(G)`. -/
wram_def arenaBaseOne (addVertP addEdgeP : ℕ)
    (oG, bG, wtG, piArr, nextArr, headArr, tailArr, repArr, edgeU, edgeV, edgeW, state, v) {
  x := addVertP(piArr, nextArr, headArr, tailArr, state, v)
  mem[repArr + v] := x
  lo := mem[oG + v]
  hi := mem[oG + v + 1]
  for e in lo .. hi {
    if mem[bG + e] == v {
      wt := mem[wtG + e]
      tmp := addEdgeP(edgeU, edgeV, edgeW, state, x, x, wt)
    }
  }
  return 0
}

/-- Self-loop edges of `v` in `G` mapped onto vertex `x` (in CSR out-edge order). -/
def selfLoopEdges (G : Graph) (v x k : ℕ) : List (ℕ × ℕ × ℕ) :=
  ((outEdges G v).take k).filterMap fun e => if e.1 = v then some (x, x, e.2.toNat) else none

private theorem selfLoopEdges_zero (G : Graph) (v x : ℕ) : selfLoopEdges G v x 0 = [] := by
  simp [selfLoopEdges]

private theorem selfLoopEdges_succ {G : Graph} {v x k : ℕ} (hk : k < (outEdges G v).length) :
    selfLoopEdges G v x (k + 1) =
      if (outEdges G v)[k].1 = v then
        selfLoopEdges G v x k ++ [(x, x, (outEdges G v)[k].2.toNat)]
      else
        selfLoopEdges G v x k := by
  unfold selfLoopEdges
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.filterMap_append]
  simp only [List.filterMap_cons, List.filterMap_nil]
  split_ifs <;> simp

theorem selfLoopEdges_full_perm {G : Graph} (_hv : G.IsValid) (_hn : G.IsNonneg) {v x : ℕ}
    (_hv_lt : v < G.n) :
    (selfLoopEdges G v x (G.outDeg v)).Perm
      ((compactInduce G {v} {v}).graph.edges.map fun e => (x + e.1, x + e.2.1, e.2.2.toNat)) := by
  have hlen : (outEdges G v).length = G.outDeg v := length_outEdges G v
  unfold selfLoopEdges
  rw [← hlen, List.take_length]
  have h1 : (outEdges G v).filterMap (fun e => if e.1 = v then some (x, x, e.2.toNat) else none) =
      G.edges.filterMap (fun e => if e.1 = v ∧ e.2.1 = v then some (x, x, e.2.2.toNat) else none) := by
    unfold outEdges
    rw [List.filterMap_map, List.filterMap_filter]
    apply List.filterMap_congr; intro e _
    simp only [Function.comp_apply, decide_eq_true_eq]
    by_cases h1 : e.1 = v <;> by_cases h2 : e.2.1 = v <;> simp [h1, h2]
  have hsort : ({v} : Finset ℕ).sort (· ≤ ·) = [v] := Finset.sort_singleton _ _
  have h2 : ((compactInduce G {v} {v}).graph.edges.map fun e => (x + e.1, x + e.2.1, e.2.2.toNat)) =
      G.edges.filterMap (fun e => if e.1 = v ∧ e.2.1 = v then some (x, x, e.2.2.toNat) else none) := by
    unfold compactInduce
    simp only [hsort, List.length_singleton, List.range_one, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.getD_cons_zero, Finset.mem_singleton, List.map_filterMap]
    apply List.filterMap_congr; intro e _
    by_cases h1 : e.1 = v <;> by_cases h2 : e.2.1 = v <;> simp [h1, h2]
  rw [h1, h2]

private theorem selfLoopEdges_mono_len {G : Graph} {v x k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    (selfLoopEdges G v x k₁).length ≤ (selfLoopEdges G v x k₂).length := by
  unfold selfLoopEdges
  have htake : (outEdges G v).take k₂ = (outEdges G v).take k₁ ++ ((outEdges G v).take k₂).drop k₁ := by
    conv_lhs => rw [← List.take_append_drop k₁ (List.take k₂ (outEdges G v)), List.take_take, Nat.min_eq_left h]
  rw [htake, List.filterMap_append, List.length_append]
  exact Nat.le_add_right _ _

def arenaBaseOneSpec (w : ℕ) :
    Spec (Graph × ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ ×
      (ℕ → List ℕ) × List (ℕ × ℕ × ℕ) × ℕ × ℕ) where
  pre := fun (G, nCap, mCap, pis, nexts, heads, tails, reps, buckets, edges, tankPtr, v) args =>
    ⨆ (oG : ℕ) (bG : ℕ) (wtG : ℕ) (piArr : ℕ) (nextArr : ℕ) (headArr : ℕ) (tailArr : ℕ)
      (repArr : ℕ) (edgeU : ℕ) (edgeV : ℕ) (edgeW : ℕ) (state : ℕ),
      ⌜args = [oG, bG, wtG, piArr, nextArr, headArr, tailArr, repArr, edgeU, edgeV, edgeW, state, v] ∧
        G.IsValid ∧ G.IsNonneg ∧ v < G.n ∧
        pis.length < nCap ∧ nexts.length = nCap ∧ reps.length = G.n ∧
        edges.length + (selfLoopEdges G v pis.length (G.outDeg v)).length ≤ mCap ∧
        ValidBuckets G.n nexts heads tails buckets ∧
        (∀ u < G.n, ∀ z ∈ buckets u, z < pis.length) ∧
        nCap < 2 ^ w ∧ mCap < 2 ^ w ∧ 1 < 2 ^ w⌝ *
        wadjNat oG bG wtG G *
        Assn.list piArr (pis ++ List.replicate (nCap - pis.length) 0) *
        Assn.list nextArr nexts *
        Assn.list headArr heads *
        Assn.list tailArr tails *
        Assn.list repArr reps *
        Assn.list edgeU (edges.map (·.1) ++ List.replicate (mCap - edges.length) 0) *
        Assn.list edgeV (edges.map (·.2.1) ++ List.replicate (mCap - edges.length) 0) *
        Assn.list edgeW (edges.map (·.2.2) ++ List.replicate (mCap - edges.length) 0) *
        Assn.list state [pis.length, edges.length, tankPtr]
  post := fun (G, nCap, mCap, pis, nexts, heads, tails, reps, buckets, edges, tankPtr, v) args r =>
    ⨆ (oG : ℕ) (bG : ℕ) (wtG : ℕ) (piArr : ℕ) (nextArr : ℕ) (headArr : ℕ) (tailArr : ℕ)
      (repArr : ℕ) (edgeU : ℕ) (edgeV : ℕ) (edgeW : ℕ) (state : ℕ),
      let x := pis.length
      let t := tails.getD v 0
      let nexts' := addVertNexts nexts t x
      let heads' := if t = 0 then heads.set v (x + 1) else heads
      let tails' := tails.set v (x + 1)
      let buckets' := Function.update buckets v (buckets v ++ [x])
      let edges' := edges ++ selfLoopEdges G v x (G.outDeg v)
      ⌜args = [oG, bG, wtG, piArr, nextArr, headArr, tailArr, repArr, edgeU, edgeV, edgeW, state, v] ∧
        r = 0 ∧
        ValidBuckets G.n nexts' heads' tails' buckets' ∧
        (∀ u < G.n, ∀ z ∈ buckets' u, z < x + 1) ∧
        (∀ z < x, (∀ y ∈ buckets v, z ≠ y) → nexts'.getD z 0 = nexts.getD z 0)⌝ *
        wadjNat oG bG wtG G *
        Assn.list piArr ((pis ++ [v]) ++ List.replicate (nCap - (x + 1)) 0) *
        Assn.list nextArr nexts' *
        Assn.list headArr heads' *
        Assn.list tailArr tails' *
        Assn.list repArr (reps.set v x) *
        Assn.list edgeU (edges'.map (·.1) ++ List.replicate (mCap - edges'.length) 0) *
        Assn.list edgeV (edges'.map (·.2.1) ++ List.replicate (mCap - edges'.length) 0) *
        Assn.list edgeW (edges'.map (·.2.2) ++ List.replicate (mCap - edges'.length) 0) *
        Assn.list state [x + 1, edges'.length, tankPtr]

attribute [local irreducible] wadjNat offsets targets wTargetsNat outAdj start in
theorem arenaBaseOne_meets {w : ℕ} {p : Program} {f addVertP addEdgeP Kv Ke : ℕ}
    (hp : p.procs[f]? = some (arenaBaseOne addVertP addEdgeP))
    (hvert : Meets w p addVertP ((arenaAddVertSpec w).withCost fun _ _ => Kv))
    (hedge : Meets w p addEdgeP ((arenaAddEdgeSpec w).withCost fun _ _ => Ke)) :
    Meets w p f ((arenaBaseOneSpec w).withCost fun x _ =>
      (Ke + 50) * x.1.outDeg x.2.2.2.2.2.2.2.2.2.2.2 + Kv + 80) := by
  sep_enter ⟨G, nCap, mCap, pis, nexts, heads, tails, reps, buckets, edges, tankPtr, v⟩
    with hv hn hv_lt hx hnl hrl hmcap_le hvb hlt hncap hmcap hw1
  sep_apply wadjNat_eq oG bG wtG G
  sep_step from (G.n, nCap, pis, nexts, heads, tails, buckets, edges.length, tankPtr, v)
  have hlenO : (offsets G.n (outAdj G)).length = G.n + 1 := length_offsets _ _
  have hlenT : (targets G.n (outAdj G)).length = G.m := length_targets_outAdj hv.1
  have hlenW : (wTargetsNat G).length = G.m := length_wTargetsNat_eq hv.1
  have hlo_eq : (offsets G.n (outAdj G))[v]'(by omega) = start (outAdj G) v := by
    rw [← List.getD_eq_getElem _ 0 (by omega), offsets_getD _ (by omega)]
  have hhi_eq : (offsets G.n (outAdj G))[v + 1]'(by omega) = start (outAdj G) (v + 1) := by
    rw [← List.getD_eq_getElem _ 0 (by omega), offsets_getD _ (by omega)]
  have hdeg_eq : start (outAdj G) (v + 1) - start (outAdj G) v = G.outDeg v := by
    rw [start_succ, length_outAdj]; omega
  have hstart_le : start (outAdj G) v ≤ start (outAdj G) (v + 1) := start_mono _ (by omega)
  have hhi_le_m : start (outAdj G) (v + 1) ≤ G.m := by
    calc start (outAdj G) (v + 1) ≤ start (outAdj G) G.n := start_mono _ (by omega)
      _ = G.m := start_outAdj_n hv.1
  sep_step; sep_step; sep_step
  have hlo_s : lo = start (outAdj G) v := by rw [hlo, hlo_eq]
  have hhi_s : hi = start (outAdj G) (v + 1) := by rw [hhi, hhi_eq]
  subst hlo_s; subst hhi_s
  set x := pis.length
  set t := tails.getD v 0
  set nexts' := addVertNexts nexts t x
  set heads' := if t = 0 then heads.set v (x + 1) else heads
  set tails' := tails.set v (x + 1)
  sep_for (fun e (s : ℕ × ℕ) =>
    let k := e - start (outAdj G) v
    let curE := edges ++ selfLoopEdges G v x k
    ⟨[oG, bG, wtG, piArr, nextArr, headArr, tailArr, repArr, edgeU, edgeV, edgeW, state, v,
      x, start (outAdj G) v, start (outAdj G) (v + 1), e, s.1, s.2],
     start (outAdj G) v ≤ e ∧ e ≤ start (outAdj G) (v + 1),
     (((Ke + 40) * (start (outAdj G) (v + 1) - e) + 10 : ℕ) : ℤ),
     [Assn.list oG (offsets G.n (outAdj G)),
      Assn.list bG (targets G.n (outAdj G)),
      Assn.list wtG (wTargetsNat G),
      Assn.list piArr ((pis ++ [v]) ++ List.replicate (nCap - (x + 1)) 0),
      Assn.list nextArr nexts',
      Assn.list headArr heads',
      Assn.list tailArr tails',
      Assn.list repArr (reps.set v x),
      Assn.list edgeU (curE.map (·.1) ++ List.replicate (mCap - curE.length) 0),
      Assn.list edgeV (curE.map (·.2.1) ++ List.replicate (mCap - curE.length) 0),
      Assn.list edgeW (curE.map (·.2.2) ++ List.replicate (mCap - curE.length) 0),
      Assn.list state [x + 1, curE.length, tankPtr]]⟩) with ⟨wt, tmp⟩
  · have he_lt_m : e < G.m := by wr_omega
    set k := e - start (outAdj G) v
    have hk_lt : k < (outEdges G v).length := by rw [length_outEdges]; wr_omega
    have hk_succ : e + 1 - start (outAdj G) v = k + 1 := by omega
    have htgt : (targets G.n (outAdj G))[e]'(by omega) = (outEdges G v)[k].1 := by
      rw [← List.getD_eq_getElem _ 0 (by omega),
        show e = start (outAdj G) v + k by omega,
        targets_getD hv_lt (by rw [length_outAdj, ← length_outEdges]; exact hk_lt)]
      simp [outAdj, List.getElem?_eq_getElem hk_lt]
    have hwt : (wTargetsNat G)[e]'(by omega) = (outEdges G v)[k].2.toNat := by
      rw [← List.getD_eq_getElem _ 0 (by omega),
        show e = start (outAdj G) v + k by omega,
        wTargetsNat_getD hv_lt hk_lt, List.getD_eq_getElem _ _ hk_lt]
    sep_step
    · -- target == v
      have hv_eq : (outEdges G v)[k].1 = v := by rw [← htgt]; exact hcond
      have hstep_sl := selfLoopEdges_succ (G := G) (v := v) (x := x) hk_lt
      simp only [hv_eq, ↓reduceIte] at hstep_sl
      have hcur_lt_mCap : (edges ++ selfLoopEdges G v x k).length < mCap := by
        have hmono : (selfLoopEdges G v x (k + 1)).length ≤ (selfLoopEdges G v x (G.outDeg v)).length :=
          selfLoopEdges_mono_len (by rw [length_outEdges] at hk_lt; omega)
        have hstep_len : (selfLoopEdges G v x (k + 1)).length = (selfLoopEdges G v x k).length + 1 := by
          rw [hstep_sl, List.length_append]; simp
        simp only [List.length_append]
        dsimp only [x] at hmono hstep_len hmcap_le ⊢; omega
      sep_step
      sep_step from (mCap, x + 1, edges ++ selfLoopEdges G v x k, tankPtr, x, x, (wTargetsNat G)[e]'(by omega))
      · rw [hk_succ, hstep_sl, hwt, List.append_assoc]
      · rw [hk_succ, hstep_sl, hwt, List.append_assoc]
      · rw [hk_succ, hstep_sl, hwt, List.append_assoc]
      · rw [hk_succ, hstep_sl, hwt, List.append_assoc]
    · -- target != v
      have hv_ne : (outEdges G v)[k].1 ≠ v := by rw [← htgt]; exact hcond
      have hstep_sl := selfLoopEdges_succ (G := G) (v := v) (x := x) hk_lt
      simp only [hv_ne, ↓reduceIte] at hstep_sl
      sep_run
      · rw [hk_succ, hstep_sl]
      · rw [hk_succ, hstep_sl]
      · rw [hk_succ, hstep_sl]
      · rw [hk_succ, hstep_sl]
  · sep_apply (wadjNat_eq oG bG wtG G).symm
    sep_run
    · rw [hdeg_eq]
    · rw [hdeg_eq]
    · rw [hdeg_eq]
    · rw [hdeg_eq]
  · simp [selfLoopEdges_zero]
  · simp [selfLoopEdges_zero]
  · simp [selfLoopEdges_zero]
  · simp [selfLoopEdges_zero]
  · rw [hdeg_eq]
    have hmul : (Ke + 40) * G.outDeg v + G.outDeg v * 9 ≤ (Ke + 50) * G.outDeg v := by
      have h1 : G.outDeg v * 9 = 9 * G.outDeg v := Nat.mul_comm _ _
      rw [h1, ← Nat.add_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    omega

/-! ## Module -/

/-- Module bundling all low-level arena procedures. -/
def arenaMod : Module String := ⟨[
  ("arenaAddVert", fun _ => arenaAddVert),
  ("arenaAddEdge", fun _ => arenaAddEdge),
  ("arenaDetach", fun _ => arenaDetach),
  ("arenaMerge", fun _ => arenaMerge),
  ("arenaBaseOne", fun idx => arenaBaseOne (idx "arenaAddVert") (idx "arenaAddEdge"))
]⟩

theorem arenaMod_noRand : arenaMod.NoRand := by
  unfold arenaMod
  wram_no_rand

structure ArenaSpecs (w : ℕ) (p : Program) (idx : String → ℕ) : Prop where
  addVert : MeetsO w p (idx "arenaAddVert") (arenaAddVertSpec w) fun _ _ => 1
  addEdge : MeetsO w p (idx "arenaAddEdge") (arenaAddEdgeSpec w) fun _ _ => 1
  detach : MeetsO w p (idx "arenaDetach") (arenaDetachSpec w) fun x _ => x.2.2.2.length + 1
  merge : MeetsO w p (idx "arenaMerge") (arenaMergeSpec w) fun x _ => x.2.2.2.2.2.1.length + 1
  baseOne : MeetsO w p (idx "arenaBaseOne") (arenaBaseOneSpec w) fun x _ =>
    x.1.outDeg x.2.2.2.2.2.2.2.2.2.2.2 + 1

theorem arenaMod_meetsO {w : ℕ} {p : Program} {idx : String → ℕ}
    (hp : arenaMod.Placed p idx) : ArenaSpecs w p idx := by
  have hv := hp.get (n := "arenaAddVert") (b := fun _ => arenaAddVert) (by simp [arenaMod])
  have he := hp.get (n := "arenaAddEdge") (b := fun _ => arenaAddEdge) (by simp [arenaMod])
  have hd := hp.get (n := "arenaDetach") (b := fun _ => arenaDetach) (by simp [arenaMod])
  have hm := hp.get (n := "arenaMerge") (b := fun _ => arenaMerge) (by simp [arenaMod])
  have hb := hp.get (n := "arenaBaseOne")
    (b := fun idx => arenaBaseOne (idx "arenaAddVert") (idx "arenaAddEdge")) (by simp [arenaMod])
  exact {
    addVert := arenaAddVert_meetsO hv
    addEdge := arenaAddEdge_meetsO he
    detach := arenaDetach_meetsO hd
    merge := arenaMerge_meetsO hm
    baseOne := MeetsO.of_meets
      (arenaBaseOne_meets hb (arenaAddVert_meets hv) (arenaAddEdge_meets he))
      (by wram_dominated)
  }

end NegSSSP.PathCover
