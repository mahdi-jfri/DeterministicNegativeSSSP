module

public import WordRAM.Sep.Tactic
public import WordRAM.Sep.CostSpec
public import WordRAM.Std.Adjacency
public import WordRAM.Std.Array
public import WordRAM.Syntax
public import WordRAM.Module
public import NegSSSP.Graph.SCC
public import NegSSSP.Wram.GraphLayout
public import NegSSSP.Wram.SCC

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring
import NegSSSP.Graph.Path

/-!
# Linear-time deterministic cycle finder on WordRAM

Given a valid graph `G` (`Assn.adj o b G.n (outAdj G)`) that contains a cycle (`∃ c, G.IsCycle c`),
`findCycleProg` computes a simple cycle `c` (`G.IsCycle c ∧ c.Nodup ∧ 1 ≤ c.length ∧ c.length ≤ G.n`)
in `O(G.n + G.m + 1)` deterministic word-RAM time:

1. Run `computeSCC` (`NegSSSP.Wram.computeSCC`) to obtain a topological SCC numbering `comp`
   (`IsTopoSCC G comp`).
2. Scan all CSR edges (`findIntraEdge` / `findIntraEdgeVertex`): for every edge `(u, v)` with
   `comp[u] = comp[v]`, record `nextV[u] := v`, `startU := u`, `found := 1`. Because `G` contains
   a cycle, at least one intra-SCC edge exists, and every vertex in `G.scc startU` has an outgoing
   intra-SCC edge, so `nextV` maps `G.scc startU` into itself along valid edges of `G`.
3. Follow `nextV` from `startU` (`walkCycle`) until a vertex repeats (at most `G.n` steps by
   pigeonhole), then copy the resulting simple cycle `walk[idx .. step - 1]` into `cycOut` and
   write its length to `lenOut`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std NegSSSP NegSSSP.Graph NegSSSP.Wram

namespace NegSSSP.Reduction

/-! ## Space and cost definitions -/

/-- Heap cells used by `findCycleProg`. -/
noncomputable def findCycleSpace (n m : ℕ) : ℕ :=
  4 * n + sccSpace n m + 2

/-- Time bound of `findCycleProg`. -/
noncomputable def findCycleCost (n m : ℕ) : ℕ :=
  computeSCCConst * (n + m + 1) + 55 * m + 160 * n + 200

/-! ## Pure mathematical helper lemmas -/

/-- Every cycle in `G` has an intra-SCC edge `(u, v)` with `u < G.n`, `v < G.n`, `G.Adj u v`,
and `v ∈ G.scc u`. -/
theorem exists_intra_scc_edge_of_cycle {G : Graph}
    {c : List ℕ} (hc : G.IsCycle c) :
    ∃ u < G.n, ∃ v ∈ outAdj G u, v ∈ G.scc u := by
  obtain ⟨v₀, hv₀, hp⟩ := Graph.isCycle_iff.mp hc
  cases c with
  | nil => simp at hv₀
  | cons a rest =>
    have ha_eq : a = v₀ := by simpa using hv₀
    subst ha_eq
    cases rest with
    | nil =>
      simp only [List.cons_append, List.nil_append] at hp
      have hadj : G.Adj a a := (List.isChain_cons_cons.mp hp.2.2).1
      have ha_lt : a < G.n := hp.2.1 a (by simp)
      exact ⟨a, ha_lt, a, mem_outAdj_iff.mpr hadj, mem_scc_self ha_lt⟩
    | cons b r =>
      have hch := List.isChain_cons_cons.mp hp.2.2
      have hadj : G.Adj a b := hch.1
      have ha_lt : a < G.n := hp.2.1 a (by simp)
      have hmem_a : a ∈ a :: b :: r := by simp
      have hmem_b : b ∈ a :: b :: r := by simp
      exact ⟨a, ha_lt, b, mem_outAdj_iff.mpr hadj, hc.mem_scc hmem_a hmem_b⟩

/-- If `startU` has an outgoing intra-SCC edge, then every vertex `x ∈ G.scc startU` also has
an outgoing intra-SCC edge `(x, y)` with `y ∈ G.scc startU`. -/
theorem exists_intra_scc_edge_in_scc {G : Graph} (hG : EdgesValid G)
    {startU v₀ : ℕ} (hv₀ : v₀ ∈ outAdj G startU) (hv₀_scc : v₀ ∈ G.scc startU)
    {x : ℕ} (hx : x ∈ G.scc startU) :
    ∃ y ∈ outAdj G x, y ∈ G.scc startU := by
  by_cases hxs : x = startU
  · subst hxs; exact ⟨v₀, hv₀, hv₀_scc⟩
  · have hreaches_xs : G.Reaches x startU := (mem_scc_iff.mp hx).2
    have hreaches_sx : G.Reaches startU x := (mem_scc_iff.mp hx).1
    obtain ⟨p, hp, hhead, hlast⟩ := hreaches_xs
    cases p with
    | nil => simp at hhead
    | cons a rest =>
      have ha : a = x := by simpa using hhead
      subst a
      cases rest with
      | nil =>
        have : x = startU := by simpa using hlast
        exact absurd this hxs
      | cons y r =>
        have hch := List.isChain_cons_cons.mp hp.2.2
        have hxy : G.Adj x y := hch.1
        have hp_yr : G.IsPath (y :: r) :=
          ⟨by simp, fun z hz => hp.2.1 z (List.mem_cons_of_mem x hz), hch.2⟩
        have hreaches_ys : G.Reaches y startU :=
          ⟨y :: r, hp_yr, rfl, by simpa using hlast⟩
        have hxy_reach : G.Reaches x y :=
          ⟨[x, y], ⟨by simp, fun z hz => by
            rcases List.mem_cons.mp hz with rfl | h2
            · exact (mem_scc_lt hx).2
            · rw [List.mem_singleton.mp h2]
              exact outAdj_lt hG (mem_outAdj_iff.mpr hxy),
            List.isChain_cons_cons.mpr ⟨hxy, List.isChain_singleton _⟩⟩, rfl, rfl⟩
        have hreaches_sy : G.Reaches startU y :=
          Graph.Reaches.trans hreaches_sx hxy_reach
        exact ⟨y, mem_outAdj_iff.mpr hxy, mem_scc_iff.mpr ⟨hreaches_sy, hreaches_ys⟩⟩

/-- Pigeonhole lemma for `walkCycle`: if `walk` holds `step` distinct vertices `< n` and `cur < n`
is not among them, then `step < n`. -/
theorem walk_step_lt_n {n step cur : ℕ} {walk : List ℕ}
    (hcur : cur < n) (hlen : step ≤ walk.length)
    (hnd : (walk.take step).Nodup)
    (hlt : ∀ x ∈ walk.take step, x < n)
    (hnot : cur ∉ walk.take step) :
    step < n := by
  have hsub : (walk.take step).toFinset ⊂ Finset.range n := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun x hx => Finset.mem_range.mpr (hlt x (List.mem_toFinset.mp hx)), ?_⟩
    intro heq
    have hmem : cur ∈ (walk.take step).toFinset := by
      rw [heq]; exact Finset.mem_range.mpr hcur
    exact hnot (List.mem_toFinset.mp hmem)
  have hcard := Finset.card_lt_card hsub
  rw [List.toFinset_card_of_nodup hnd, List.length_take, Nat.min_eq_left hlen,
    Finset.card_range] at hcard
  exact hcard

/-- Extracting a simple cycle from a walk `walk[0 .. step - 1]` whose next vertex `cur` already
appears at index `idx < step`. -/
theorem cycle_of_walk_repeat {G : Graph} {walk : List ℕ} {step idx cur : ℕ}
    (hstep_le : step ≤ walk.length) (hidx : idx < step)
    (hnd : (walk.take step).Nodup)
    (hlt : ∀ i < step, walk.getD i 0 < G.n)
    (hadj_step : ∀ i, i + 1 < step → G.Adj (walk.getD i 0) (walk.getD (i + 1) 0))
    (hlast_adj : G.Adj (walk.getD (step - 1) 0) cur)
    (hcur_eq : walk.getD idx 0 = cur) :
    let c := (walk.drop idx).take (step - idx)
    G.IsCycle c ∧ c.Nodup ∧ 1 ≤ c.length ∧ c.length ≤ G.n := by
  set c := (walk.drop idx).take (step - idx)
  have hc_eq : c = (walk.take step).drop idx := by
    rw [List.drop_take]
  have hc_len : c.length = step - idx := by
    rw [hc_eq, List.length_drop, List.length_take, Nat.min_eq_left hstep_le]
  have hc_nd : c.Nodup := by
    rw [hc_eq]; exact hnd.drop
  have hc_len_ge : 1 ≤ c.length := by omega
  have hc_get : ∀ j (hj : j < step - idx), c[j]'(by omega) = walk.getD (idx + j) 0 := by
    intro j hj
    rw [List.getElem_take, List.getElem_drop, ← List.getD_eq_getElem walk 0 (by omega)]
  have hc_head : c.head? = some cur := by
    cases hc_cases : c with
    | nil => simp [hc_cases] at hc_len; omega
    | cons a as =>
      simp only [List.head?_cons, Option.some.injEq]
      have h0 := hc_get 0 (by omega)
      simp only [hc_cases, List.getElem_cons_zero, Nat.add_zero] at h0
      exact h0.trans hcur_eq
  have hc_path : G.IsPath (c ++ [cur]) := by
    refine ⟨by simp, ?_, ?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with h1 | h2
      · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp h1
        have hj' : j < step - idx := by omega
        rw [hc_get j hj']
        exact hlt (idx + j) (by omega)
      · rw [List.mem_singleton.mp h2, ← hcur_eq]
        exact hlt idx hidx
    · rw [List.isChain_iff_getElem]
      intro j hj
      have hlen_app : (c ++ [cur]).length = step - idx + 1 := by simp [hc_len]
      have hj_lt : j < step - idx := by omega
      have hleft : (c ++ [cur])[j]'(by omega) = walk.getD (idx + j) 0 := by
        rw [List.getElem_append_left (by omega)]
        exact hc_get j hj_lt
      rw [hleft]
      by_cases hlast : j + 1 < step - idx
      · have hright : (c ++ [cur])[j + 1]'(by omega) = walk.getD (idx + j + 1) 0 := by
          rw [List.getElem_append_left (by omega)]
          simpa [Nat.add_assoc] using hc_get (j + 1) hlast
        rw [hright]
        exact hadj_step (idx + j) (by omega)
      · have hj_eq : idx + j = step - 1 := by omega
        have hright : (c ++ [cur])[j + 1]'(by omega) = cur := by
          rw [List.getElem_append_right (by omega)]
          have : j + 1 - c.length = 0 := by omega
          simp [this]
        rw [hright, hj_eq]
        exact hlast_adj
  have hc_cyc : G.IsCycle c := Graph.isCycle_iff.mpr ⟨cur, hc_head, hc_path⟩
  have hc_le_n : c.length ≤ G.n := by
    have hsub : c.toFinset ⊆ Finset.range G.n := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hx)
      have hj' : j < step - idx := by omega
      rw [hc_get j hj']
      exact Finset.mem_range.mpr (hlt (idx + j) (by omega))
    calc c.length = c.toFinset.card := (List.toFinset_card_of_nodup hc_nd).symm
      _ ≤ (Finset.range G.n).card := Finset.card_le_card hsub
      _ = G.n := Finset.card_range G.n
  exact ⟨hc_cyc, hc_nd, hc_len_ge, hc_le_n⟩

private theorem free_split_of_le_cf (a k r : ℕ) (hk : k ≤ r) :
    Assn.free a r = Assn.free a k * Assn.free (a + k) (r - k) := by
  unfold Assn.free
  have heq : r = k + (r - k) := by omega
  conv_lhs => rw [heq]
  exact list_replicate_split a k (r - k)

private theorem list_split_three {α : Type} [Inhabited α] (l : List α) (i k : ℕ) :
    l = l.take i ++ (l.drop i).take k ++ l.drop (i + k) := by
  have h1 : (l.drop i).take k ++ l.drop (i + k) = l.drop i := by
    simp
  rw [List.append_assoc, h1, List.take_append_drop]

private theorem getD_set_eq_nat (l : List ℕ) (i v : ℕ) (hi : i < l.length) :
    (l.set i v).getD i 0 = v := by
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_set_self]

private theorem getD_set_ne_nat (l : List ℕ) (i j v : ℕ) (hne : j ≠ i) :
    (l.set i v).getD j 0 = l.getD j 0 := by
  by_cases hj : j < l.length
  · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ hj,
      List.getElem_set_ne (Ne.symm hne)]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

/-! ## Procedure 1: `findIntraEdgeVertex` -/

/-- Scan the outgoing adjacency list of vertex `u`: for every edge `(u, v)` with
`comp[u] = comp[v]`, set `nextV[u] := v`, `mem[startOut] := u`, `mem[foundOut] := 1`. -/
wram_def findIntraEdgeVertex (o, b, comp, nextV, startOut, foundOut, u) {
  lo := mem[o + u]
  hi := mem[o + u + 1]
  cu := mem[comp + u]
  for j in lo..hi {
    v := mem[b + j]
    cv := mem[comp + v]
    if cu == cv {
      mem[nextV + u] := v
      mem[startOut] := u
      mem[foundOut] := 1
    }
  }
  return 0
}

def findIntraEdgeVertexSpec (w : ℕ) : Spec (Graph × List ℕ × List ℕ × ℕ × ℕ × ℕ) where
  pre := fun (G, comp, nextV, start0, found0, u) args =>
    ⨆ (o : ℕ) (b : ℕ) (compA : ℕ) (nextA : ℕ) (startA : ℕ) (foundA : ℕ),
    ⌜args = [o, b, compA, nextA, startA, foundA, u] ∧
      EdgesValid G ∧ u < G.n ∧ IsTopoSCC G comp ∧ nextV.length = G.n ∧
      (found0 = 1 → start0 < G.n ∧ ∃ v ∈ outAdj G start0, v ∈ G.scc start0) ∧
      1 < 2 ^ w⌝ *
      Assn.adj o b G.n (outAdj G) * Assn.list compA comp * Assn.list nextA nextV *
      (startA ↦ start0) * (foundA ↦ found0)
  post := fun (G, comp, nextV, _start0, found0, u) args _ =>
    ⨆ (o : ℕ) (b : ℕ) (compA : ℕ) (nextA : ℕ) (startA : ℕ) (foundA : ℕ)
      (nextV' : List ℕ) (start1 : ℕ) (found1 : ℕ),
    ⌜args = [o, b, compA, nextA, startA, foundA, u] ∧
      nextV'.length = G.n ∧
      (∀ x, x ≠ u → nextV'.getD x 0 = nextV.getD x 0) ∧
      (found0 = 1 → found1 = 1) ∧
      (found1 = 1 → start1 < G.n ∧ ∃ v ∈ outAdj G start1, v ∈ G.scc start1) ∧
      ((∃ v ∈ outAdj G u, v ∈ G.scc u) →
        found1 = 1 ∧ nextV'.getD u 0 ∈ outAdj G u ∧ nextV'.getD u 0 ∈ G.scc u)⌝ *
      Assn.adj o b G.n (outAdj G) * Assn.list compA comp * Assn.list nextA nextV' *
      (startA ↦ start1) * (foundA ↦ found1)

theorem findIntraEdgeVertex_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some findIntraEdgeVertex) :
    Meets w p f ((findIntraEdgeVertexSpec w).withCost fun x _ =>
      50 * (outAdj x.1 x.2.2.2.2.2).length + 45) := by
  sep_enter ⟨G, comp, nextV, start0, found0, u⟩ with hG hu hcomp hnext_len hstart0 hw1
  have hadj_unfold : Assn.adj o b G.n (outAdj G) =
      Assn.list o (offsets G.n (outAdj G)) * Assn.list b (targets G.n (outAdj G)) := rfl
  sep_apply hadj_unfold
  have hlo : (offsets G.n (outAdj G))[u]'(by rw [length_offsets]; omega) = start (outAdj G) u := by
    rw [← List.getD_eq_getElem _ 0 (by rw [length_offsets]; omega)]
    exact offsets_getD (outAdj G) (by omega)
  have hhi : (offsets G.n (outAdj G))[u + 1]'(by rw [length_offsets]; omega) =
      start (outAdj G) u + (outAdj G u).length := by
    rw [← List.getD_eq_getElem _ 0 (by rw [length_offsets]; omega), offsets_getD (outAdj G) (by omega),
      start_succ]
  have hhi_le : start (outAdj G) u + (outAdj G u).length ≤ (targets G.n (outAdj G)).length := by
    rw [length_targets_outAdj hG, ← start_succ, ← start_outAdj_n hG]
    exact start_mono (outAdj G) (by omega)
  have hcomp_len : comp.length = G.n := hcomp.1
  sep_step; sep_step; sep_step
  have hcu_eq : comp[u]'(by omega) = comp.getD u 0 :=
    (List.getD_eq_getElem comp 0 (by omega)).symm
  rw [hlo_1, hhi_1, hlo, hhi, hcu_eq]
  sep_for
    (fun j (t : List ℕ × ℕ × ℕ × ℕ × ℕ) =>
      let curNext := t.1
      let curStart := t.2.1
      let curFound := t.2.2.1
      let vv := t.2.2.2.1
      let cvv := t.2.2.2.2
      (⟨[o, b, compA, nextA, startA, foundA, u, start (outAdj G) u,
          start (outAdj G) u + (outAdj G u).length, comp.getD u 0, j, vv, cvv],
        curNext.length = G.n ∧
          (∀ x, x ≠ u → curNext.getD x 0 = nextV.getD x 0) ∧
          (found0 = 1 → curFound = 1) ∧
          (curFound = 1 → curStart < G.n ∧ ∃ v ∈ outAdj G curStart, v ∈ G.scc curStart) ∧
          ((∃ k < j - start (outAdj G) u,
              ∃ hk : k < (outAdj G u).length,
                (outAdj G u)[k]'hk ∈ G.scc u) →
            curFound = 1 ∧ curNext.getD u 0 ∈ outAdj G u ∧ curNext.getD u 0 ∈ G.scc u),
        (40 * (start (outAdj G) u + (outAdj G u).length - j) + 12 : ℕ),
        [Assn.list o (offsets G.n (outAdj G)),
         Assn.list b (targets G.n (outAdj G)),
         Assn.list compA comp,
         Assn.list nextA curNext,
         (startA ↦ curStart),
         (foundA ↦ curFound)]⟩ : SInv))
    with ⟨curNext, curStart, curFound, vv, cvv⟩
  · -- loop body: lo ≤ j < hi
    have hk_lt : j - start (outAdj G) u < (outAdj G u).length := by omega
    have hv_eq : (targets G.n (outAdj G))[j]'(by omega) = (outAdj G u)[j - start (outAdj G) u]'hk_lt := by
      rw [← List.getD_eq_getElem _ 0 (by omega)]
      have h1 := targets_getD (n := G.n) (G := outAdj G) hu hk_lt
      have hidx : start (outAdj G) u + (j - start (outAdj G) u) = j := by omega
      rw [hidx] at h1
      rw [h1, List.getD_eq_getElem _ 0 hk_lt]
    have hv_mem : (targets G.n (outAdj G))[j]'(by omega) ∈ outAdj G u := by
      rw [hv_eq]; exact List.getElem_mem hk_lt
    have hv_lt : (targets G.n (outAdj G))[j]'(by omega) < G.n := outAdj_lt hG hv_mem
    sep_step; sep_step
    have hcv_v : comp[v]'(by omega) = comp.getD v 0 :=
      (List.getD_eq_getElem comp 0 (by omega)).symm
    rw [hcv_v]
    sep_step
    · -- comp[u] = comp[v]
      have hv_scc : v ∈ G.scc u :=
        (hcomp.2.2.1 u hu v (by rw [hv]; exact hv_lt)).mp hcond
      have hv_mem' : v ∈ outAdj G u := by rw [hv]; exact hv_mem
      sep_run
      · intro x hxu
        rw [getD_set_ne_nat _ _ _ _ hxu]; exact hinv_1 x hxu
      · intro _; exact ⟨hu, v, hv_mem', hv_scc⟩
      · intro _
        exact ⟨rfl, by rw [getD_set_eq_nat _ _ _ (by omega)]; exact hv_mem',
          by rw [getD_set_eq_nat _ _ _ (by omega)]; exact hv_scc⟩
    · -- comp[u] ≠ comp[v]
      have hv_nscc : v ∉ G.scc u := fun hs =>
        hcond ((hcomp.2.2.1 u hu v (by rw [hv]; exact hv_lt)).mpr hs)
      sep_run
      · rintro ⟨k, hk, hkl, hks⟩
        have hk_old : k < j - start (outAdj G) u := by
          by_contra hge
          have hkeq : k = j - start (outAdj G) u := by omega
          subst hkeq
          exact hv_nscc (by rw [hv, hv_eq]; exact hks)
        exact hinv_4 ⟨k, hk_old, hkl, hks⟩
  · -- loop exit
    sep_apply hadj_unfold.symm
    sep_run
    · rintro ⟨v, hv_mem, hv_scc⟩
      obtain ⟨k, hkl, rfl⟩ := List.mem_iff_getElem.mp hv_mem
      exact hinv_4 ⟨k, by omega, hkl, hv_scc⟩

/-! ## Procedure 2: `findIntraEdge` -/

/-- Scan all vertices `u = 0, ..., n - 1` using `findIntraEdgeVertex`. When `G` contains a cycle,
this finds a vertex `startU < G.n` with `found = 1` such that `nextV` maps every vertex in
`G.scc startU` along an outgoing edge inside `G.scc startU`. -/
wram_def findIntraEdge (vtxP : ℕ) (o, b, n, comp, nextV, startOut, foundOut) {
  for u in 0..n {
    x := vtxP(o, b, comp, nextV, startOut, foundOut, u)
  }
  return 0
}

def findIntraEdgeSpec (w : ℕ) : Spec (Graph × List ℕ) where
  pre := fun (G, comp) args =>
    ⨆ (o : ℕ) (b : ℕ) (compA : ℕ) (nextA : ℕ) (startA : ℕ) (foundA : ℕ),
    ⌜args = [o, b, G.n, compA, nextA, startA, foundA] ∧
      EdgesValid G ∧ IsTopoSCC G comp ∧ (∃ c, G.IsCycle c) ∧ 1 < 2 ^ w⌝ *
      Assn.adj o b G.n (outAdj G) * Assn.list compA comp *
      Assn.list nextA (List.replicate G.n 0) * (startA ↦ 0) * (foundA ↦ 0)
  post := fun (G, comp) args _ =>
    ⨆ (o : ℕ) (b : ℕ) (compA : ℕ) (nextA : ℕ) (startA : ℕ) (foundA : ℕ)
      (nextV : List ℕ) (startU : ℕ),
    ⌜args = [o, b, G.n, compA, nextA, startA, foundA] ∧
      nextV.length = G.n ∧ startU < G.n ∧
      (∀ x ∈ G.scc startU,
        nextV.getD x 0 < G.n ∧ G.Adj x (nextV.getD x 0) ∧ nextV.getD x 0 ∈ G.scc startU)⌝ *
      Assn.adj o b G.n (outAdj G) * Assn.list compA comp * Assn.list nextA nextV *
      (startA ↦ startU) * (foundA ↦ 1)

theorem findIntraEdge_meets {w : ℕ} {p : Program} {f vtxP : ℕ}
    (hp : p.procs[f]? = some (findIntraEdge vtxP))
    (hvtx : Meets w p vtxP ((findIntraEdgeVertexSpec w).withCost fun x _ =>
      50 * (outAdj x.1 x.2.2.2.2.2).length + 45)) :
    Meets w p f ((findIntraEdgeSpec w).withCost fun x _ => 50 * x.1.m + 70 * x.1.n + 30) := by
  sep_enter ⟨G, comp⟩ with hG hcomp hcyc hw1
  sep_for
    (fun u (t : List ℕ × ℕ × ℕ × ℕ) =>
      let curNext := t.1
      let curStart := t.2.1
      let curFound := t.2.2.1
      let xv := t.2.2.2
      (⟨[o, b, G.n, compA, nextA, startA, foundA, u, xv],
        curNext.length = G.n ∧
          (curFound = 1 → curStart < G.n ∧ ∃ v ∈ outAdj G curStart, v ∈ G.scc curStart) ∧
          (∀ y < u, (∃ v ∈ outAdj G y, v ∈ G.scc y) →
            curFound = 1 ∧ curNext.getD y 0 ∈ outAdj G y ∧ curNext.getD y 0 ∈ G.scc y),
        (50 * (G.m - start (outAdj G) u) + 60 * (G.n - u) + 12 : ℕ),
        [Assn.adj o b G.n (outAdj G),
         Assn.list compA comp,
         Assn.list nextA curNext,
         (startA ↦ curStart),
         (foundA ↦ curFound)]⟩ : SInv))
    with ⟨curNext, curStart, curFound, xv⟩
  · -- loop body: u < G.n
    have hst_succ : start (outAdj G) (u + 1) = start (outAdj G) u + (outAdj G u).length :=
      start_succ (outAdj G) u
    have hst_le : start (outAdj G) (u + 1) ≤ G.m := by
      rw [← start_outAdj_n hG]; exact start_mono (outAdj G) (by omega)
    sep_step from (G, comp, curNext, curStart, curFound, u)
    · intro y hy hye
      by_cases hyu : y = u
      · subst y; exact (‹(∃ v ∈ outAdj G u, v ∈ G.scc u) → _›) hye
      · have hprev := hinv_2 y (by omega) hye
        have heq := (‹∀ x, x ≠ u → nextV'.getD x 0 = curNext.getD x 0›) y hyu
        exact ⟨(‹curFound = 1 → found1 = 1›) hprev.1, by rw [heq]; exact hprev.2.1,
          by rw [heq]; exact hprev.2.2⟩
  · -- loop exit: u = G.n
    obtain ⟨c₀, hc₀⟩ := hcyc
    obtain ⟨u₀, hu₀, v₀, hv₀_mem, hv₀_scc⟩ := exists_intra_scc_edge_of_cycle hc₀
    have hf1 : curFound = 1 := (hinv_2 u₀ hu₀ ⟨v₀, hv₀_mem, hv₀_scc⟩).1
    obtain ⟨hstart_lt, vs, hvs_mem, hvs_scc⟩ := hinv_1 hf1
    have hclose : ∀ x ∈ G.scc curStart,
        curNext.getD x 0 < G.n ∧ G.Adj x (curNext.getD x 0) ∧
          curNext.getD x 0 ∈ G.scc curStart := by
      intro x hx
      have hx_lt : x < G.n := (mem_scc_lt hx).2
      obtain ⟨y, hy_mem, hy_scc⟩ := exists_intra_scc_edge_in_scc hG hvs_mem hvs_scc hx
      have hy_scc_x : y ∈ G.scc x := by rw [scc_eq_of_mem hx]; exact hy_scc
      have hres := hinv_2 x hx_lt ⟨y, hy_mem, hy_scc_x⟩
      refine ⟨outAdj_lt hG hres.2.1, mem_outAdj_iff.mp hres.2.1, ?_⟩
      have := hres.2.2
      rwa [scc_eq_of_mem hx] at this
    rw [hf1]
    sep_run

/-! ## Procedure 3: `walkCycle` -/

/-- Invariant of the walk loop in `walkCycle`. -/
structure WalkCycleInv (G : Graph) (startU : ℕ) (nextV pos walk : List ℕ) (cur step : ℕ) : Prop where
  hpos_len : pos.length = G.n
  hwalk_len : walk.length = G.n
  hstep_le : step ≤ G.n
  hcur_lt : cur < G.n
  hcur_scc : cur ∈ G.scc startU
  hwalk_lt : ∀ i < step, walk.getD i 0 < G.n
  hwalk_scc : ∀ i < step, walk.getD i 0 ∈ G.scc startU
  hwalk_nd : (walk.take step).Nodup
  hpos_walk : ∀ i < step, pos.getD (walk.getD i 0) 0 = i + 1
  hpos_nz : ∀ v < G.n, pos.getD v 0 ≠ 0 →
    pos.getD v 0 ≤ step ∧ walk.getD (pos.getD v 0 - 1) 0 = v
  hadj_step : ∀ i, i + 1 < step → G.Adj (walk.getD i 0) (walk.getD (i + 1) 0)
  hlast_adj : 0 < step → G.Adj (walk.getD (step - 1) 0) cur

/-- Follow `nextV` from `startU` until a vertex repeats, copy the simple cycle to `cycOut`,
and store its length in `lenOut`. -/
wram_def walkCycle (copyP : ℕ) (n, nextV, pos, walk, startU, cycOut, lenOut) {
  cur := startU
  step := 0
  p := mem[pos + cur]
  while p == 0 {
    mem[pos + cur] := step + 1
    mem[walk + step] := cur
    cur := mem[nextV + cur]
    step := step + 1
    p := mem[pos + cur]
  }
  idx := p - 1
  k := step - idx
  x := copyP(walk + idx, cycOut, k)
  mem[lenOut] := k
  return k
}

def walkCycleSpec (w : ℕ) : Spec (Graph × List ℕ × ℕ) where
  pre := fun (G, nextV, startU) args =>
    ⨆ (nextA : ℕ) (posA : ℕ) (walkA : ℕ) (cycA : ℕ) (lenA : ℕ) (oldLen : ℕ),
    ⌜args = [G.n, nextA, posA, walkA, startU, cycA, lenA] ∧
      nextV.length = G.n ∧ startU < G.n ∧ G.n + 2 < 2 ^ w ∧
      (∀ x ∈ G.scc startU,
        nextV.getD x 0 < G.n ∧ G.Adj x (nextV.getD x 0) ∧ nextV.getD x 0 ∈ G.scc startU)⌝ *
      Assn.list nextA nextV * Assn.list posA (List.replicate G.n 0) *
      Assn.list walkA (List.replicate G.n 0) * Assn.list cycA (List.replicate G.n 0) *
      (lenA ↦ oldLen)
  post := fun (G, nextV, startU) args k =>
    ⨆ (nextA : ℕ) (posA : ℕ) (walkA : ℕ) (cycA : ℕ) (lenA : ℕ)
      (pos' : List ℕ) (walk' : List ℕ) (cyc : List ℕ),
    ⌜args = [G.n, nextA, posA, walkA, startU, cycA, lenA] ∧
      k = cyc.length ∧ G.IsCycle cyc ∧ cyc.Nodup ∧ 1 ≤ cyc.length ∧ cyc.length ≤ G.n⌝ *
      Assn.list nextA nextV * Assn.list posA pos' * Assn.list walkA walk' *
      Assn.list cycA cyc * Assn.list (cycA + cyc.length) (List.replicate (G.n - cyc.length) 0) *
      (lenA ↦ k)

theorem walkCycle_meets {w : ℕ} {p : Program} {f copyP : ℕ}
    (hp : p.procs[f]? = some (walkCycle copyP))
    (hcopy : Meets w p copyP ((copySpec w).withCost fun x _ => 17 * x.1.length + 10)) :
    Meets w p f ((walkCycleSpec w).withCost fun x _ => 80 * x.1.n + 60) := by
  sep_enter ⟨G, nextV, startU⟩ with hnext_len hstart_lt hw_n hclose
  sep_step; sep_step; sep_step
  have hrep0_eq : (List.replicate G.n 0)[startU]'(by simp; omega) =
      (List.replicate G.n 0).getD startU 0 :=
    (List.getD_eq_getElem _ 0 (by simp; omega)).symm
  sep_while
    (fun (t : List ℕ × List ℕ × ℕ × ℕ × ℕ) =>
      let pos := t.1
      let walk := t.2.1
      let cur := t.2.2.1
      let step := t.2.2.2.1
      let pv := t.2.2.2.2
      (⟨[G.n, nextA, posA, walkA, startU, cycA, lenA, cur, step, pv, 0, 0, 0],
        WalkCycleInv G startU nextV pos walk cur step ∧ pv = pos.getD cur 0,
        (55 * (G.n - step) + 17 * G.n + 40 : ℕ),
        [Assn.list nextA nextV,
         Assn.list posA pos,
         Assn.list walkA walk,
         Assn.list cycA (List.replicate G.n 0),
         (lenA ↦ oldLen)]⟩ : SInv))
    (fun t => G.n - t.2.2.2.1)
    from (List.replicate G.n 0, List.replicate G.n 0, startU, 0,
      (List.replicate G.n 0)[startU]'(by simp; omega))
    with ⟨pos, walk, cur, step, pv⟩
  · -- while body: pv = 0 (so pos[cur] = 0)
    have hpos_len := hinv.hpos_len
    have hwalk_len := hinv.hwalk_len
    have hstep_le := hinv.hstep_le
    have hcur_lt := hinv.hcur_lt
    have hpos_cur0 : pos.getD cur 0 = 0 := hinv_1.symm.trans hcond
    have hcur_not_mem : cur ∉ walk.take step := by
      intro hmem
      obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hmem
      have hi_lt : i < step := by
        rw [List.length_take, Nat.min_eq_left (by omega)] at hi; exact hi
      have hget : walk.getD i 0 = cur := by
        rw [List.getD_eq_getElem _ _ (by omega)]
        simpa [List.getElem_take] using heq
      have h1 := hinv.hpos_walk i hi_lt
      rw [hget, hpos_cur0] at h1
      omega
    have hstep_lt : step < G.n :=
      walk_step_lt_n hcur_lt (by omega) hinv.hwalk_nd
        (fun x hx => by
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
          have hi_lt : i < step := by
            rw [List.length_take, Nat.min_eq_left (by omega)] at hi; exact hi
          rw [List.getElem_take, ← List.getD_eq_getElem walk 0 (by omega)]
          exact hinv.hwalk_lt i hi_lt)
        hcur_not_mem
    have hnext_prop := hclose cur hinv.hcur_scc
    have hpos_set_len : (pos.set cur (step + 1)).length = G.n := by simp [hpos_len]
    have hwalk_set_len : (walk.set step cur).length = G.n := by simp [hwalk_len]
    have htake_set : (walk.set step cur).take (step + 1) = walk.take step ++ [cur] := by
      apply List.ext_getElem
      · simp [hwalk_set_len, hwalk_len]; omega
      · intro i hi1 hi2
        rw [List.getElem_take]
        by_cases hilt : i < step
        · rw [List.getElem_set_ne (by omega),
            List.getElem_append_left (by simp [hwalk_len]; omega), List.getElem_take]
        · have hieq : i = step := by simp [hwalk_set_len] at hi1; omega
          subst hieq
          rw [List.getElem_set_self,
            List.getElem_append_right (by simp [hwalk_len])]
          simp [hwalk_len]
    have hnd_next : ((walk.set step cur).take (step + 1)).Nodup := by
      rw [htake_set, List.nodup_append]
      exact ⟨hinv.hwalk_nd, List.nodup_singleton cur, fun a ha b hb => by
        rw [List.mem_singleton.mp hb]; intro h; exact hcur_not_mem (h ▸ ha)⟩
    have hwi_next : WalkCycleInv G startU nextV (pos.set cur (step + 1)) (walk.set step cur)
        (nextV.getD cur 0) (step + 1) := by
      refine ⟨hpos_set_len, hwalk_set_len, by omega, hnext_prop.1, hnext_prop.2.2,
        fun i hi => ?_, fun i hi => ?_, hnd_next, fun i hi => ?_, fun v hv hnz => ?_,
        fun i hi => ?_, fun _ => ?_⟩
      · by_cases hlt : i < step
        · rw [getD_set_ne_nat _ _ _ _ (by omega)]; exact hinv.hwalk_lt i hlt
        · have : i = step := by omega
          subst this; rw [getD_set_eq_nat _ _ _ (by omega)]; exact hcur_lt
      · by_cases hlt : i < step
        · rw [getD_set_ne_nat _ _ _ _ (by omega)]; exact hinv.hwalk_scc i hlt
        · have : i = step := by omega
          subst this; rw [getD_set_eq_nat _ _ _ (by omega)]; exact hinv.hcur_scc
      · by_cases hlt : i < step
        · rw [getD_set_ne_nat walk step i cur (by omega)]
          have hne : walk.getD i 0 ≠ cur := by
            intro heq
            have h1 := hinv.hpos_walk i hlt
            rw [heq, hpos_cur0] at h1; omega
          rw [getD_set_ne_nat pos cur _ (step + 1) hne]
          exact hinv.hpos_walk i hlt
        · have : i = step := by omega
          subst i
          rw [getD_set_eq_nat walk step cur (by omega), getD_set_eq_nat pos cur (step + 1) (by omega)]
      · by_cases hvc : v = cur
        · subst v
          rw [getD_set_eq_nat pos cur (step + 1) (by omega)]
          exact ⟨le_rfl, by simpa using getD_set_eq_nat walk step cur (by omega)⟩
        · rw [getD_set_ne_nat _ _ _ _ hvc] at hnz ⊢
          have h1 := hinv.hpos_nz v hv hnz
          refine ⟨by omega, ?_⟩
          have hlt : pos.getD v 0 - 1 < step := by omega
          rw [getD_set_ne_nat _ _ _ _ (by omega)]
          exact h1.2
      · by_cases hlt : i + 1 < step
        · rw [getD_set_ne_nat _ _ _ _ (by omega), getD_set_ne_nat _ _ _ _ (by omega)]
          exact hinv.hadj_step i hlt
        · have hieq : i = step - 1 := by omega
          have hi1 : i + 1 = step := by omega
          rw [hi1, getD_set_eq_nat _ _ _ (by omega),
            getD_set_ne_nat _ _ _ _ (by omega), hieq]
          exact hinv.hlast_adj (by omega)
      · simp only [Nat.add_sub_cancel]
        rw [getD_set_eq_nat _ _ _ (by omega)]
        exact hnext_prop.2.1
    have hcur_idx_lt : cur < pos.length := by omega
    have hnext_cur_eq : nextV[cur]'(by omega) = nextV.getD cur 0 :=
      (List.getD_eq_getElem nextV 0 (by omega)).symm
    have hnext_cur_lt : nextV[cur]'(by omega) < (pos.set cur (step + 1)).length := by
      rw [hpos_set_len, hnext_cur_eq]; exact hnext_prop.1
    sep_step; sep_step; sep_step; sep_step; sep_step
    rw [hnext_cur_eq]
    · exact hwi_next
  · -- while exit: pv ≠ 0
    have hpos_len := hinv.hpos_len
    have hwalk_len := hinv.hwalk_len
    have hstep_le := hinv.hstep_le
    have hcur_lt := hinv.hcur_lt
    have hpos_nz : pos.getD cur 0 ≠ 0 := hinv_1 ▸ hcond
    obtain ⟨hp_le, hwalk_idx⟩ := hinv.hpos_nz cur hcur_lt hpos_nz
    set idx := pv - 1
    set k := step - idx
    have hidx_lt : idx < step := by omega
    have hstep_pos : 0 < step := by omega
    have hk_pos : 1 ≤ k := by omega
    have hik_le : idx + k ≤ walk.length := by omega
    have hwalk_eq : walk.getD idx 0 = cur := by
      simpa [idx, hinv_1] using hwalk_idx
    have hcyc_prop := cycle_of_walk_repeat (by omega) hidx_lt hinv.hwalk_nd
      hinv.hwalk_lt hinv.hadj_step (hinv.hlast_adj hstep_pos) hwalk_eq
    set cyc := (walk.drop idx).take k
    have hcyc_is : G.IsCycle cyc := hcyc_prop.1
    have hcyc_nd : cyc.Nodup := hcyc_prop.2.1
    have hcyc_ge : 1 ≤ cyc.length := hcyc_prop.2.2.1
    have hcyc_le : cyc.length ≤ G.n := hcyc_prop.2.2.2
    have hcyc_len : cyc.length = k := by
      simp [cyc, List.length_take, List.length_drop, hwalk_len]; omega
    have hwalk_split : Assn.list walkA walk =
        Assn.list walkA (walk.take idx) *
        Assn.list (walkA + idx) cyc *
        Assn.list (walkA + idx + k) (walk.drop (idx + k)) := by
      have hlist := list_split_three walk idx k
      conv_lhs => rw [hlist]
      rw [Assn.list_append, Assn.list_append]
      have hl1 : (walk.take idx).length = idx := by simp [hwalk_len]; omega
      have hl2 : (walk.take idx ++ cyc).length = idx + k := by simp [hl1, hcyc_len]
      rw [hl1, hl2, Nat.add_assoc]
    have hcyc_split : Assn.list cycA (List.replicate G.n 0) =
        Assn.list cycA (List.replicate k 0) *
        Assn.list (cycA + k) (List.replicate (G.n - k) 0) := by
      have heq : G.n = k + (G.n - k) := by omega
      conv_lhs => rw [heq]
      exact list_replicate_split cycA k (G.n - k)
    sep_apply hwalk_split
    sep_apply hcyc_split
    sep_step; sep_step
    sep_step from (cyc, List.replicate k 0)
    sep_apply hwalk_split.symm
    sep_step
    have hcyc_tail : Assn.list (cycA + k) (List.replicate (G.n - k) 0) =
        Assn.list (cycA + cyc.length) (List.replicate (G.n - cyc.length) 0) := by
      rw [hcyc_len]
    sep_apply hcyc_tail
    sep_run
  · -- initial invariant (WalkCycleInv)
    exact ⟨by simp, by simp, Nat.zero_le _, hstart_lt, mem_scc_self hstart_lt,
      fun _ h => by omega, fun _ h => by omega, by simp, fun _ h => by omega,
      fun v hv hnz => by
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_replicate] at hnz
        exact absurd rfl hnz,
      fun _ h => by omega, fun h => by omega⟩

/-! ## Procedure 4: `findCycleProg` -/

/-- Find a simple cycle in a valid graph `G` known to contain a cycle (`∃ c, G.IsCycle c`),
writing the vertices to `cycOut` and the cycle length to `lenOut`. Returns the new heap pointer. -/
wram_def findCycleProg (sccP scanP walkP : ℕ) (o, b, n, m, cycOut, lenOut, h) {
  comp := h
  h := h + n
  h := sccP(o, b, n, m, comp, h)
  nextV := h
  pos := h + n
  walk := h + 2 * n
  startC := h + 3 * n
  foundC := h + 3 * n + 1
  h := h + 3 * n + 2
  x := scanP(o, b, n, comp, nextV, startC, foundC)
  startU := mem[startC]
  k := walkP(n, nextV, pos, walk, startU, cycOut, lenOut)
  return h
}

def findCycleSpec (w : ℕ) : Spec Graph where
  pre := fun G args =>
    ⨆ (o : ℕ) (b : ℕ) (cycOut : ℕ) (lenOut : ℕ) (oldLen : ℕ) (h : ℕ),
    ⌜args = [o, b, G.n, G.m, cycOut, lenOut, h] ∧
      EdgesValid G ∧ (∃ c, G.IsCycle c) ∧
      G.n + 2 < 2 ^ w ∧ h + findCycleSpace G.n G.m < 2 ^ w⌝ *
      Assn.adj o b G.n (outAdj G) * Assn.list cycOut (List.replicate G.n 0) *
      (lenOut ↦ oldLen) * Assn.free h (2 ^ w - h)
  post := fun G args hEnd =>
    ⨆ (o : ℕ) (b : ℕ) (cycOut : ℕ) (lenOut : ℕ) (h : ℕ) (cyc : List ℕ),
    ⌜args = [o, b, G.n, G.m, cycOut, lenOut, h] ∧
      h ≤ hEnd ∧ hEnd ≤ h + findCycleSpace G.n G.m ∧
      G.IsCycle cyc ∧ cyc.Nodup ∧ 1 ≤ cyc.length ∧ cyc.length ≤ G.n⌝ *
      Assn.adj o b G.n (outAdj G) * Assn.list cycOut cyc *
      Assn.list (cycOut + cyc.length) (List.replicate (G.n - cyc.length) 0) *
      (lenOut ↦ cyc.length) * Assn.gc * Assn.free hEnd (2 ^ w - hEnd)

theorem findCycle_meets {w : ℕ} {p : Program} {f sccP scanP walkP : ℕ}
    (hp : p.procs[f]? = some (findCycleProg sccP scanP walkP))
    (hscc : Meets w p sccP ((computeSCCSpec w).withCost fun x _ =>
      computeSCCConst * (x.1.n + x.1.m + 1)))
    (hscan : Meets w p scanP ((findIntraEdgeSpec w).withCost fun x _ =>
      50 * x.1.m + 70 * x.1.n + 30))
    (hwalk : Meets w p walkP ((walkCycleSpec w).withCost fun x _ =>
      80 * x.1.n + 60)) :
    Meets w p f ((findCycleSpec w).withCost fun G _ => findCycleCost G.n G.m) := by
  sep_enter G with hG hcyc hw_n hmem
  have hn_pos : 1 ≤ G.n := by
    obtain ⟨c, hc⟩ := hcyc
    obtain ⟨u, hu, _⟩ := exists_intra_scc_edge_of_cycle hc
    omega
  have hw3 : 3 < 2 ^ w := by omega
  have hsp_raw : h + 4 * G.n + sccSpace G.n G.m + 2 < 2 ^ w := by
    unfold findCycleSpace at hmem; omega
  sep_apply free_split_of_le_cf h G.n (2 ^ w - h) (by omega)
  sep_apply (show Assn.free h G.n = Assn.list h (List.replicate G.n 0) from rfl)
  have hfree1 : Assn.free (h + G.n) (2 ^ w - h - G.n) = Assn.free (h + G.n) (2 ^ w - (h + G.n)) := by
    congr 1; omega
  sep_apply hfree1
  sep_step; sep_step
  sep_step from (G, List.replicate G.n 0)
  have hbuf_avail : 3 * G.n + 2 ≤ 2 ^ w - h_2 := by omega
  sep_apply free_split_of_le_cf h_2 (3 * G.n + 2) (2 ^ w - h_2) hbuf_avail
  have hsp_buf : Assn.free h_2 (3 * G.n + 2) =
      Assn.list h_2 (List.replicate G.n 0) *
      Assn.list (h_2 + G.n) (List.replicate G.n 0) *
      Assn.list (h_2 + 2 * G.n) (List.replicate G.n 0) *
      ((h_2 + 3 * G.n) ↦ 0) * ((h_2 + 3 * G.n + 1) ↦ 0) := by
    unfold Assn.free
    rw [show 3 * G.n + 2 = G.n + (G.n + (G.n + (1 + 1))) by omega,
      list_replicate_split h_2 G.n _,
      list_replicate_split (h_2 + G.n) G.n _,
      list_replicate_split (h_2 + G.n + G.n) G.n _,
      list_replicate_split (h_2 + G.n + G.n + G.n) 1 1]
    have h3n : h_2 + G.n + G.n + G.n = h_2 + 3 * G.n := by omega
    have h2n : h_2 + G.n + G.n = h_2 + 2 * G.n := by omega
    rw [h3n, h2n]
    simp [Assn.list, mul_assoc]
  sep_apply hsp_buf
  have hfree2 :
      Assn.free (h_2 + (3 * G.n + 2)) (2 ^ w - h_2 - (3 * G.n + 2)) =
        Assn.free (h_2 + 3 * G.n + 2) (2 ^ w - (h_2 + 3 * G.n + 2)) := by
    congr 1; omega
  sep_apply hfree2
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step from (G, comp)
  sep_step
  sep_step from (G, nextV, startU)
  sep_run
  · unfold findCycleCost; push_cast; wr_omega
  · unfold findCycleSpace; omega

/-! ## Module and `NoRand` -/

def cycleFinderMod : Module String := ⟨[
  ("findIntraEdgeVertex", fun _ => findIntraEdgeVertex),
  ("findIntraEdge", fun idx => findIntraEdge (idx "findIntraEdgeVertex")),
  ("walkCycle", fun idx => walkCycle (idx "copy")),
  ("findCycle", fun idx =>
    findCycleProg (idx "computeSCC") (idx "findIntraEdge") (idx "walkCycle"))
]⟩

theorem cycleFinderMod_noRand : cycleFinderMod.NoRand := by wram_no_rand

end NegSSSP.Reduction
