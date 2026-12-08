module

public import NegSSSP.Reduction.GraphOps
public import NegSSSP.Reduction.Prog.CheckPotential
public import NegSSSP.Wram.GraphLayout
public import NegSSSP.Wram.SignedInt
public import WordRAM.Std.Adjacency

import NegSSSP.Graph.Path
import NegSSSP.Reduction.PathDist
import Mathlib.Data.Finset.Card

/-!
# Linear-time WordRAM computation of `treeDist`

Given a valid graph `G` in CSR format (`wadj o b wt G`), a source `s < G.n`, and a parent array
`par` of length `G.n`, this module computes `(reached, dists)` satisfying
`RepresentsDistOpt G.n (treeDist G s (fun v => par.getD v 0)) reached dists` in `O(n + m + 1)`
steps and `treeDistSpace G.n = 9 * G.n + 1` heap cells.

The algorithm runs in three linear-time passes:
1. `extractParEdges`: scan CSR edges `(u, v, w)` of `G`; when `v ≠ s` and `par[v] = u`, record
   `parOk[v] := 1` and `parWt[v] := encInt w`.
2. `collectTreeEdges` + `WordRAM.Std.adjBuild`: collect the `≤ n` valid parent edges `(par[v], v)`
   and build the children CSR adjacency list.
3. `treeBfs`: BFS from `s` along the children adjacency list, accumulating signed distances via
   `zAdd`. Because every vertex has in-degree at most `1` and `s` has in-degree `0`, every vertex
   visited by the BFS at queue position `i < tail ≤ n` satisfies
   `followPar G s par i v = some d`, matching `treeDist G s par`.
-/

@[expose] public section

namespace NegSSSP.Reduction

open WordRAM WordRAM.Sep WordRAM.Std
open NegSSSP NegSSSP.Graph NegSSSP.Wram

/-! ## Pure math helpers for `followPar`, `treeEdgeList`, and BFS -/

theorem followPar_mono {G : Graph} {s : ℕ} {par : ℕ → ℕ} {fuel fuel' v : ℕ} {d : ℤ}
    (h : followPar G s par fuel v = some d) (hle : fuel ≤ fuel') :
    followPar G s par fuel' v = some d := by
  induction fuel generalizing v d fuel' with
  | zero =>
    simp only [followPar] at h
    split_ifs at h with hvs
    subst hvs
    simp only [Option.some.injEq] at h
    subst h
    cases fuel' <;> simp [followPar]
  | succ fuel ih =>
    cases fuel' with
    | zero => omega
    | succ fuel' =>
      simp only [followPar] at h ⊢
      split_ifs at h ⊢ with hvs hcond
      · exact h
      · cases hf : followPar G s par fuel (par v) with
        | none => simp [hf] at h
        | some du =>
          rw [hf] at h
          rw [ih hf (by omega)]
          exact h

theorem treeDist_eq_of_followPar {G : Graph} {s : ℕ} {par : ℕ → ℕ} {fuel v : ℕ} {d : ℤ}
    (hv : v < G.n) (hfuel : fuel < G.n) (h : followPar G s par fuel v = some d) :
    treeDist G s par v = some d := by
  unfold treeDist
  simp only [hv, ↓reduceIte]
  exact followPar_mono h (by omega)

/-- The list of valid parent edges `(par[v], v)` for vertices `v < k` with `parOk[v] ≠ 0`. -/
def treeEdgeListPrefix (k : ℕ) (par parOk : List ℕ) : List (ℕ × ℕ) :=
  ((List.range k).filter fun v => decide (parOk.getD v 0 ≠ 0)).map fun v => (par.getD v 0, v)

/-- The list of all valid parent edges `(par[v], v)` for `v < n`. -/
def treeEdgeList (n : ℕ) (par parOk : List ℕ) : List (ℕ × ℕ) :=
  treeEdgeListPrefix n par parOk

private theorem treeEdgeListPrefix_zero (par parOk : List ℕ) :
    treeEdgeListPrefix 0 par parOk = [] := rfl

private theorem treeEdgeListPrefix_succ (k : ℕ) (par parOk : List ℕ) :
    treeEdgeListPrefix (k + 1) par parOk =
      treeEdgeListPrefix k par parOk ++
        if parOk.getD k 0 ≠ 0 then [(par.getD k 0, k)] else [] := by
  unfold treeEdgeListPrefix
  rw [List.range_succ, List.filter_append, List.map_append]
  split_ifs with h
  · simp only [List.filter_cons, decide_eq_true h, ↓reduceIte, List.filter_nil, List.map_cons,
      List.map_nil]
  · simp only [List.filter_cons, decide_eq_false h, Bool.false_eq_true, ↓reduceIte,
      List.filter_nil, List.map_nil]

private theorem treeEdgeListPrefix_length_le (k : ℕ) (par parOk : List ℕ) :
    (treeEdgeListPrefix k par parOk).length ≤ k := by
  unfold treeEdgeListPrefix
  rw [List.length_map]
  exact (List.length_filter_le _ _).trans (by simp)

private theorem mem_adjOf_treeEdgeList_iff {n : ℕ} {par parOk : List ℕ} {u v : ℕ} :
    v ∈ adjOf (treeEdgeList n par parOk) u ↔
      v < n ∧ parOk.getD v 0 ≠ 0 ∧ par.getD v 0 = u := by
  simp only [adjOf, treeEdgeList, treeEdgeListPrefix, List.mem_map, List.mem_filter,
    List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨⟨x, ⟨hx, hok⟩, hpair⟩, hau⟩, rfl⟩
    have ha : a = par.getD x 0 := congrArg Prod.fst hpair |>.symm
    have hb : b = x := congrArg Prod.snd hpair |>.symm
    subst hb; exact ⟨hx, hok, ha ▸ hau⟩
  · rintro ⟨hv, hok, hpu⟩
    exact ⟨(u, v), ⟨⟨v, ⟨hv, hok⟩, Prod.ext hpu rfl⟩, rfl⟩, rfl⟩

/-- Postcondition of Pass 1 (`extractParEdges`): `parOk` marks vertices `v ≠ s` with a valid
parent edge `(par[v], v)` in `G`, and `parWt[v]` holds `encInt (G.wt (par[v]) v)`. -/
def ParEdgesExtracted (G : Graph) (s : ℕ) (par parOk parWt : List ℕ) : Prop :=
  parOk.length = G.n ∧ parWt.length = G.n ∧
  (∀ v < G.n, parOk.getD v 0 ≠ 0 ↔ (v ≠ s ∧ par.getD v 0 < G.n ∧ G.Adj (par.getD v 0) v)) ∧
  (∀ v < G.n, parOk.getD v 0 ≠ 0 → parWt.getD v 0 = encInt (G.wt (par.getD v 0) v))

/-- Remaining child-adjacency edges across vertices `< n` not yet in `popped`. -/
def remTreeEdges (T : ℕ → List ℕ) (n : ℕ) (popped : List ℕ) : ℕ :=
  (((List.range n).filter fun v => decide (v ∉ popped)).map fun v => (T v).length).sum

private theorem remTreeEdges_nil (T : ℕ → List ℕ) (n : ℕ) :
    remTreeEdges T n [] = start T n := by
  simp [remTreeEdges, start]

private theorem sum_filter_pop_aux {l popped : List ℕ} {u : ℕ} (f : ℕ → ℕ)
    (hnd : l.Nodup) (hu : u ∈ l) (hup : u ∉ popped) :
    ((l.filter fun v => decide (v ∉ popped)).map f).sum =
      f u + ((l.filter fun v => decide (v ∉ popped ++ [u])).map f).sum := by
  induction l with
  | nil => simp at hu
  | cons a as ih =>
    obtain ⟨ha_not, has_nd⟩ := List.nodup_cons.mp hnd
    rcases List.mem_cons.mp hu with rfl | hu_as
    · have htail :
          as.filter (fun v => decide (v ∉ popped)) =
            as.filter (fun v => decide (v ∉ popped ++ [u])) := by
        apply List.filter_congr
        intro x hx
        have hxu : x ≠ u := fun h => ha_not (h ▸ hx)
        simp [hxu]
      simp only [List.filter_cons, decide_eq_true hup, List.mem_append, List.mem_singleton,
        or_true, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte, List.map_cons,
        List.sum_cons, htail]
    · have hau : a ≠ u := fun h => ha_not (h ▸ hu_as)
      have hiff : (a ∉ popped ++ [u]) ↔ (a ∉ popped) := by simp [hau]
      by_cases hap : a ∉ popped
      · have hap' : a ∉ popped ++ [u] := hiff.mpr hap
        simp only [List.filter_cons, decide_eq_true hap, decide_eq_true hap', ↓reduceIte,
          List.map_cons, List.sum_cons]
        have := ih has_nd hu_as
        omega
      · have hap' : ¬ (a ∉ popped ++ [u]) := fun h => hap (hiff.mp h)
        simp only [List.filter_cons, decide_eq_false hap, decide_eq_false hap',
          Bool.false_eq_true, ↓reduceIte]
        exact ih has_nd hu_as

private theorem remTreeEdges_pop (T : ℕ → List ℕ) {n u : ℕ} {popped : List ℕ}
    (hu : u < n) (hup : u ∉ popped) :
    remTreeEdges T n popped = (T u).length + remTreeEdges T n (popped ++ [u]) :=
  sum_filter_pop_aux (fun v => (T v).length) List.nodup_range (List.mem_range.mpr hu) hup

private theorem length_lt_of_nodup_not_mem {l : List ℕ} {n v : ℕ}
    (hnd : l.Nodup) (hlt : ∀ x ∈ l, x < n) (hv : v < n) (hvn : v ∉ l) :
    l.length < n := by
  have hnd' : (v :: l).Nodup := List.nodup_cons.mpr ⟨hvn, hnd⟩
  have hsub : (v :: l).toFinset ⊆ Finset.range n := by
    intro x hx
    rw [List.mem_toFinset] at hx
    rw [Finset.mem_range]
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hv
    · exact hlt x hx'
  have hcard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd', Finset.card_range, List.length_cons] at hcard
  omega

/-! ## Pass 1: `extractParEdgesVertex` and `extractParEdges` -/

/-- Scan edges out of vertex `u` (at CSR positions `lo .. hi`) and record any valid parent edge
`(u, v)` with `v ≠ s` and `par[v] = u`. -/
wram_def extractParEdgesVertex (b, wt, par, parOk, parWt, s, u, lo, hi) {
  for k in lo .. hi {
    v := mem[b + k]
    if v == s {
      skip
    } else {
      pv := mem[par + v]
      if pv == u {
        w0 := mem[wt + k]
        mem[parOk + v] := 1
        mem[parWt + v] := w0
      }
    }
  }
  return 0
}

def ParExtractedUpTo (G : Graph) (s u r : ℕ) (par parOk parWt : List ℕ) : Prop :=
  parOk.length = G.n ∧ parWt.length = G.n ∧
  (∀ v < G.n, parOk.getD v 0 ≠ 0 ↔
    (v ≠ s ∧ ((par.getD v 0 < u ∧ G.Adj (par.getD v 0) v) ∨
      (par.getD v 0 = u ∧ ∃ j < r, ((outEdges G u).getD j (0, 0)).1 = v)))) ∧
  (∀ v < G.n, parOk.getD v 0 ≠ 0 → parWt.getD v 0 = encInt (G.wt (par.getD v 0) v))

private theorem adj_iff_exists_outEdges {G : Graph} {u v : ℕ} :
    G.Adj u v ↔ ∃ j < (outEdges G u).length, ((outEdges G u).getD j (0, 0)).1 = v := by
  constructor
  · rintro ⟨c, hc⟩
    have hm : (v, c) ∈ outEdges G u := mem_outEdges_iff.mpr hc
    obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hm
    exact ⟨j, hj, by rw [List.getD_eq_getElem _ _ hj, hget]⟩
  · rintro ⟨j, hj, h1⟩
    set vw := (outEdges G u)[j]'hj
    have hmem : (u, vw.1, vw.2) ∈ G.edges :=
      mem_outEdges_iff.mp (List.getElem_mem hj)
    have hv : vw.1 = v := by rw [List.getD_eq_getElem _ _ hj] at h1; exact h1
    rw [hv] at hmem
    exact ⟨vw.2, hmem⟩

def extractParEdgesVertexSpec (w : ℕ) :
    Spec (Graph × ℕ × ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (G, s, u, par, parOk, parWt) args =>
    ⨆ (b : ℕ) (wt : ℕ) (parA : ℕ) (okA : ℕ) (wtA : ℕ),
      ⌜args = [b, wt, parA, okA, wtA, s, u, start (outAdj G) u, start (outAdj G) (u + 1)] ∧
        G.IsValid ∧ u < G.n ∧ par.length = G.n ∧ ParExtractedUpTo G s u 0 par parOk parWt ∧
        1 < 2 ^ w⌝ *
        Assn.list b (targets G.n (outAdj G)) * Assn.list wt (wTargets G) *
        Assn.list parA par * Assn.list okA parOk * Assn.list wtA parWt
  post := fun (G, s, u, par, _parOk, _parWt) args _ =>
    ⨆ (b : ℕ) (wt : ℕ) (parA : ℕ) (okA : ℕ) (wtA : ℕ) (parOk' : List ℕ) (parWt' : List ℕ),
      ⌜args = [b, wt, parA, okA, wtA, s, u, start (outAdj G) u, start (outAdj G) (u + 1)] ∧
        ParExtractedUpTo G s (u + 1) 0 par parOk' parWt'⌝ *
        Assn.list b (targets G.n (outAdj G)) * Assn.list wt (wTargets G) *
        Assn.list parA par * Assn.list okA parOk' * Assn.list wtA parWt'

theorem extractParEdgesVertex_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some extractParEdgesVertex) :
    Meets w p f ((extractParEdgesVertexSpec w).withCost fun x _ =>
      60 * x.1.outDeg x.2.2.1 + 30) := by
  sep_enter ⟨G, s, u, par, parOk0, parWt0⟩ with hG hu hparlen hinit hw
  have hdeg : start (outAdj G) (u + 1) - start (outAdj G) u = G.outDeg u := by
    rw [start_succ, length_outAdj]; omega
  have hst_le : start (outAdj G) u ≤ start (outAdj G) (u + 1) :=
    start_mono (outAdj G) (Nat.le_succ u)
  have hhi_le : start (outAdj G) (u + 1) ≤ G.m := by
    have := start_mono (outAdj G) (show u + 1 ≤ G.n by omega)
    rw [start_outAdj_n hG.1] at this; exact this
  have hbt_len : (targets G.n (outAdj G)).length = G.m := length_targets_outAdj hG.1
  have hwt_len : (wTargets G).length = G.m := by rw [length_wTargets, start_outAdj_n hG.1]
  sep_for (fun k (t : ℕ × ℕ × ℕ × List ℕ × List ℕ) =>
      ⟨[b, wt, parA, okA, wtA, s, u, start (outAdj G) u, start (outAdj G) (u + 1),
        k, t.1, t.2.1, t.2.2.1],
       start (outAdj G) u ≤ k ∧ k ≤ start (outAdj G) (u + 1) ∧
         ParExtractedUpTo G s u (k - start (outAdj G) u) par t.2.2.2.1 t.2.2.2.2,
       45 * (start (outAdj G) (u + 1) - k) + 5,
       [Assn.list b (targets G.n (outAdj G)),
        Assn.list wt (wTargets G),
        Assn.list parA par,
        Assn.list okA t.2.2.2.1,
        Assn.list wtA t.2.2.2.2]⟩)
    with ⟨v, pv, w0, curOk, curWt⟩
  · rcases hinv_2 with ⟨hinv_ok, hinv_wt, hinv_iff, hinv_wval⟩
    set r := k - start (outAdj G) u
    have hr : r < (outEdges G u).length := by
      rw [start_succ, length_outAdj] at hhi; rw [length_outEdges]; omega
    have hkr : start (outAdj G) u + r = k := by omega
    have hr_succ : k + 1 - start (outAdj G) u = r + 1 := by omega
    set vw := (outEdges G u).getD r (0, 0)
    have hmem_e : (u, vw.1, vw.2) ∈ G.edges := by
      rw [← mem_outEdges_iff]
      simp only [vw, List.getD_eq_getElem _ _ hr]
      exact List.getElem_mem hr
    have hv_lt : vw.1 < G.n := (hG.1 _ hmem_e).2
    have hv_get : (targets G.n (outAdj G))[k]'(by omega) = vw.1 := by
      rw [← List.getD_eq_getElem _ 0 (by omega), ← hkr]
      exact targets_outAdj_getD hu hr
    have hw_get : (wTargets G)[k]'(by omega) = encInt vw.2 := by
      rw [← List.getD_eq_getElem _ 0 (by omega), ← hkr]
      exact wTargets_getD hu hr
    sep_step
    have hv_eq : v_1 = vw.1 := by rw [hv_1]; exact hv_get
    subst hv_eq
    sep_step
    · -- v == s
      sep_run
      rw [hr_succ]
      refine ⟨hinv_ok, hinv_wt, ?_, hinv_wval⟩
      intro x hx
      rw [hinv_iff x hx]
      constructor
      · rintro ⟨hxs, hlt | ⟨heq, j, hj, hjeq⟩⟩
        · exact ⟨hxs, Or.inl hlt⟩
        · exact ⟨hxs, Or.inr ⟨heq, j, by omega, hjeq⟩⟩
      · rintro ⟨hxs, hlt | ⟨heq, j, hj, hjeq⟩⟩
        · exact ⟨hxs, Or.inl hlt⟩
        · have hj' : j < r := by
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjlt | rfl
            · exact hjlt
            · exfalso; rw [← hjeq] at hxs; exact hxs hcond
          exact ⟨hxs, Or.inr ⟨heq, j, hj', hjeq⟩⟩
    · -- v ≠ s
      sep_step
      have hpv_eq : pv_1 = par.getD vw.1 0 := by
        rw [hpv_1, List.getD_eq_getElem _ 0 (by omega)]
      subst hpv_eq
      sep_step
      · -- par[v] == u
        sep_step
        have hw0_eq : w0_1 = encInt vw.2 := by rw [hw0_1]; exact hw_get
        subst hw0_eq
        sep_run
        rw [hr_succ]
        refine ⟨by simp [hinv_ok], by simp [hinv_wt], ?_, ?_⟩
        · intro x hx
          by_cases hxv : x = vw.1
          · subst hxv
            rw [List.getD_eq_getElem _ 0 (by simp; omega), List.getElem_set_self]
            exact ⟨fun _ => ⟨hcond, Or.inr ⟨hcond_1, r, by omega, rfl⟩⟩, fun _ => by omega⟩
          · rw [List.getD_eq_getElem _ 0 (by simp; omega), List.getElem_set_ne (by omega),
              ← List.getD_eq_getElem _ 0 (by omega), hinv_iff x hx]
            constructor
            · rintro ⟨hxs, hlt | ⟨heq, j, hj, hjeq⟩⟩
              · exact ⟨hxs, Or.inl hlt⟩
              · exact ⟨hxs, Or.inr ⟨heq, j, by omega, hjeq⟩⟩
            · rintro ⟨hxs, hlt | ⟨heq, j, hj, hjeq⟩⟩
              · exact ⟨hxs, Or.inl hlt⟩
              · have hj' : j < r := by
                  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjlt | rfl
                  · exact hjlt
                  · exact absurd hjeq.symm hxv
                exact ⟨hxs, Or.inr ⟨heq, j, hj', hjeq⟩⟩
        · intro x hx hokx
          by_cases hxv : x = vw.1
          · subst hxv
            rw [List.getD_eq_getElem _ 0 (by simp; omega), List.getElem_set_self, hcond_1,
              hG.wt_eq_of_mem hmem_e]
          · rw [List.getD_eq_getElem _ 0 (by simp; omega), List.getElem_set_ne (by omega),
              ← List.getD_eq_getElem _ 0 (by omega)] at hokx ⊢
            exact hinv_wval x hx hokx
      · -- par[v] ≠ u
        sep_run
        rw [hr_succ]
        refine ⟨hinv_ok, hinv_wt, ?_, hinv_wval⟩
        intro x hx
        rw [hinv_iff x hx]
        constructor
        · rintro ⟨hxs, hlt | ⟨heq, j, hj, hjeq⟩⟩
          · exact ⟨hxs, Or.inl hlt⟩
          · exact ⟨hxs, Or.inr ⟨heq, j, by omega, hjeq⟩⟩
        · rintro ⟨hxs, hlt | ⟨heq, j, hj, hjeq⟩⟩
          · exact ⟨hxs, Or.inl hlt⟩
          · have hj' : j < r := by
              rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjlt | rfl
              · exact hjlt
              · exfalso; rw [← hjeq] at heq; exact hcond_1 heq
            exact ⟨hxs, Or.inr ⟨heq, j, hj', hjeq⟩⟩
  · have hdone : start (outAdj G) (u + 1) - start (outAdj G) u = (outEdges G u).length := by
      rw [hdeg, length_outEdges]
    rcases hinv_2 with ⟨hok, hwt, hiff, hwval⟩
    sep_run
    refine ⟨hok, hwt, ?_, hwval⟩
    intro v hv
    rw [hiff v hv, hdone]
    constructor
    · rintro ⟨hvs, ⟨hlt, hadj⟩ | ⟨heq, j, hj, hjeq⟩⟩
      · exact ⟨hvs, Or.inl ⟨by omega, hadj⟩⟩
      · refine ⟨hvs, Or.inl ⟨by omega, ?_⟩⟩
        rw [heq]; exact adj_iff_exists_outEdges.mpr ⟨j, hj, hjeq⟩
    · rintro ⟨hvs, ⟨hlt, hadj⟩ | ⟨_, j, hj, _⟩⟩
      · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hlt' | heq
        · exact ⟨hvs, Or.inl ⟨hlt', hadj⟩⟩
        · refine ⟨hvs, Or.inr ⟨heq, ?_⟩⟩
          rw [heq] at hadj; exact adj_iff_exists_outEdges.mp hadj
      · omega
  · simpa using hinit

/-- Extract all valid parent edges `(par[v], v)` with `v ≠ s` across all vertices `0, …, n - 1`. -/
wram_def extractParEdges (epvP : ℕ) (o, b, wt, par, parOk, parWt, s, n) {
  for u in 0 .. n {
    lo := mem[o + u]
    hi := mem[o + u + 1]
    x := epvP(b, wt, par, parOk, parWt, s, u, lo, hi)
  }
  return 0
}

def extractParEdgesSpec (w : ℕ) : Spec (Graph × ℕ × List ℕ) where
  pre := fun (G, s, par) args => ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (parA : ℕ) (okA : ℕ) (wtA : ℕ),
    ⌜args = [o, b, wt, parA, okA, wtA, s, G.n] ∧ G.IsValid ∧ par.length = G.n ∧ 1 < 2 ^ w⌝ *
      wadj o b wt G * Assn.list parA par *
      Assn.list okA (List.replicate G.n 0) * Assn.list wtA (List.replicate G.n 0)
  post := fun (G, s, par) args _ =>
    ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (parA : ℕ) (okA : ℕ) (wtA : ℕ) (parOk : List ℕ) (parWt : List ℕ),
      ⌜args = [o, b, wt, parA, okA, wtA, s, G.n] ∧ ParEdgesExtracted G s par parOk parWt⌝ *
        wadj o b wt G * Assn.list parA par * Assn.list okA parOk * Assn.list wtA parWt

theorem extractParEdges_meets {w : ℕ} {p : Program} {f epvP : ℕ}
    (hp : p.procs[f]? = some (extractParEdges epvP))
    (hepv : Meets w p epvP ((extractParEdgesVertexSpec w).withCost fun x _ =>
      60 * x.1.outDeg x.2.2.1 + 30)) :
    Meets w p f ((extractParEdgesSpec w).withCost fun x _ => 65 * x.1.m + 65 * x.1.n + 35) := by
  sep_enter ⟨G, s, par⟩ with hG hparlen hw
  have hwadj : wadj o b wt G =
      Assn.list o (offsets G.n (outAdj G)) * Assn.list b (targets G.n (outAdj G)) *
        Assn.list wt (wTargets G) := rfl
  sep_apply hwadj
  sep_for (fun u (t : ℕ × ℕ × ℕ × List ℕ × List ℕ) =>
      ⟨[o, b, wt, parA, okA, wtA, s, G.n, u, t.1, t.2.1, t.2.2.1],
       u ≤ G.n ∧ ParExtractedUpTo G s u 0 par t.2.2.2.1 t.2.2.2.2,
       60 * (G.m - start (outAdj G) u) + 55 * (G.n - u) + 10,
       [Assn.list o (offsets G.n (outAdj G)),
        Assn.list b (targets G.n (outAdj G)),
        Assn.list wt (wTargets G),
        Assn.list parA par,
        Assn.list okA t.2.2.2.1,
        Assn.list wtA t.2.2.2.2]⟩)
    with ⟨lo, hi, x, curOk, curWt⟩
  · have hlo_get : (offsets G.n (outAdj G))[u]'(by rw [length_offsets]; omega) =
        start (outAdj G) u := by
      rw [← List.getD_eq_getElem _ 0 (by rw [length_offsets]; omega)]
      exact offsets_getD (outAdj G) (by omega)
    have hhi_get : (offsets G.n (outAdj G))[u + 1]'(by rw [length_offsets]; omega) =
        start (outAdj G) (u + 1) := by
      rw [← List.getD_eq_getElem _ 0 (by rw [length_offsets]; omega)]
      exact offsets_getD (outAdj G) (by omega)
    have hst_succ : start (outAdj G) (u + 1) = start (outAdj G) u + G.outDeg u := by
      rw [start_succ, length_outAdj]
    have hst_le : start (outAdj G) (u + 1) ≤ G.m := by
      have := start_mono (outAdj G) (show u + 1 ≤ G.n by omega)
      rw [start_outAdj_n hG.1] at this; exact this
    sep_step
    have hlo_eq : lo_1 = start (outAdj G) u := by rw [hlo_1]; exact hlo_get
    subst hlo_eq
    sep_step
    have hhi_eq : hi_1 = start (outAdj G) (u + 1) := by rw [hhi_1]; exact hhi_get
    subst hhi_eq
    sep_step from (G, s, u, par, curOk, curWt)
  · rcases hinv_1 with ⟨hok, hwt, hiff, hwval⟩
    sep_run
    · rw [hwadj]; sep_entail
      have := start_outAdj_n hG.1; omega
    · refine ⟨hok, hwt, ?_, hwval⟩
      intro v hv
      rw [hiff v hv]
      simp

/-! ## Pass 2: `collectTreeEdges` -/

/-- Collect all `(par[v], v)` pairs with `parOk[v] ≠ 0` into `eOut` (2 words per edge) and return
the number of edges written. -/
wram_def collectTreeEdges (par, parOk, n, eOut) {
  cnt := 0
  for v in 0 .. n {
    ok := mem[parOk + v]
    if ok == 0 {
      skip
    } else {
      u := mem[par + v]
      mem[eOut + cnt + cnt] := u
      mem[eOut + cnt + cnt + 1] := v
      cnt := cnt + 1
    }
  }
  return cnt
}

def collectTreeEdgesSpec (w : ℕ) : Spec (ℕ × List ℕ × List ℕ) where
  pre := fun (n, par, parOk) args => ⨆ (parA : ℕ) (okA : ℕ) (eOut : ℕ),
    ⌜args = [parA, okA, n, eOut] ∧ par.length = n ∧ parOk.length = n ∧
      eOut + 2 * n < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list parA par * Assn.list okA parOk * Assn.list eOut (List.replicate (2 * n) 0)
  post := fun (n, par, parOk) args mTree => ⨆ (parA : ℕ) (okA : ℕ) (eOut : ℕ) (rem : List ℕ),
    ⌜args = [parA, okA, n, eOut] ∧ mTree = (treeEdgeList n par parOk).length ∧
      rem.length = 2 * n - 2 * mTree⌝ *
      Assn.list parA par * Assn.list okA parOk *
      Assn.list eOut (edgeCells (treeEdgeList n par parOk)) *
      Assn.list (eOut + 2 * mTree) rem

private theorem length_edgeCells (E : List (ℕ × ℕ)) : (edgeCells E).length = 2 * E.length := by
  induction E with
  | nil => rfl
  | cons e es ih => simp [edgeCells]; omega

private theorem edgeCells_append (E₁ E₂ : List (ℕ × ℕ)) :
    edgeCells (E₁ ++ E₂) = edgeCells E₁ ++ edgeCells E₂ := by
  simp [edgeCells, List.flatMap_append]

private theorem set_two_take {buf : List ℕ} {k u v : ℕ} (hk : 2 * k + 1 < buf.length) :
    ((buf.set (2 * k) u).set (2 * k + 1) v).take (2 * (k + 1)) =
      buf.take (2 * k) ++ [u, v] := by
  apply List.ext_getElem
  · simp; omega
  · intro i hi1 hi2
    simp only [List.length_take, List.length_set] at hi1
    by_cases hi : i < 2 * k
    · rw [List.getElem_take, List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
        List.getElem_append_left (by simp; omega), List.getElem_take]
    · by_cases hi' : i = 2 * k
      · subst hi'
        rw [List.getElem_take, List.getElem_set_ne (by omega), List.getElem_set_self,
          List.getElem_append_right (by rw [List.length_take]; omega)]
        simp [List.length_take, Nat.min_eq_left (show 2 * k ≤ buf.length by omega)]
      · have hi'' : i = 2 * k + 1 := by omega
        subst hi''
        rw [List.getElem_take, List.getElem_set_self,
          List.getElem_append_right (by rw [List.length_take]; omega)]
        simp [List.length_take, Nat.min_eq_left (show 2 * k ≤ buf.length by omega)]

theorem collectTreeEdges_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some collectTreeEdges) :
    Meets w p f ((collectTreeEdgesSpec w).withCost fun x _ => 55 * x.1 + 30) := by
  sep_enter ⟨n, par, parOk⟩ with hparlen hoklen hfit hw
  sep_step
  sep_for (fun v (t : ℕ × ℕ × ℕ × List ℕ) =>
      ⟨[parA, okA, n, eOut, t.1, v, t.2.1, t.2.2.1],
       v ≤ n ∧ t.1 = (treeEdgeListPrefix v par parOk).length ∧
         t.2.2.2.length = 2 * n ∧
         t.2.2.2.take (2 * t.1) = edgeCells (treeEdgeListPrefix v par parOk),
       45 * (n - v) + 5,
       [Assn.list parA par, Assn.list okA parOk, Assn.list eOut t.2.2.2]⟩)
    with ⟨cnt, ok, u, buf⟩
  · have hcnt_le : cnt ≤ v := hinv_1 ▸ treeEdgeListPrefix_length_le v par parOk
    have hok_get : parOk[v]'(by omega) = parOk.getD v 0 := (List.getD_eq_getElem _ 0 (by omega)).symm
    sep_step
    rw [hok_get]
    sep_step
    · -- parOk[v] == 0
      sep_run
      · rw [treeEdgeListPrefix_succ]; simp only [hcond, ne_eq, not_true_eq_false, ↓reduceIte,
          List.append_nil]; exact hinv_1
      · rw [treeEdgeListPrefix_succ]; simp only [hcond, ne_eq, not_true_eq_false, ↓reduceIte,
          List.append_nil]; exact hinv_3
    · -- parOk[v] ≠ 0
      have hu_get : par[v]'(by omega) = par.getD v 0 := (List.getD_eq_getElem _ 0 (by omega)).symm
      sep_step
      rw [hu_get]
      sep_run
      · rw [treeEdgeListPrefix_succ]; simp only [hcond, ne_eq, not_false_eq_true, ↓reduceIte,
          List.length_append, List.length_singleton]; omega
      · rw [treeEdgeListPrefix_succ]; simp only [hcond, ne_eq, not_false_eq_true, ↓reduceIte,
          edgeCells_append]
        have hset : ((buf.set (cnt + cnt) (par.getD v 0)).set (cnt + cnt + 1) v).take
            (2 * (cnt + 1)) = buf.take (2 * cnt) ++ [par.getD v 0, v] := by
          have h1 : cnt + cnt = 2 * cnt := by omega
          rw [h1]
          exact set_two_take (by omega)
        rw [hset, hinv_3]; rfl
  · have hsplit : buf = edgeCells (treeEdgeList n par parOk) ++ buf.drop (2 * cnt) := by
      conv_lhs => rw [← List.take_append_drop (2 * cnt) buf]
      rw [hinv_3]; rfl
    have hcnt_le : cnt ≤ n := hinv_1 ▸ treeEdgeListPrefix_length_le n par parOk
    have helen : (edgeCells (treeEdgeList n par parOk)).length = 2 * cnt := by
      rw [length_edgeCells, treeEdgeList, ← hinv_1]
    sep_apply (show Assn.list eOut buf =
        Assn.list eOut (edgeCells (treeEdgeList n par parOk)) *
          Assn.list (eOut + 2 * cnt) (buf.drop (2 * cnt)) by
      conv_lhs => rw [hsplit]
      rw [Assn.list_append, helen])
    sep_run
    exact hinv_1

/-! ## Pass 3: `treeBfsScan` and `treeBfs` -/

/-- BFS invariant for `treeBfs` and `treeBfsScan`. -/
structure BfsInv (G : Graph) (s : ℕ) (par parOk : List ℕ) (head tail : ℕ)
    (reached dists q : List ℕ) : Prop where
  hlen_r : reached.length = G.n
  hlen_d : dists.length = G.n
  hlen_q : q.length = G.n
  hhead_le : head ≤ tail
  htail_pos : 1 ≤ tail
  htail_le : tail ≤ G.n
  hq_lt : ∀ i < tail, q.getD i 0 < G.n
  hq_nd : (q.take tail).Nodup
  hq0 : q.getD 0 0 = s
  hreach_iff : ∀ v < G.n, reached.getD v 0 ≠ 0 ↔ ∃ i < tail, q.getD i 0 = v
  hreach_val : ∀ i < tail,
    ∃ d : ℤ, followPar G s (fun x => par.getD x 0) i (q.getD i 0) = some d ∧
      dists.getD (q.getD i 0) 0 = encInt d
  hpopped : ∀ i < head, ∀ v ∈ adjOf (treeEdgeList G.n par parOk) (q.getD i 0),
    reached.getD v 0 ≠ 0

private theorem bfsInv_finish_represents {G : Graph} {s : ℕ} {par parOk parWt : List ℕ}
    {tail : ℕ} {reached dists q : List ℕ}
    (hs : s < G.n) (hpar : ParEdgesExtracted G s par parOk parWt)
    (hinv : BfsInv G s par parOk tail tail reached dists q) :
    RepresentsDistOpt G.n (treeDist G s fun x => par.getD x 0) reached dists := by
  refine ⟨hinv.hlen_r, hinv.hlen_d, fun v hv => ?_⟩
  have hcomplete : ∀ fuel x, x < G.n → (followPar G s (fun z => par.getD z 0) fuel x).isSome →
      reached.getD x 0 ≠ 0 := by
    intro fuel
    induction fuel with
    | zero =>
      intro x hx hsome
      simp only [followPar] at hsome
      split_ifs at hsome with hxs
      · subst hxs
        exact (hinv.hreach_iff x hx).mpr ⟨0, hinv.htail_pos, hinv.hq0⟩
      · simp at hsome
    | succ fuel ih =>
      intro x hx hsome
      simp only [followPar] at hsome
      split_ifs at hsome with hxs hcond
      · subst hxs
        exact (hinv.hreach_iff x hx).mpr ⟨0, hinv.htail_pos, hinv.hq0⟩
      · obtain ⟨hpu_lt, hedge⟩ := hcond
        have hadj : G.Adj (par.getD x 0) x := (hasEdge_iff_adj G _ _).mp hedge
        cases hf : followPar G s (fun z => par.getD z 0) fuel (par.getD x 0) with
        | none =>
          rw [hf] at hsome
          simp at hsome
        | some du =>
          have hu_reach : reached.getD (par.getD x 0) 0 ≠ 0 :=
            ih (par.getD x 0) hpu_lt (by rw [hf]; rfl)
          obtain ⟨i, hi, hqi⟩ := (hinv.hreach_iff _ hpu_lt).mp hu_reach
          have hokx : parOk.getD x 0 ≠ 0 := (hpar.2.2.1 x hx).mpr ⟨hxs, hpu_lt, hadj⟩
          have hv_mem : x ∈ adjOf (treeEdgeList G.n par parOk) (q.getD i 0) :=
            mem_adjOf_treeEdgeList_iff.mpr ⟨hx, hokx, hqi.symm⟩
          exact hinv.hpopped i hi x hv_mem
      · simp at hsome
  cases htd : treeDist G s (fun x => par.getD x 0) v with
  | none =>
    by_contra hne
    obtain ⟨i, hi, hqi⟩ := (hinv.hreach_iff v hv).mp hne
    obtain ⟨d, hfp, _⟩ := hinv.hreach_val i hi
    rw [hqi] at hfp
    have htd' := treeDist_eq_of_followPar hv (lt_of_lt_of_le hi hinv.htail_le) hfp
    rw [htd] at htd'
    exact absurd htd' (by simp)
  | some d =>
    have hfp_some : (followPar G s (fun x => par.getD x 0) (G.n - 1) v).isSome := by
      unfold treeDist at htd
      simp only [hv, ↓reduceIte] at htd
      rw [htd]; rfl
    have hrv : reached.getD v 0 ≠ 0 := hcomplete (G.n - 1) v hv hfp_some
    obtain ⟨i, hi, hqi⟩ := (hinv.hreach_iff v hv).mp hrv
    obtain ⟨d', hfp', hdist'⟩ := hinv.hreach_val i hi
    rw [hqi] at hfp' hdist'
    have htd' := treeDist_eq_of_followPar hv (lt_of_lt_of_le hi hinv.htail_le) hfp'
    rw [htd] at htd'
    have hdd : d' = d := Option.some.inj htd'.symm
    subst hdd
    exact ⟨hrv, hdist'⟩

/-- Scan the children of `u` (at CSR positions `lo .. hi` of `cb`), pushing unvisited children onto
the BFS queue `q` with updated distances via `zAdd`. Returns the new `tail`. -/
wram_def treeBfsScan (zAddP : ℕ) (cb, parWt, reached, dists, q, du, lo, hi, tail) {
  for k in lo .. hi {
    v := mem[cb + k]
    rv := mem[reached + v]
    if rv == 0 {
      wv := mem[parWt + v]
      dv := zAddP(du, wv)
      mem[reached + v] := 1
      mem[dists + v] := dv
      mem[q + tail] := v
      tail := tail + 1
    }
  }
  return tail
}

def treeBfsScanSpec (w : ℕ) :
    Spec (Graph × ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ × ℤ × List ℕ × List ℕ × List ℕ) where
  pre := fun (G, s, par, parOk, parWt, head, tail, du, reached, dists, q) args =>
    let E := treeEdgeList G.n par parOk
    let u := q.getD head 0
    ⨆ (cb : ℕ) (wtA : ℕ) (rA : ℕ) (dA : ℕ) (qA : ℕ),
      ⌜args = [cb, wtA, rA, dA, qA, encInt du,
          start (adjOf E) u, start (adjOf E) (u + 1), tail] ∧
        ParEdgesExtracted G s par parOk parWt ∧
        head < tail ∧ BfsInv G s par parOk head tail reached dists q ∧
        followPar G s (fun x => par.getD x 0) head u = some du ∧
        (∀ v < G.n, ∀ d, treeDist G s (fun x => par.getD x 0) v = some d → encInt d < 2 ^ w) ∧
        G.n < 2 ^ w ∧ 2 < 2 ^ w⌝ *
        Assn.list cb (targets G.n (adjOf E)) * Assn.list wtA parWt *
        Assn.list rA reached * Assn.list dA dists * Assn.list qA q
  post := fun (G, s, par, parOk, parWt, head, tail, du, _reached, _dists, q) args tail' =>
    let E := treeEdgeList G.n par parOk
    let u := q.getD head 0
    ⨆ (cb : ℕ) (wtA : ℕ) (rA : ℕ) (dA : ℕ) (qA : ℕ)
        (reached' : List ℕ) (dists' : List ℕ) (q' : List ℕ),
      ⌜args = [cb, wtA, rA, dA, qA, encInt du,
          start (adjOf E) u, start (adjOf E) (u + 1), tail] ∧
        tail ≤ tail' ∧ q'.take (head + 1) = q.take (head + 1) ∧
        BfsInv G s par parOk (head + 1) tail' reached' dists' q'⌝ *
        Assn.list cb (targets G.n (adjOf E)) * Assn.list wtA parWt *
        Assn.list rA reached' * Assn.list dA dists' * Assn.list qA q'

private theorem take_set_succ {q : List ℕ} {t v : ℕ} (ht : t < q.length) :
    (q.set t v).take (t + 1) = q.take t ++ [v] := by
  apply List.ext_getElem
  · simp; omega
  · intro i hi1 hi2
    by_cases hi : i < t
    · rw [List.getElem_take, List.getElem_set_ne (by omega),
        List.getElem_append_left (by simp; omega), List.getElem_take]
    · have hit : i = t := by simp only [List.length_take, List.length_set] at hi1; omega
      subst hit
      rw [List.getElem_take, List.getElem_set_self,
        List.getElem_append_right (by rw [List.length_take]; omega)]
      simp [List.length_take, Nat.min_eq_left (show i ≤ q.length by omega)]

private theorem getD_mem_take_iff {q : List ℕ} {t v : ℕ} (ht : t ≤ q.length) :
    v ∈ q.take t ↔ ∃ i < t, q.getD i 0 = v := by
  constructor
  · intro hm
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hm
    rw [List.length_take, Nat.min_eq_left ht] at hi
    rw [List.getElem_take] at hget
    exact ⟨i, hi, by rw [List.getD_eq_getElem _ 0 (by omega), hget]⟩
  · rintro ⟨i, hi, hget⟩
    have hi' : i < (q.take t).length := by rw [List.length_take, Nat.min_eq_left ht]; exact hi
    have hmem := List.getElem_mem hi'
    rw [List.getElem_take] at hmem
    rw [List.getD_eq_getElem _ 0 (by omega)] at hget
    rwa [hget] at hmem

theorem treeBfsScan_meets {w : ℕ} {p : Program} {f zAddP : ℕ}
    (hp : p.procs[f]? = some (treeBfsScan zAddP))
    (hadd : Meets w p zAddP ((zAddSpec w).withCost fun _ _ => 35)) :
    Meets w p f ((treeBfsScanSpec w).withCost fun x _ =>
      let G := x.1
      let par := x.2.2.1
      let parOk := x.2.2.2.1
      let head := x.2.2.2.2.2.1
      let q := x.2.2.2.2.2.2.2.2.2.2
      120 * (adjOf (treeEdgeList G.n par parOk) (q.getD head 0)).length + 40) := by
  sep_enter ⟨G, s, par, parOk, parWt, head, tail0, du, reached0, dists0, q0⟩ with
    hpar hht hinv0 hfp_u hfits hgn hw
  set E := treeEdgeList G.n par parOk
  set u := q0.getD head 0
  have hu_lt : u < G.n := hinv0.hq_lt head hht
  have hcb_len : (targets G.n (adjOf E)).length = start (adjOf E) G.n :=
    length_targets G.n (adjOf E)
  have hst_le : start (adjOf E) u ≤ start (adjOf E) (u + 1) :=
    start_mono (adjOf E) (Nat.le_succ u)
  have hhi_le : start (adjOf E) (u + 1) ≤ start (adjOf E) G.n :=
    start_mono (adjOf E) (by omega)
  have hdeg : start (adjOf E) (u + 1) - start (adjOf E) u = (adjOf E u).length := by
    rw [start_succ]; omega
  sep_for (fun k (t : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ) =>
      ⟨[cb, wtA, rA, dA, qA, encInt du, start (adjOf E) u, start (adjOf E) (u + 1),
        t.1, k, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1],
       start (adjOf E) u ≤ k ∧ k ≤ start (adjOf E) (u + 1) ∧
         tail0 ≤ t.1 ∧ t.2.2.2.2.2.2.2.take (head + 1) = q0.take (head + 1) ∧
         BfsInv G s par parOk head t.1 t.2.2.2.2.2.1 t.2.2.2.2.2.2.1 t.2.2.2.2.2.2.2 ∧
         (∀ j < k - start (adjOf E) u,
           t.2.2.2.2.2.1.getD ((adjOf E u).getD j 0) 0 ≠ 0),
       100 * (start (adjOf E) (u + 1) - k) + 5,
       [Assn.list cb (targets G.n (adjOf E)),
        Assn.list wtA parWt,
        Assn.list rA t.2.2.2.2.2.1,
        Assn.list dA t.2.2.2.2.2.2.1,
        Assn.list qA t.2.2.2.2.2.2.2]⟩)
    with ⟨curTail, v, rv, wv, dv, curR, curD, curQ⟩
  · set r := k - start (adjOf E) u
    have hr : r < (adjOf E u).length := by rw [start_succ] at hhi; omega
    have hkr : start (adjOf E) u + r = k := by omega
    have hr_succ : k + 1 - start (adjOf E) u = r + 1 := by omega
    set child := (adjOf E u).getD r 0
    have hchild_mem : child ∈ adjOf E u := by
      simp only [child, List.getD_eq_getElem _ _ hr]; exact List.getElem_mem hr
    obtain ⟨hchild_lt, hchild_ok, hchild_par⟩ := mem_adjOf_treeEdgeList_iff.mp hchild_mem
    obtain ⟨hchild_ne_s, _, hchild_adj⟩ := (hpar.2.2.1 child hchild_lt).mp hchild_ok
    rw [hchild_par] at hchild_adj
    have hchild_wt : parWt.getD child 0 = encInt (G.wt u child) := by
      have := hpar.2.2.2 child hchild_lt hchild_ok
      rwa [hchild_par] at this
    have hv_get : (targets G.n (adjOf E))[k]'(by omega) = child := by
      rw [← List.getD_eq_getElem _ 0 (by omega), ← hkr]
      exact targets_getD hu_lt hr
    have hlen_r := hinv_4.hlen_r
    have hlen_d := hinv_4.hlen_d
    have hlen_q := hinv_4.hlen_q
    have hcurTail_le := hinv_4.htail_le
    have hcurHead_le := hinv_4.hhead_le
    have hcurTail_pos := hinv_4.htail_pos
    have hparwt_len := hpar.2.1
    sep_step
    have hv_eq : v_1 = child := by rw [hv_1]; exact hv_get
    subst hv_eq
    have hrv_get : curR[child]'(by omega) = curR.getD child 0 :=
      (List.getD_eq_getElem _ 0 (by omega)).symm
    sep_step
    rw [hrv_get]
    sep_step
    · -- rv == 0: discover child!
      have hnot_in : child ∉ curQ.take curTail := by
        rw [getD_mem_take_iff (by omega)]
        intro hex
        exact absurd ((hinv_4.hreach_iff child hchild_lt).mpr hex) (by omega)
      have hcurTail_lt : curTail < G.n := by
        have hlen := length_lt_of_nodup_not_mem hinv_4.hq_nd
          (fun x hx => by
            obtain ⟨i, hi, hqi⟩ := (getD_mem_take_iff (by omega)).mp hx
            exact hqi ▸ hinv_4.hq_lt i hi)
          hchild_lt hnot_in
        rw [List.length_take, Nat.min_eq_left (by omega)] at hlen
        exact hlen
      have hfp_child :
          followPar G s (fun x => par.getD x 0) (head + 1) child =
            some (du + G.wt u child) := by
        simp only [followPar, hchild_ne_s, ↓reduceIte, hchild_par, hu_lt,
          (hasEdge_iff_adj G u child).mpr hchild_adj, and_self, hfp_u]
      have hfp_child_tail :
          followPar G s (fun x => par.getD x 0) curTail child =
            some (du + G.wt u child) :=
        followPar_mono hfp_child (by omega)
      have htd_child :
          treeDist G s (fun x => par.getD x 0) child = some (du + G.wt u child) :=
        treeDist_eq_of_followPar hchild_lt hcurTail_lt hfp_child_tail
      have hfit_child : encInt (du + G.wt u child) < 2 ^ w :=
        hfits child hchild_lt _ htd_child
      have hwv_get : parWt[child]'(by omega) = encInt (G.wt u child) := by
        rw [← List.getD_eq_getElem _ 0 (by omega), hchild_wt]
      sep_step
      rw [hwv_get]
      sep_step from (du, G.wt u child)
      sep_run
      · -- take (head + 1) unchanged
        rw [List.take_set_of_le (by omega), hinv_3]
      · -- BfsInv preserved
        refine ⟨by simp [hlen_r], by simp [hlen_d], by simp [hlen_q], by omega, by omega,
          by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro i hi
          by_cases hit : i = curTail
          · subst hit
            rw [List.getD_eq_getElem _ 0 (by rw [List.length_set]; omega), List.getElem_set_self]
            exact hchild_lt
          · rw [List.getD_eq_getElem _ 0 (by rw [List.length_set]; omega),
              List.getElem_set_ne (by omega), ← List.getD_eq_getElem _ 0 (by omega)]
            exact hinv_4.hq_lt i (by omega)
        · rw [take_set_succ (by omega), List.nodup_append]
          refine ⟨hinv_4.hq_nd, List.nodup_singleton _, fun x hx y hy => ?_⟩
          simp only [List.mem_singleton] at hy; subst hy
          exact fun heq => hnot_in (heq ▸ hx)
        · rw [List.getD_eq_getElem _ 0 (by rw [List.length_set]; omega),
            List.getElem_set_ne (by omega), ← List.getD_eq_getElem _ 0 (by omega)]
          exact hinv_4.hq0
        · intro x hx
          by_cases hxc : x = child
          · subst hxc
            rw [List.getD_eq_getElem _ 0 (by rw [List.length_set]; omega), List.getElem_set_self]
            exact ⟨fun _ => ⟨curTail, by omega, by
              rw [List.getD_eq_getElem _ 0 (by rw [List.length_set]; omega), List.getElem_set_self]⟩,
              fun _ => by omega⟩
          · rw [List.getD_eq_getElem _ 0 (by rw [List.length_set]; omega),
              List.getElem_set_ne (by omega), ← List.getD_eq_getElem _ 0 (by omega),
              hinv_4.hreach_iff x hx]
            constructor
            · rintro ⟨i, hi, hqi⟩
              refine ⟨i, by omega, ?_⟩
              rw [List.getD_eq_getElem _ 0 (by rw [List.length_set]; omega),
                List.getElem_set_ne (by omega), ← List.getD_eq_getElem _ 0 (by omega)]
              exact hqi
            · rintro ⟨i, hi, hqi⟩
              by_cases hit : i = curTail
              · subst hit
                rw [List.getD_eq_getElem _ 0 (by rw [List.length_set]; omega),
                  List.getElem_set_self] at hqi
                exact absurd hqi.symm hxc
              · rw [List.getD_eq_getElem _ 0 (by rw [List.length_set]; omega),
                  List.getElem_set_ne (by omega), ← List.getD_eq_getElem _ 0 (by omega)] at hqi
                exact ⟨i, by omega, hqi⟩
        · intro i hi
          by_cases hit : i = curTail
          · subst hit
            rw [List.getD_eq_getElem _ 0 (by rw [List.length_set]; omega), List.getElem_set_self]
            refine ⟨du + G.wt u child, hfp_child_tail, ?_⟩
            rw [List.getD_eq_getElem _ 0 (by rw [List.length_set]; omega),
              List.getElem_set_self, hdv_1]
          · have hi' : i < curTail := by omega
            have hqi_eq : (curQ.set curTail child).getD i 0 = curQ.getD i 0 := by
              rw [List.getD_eq_getElem _ 0 (by rw [List.length_set]; omega),
                List.getElem_set_ne (by omega), ← List.getD_eq_getElem _ 0 (by omega)]
            have hqi_ne : curQ.getD i 0 ≠ child := fun heq =>
              hnot_in ((getD_mem_take_iff (by omega)).mpr ⟨i, hi', heq⟩)
            have hqi_lt := hinv_4.hq_lt i hi'
            obtain ⟨d, hfp, hd⟩ := hinv_4.hreach_val i hi'
            rw [hqi_eq]
            refine ⟨d, hfp, ?_⟩
            rw [List.getD_eq_getElem _ 0 (by rw [List.length_set]; omega),
              List.getElem_set_ne hqi_ne.symm, ← List.getD_eq_getElem _ 0 (by omega)]
            exact hd
        · intro i hi x hx
          have hqi_eq : (curQ.set curTail child).getD i 0 = curQ.getD i 0 := by
            rw [List.getD_eq_getElem _ 0 (by rw [List.length_set]; omega),
              List.getElem_set_ne (by omega), ← List.getD_eq_getElem _ 0 (by omega)]
          rw [hqi_eq] at hx
          have hx_lt : x < G.n := (mem_adjOf_treeEdgeList_iff.mp hx).1
          by_cases hxc : x = child
          · subst hxc
            rw [List.getD_eq_getElem _ 0 (by rw [List.length_set]; omega),
              List.getElem_set_self]; omega
          · rw [List.getD_eq_getElem _ 0 (by rw [List.length_set]; omega),
              List.getElem_set_ne (by omega), ← List.getD_eq_getElem _ 0 (by omega)]
            exact hinv_4.hpopped i hi x hx
      · -- scanned prefix up to r + 1
        rw [hr_succ]
        intro j hj
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjlt | rfl
        · have hj_lt : (adjOf E u).getD j 0 < G.n := by
            have hj' : j < (adjOf E u).length := by omega
            have hm : (adjOf E u).getD j 0 ∈ adjOf E u := by
              rw [List.getD_eq_getElem _ _ hj']; exact List.getElem_mem hj'
            exact (mem_adjOf_treeEdgeList_iff.mp hm).1
          by_cases heq : (adjOf E u).getD j 0 = child
          · rw [heq, List.getD_eq_getElem _ 0 (by rw [List.length_set]; omega),
              List.getElem_set_self]; omega
          · rw [List.getD_eq_getElem _ 0 (by rw [List.length_set]; omega),
              List.getElem_set_ne (by omega), ← List.getD_eq_getElem _ 0 (by omega)]
            exact hinv_5 j hjlt
        · rw [List.getD_eq_getElem _ 0 (by rw [List.length_set]; omega),
            List.getElem_set_self]; omega
    · -- rv ≠ 0: already visited
      sep_run
      rw [hr_succ]
      intro j hj
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjlt | rfl
      · exact hinv_5 j hjlt
      · exact hcond
  · have hdone : start (adjOf E) (u + 1) - start (adjOf E) u = (adjOf E u).length := hdeg
    sep_run
    refine ⟨hinv_4.hlen_r, hinv_4.hlen_d, hinv_4.hlen_q, by omega, hinv_4.htail_pos, hinv_4.htail_le,
      hinv_4.hq_lt, hinv_4.hq_nd, hinv_4.hq0, hinv_4.hreach_iff, hinv_4.hreach_val, ?_⟩
    intro i hi x hx
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hilt | rfl
    · exact hinv_4.hpopped i hilt x hx
    · have hqi_u : curQ.getD i 0 = u := by
        have hlen_tk : i < (curQ.take (i + 1)).length := by
          rw [List.length_take, Nat.min_eq_left (by have := hinv_4.hlen_q; have := hinv_4.htail_le; omega)]
          omega
        have h1 : (curQ.take (i + 1))[i]'hlen_tk = (q0.take (i + 1))[i]'(by
          rw [← hinv_3]; exact hlen_tk) := by simp only [hinv_3]
        rw [List.getElem_take, List.getElem_take] at h1
        dsimp only [u]
        rw [List.getD_eq_getElem _ 0 (by have := hinv_4.hlen_q; have := hinv_4.htail_le; omega),
          List.getD_eq_getElem _ 0 (by have := hinv0.hlen_q; have := hinv0.htail_le; omega)]
        exact h1
      rw [hqi_u] at hx
      obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hx
      have hsc := hinv_5 j (hdone.symm ▸ hj)
      rwa [List.getD_eq_getElem _ _ hj, hget] at hsc

/-- BFS from `s` on the children CSR `(co, cb)`, filling `reached` and `dists`. -/
wram_def treeBfs (scanP : ℕ) (co, cb, parWt, reached, dists, q, s) {
  mem[reached + s] := 1
  mem[dists + s] := 0
  mem[q] := s
  head := 0
  tail := 1
  while head < tail {
    u := mem[q + head]
    head := head + 1
    du := mem[dists + u]
    lo := mem[co + u]
    hi := mem[co + u + 1]
    tail := scanP(cb, parWt, reached, dists, q, du, lo, hi, tail)
  }
  return tail
}

def treeBfsSpec (w : ℕ) : Spec (Graph × ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (G, s, par, parOk, parWt) args =>
    let E := treeEdgeList G.n par parOk
    ⨆ (co : ℕ) (cb : ℕ) (wtA : ℕ) (rA : ℕ) (dA : ℕ) (qA : ℕ),
      ⌜args = [co, cb, wtA, rA, dA, qA, s] ∧ s < G.n ∧
        ParEdgesExtracted G s par parOk parWt ∧
        (∀ v < G.n, ∀ d, treeDist G s (fun x => par.getD x 0) v = some d → encInt d < 2 ^ w) ∧
        G.n < 2 ^ w ∧ 2 < 2 ^ w⌝ *
        Assn.adj co cb G.n (adjOf E) * Assn.list wtA parWt *
        Assn.list rA (List.replicate G.n 0) * Assn.list dA (List.replicate G.n 0) *
        Assn.list qA (List.replicate G.n 0)
  post := fun (G, s, par, parOk, parWt) args _ =>
    let E := treeEdgeList G.n par parOk
    ⨆ (co : ℕ) (cb : ℕ) (wtA : ℕ) (rA : ℕ) (dA : ℕ) (qA : ℕ)
        (reached : List ℕ) (dists : List ℕ) (q : List ℕ),
      ⌜args = [co, cb, wtA, rA, dA, qA, s] ∧
        RepresentsDistOpt G.n (treeDist G s fun x => par.getD x 0) reached dists ∧
        q.length = G.n⌝ *
        Assn.adj co cb G.n (adjOf E) * Assn.list wtA parWt *
        Assn.list rA reached * Assn.list dA dists * Assn.list qA q

theorem treeBfs_meets {w : ℕ} {p : Program} {f scanP : ℕ}
    (hp : p.procs[f]? = some (treeBfs scanP))
    (hscan : Meets w p scanP ((treeBfsScanSpec w).withCost fun x _ =>
      let G := x.1
      let par := x.2.2.1
      let parOk := x.2.2.2.1
      let head := x.2.2.2.2.2.1
      let q := x.2.2.2.2.2.2.2.2.2.2
      120 * (adjOf (treeEdgeList G.n par parOk) (q.getD head 0)).length + 40)) :
    Meets w p f ((treeBfsSpec w).withCost fun x _ => 240 * x.1.n + 60) := by
  sep_enter ⟨G, s, par, parOk, parWt⟩ with hs hpar hfits hgn hw
  set E := treeEdgeList G.n par parOk
  have hadj : Assn.adj co cb G.n (adjOf E) =
      Assn.list co (offsets G.n (adjOf E)) * Assn.list cb (targets G.n (adjOf E)) := rfl
  sep_apply hadj
  have hE_le : start (adjOf E) G.n ≤ G.n := by
    have htails : ∀ x ∈ E, x.1 < G.n := by
      intro x hx
      simp only [E, treeEdgeList, treeEdgeListPrefix, List.mem_map, List.mem_filter,
        List.mem_range, decide_eq_true_eq] at hx
      obtain ⟨v, ⟨hv, hok⟩, rfl⟩ := hx
      exact ((hpar.2.2.1 v hv).mp hok).2.1
    have hcnt := sum_countList htails
    have hst : start (adjOf E) G.n ≤ (countList E G.n E.length).sum := by
      unfold start countList
      rw [List.range_succ, List.map_append, List.sum_append]
      have heq : (List.range G.n).map (fun z => (adjOf E z).length) =
          (List.range G.n).map (cnt E E.length) := by
        apply List.map_congr_left
        intro v _
        simp [adjOf, cnt]
      rw [heq]; omega
    exact (hst.trans hcnt.le).trans (treeEdgeListPrefix_length_le G.n par parOk)
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_while (fun (t : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ) =>
      (⟨[co, cb, wtA, rA, dA, qA, s, t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1],
       BfsInv G s par parOk t.1 t.2.1 t.2.2.2.2.2.2.1 t.2.2.2.2.2.2.2.1 t.2.2.2.2.2.2.2.2,
       120 * remTreeEdges (adjOf E) G.n (t.2.2.2.2.2.2.2.2.take t.1) + 100 * (G.n - t.1) + 10,
       [Assn.list co (offsets G.n (adjOf E)),
        Assn.list cb (targets G.n (adjOf E)),
        Assn.list wtA parWt,
        Assn.list rA t.2.2.2.2.2.2.1,
        Assn.list dA t.2.2.2.2.2.2.2.1,
        Assn.list qA t.2.2.2.2.2.2.2.2]⟩ : SInv))
    (fun t => G.n - t.1)
    from (0, 1, 0, 0, 0, 0, (List.replicate G.n 0).set s 1, (List.replicate G.n 0).set s 0,
      (List.replicate G.n 0).set 0 s)
    with ⟨head, tail, u, du, lo, hi, curR, curD, curQ⟩
  · -- while body: head < tail
    have hlen_r := hinv.hlen_r
    have hlen_d := hinv.hlen_d
    have hlen_q := hinv.hlen_q
    have htail_le := hinv.htail_le
    set u0 := curQ.getD head 0
    have hu0_lt : u0 < G.n := hinv.hq_lt head hcond
    obtain ⟨du0, hfp_u0, hdu0_eq⟩ := hinv.hreach_val head hcond
    have hu0_not_popped : u0 ∉ curQ.take head := by
      intro hm
      obtain ⟨i, hi_lt, hqi⟩ := (getD_mem_take_iff (by omega)).mp hm
      have hnd := hinv.hq_nd
      have hi1 : i < (curQ.take tail).length := by
        rw [List.length_take, Nat.min_eq_left (by omega)]; omega
      have hi2 : head < (curQ.take tail).length := by
        rw [List.length_take, Nat.min_eq_left (by omega)]; omega
      have hget1 : (curQ.take tail)[i]'hi1 = curQ[i]'(by omega) := List.getElem_take
      have hget2 : (curQ.take tail)[head]'hi2 = curQ[head]'(by omega) := List.getElem_take
      have hveq : (curQ.take tail)[i]'hi1 = (curQ.take tail)[head]'hi2 := by
        rw [hget1, hget2, ← List.getD_eq_getElem _ 0 (by omega),
          ← List.getD_eq_getElem _ 0 (by omega)]
        exact hqi
      have := (List.Nodup.getElem_inj_iff hnd).mp hveq
      omega
    have htake_succ : curQ.take (head + 1) = curQ.take head ++ [u0] := by
      rw [List.take_succ_eq_append_getElem (show head < curQ.length by omega)]
      congr 2
      exact (List.getD_eq_getElem _ 0 (by omega)).symm
    have hrem_drop :
        remTreeEdges (adjOf E) G.n (curQ.take head) =
          (adjOf E u0).length + remTreeEdges (adjOf E) G.n (curQ.take (head + 1)) := by
      rw [htake_succ]
      exact remTreeEdges_pop (adjOf E) hu0_lt hu0_not_popped
    have hlo_get : (offsets G.n (adjOf E))[u0]'(by rw [length_offsets]; omega) =
        start (adjOf E) u0 := by
      rw [← List.getD_eq_getElem _ 0 (by rw [length_offsets]; omega)]
      exact offsets_getD (adjOf E) (by omega)
    have hhi_get : (offsets G.n (adjOf E))[u0 + 1]'(by rw [length_offsets]; omega) =
        start (adjOf E) (u0 + 1) := by
      rw [← List.getD_eq_getElem _ 0 (by rw [length_offsets]; omega)]
      exact offsets_getD (adjOf E) (by omega)
    have hco_len : (offsets G.n (adjOf E)).length = G.n + 1 := length_offsets G.n (adjOf E)
    have hq_get : curQ[head]'(by omega) = u0 := (List.getD_eq_getElem _ 0 (by omega)).symm
    sep_step
    rw [hq_get]
    sep_step
    sep_step
    have hdu_get : curD[u0]'(by omega) = encInt du0 := by
      rw [← List.getD_eq_getElem _ 0 (by omega), hdu0_eq]
    rw [hdu_get]
    sep_step
    have hlo_eq : lo_1 = start (adjOf E) u0 := by rw [hlo_1]; exact hlo_get
    subst hlo_eq
    sep_step
    have hhi_eq : hi_1 = start (adjOf E) (u0 + 1) := by rw [hhi_1]; exact hhi_get
    subst hhi_eq
    sep_step from (G, s, par, parOk, parWt, head, tail, du0, curR, curD, curQ)
    have hrem_eq : remTreeEdges (adjOf E) G.n (q'.take (head + 1)) =
        remTreeEdges (adjOf E) G.n (curQ.take (head + 1)) := by rw [h_1]
    rw [hrem_drop, hrem_eq]
    dsimp only [E, u0] at *
    wr_omega
  · -- while exit: head ≥ tail → head = tail
    have hht : head = tail := by have := hinv.hhead_le; omega
    have htail_le := hinv.htail_le
    subst hht
    have hrep := bfsInv_finish_represents hs hpar hinv
    sep_apply (show Assn.list co (offsets G.n (adjOf E)) * Assn.list cb (targets G.n (adjOf E)) =
        Assn.adj co cb G.n (adjOf E) from rfl)
    sep_run
    exact hinv.hlen_q
  · -- credit goal for initial invariant
    have hrem0 : remTreeEdges (adjOf E) G.n
        (((List.replicate G.n 0).set 0 s).take 0) = start (adjOf E) G.n := by
      simpa using remTreeEdges_nil (adjOf E) G.n
    rw [hrem0]; push_cast; wr_omega
  · -- initial BfsInv after setting reached[s]=1, dists[s]=0, q[0]=s
    refine ⟨by simp, by simp, by simp, Nat.zero_le 1, le_rfl, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      have hi0 : i = 0 := by omega
      subst hi0
      rw [List.getD_eq_getElem _ 0 (by simp; omega), List.getElem_set_self]
      exact hs
    · have ht1 : ((List.replicate G.n 0).set 0 s).take 1 = [s] := by
        apply List.ext_getElem
        · simp; omega
        · intro i hi1 hi2
          have hi0 : i = 0 := by simp at hi2; omega
          subst hi0
          rw [List.getElem_take, List.getElem_set_self]; rfl
      rw [ht1]; exact List.nodup_singleton s
    · rw [List.getD_eq_getElem _ 0 (by simp; omega), List.getElem_set_self]
    · intro v hv
      by_cases hvs : v = s
      · subst hvs
        rw [List.getD_eq_getElem _ 0 (by simp; omega), List.getElem_set_self]
        exact ⟨fun _ => ⟨0, Nat.zero_lt_one, by
          rw [List.getD_eq_getElem _ 0 (by simp; omega), List.getElem_set_self]⟩,
          fun _ => by omega⟩
      · rw [List.getD_eq_getElem _ 0 (by simp; omega), List.getElem_set_ne (by omega),
          List.getElem_replicate]
        constructor
        · intro h; exact absurd rfl h
        · rintro ⟨i, hi, hqi⟩
          have hi0 : i = 0 := by omega
          subst hi0
          rw [List.getD_eq_getElem _ 0 (by simp; omega), List.getElem_set_self] at hqi
          exact absurd hqi.symm hvs
    · intro i hi
      have hi0 : i = 0 := by omega
      subst hi0
      rw [List.getD_eq_getElem _ 0 (by simp; omega), List.getElem_set_self]
      refine ⟨0, by simp [followPar], ?_⟩
      rw [List.getD_eq_getElem _ 0 (by simp; omega), List.getElem_set_self]; rfl
    · intro i hi; omega

/-! ## Combined wrapper: `computeTreeDist` -/

/-- Heap cells used by `computeTreeDist` (including outputs `reached` at `h` and `dists` at
`h + n`). -/
def treeDistSpace (n : ℕ) : ℕ := 9 * n + 1

/-- Compute `(reached, dists)` representing `treeDist G s par` at `h` and `h + n`, consuming
`treeDistSpace n = 9 * n + 1` free cells from `h` and returning `h + treeDistSpace n`. -/
wram_def computeTreeDist (extP colP adjP bfsP : ℕ) (o, b, wt, par, n, s, h) {
  reached := h
  dists := h + n
  parOk := h + n + n
  parWt := h + n + n + n
  eOut := h + n + n + n + n
  q := h + n + n + n + n + n + n
  hAdj := h + n + n + n + n + n + n + n
  x := extP(o, b, wt, par, parOk, parWt, s, n)
  mT := colP(par, parOk, n, eOut)
  hEnd := adjP(eOut, n, mT, hAdj)
  co := hAdj
  cb := hAdj + n + 1
  x := bfsP(co, cb, parWt, reached, dists, q, s)
  return hAdj + n + n + 1
}

def computeTreeDistSpec (w : ℕ) : Spec (Graph × ℕ × List ℕ × ℕ) where
  pre := fun (G, s, par, r) args => ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (parA : ℕ) (h : ℕ),
    ⌜args = [o, b, wt, parA, G.n, s, h] ∧ G.IsValid ∧ s < G.n ∧ par.length = G.n ∧
      (∀ v < G.n, ∀ d, treeDist G s (fun x => par.getD x 0) v = some d → encInt d < 2 ^ w) ∧
      h + treeDistSpace G.n < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      wadj o b wt G * Assn.list parA par * Assn.free h (treeDistSpace G.n + r)
  post := fun (G, s, par, r) args v =>
    ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (parA : ℕ) (h : ℕ) (reached : List ℕ) (dists : List ℕ),
      ⌜args = [o, b, wt, parA, G.n, s, h] ∧ v = h + treeDistSpace G.n ∧
        RepresentsDistOpt G.n (treeDist G s fun x => par.getD x 0) reached dists⌝ *
        wadj o b wt G * Assn.list parA par * Assn.list h reached * Assn.list (h + G.n) dists *
        Assn.gc * Assn.free (h + treeDistSpace G.n) r

private theorem free_split_treeDist (h n r : ℕ) :
    Assn.free h (treeDistSpace n + r) =
      Assn.list h (List.replicate n 0) *
      Assn.list (h + n) (List.replicate n 0) *
      Assn.list (h + 2 * n) (List.replicate n 0) *
      Assn.list (h + 3 * n) (List.replicate n 0) *
      Assn.list (h + 4 * n) (List.replicate (2 * n) 0) *
      Assn.list (h + 6 * n) (List.replicate n 0) *
      Assn.free (h + 7 * n) (2 * n + 1) *
      Assn.free (h + treeDistSpace n) r := by
  unfold treeDistSpace Assn.free
  simp only [show 9 * n + 1 + r = n + (n + (n + (n + (2 * n + (n + ((2 * n + 1) + r)))))) by omega]
  repeat rw [list_replicate_split]
  simp only [show h + n + n = h + 2 * n by omega,
    show h + 2 * n + n = h + 3 * n by omega,
    show h + 3 * n + n = h + 4 * n by omega,
    show h + 4 * n + 2 * n = h + 6 * n by omega,
    show h + 6 * n + n = h + 7 * n by omega,
    show h + 7 * n + (2 * n + 1) = h + (9 * n + 1) by omega, mul_assoc]

private theorem free_to_tank (a n : ℕ) :
    Assn.free a n * $ (n : ℤ) = Assn.tank a n := rfl

theorem computeTreeDist_meets {w : ℕ} {p : Program} {f extP colP adjP bfsP : ℕ}
    (hp : p.procs[f]? = some (computeTreeDist extP colP adjP bfsP))
    (hext : Meets w p extP ((extractParEdgesSpec w).withCost fun x _ => 65 * x.1.m + 65 * x.1.n + 35))
    (hcol : Meets w p colP ((collectTreeEdgesSpec w).withCost fun x _ => 55 * x.1 + 30))
    (hadj : Meets w p adjP ((adjBuildSpec w).withCost fun x _ => adjBuildCost x.1 x.2.1.length))
    (hbfs : Meets w p bfsP ((treeBfsSpec w).withCost fun x _ => 240 * x.1.n + 60)) :
    Meets w p f ((computeTreeDistSpec w).withCost fun x _ => 70 * x.1.m + 570 * x.1.n + 400) := by
  sep_enter ⟨G, s, par, r⟩ with hG hs hparlen hfits hsp hw
  sep_apply free_split_treeDist h G.n r
  have hsp' : h + 9 * G.n + 1 < 2 ^ w := by unfold treeDistSpace at hsp; omega
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  -- Pass 1: extractParEdges
  sep_step from (G, s, par)
  -- Pass 2a: collectTreeEdges
  have hoklen := h_1.1
  sep_step from (G.n, par, parOk_1)
  -- Pass 2b: adjBuild (turn Assn.free (h + 7*n) (2*n + 1) into Assn.tank)
  set E := treeEdgeList G.n par parOk_1
  have hE_le : E.length ≤ G.n := treeEdgeListPrefix_length_le G.n par parOk_1
  have hE_tails : ∀ e ∈ E, e.1 < G.n := by
    intro e he
    simp only [E, treeEdgeList, treeEdgeListPrefix, List.mem_map, List.mem_filter,
      List.mem_range, decide_eq_true_eq] at he
    obtain ⟨v, ⟨hv, hok⟩, rfl⟩ := he
    exact ((h_1.2.2.1 v hv).mp hok).2.1
  have hfree_eq : Assn.free (h + 7 * G.n) (2 * G.n + 1) =
      Assn.free (h + 7 * G.n) (G.n + 1 + E.length + (G.n - E.length)) := by
    congr 1; omega
  sep_apply hfree_eq
  sep_apply (show Assn.free (h + 7 * G.n) (G.n + 1 + E.length + (G.n - E.length)) =
      Assn.tank (h + 7 * G.n) (G.n + 1 + E.length + (G.n - E.length)) *
      $ (- ((G.n + 1 + E.length + (G.n - E.length) : ℕ) : ℤ)) by
    unfold Assn.tank; rw [mul_assoc, ← Assn.credits_add]; simp)
  sep_step from (G.n, E, G.n - E.length)
  -- Pass 3: treeBfs
  sep_step; sep_step
  sep_step from (G, s, par, parOk_1, parWt_1)
  sep_run
  · unfold Assn.tank Assn.adj
    sep_entail
    unfold adjBuildCost; push_cast; wr_omega
  · unfold treeDistSpace; omega

/-! ## Module and `NoRand` -/

def treeDistMod : Module String := ⟨[
  ("extractParEdgesVertex", fun _ => extractParEdgesVertex),
  ("extractParEdges", fun idx => extractParEdges (idx "extractParEdgesVertex")),
  ("collectTreeEdges", fun _ => collectTreeEdges),
  ("treeBfsScan", fun idx => treeBfsScan (idx "zAdd")),
  ("treeBfs", fun idx => treeBfs (idx "treeBfsScan")),
  ("computeTreeDist", fun idx =>
    computeTreeDist (idx "extractParEdges") (idx "collectTreeEdges")
      (idx "adjBuild") (idx "treeBfs"))
]⟩

theorem treeDistMod_noRand : treeDistMod.NoRand := by wram_no_rand

theorem treeDistMod_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hw : 1 < 2 ^ w)
    (hm : treeDistMod.Placed p idx)
    (hs : signedIntMod.Placed p idx)
    (ha : adjMod.Placed p idx)
    (harr : arrayMod.Placed p idx) :
    Meets w p (idx "computeTreeDist")
      ((computeTreeDistSpec w).withCost fun x _ => 70 * x.1.m + 570 * x.1.n + 400) := by
  have hev := hm.get (n := "extractParEdgesVertex")
    (b := fun _ => extractParEdgesVertex) (by simp [treeDistMod])
  have he := hm.get (n := "extractParEdges")
    (b := fun idx => extractParEdges (idx "extractParEdgesVertex")) (by simp [treeDistMod])
  have hc := hm.get (n := "collectTreeEdges")
    (b := fun _ => collectTreeEdges) (by simp [treeDistMod])
  have hadd := hs.get (n := "zAdd") (b := fun _ => zAdd) (by simp [signedIntMod])
  have hsc := hm.get (n := "treeBfsScan")
    (b := fun idx => treeBfsScan (idx "zAdd")) (by simp [treeDistMod])
  have hbf := hm.get (n := "treeBfs")
    (b := fun idx => treeBfs (idx "treeBfsScan")) (by simp [treeDistMod])
  have hct := hm.get (n := "computeTreeDist")
    (b := fun idx => computeTreeDist (idx "extractParEdges") (idx "collectTreeEdges")
      (idx "adjBuild") (idx "treeBfs")) (by simp [treeDistMod])
  have hadjCnt := ha.get (n := "adjCount") (b := fun _ => adjCount) (by simp [adjMod])
  have hadjPre := arrayMod_get harr (n := "prefixSums") (s := prefixSums) (by simp [arrayMod])
  have hadjFill := ha.get (n := "adjFill") (b := fun _ => adjFill) (by simp [adjMod])
  have hadjBld := ha.get (n := "adjBuild")
    (b := fun idx => adjBuild (idx "adjCount") (idx "prefixSums") (idx "adjFill"))
    (by simp [adjMod])
  exact computeTreeDist_meets hct
    (extractParEdges_meets he (extractParEdgesVertex_meets hev))
    (collectTreeEdges_meets hc)
    (adjBuild_meets hadjBld (adjCount_meets hw hadjCnt) (prefixSums_meets hadjPre)
      (adjFill_meets hw hadjFill))
    (treeBfs_meets hbf (treeBfsScan_meets hsc (zAdd_meets hadd)))

end NegSSSP.Reduction
