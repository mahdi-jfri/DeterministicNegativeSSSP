module

public import WordRAM.Sep.Tactic
public import WordRAM.Sep.CostSpec
public import WordRAM.Std.Adjacency
public import WordRAM.Syntax
public import WordRAM.Module
public import NegSSSP.Wram.InputBuild

/-!
# Reversing a weighted graph in CSR format

This file provides linear-time `O(n + m + 1)` reversal of a weighted graph stored in CSR format
(`wadj` or `wadjNat`), reusing `buildWAdj` (`NegSSSP/Wram/InputBuild.lean`):

* `expandTails`: given `offsets G.n (outAdj G)`, writes the tail vertex `u` for every CSR edge
  slot `k ∈ [start u, start (u + 1))`, producing `(csrEdges G).map Prod.fst` in `O(n + m + 1)`.
* `graphReverse`: expands the tails of `G` and calls `buildWAdj` with `(targets, tails, weights)`
  to construct `wadj` (and, with the same code, `wadjNat`) of `csrReverse G`, together with
  `SameGraph (csrReverse G) G.reverse`.

All procedures are collected in `reverseMod : Module String`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace NegSSSP.Wram

/-! ### CSR edge list projections -/

/-- The tail vertices of `G`'s edges in CSR order. -/
def csrTails (G : Graph) : List ℕ :=
  (csrEdges G).map fun e => e.1

theorem csrEdges_map_fst (G : Graph) :
    (csrEdges G).map (fun e => e.1) =
      (List.range G.n).flatMap fun u => List.replicate (outAdj G u).length u := by
  simp only [csrEdges, List.map_flatMap]
  apply List.flatMap_congr; intro u _
  rw [List.map_map]
  have h1 : ((fun e : ℕ × ℕ × ℤ => e.1) ∘ fun vw : ℕ × ℤ => (u, vw.1, vw.2)) = fun _ => u := rfl
  rw [h1, List.map_const', length_outEdges, length_outAdj]

theorem csrEdges_map_snd_fst (G : Graph) :
    (csrEdges G).map (fun e => e.2.1) = targets G.n (outAdj G) := by
  simp only [csrEdges, targets, List.map_flatMap]
  apply List.flatMap_congr; intro u _
  rw [List.map_map]; rfl

theorem csrEdges_map_wt (G : Graph) :
    (csrEdges G).map (fun e => encInt e.2.2) = wTargets G := by
  simp only [csrEdges, wTargets, outWts, List.map_flatMap]
  apply List.flatMap_congr; intro u _
  rw [List.map_map, List.map_map]; rfl

theorem csrEdges_map_wtNat (G : Graph) :
    (csrEdges G).map (fun e => e.2.2.toNat) = wTargetsNat G := by
  simp only [csrEdges, wTargetsNat, outWts, List.map_flatMap]
  apply List.flatMap_congr; intro u _
  rw [List.map_map, List.map_map]; rfl

private theorem length_flatMap_replicate (G : Graph) (k : ℕ) :
    ((List.range k).flatMap fun u => List.replicate (outAdj G u).length u).length =
      start (outAdj G) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
      ih, List.length_replicate, start_succ]

theorem length_csrTails (G : Graph) : (csrTails G).length = start (outAdj G) G.n := by
  rw [csrTails, csrEdges_map_fst, length_flatMap_replicate]

theorem length_csrTails_eq {G : Graph} (hG : EdgesValid G) : (csrTails G).length = G.m := by
  rw [length_csrTails, start_outAdj_n hG]

private theorem csrTails_take_succ_vertex (G : Graph) {u : ℕ} (hu : u < G.n) :
    (csrTails G).take (start (outAdj G) (u + 1)) =
      (csrTails G).take (start (outAdj G) u) ++ List.replicate (outAdj G u).length u := by
  have hsplit : List.range G.n = List.range u ++ u :: (List.range G.n).drop (u + 1) := by
    conv_lhs => rw [← List.take_append_drop u (List.range G.n)]
    rw [List.take_range, Nat.min_eq_left hu.le, List.drop_eq_getElem_cons (by simp; exact hu)]
    simp
  have hct : csrTails G =
      ((List.range u).flatMap fun z => List.replicate (outAdj G z).length z) ++
      List.replicate (outAdj G u).length u ++
      (((List.range G.n).drop (u + 1)).flatMap fun z => List.replicate (outAdj G z).length z) := by
    conv_lhs => rw [csrTails, csrEdges_map_fst, hsplit]
    rw [List.flatMap_append, List.flatMap_cons, List.append_assoc]
  have hlen_u := length_flatMap_replicate G u
  rw [hct, List.take_append_of_le_length (by rw [List.length_append, hlen_u, start_succ, List.length_replicate]),
    List.take_of_length_le (by rw [List.length_append, hlen_u, start_succ, List.length_replicate])]
  congr 1
  rw [List.append_assoc, List.take_append_of_le_length (by rw [hlen_u]),
    List.take_of_length_le (by rw [hlen_u])]

private theorem set_csrTails_step {G : Graph} (hG : EdgesValid G) {u k : ℕ} (hu : u < G.n)
    (hlo : start (outAdj G) u ≤ k) (hhi : k < start (outAdj G) (u + 1)) :
    ((csrTails G).take k ++ List.replicate (G.m - k) 0).set k u =
      (csrTails G).take (k + 1) ++ List.replicate (G.m - (k + 1)) 0 := by
  have hlen : (csrTails G).length = G.m := length_csrTails_eq hG
  have hkm : k < G.m := by
    have := start_mono (outAdj G) (show u + 1 ≤ G.n by omega)
    rw [start_outAdj_n hG] at this; omega
  have hget : (csrTails G)[k]'(by omega) = u := by
    have h1 := csrTails_take_succ_vertex G hu
    have hk1 : k < ((csrTails G).take (start (outAdj G) (u + 1))).length := by
      simp [hlen]; omega
    have h2 : (csrTails G)[k]'(by omega) = ((csrTails G).take (start (outAdj G) (u + 1)))[k]'hk1 :=
      (List.getElem_take ..).symm
    rw [h2]
    have hlu : ((csrTails G).take (start (outAdj G) u)).length = start (outAdj G) u := by
      simp [hlen]; omega
    have hrhs : ((csrTails G).take (start (outAdj G) u) ++
        List.replicate (outAdj G u).length u)[k]'(by rw [← h1]; exact hk1) = u := by
      rw [List.getElem_append_right (by omega), List.getElem_replicate]
    simpa [h1] using hrhs
  have ht1 : (csrTails G).take (k + 1) = (csrTails G).take k ++ [u] := by
    rw [List.take_add_one, List.getElem?_eq_getElem (by omega), hget]; simp
  have hrem : G.m - k = 1 + (G.m - (k + 1)) := by omega
  rw [ht1, hrem, List.replicate_add]
  have htk : ((csrTails G).take k).length = k := by simp [hlen]; omega
  rw [List.set_append_right _ _ (by omega), htk, Nat.sub_self]
  simp [List.append_assoc]

/-! ### Step 1: Expand CSR offsets into the tail array `csrTails G` -/

/-- Fill `tails[lo .. hi - 1]` with `u`. -/
wram_def expandTailsVertex (tails, u, lo, hi) {
  for k in lo .. hi {
    mem[tails + k] := u
  }
  return 0
}

def expandTailsVertexSpec : Spec (Graph × ℕ) where
  pre := fun (G, u) args => ⨆ (tAddr : ℕ),
    ⌜args = [tAddr, u, start (outAdj G) u, start (outAdj G) (u + 1)] ∧
      EdgesValid G ∧ u < G.n⌝ *
      Assn.list tAddr ((csrTails G).take (start (outAdj G) u) ++
        List.replicate (G.m - start (outAdj G) u) 0)
  post := fun (G, u) args v => ⨆ (tAddr : ℕ),
    ⌜args = [tAddr, u, start (outAdj G) u, start (outAdj G) (u + 1)] ∧ v = 0⌝ *
      Assn.list tAddr ((csrTails G).take (start (outAdj G) (u + 1)) ++
        List.replicate (G.m - start (outAdj G) (u + 1)) 0)

theorem expandTailsVertex_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some expandTailsVertex) :
    Meets w p f (expandTailsVertexSpec.withCost fun x _ => 20 * x.1.outDeg x.2 + 15) := by
  sep_enter ⟨G, u⟩ with hG hu
  have hlen : (csrTails G).length = G.m := length_csrTails_eq hG
  have hsu1_le : start (outAdj G) (u + 1) ≤ G.m := by
    have := start_mono (outAdj G) (show u + 1 ≤ G.n by omega)
    rwa [start_outAdj_n hG] at this
  have hsu_le : start (outAdj G) u ≤ start (outAdj G) (u + 1) := start_mono (outAdj G) (by omega)
  have hdeg : start (outAdj G) (u + 1) - start (outAdj G) u = G.outDeg u := by
    rw [start_succ, length_outAdj]; omega
  sep_for fun k => ⟨[tAddr, u, start (outAdj G) u, start (outAdj G) (u + 1), k],
      start (outAdj G) u ≤ k ∧ k ≤ start (outAdj G) (u + 1),
      10 * (start (outAdj G) (u + 1) - k) + 5,
      [Assn.list tAddr ((csrTails G).take k ++ List.replicate (G.m - k) 0)]⟩
  · have hk_lt : k < ((csrTails G).take k ++ List.replicate (G.m - k) 0).length := by
      simp [hlen]; omega
    sep_run
    exact set_csrTails_step hG hu hlo hhi
  · sep_run

/-- Expand offsets `o` (length `n + 1`) into `csrTails G` at `tails` (length `m`). -/
wram_def expandTails (expVP : ℕ) (o, tails, n) {
  for u in 0 .. n {
    lo := mem[o + u]
    hi := mem[o + u + 1]
    x := expVP(tails, u, lo, hi)
  }
  return 0
}

def expandTailsSpec : Spec Graph where
  pre G args := ⨆ (o : ℕ) (tAddr : ℕ),
    ⌜args = [o, tAddr, G.n] ∧ EdgesValid G⌝ *
      Assn.list o (offsets G.n (outAdj G)) * Assn.list tAddr (List.replicate G.m 0)
  post G args v := ⨆ (o : ℕ) (tAddr : ℕ),
    ⌜args = [o, tAddr, G.n] ∧ v = 0⌝ *
      Assn.list o (offsets G.n (outAdj G)) * Assn.list tAddr (csrTails G)

theorem expandTails_meets {w : ℕ} {p : Program} {f expVP : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some (expandTails expVP))
    (hvp : Meets w p expVP (expandTailsVertexSpec.withCost fun x _ => 20 * x.1.outDeg x.2 + 15)) :
    Meets w p f (expandTailsSpec.withCost fun G _ => 25 * G.m + 45 * G.n + 20) := by
  sep_enter G with hG
  have hlen : (csrTails G).length = G.m := length_csrTails_eq hG
  have h0 : List.replicate G.m 0 =
      (csrTails G).take (start (outAdj G) 0) ++ List.replicate (G.m - start (outAdj G) 0) 0 := by
    simp [start_zero]
  sep_apply (congrArg (Assn.list tAddr) h0)
  sep_for (fun u (t : ℕ × ℕ × ℕ) =>
      ⟨[o, tAddr, G.n, u, t.1, t.2.1, t.2.2],
       u ≤ G.n,
       25 * (G.m - start (outAdj G) u) + 35 * (G.n - u) + 5,
       [Assn.list o (offsets G.n (outAdj G)),
        Assn.list tAddr ((csrTails G).take (start (outAdj G) u) ++
          List.replicate (G.m - start (outAdj G) u) 0)]⟩)
    with ⟨lo, hi, x⟩
  · have hlo_get : (offsets G.n (outAdj G))[u]'(by simp; omega) = start (outAdj G) u := by
      simp [offsets]
    have hhi_get : (offsets G.n (outAdj G))[u + 1]'(by simp; omega) = start (outAdj G) (u + 1) := by
      simp [offsets]
    have hsu_succ : start (outAdj G) (u + 1) = start (outAdj G) u + G.outDeg u := by
      rw [start_succ, length_outAdj]
    have hsu1_le : start (outAdj G) (u + 1) ≤ G.m := by
      have := start_mono (outAdj G) (show u + 1 ≤ G.n by omega)
      rwa [start_outAdj_n hG] at this
    sep_step
    have hlo_eq : lo_1 = start (outAdj G) u := by rw [hlo_1]; exact hlo_get
    subst hlo_eq
    sep_step
    have hhi_eq : hi_1 = start (outAdj G) (u + 1) := by rw [hhi_1]; exact hhi_get
    subst hhi_eq
    sep_step from (G, u)
  · sep_run
    · rw [start_outAdj_n hG]; simp [hlen]
    · rw [start_outAdj_n hG]; omega

/-! ### Step 2: Reverse a CSR weighted graph (`wadj` and `wadjNat`) -/

/-- Space consumed by `graphReverse` on a graph of `n` vertices and `m` edges. -/
def graphReverseSpace (n m : ℕ) : ℕ := n + 1 + 6 * m

/-- Build the reversed CSR weighted graph `csrReverse G` (with `SameGraph (csrReverse G) G.reverse`)
in `n + 1 + 6 * m` cells from the tank at `h`:
* `offsets` at `h + 3 * m`,
* `targets` at `h + n + 1 + 4 * m`,
* `weights` at `h + n + 1 + 5 * m`,
returning the new heap pointer `h + n + 1 + 6 * m`.
Works identically for both signed (`wadj`) and nonnegative (`wadjNat`) weight arrays. -/
wram_def graphReverse (expP wadP : ℕ) (o, b, wt, n, m, h) {
  x := expP(o, h, n)
  hEnd := wadP(b, h, wt, n, m, h + m)
  return hEnd
}

def graphReverseSpec (w : ℕ) : Spec (Graph × ℕ) where
  pre := fun (G, r) args => ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (h : ℕ),
    ⌜args = [o, b, wt, G.n, G.m, h] ∧ EdgesValid G ∧
      h + graphReverseSpace G.n G.m < 2 ^ w⌝ *
      wadj o b wt G * Assn.tank h (graphReverseSpace G.n G.m + r)
  post := fun (G, r) args v => ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (h : ℕ),
    ⌜args = [o, b, wt, G.n, G.m, h] ∧ v = h + graphReverseSpace G.n G.m ∧
      SameGraph (csrReverse G) G.reverse⌝ *
      wadj o b wt G *
      wadj (h + 3 * G.m) (h + G.n + 1 + 4 * G.m) (h + G.n + 1 + 5 * G.m) (csrReverse G) *
      Assn.tank (h + graphReverseSpace G.n G.m) r

def graphReverseNatSpec (w : ℕ) : Spec (Graph × ℕ) where
  pre := fun (G, r) args => ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (h : ℕ),
    ⌜args = [o, b, wt, G.n, G.m, h] ∧ EdgesValid G ∧
      h + graphReverseSpace G.n G.m < 2 ^ w⌝ *
      wadjNat o b wt G * Assn.tank h (graphReverseSpace G.n G.m + r)
  post := fun (G, r) args v => ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (h : ℕ),
    ⌜args = [o, b, wt, G.n, G.m, h] ∧ v = h + graphReverseSpace G.n G.m ∧
      SameGraph (csrReverse G) G.reverse⌝ *
      wadjNat o b wt G *
      wadjNat (h + 3 * G.m) (h + G.n + 1 + 4 * G.m) (h + G.n + 1 + 5 * G.m) (csrReverse G) *
      Assn.tank (h + graphReverseSpace G.n G.m) r

theorem graphReverse_meets {w : ℕ} {p : Program} {f expP wadP : ℕ}
    (hp : p.procs[f]? = some (graphReverse expP wadP))
    (hexp : Meets w p expP (expandTailsSpec.withCost fun G _ => 25 * G.m + 45 * G.n + 20))
    (hwad : Meets w p wadP ((buildWAdjSpec w).withCost fun x _ => buildWAdjCost x.1 x.2.1.length)) :
    Meets w p f ((graphReverseSpec w).withCost fun x _ => 210 * x.1.m + 90 * x.1.n + 250) := by
  sep_enter ⟨G, r⟩ with hG hfit
  have hwadj : wadj o b wt G =
      Assn.list o (offsets G.n (outAdj G)) * Assn.list b (targets G.n (outAdj G)) *
        Assn.list wt (wTargets G) := rfl
  sep_apply hwadj
  have hsp : graphReverseSpace G.n G.m + r = G.m + (G.n + 1 + 5 * G.m + r) := by
    unfold graphReverseSpace; omega
  sep_apply (congrArg (Assn.tank h) hsp)
  sep_apply Assn.tank_take h G.m (G.n + 1 + 5 * G.m + r)
  have htlen : (targets G.n (outAdj G)).length = G.m := length_targets_outAdj hG
  have hwlen : (wTargets G).length = G.m := length_wTargets_eq hG
  have hclen : (csrTails G).length = G.m := length_csrTails_eq hG
  have hvlt : ∀ v ∈ targets G.n (outAdj G), v < G.n := fun _ hv => targets_outAdj_lt hG hv
  sep_step from G
  have htank1 : Assn.tank (h + G.m) (G.n + 1 + 5 * G.m + r) =
      Assn.tank (h + G.m) (G.n + 1 + 5 * (targets G.n (outAdj G)).length + r) := by rw [htlen]
  sep_apply htank1
  have hfit1 : h + G.m + G.n + 1 + 5 * (targets G.n (outAdj G)).length < 2 ^ w := by
    rw [htlen]; unfold graphReverseSpace at hfit; omega
  sep_step from (G.n, targets G.n (outAdj G), csrTails G, wTargets G, r)
  have hrev := indexedTails_graph_eq (csrReverse G)
  have hru : (csrReverse G).edges.map (fun e => e.1) = targets G.n (outAdj G) := by
    simp only [csrReverse, csrGraph, Graph.reverse, List.map_map]
    exact csrEdges_map_snd_fst G
  have hrv : (csrReverse G).edges.map (fun e => e.2.1) = csrTails G := by
    simp only [csrReverse, csrGraph, Graph.reverse, csrTails, List.map_map]; rfl
  have hrw : (csrReverse G).edges.map (fun e => encInt e.2.2) = wTargets G := by
    simp only [csrReverse, csrGraph, Graph.reverse, List.map_map]
    exact csrEdges_map_wt G
  rw [hru, hrv, hrw] at hrev
  sep_run
  rw [hwadj, wadj_eq, ← hrev.1, ← hrev.2.1, ← hrev.2.2]
  sep_entail
  · unfold buildWAdjCost; rw [htlen]; push_cast; wr_omega
  · exact sameGraph_csrReverse hG

theorem graphReverseNat_meets {w : ℕ} {p : Program} {f expP wadP : ℕ}
    (hp : p.procs[f]? = some (graphReverse expP wadP))
    (hexp : Meets w p expP (expandTailsSpec.withCost fun G _ => 25 * G.m + 45 * G.n + 20))
    (hwad : Meets w p wadP ((buildWAdjSpec w).withCost fun x _ => buildWAdjCost x.1 x.2.1.length)) :
    Meets w p f ((graphReverseNatSpec w).withCost fun x _ => 210 * x.1.m + 90 * x.1.n + 250) := by
  sep_enter ⟨G, r⟩ with hG hfit
  have hwadj : wadjNat o b wt G =
      Assn.list o (offsets G.n (outAdj G)) * Assn.list b (targets G.n (outAdj G)) *
        Assn.list wt (wTargetsNat G) := rfl
  sep_apply hwadj
  have hsp : graphReverseSpace G.n G.m + r = G.m + (G.n + 1 + 5 * G.m + r) := by
    unfold graphReverseSpace; omega
  sep_apply (congrArg (Assn.tank h) hsp)
  sep_apply Assn.tank_take h G.m (G.n + 1 + 5 * G.m + r)
  have htlen : (targets G.n (outAdj G)).length = G.m := length_targets_outAdj hG
  have hwlen : (wTargetsNat G).length = G.m := length_wTargetsNat_eq hG
  have hclen : (csrTails G).length = G.m := length_csrTails_eq hG
  have hvlt : ∀ v ∈ targets G.n (outAdj G), v < G.n := fun _ hv => targets_outAdj_lt hG hv
  sep_step from G
  have htank1 : Assn.tank (h + G.m) (G.n + 1 + 5 * G.m + r) =
      Assn.tank (h + G.m) (G.n + 1 + 5 * (targets G.n (outAdj G)).length + r) := by rw [htlen]
  sep_apply htank1
  have hfit1 : h + G.m + G.n + 1 + 5 * (targets G.n (outAdj G)).length < 2 ^ w := by
    rw [htlen]; unfold graphReverseSpace at hfit; omega
  sep_step from (G.n, targets G.n (outAdj G), csrTails G, wTargetsNat G, r)
  have hrev := indexedTails_graph_eq (csrReverse G)
  have hrevN := indexedTails_graph_nat_eq (csrReverse G)
  have hru : (csrReverse G).edges.map (fun e => e.1) = targets G.n (outAdj G) := by
    simp only [csrReverse, csrGraph, Graph.reverse, List.map_map]
    exact csrEdges_map_snd_fst G
  have hrv : (csrReverse G).edges.map (fun e => e.2.1) = csrTails G := by
    simp only [csrReverse, csrGraph, Graph.reverse, csrTails, List.map_map]; rfl
  have hrwN : (csrReverse G).edges.map (fun e => e.2.2.toNat) = wTargetsNat G := by
    simp only [csrReverse, csrGraph, Graph.reverse, List.map_map]
    exact csrEdges_map_wtNat G
  rw [hru, hrv] at hrev
  rw [hru, hrwN] at hrevN
  sep_run
  rw [hwadj, wadjNat_eq, ← hrev.1, ← hrev.2.1, ← hrevN]
  sep_entail
  · unfold buildWAdjCost; rw [htlen]; push_cast; wr_omega
  · exact sameGraph_csrReverse hG

/-- Free-memory specification for `graphReverse` on `wadjNat` (paying the linear tank credits from
cost). -/
def graphReverseNatFreeSpec (w : ℕ) : Spec Graph where
  pre := fun G args => ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (h : ℕ),
    ⌜args = [o, b, wt, G.n, G.m, h] ∧ EdgesValid G ∧
      h + graphReverseSpace G.n G.m < 2 ^ w⌝ *
      wadjNat o b wt G * Assn.free h (graphReverseSpace G.n G.m)
  post := fun G args v => ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (h : ℕ),
    ⌜args = [o, b, wt, G.n, G.m, h] ∧ v = h + graphReverseSpace G.n G.m ∧
      SameGraph (csrReverse G) G.reverse⌝ *
      wadjNat o b wt G *
      wadjNat (h + 3 * G.m) (h + G.n + 1 + 4 * G.m) (h + G.n + 1 + 5 * G.m) (csrReverse G)

theorem graphReverseNatFree_meets {w : ℕ} {p : Program} {f : ℕ}
    (hrev : Meets w p f ((graphReverseNatSpec w).withCost fun x _ => 210 * x.1.m + 90 * x.1.n + 250)) :
    Meets w p f ((graphReverseNatFreeSpec w).withCost fun G _ =>
      210 * G.m + 90 * G.n + 250 + graphReverseSpace G.n G.m) := by
  obtain ⟨body, hproc, ht⟩ := hrev
  refine ⟨body, hproc, fun G args =>
    ((ht (G, 0) args).mono_pre fun _ => ?_).mono_post fun _ _ => ?_⟩
  · refine Assn.mul_le_mul_of_le le_rfl ?_
    simp only [Spec.withCost, graphReverseNatFreeSpec, graphReverseNatSpec]
    rw [Assn.iSup_mul]; refine iSup_le fun o => ?_
    rw [Assn.iSup_mul]; refine iSup_le fun b => ?_
    rw [Assn.iSup_mul]; refine iSup_le fun wt => ?_
    rw [Assn.iSup_mul]; refine iSup_le fun h => ?_
    refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup_of_le o (le_iSup_of_le b
      (le_iSup_of_le wt (le_iSup_of_le h le_rfl)))) le_rfl)
    have htk : Assn.free h (graphReverseSpace G.n G.m) *
        $ ((210 * G.m + 90 * G.n + 250 + graphReverseSpace G.n G.m : ℕ) : ℤ) =
        Assn.tank h (graphReverseSpace G.n G.m + 0) * $ ((210 * G.m + 90 * G.n + 250 : ℕ) : ℤ) := by
      rw [Nat.add_zero, Assn.tank, Nat.cast_add, Assn.credits_add]; ac_rfl
    exact le_of_eq (by rw [mul_assoc, htk, ← mul_assoc])
  · simp only [Spec.withCost, graphReverseNatFreeSpec, graphReverseNatSpec]
    refine iSup_le fun o => iSup_le fun b => iSup_le fun wt => iSup_le fun h => ?_
    refine le_trans ?_ (le_iSup_of_le o (le_iSup_of_le b (le_iSup_of_le wt (le_iSup_of_le h le_rfl))))
    rw [Assn.tank, Assn.free_zero, Nat.cast_zero, Assn.credits_zero, mul_one, mul_one]

/-! ### Module -/

/-- The graph-reversal module. Depends on `inputBuildMod` (`buildWAdj`), `adjMod`, and `arrayMod`. -/
def reverseMod : Module String := ⟨[
  ("expandTailsVertex", fun _ => expandTailsVertex),
  ("expandTails", fun idx => expandTails (idx "expandTailsVertex")),
  ("graphReverse", fun idx => graphReverse (idx "expandTails") (idx "buildWAdj"))
]⟩

theorem reverseMod_noRand : reverseMod.NoRand := by wram_no_rand

/-- Every procedure of `reverseMod` meets its specification in `O(n + m + 1)` time. -/
theorem reverseMod_meets {w : ℕ} {p : Program} {idx : String → ℕ} (hw : 1 < 2 ^ w)
    (hp : reverseMod.Placed p idx) (hib : inputBuildMod.Placed p idx)
    (hadj : adjMod.Placed p idx) (ha : arrayMod.Placed p idx) :
    MeetsO w p (idx "expandTails") expandTailsSpec (fun G _ => G.n + G.m + 1) ∧
    MeetsO w p (idx "graphReverse") (graphReverseSpec w) (fun x _ => x.1.n + x.1.m + 1) ∧
    MeetsO w p (idx "graphReverse") (graphReverseNatSpec w) (fun x _ => x.1.n + x.1.m + 1) := by
  have hev := hp.get (n := "expandTailsVertex") (b := fun _ => expandTailsVertex)
    (by simp [reverseMod])
  have hexp := hp.get (n := "expandTails") (b := fun idx => expandTails (idx "expandTailsVertex"))
    (by simp [reverseMod])
  have hrev := hp.get (n := "graphReverse")
    (b := fun idx => graphReverse (idx "expandTails") (idx "buildWAdj")) (by simp [reverseMod])
  have hpair := hib.get (n := "makeIndexedPairs") (b := fun _ => makeIndexedPairs)
    (by simp [inputBuildMod])
  have hscat := hib.get (n := "scatterPairs") (b := fun _ => scatterPairs)
    (by simp [inputBuildMod])
  have hwad := hib.get (n := "buildWAdj")
    (b := fun idx => buildWAdj (idx "makeIndexedPairs") (idx "adjBuild") (idx "scatterPairs"))
    (by simp [inputBuildMod])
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
  have hexpM := expandTails_meets hw hexp (expandTailsVertex_meets hw hev)
  exact ⟨
    MeetsO.of_meets hexpM ⟨45, fun _ => by dsimp; wr_omega⟩,
    MeetsO.of_meets (graphReverse_meets hrev hexpM hwadM) ⟨250, fun _ => by dsimp; wr_omega⟩,
    MeetsO.of_meets (graphReverseNat_meets hrev hexpM hwadM) ⟨250, fun _ => by dsimp; wr_omega⟩
  ⟩

end NegSSSP.Wram
