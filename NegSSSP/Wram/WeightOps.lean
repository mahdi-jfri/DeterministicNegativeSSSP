module

public import WordRAM.Sep.Tactic
public import WordRAM.Sep.CostSpec
public import WordRAM.Std.Adjacency
public import WordRAM.Std.ListFacts
public import WordRAM.Syntax
public import WordRAM.Module
public import NegSSSP.Wram.GraphLayout

/-!
# Weight-transforming graph constructions (`posPart`, `adjust`, signed/unsigned conversion)

This file provides linear-time word-RAM procedures that transform edge weights of a weighted graph
stored in CSR format (`wadj` / `wadjNat`), keeping the topology `(o, b)` unchanged:

* `graphPosPart`: builds `wTargets G.posPart` (truncating negative weights at `0` in zigzag
  encoding, `O(m + 1)`), yielding `wadj o b wt' G.posPart`.
* `graphPosPartNat`: builds `wTargetsNat G.posPart` (truncating negative weights at `0` as plain
  `ℕ` weights, `O(m + 1)`), yielding `wadjNat o b wt' G.posPart` (used for `H_{≥0}` in Section 5.1).
* `graphAdjust`: given a potential array `φ` (zigzag-encoded), computes `wTargets (G.adjust φ)`
  in `O(n + m + 1)`, yielding `wadj o b wt' (G.adjust φ)`.
* `graphAdjustNat`: given a potential array `φ` such that `(G.adjust φ).IsNonneg`, computes
  `wTargetsNat (G.adjust φ)` in `O(n + m + 1)`, yielding `wadjNat o b wt' (G.adjust φ)`
  (used in Lemma 5.4 before invoking Dijkstra).
* `wadjToNat` and `wadjOfNat`: convert between `wadj` (zigzag) and `wadjNat` (plain `ℕ`) for
  nonnegative graphs, in `O(m + 1)`.

All procedures are collected in `weightOpsMod : Module String`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace NegSSSP.Wram

/-! ### List helper for in-order array map loops -/

theorem set_map_take_replicate_fn (f : ℕ → ℕ) {xs : List ℕ} {i : ℕ} (hi : i < xs.length) :
    ((xs.map f).take i ++ List.replicate (xs.length - i) 0).set i (f xs[i]) =
      (xs.map f).take (i + 1) ++ List.replicate (xs.length - (i + 1)) 0 := by
  have h1 : (xs.map f).take (i + 1) = (xs.map f).take i ++ [f xs[i]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using hi)]; simp
  have hrem : xs.length - i = 1 + (xs.length - (i + 1)) := by omega
  rw [h1, hrem, List.replicate_add]
  have hlt : ((xs.map f).take i).length = i := by simp; omega
  rw [List.set_append_right _ _ (by omega), hlt, Nat.sub_self]
  simp [List.append_assoc]

/-! ### `posPart`: `G_{≥0}` (signed and plain `ℕ`) -/

/-- Compute `wTargets G.posPart` at `wtOut` from `wTargets G` at `wt`. -/
wram_def graphPosPart (wt, wtOut, m) {
  for i in 0 .. m {
    x := mem[wt + i]
    if x % 2 == 0 {
      mem[wtOut + i] := x
    } else {
      mem[wtOut + i] := 0
    }
  }
  return 0
}

def graphPosPartSpec (w : ℕ) : Spec Graph where
  pre G args := ⨆ (wt : ℕ) (wtOut : ℕ),
    ⌜args = [wt, wtOut, G.m] ∧ EdgesValid G ∧ 2 < 2 ^ w⌝ *
      Assn.list wt (wTargets G) * Assn.list wtOut (List.replicate G.m 0)
  post G args v := ⨆ (wt : ℕ) (wtOut : ℕ),
    ⌜args = [wt, wtOut, G.m] ∧ v = 0⌝ *
      Assn.list wt (wTargets G) * Assn.list wtOut (wTargets G.posPart)

theorem graphPosPart_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some graphPosPart) :
    Meets w p f ((graphPosPartSpec w).withCost fun G _ => 35 * G.m + 15) := by
  sep_enter G with hG hw
  have hlen : (wTargets G).length = G.m := length_wTargets_eq hG
  let fn : ℕ → ℕ := fun x => if x % 2 = 0 then x else 0
  have h0 : List.replicate G.m 0 = ((wTargets G).map fn).take 0 ++ List.replicate (G.m - 0) 0 := by
    simp
  sep_apply (congrArg (Assn.list wtOut) h0)
  sep_for (fun i (x : ℕ) => ⟨[wt, wtOut, G.m, i, x], i ≤ G.m, 25 * (G.m - i) + 5,
      [Assn.list wt (wTargets G),
       Assn.list wtOut (((wTargets G).map fn).take i ++ List.replicate (G.m - i) 0)]⟩) with x
  · have hout_len : i < (((wTargets G).map fn).take i ++ List.replicate (G.m - i) 0).length := by
      simp [hlen]; omega
    sep_run
    · rw [hx_1] at hcond ⊢
      have := set_map_take_replicate_fn fn (xs := wTargets G) (i := i) (by omega)
      simp only [fn, hlen, hcond, ↓reduceIte] at this
      exact this
    · rw [hx_1] at hcond
      have := set_map_take_replicate_fn fn (xs := wTargets G) (i := i) (by omega)
      simp only [fn, hlen, hcond, ↓reduceIte] at this
      exact this
  · sep_run
    rw [wTargets_posPart]; simp [fn, hlen]

theorem graphPosPart_meetsO {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some graphPosPart) :
    MeetsO w p f (graphPosPartSpec w) fun G _ => G.m + 1 :=
  MeetsO.of_meets (graphPosPart_meets hp) ⟨35, fun _ => by dsimp; wr_omega⟩

/-- Compute `wTargetsNat G.posPart` (plain `ℕ` weights) at `wtOut` from `wTargets G` at `wt`. -/
wram_def graphPosPartNat (wt, wtOut, m) {
  for i in 0 .. m {
    x := mem[wt + i]
    if x % 2 == 0 {
      mem[wtOut + i] := x / 2
    } else {
      mem[wtOut + i] := 0
    }
  }
  return 0
}

def graphPosPartNatSpec (w : ℕ) : Spec Graph where
  pre G args := ⨆ (wt : ℕ) (wtOut : ℕ),
    ⌜args = [wt, wtOut, G.m] ∧ EdgesValid G ∧ 2 < 2 ^ w⌝ *
      Assn.list wt (wTargets G) * Assn.list wtOut (List.replicate G.m 0)
  post G args v := ⨆ (wt : ℕ) (wtOut : ℕ),
    ⌜args = [wt, wtOut, G.m] ∧ v = 0⌝ *
      Assn.list wt (wTargets G) * Assn.list wtOut (wTargetsNat G.posPart)

theorem graphPosPartNat_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some graphPosPartNat) :
    Meets w p f ((graphPosPartNatSpec w).withCost fun G _ => 40 * G.m + 15) := by
  sep_enter G with hG hw
  have hlen : (wTargets G).length = G.m := length_wTargets_eq hG
  let fn : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else 0
  have h0 : List.replicate G.m 0 = ((wTargets G).map fn).take 0 ++ List.replicate (G.m - 0) 0 := by
    simp
  sep_apply (congrArg (Assn.list wtOut) h0)
  sep_for (fun i (x : ℕ) => ⟨[wt, wtOut, G.m, i, x], i ≤ G.m, 30 * (G.m - i) + 5,
      [Assn.list wt (wTargets G),
       Assn.list wtOut (((wTargets G).map fn).take i ++ List.replicate (G.m - i) 0)]⟩) with x
  · have hout_len : i < (((wTargets G).map fn).take i ++ List.replicate (G.m - i) 0).length := by
      simp [hlen]; omega
    sep_run
    · rw [hx_1] at hcond ⊢
      have := set_map_take_replicate_fn fn (xs := wTargets G) (i := i) (by omega)
      simp only [fn, hlen, hcond, ↓reduceIte] at this
      exact this
    · rw [hx_1] at hcond
      have := set_map_take_replicate_fn fn (xs := wTargets G) (i := i) (by omega)
      simp only [fn, hlen, hcond, ↓reduceIte] at this
      exact this
  · sep_run
    rw [wTargetsNat_posPart]; simp [fn, hlen]

theorem graphPosPartNat_meetsO {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some graphPosPartNat) :
    MeetsO w p f (graphPosPartNatSpec w) fun G _ => G.m + 1 :=
  MeetsO.of_meets (graphPosPartNat_meets hp) ⟨40, fun _ => by dsimp; wr_omega⟩

/-! ### Converting between signed `wadj` and unsigned `wadjNat` on nonnegative graphs -/

/-- Convert `wTargets G` to `wTargetsNat G` when `G.IsNonneg`. -/
wram_def wadjToNat (wt, wtOut, m) {
  for i in 0 .. m {
    mem[wtOut + i] := mem[wt + i] / 2
  }
  return 0
}

def wadjToNatSpec (w : ℕ) : Spec Graph where
  pre G args := ⨆ (wt : ℕ) (wtOut : ℕ),
    ⌜args = [wt, wtOut, G.m] ∧ EdgesValid G ∧ G.IsNonneg ∧ 2 < 2 ^ w⌝ *
      Assn.list wt (wTargets G) * Assn.list wtOut (List.replicate G.m 0)
  post G args v := ⨆ (wt : ℕ) (wtOut : ℕ),
    ⌜args = [wt, wtOut, G.m] ∧ v = 0⌝ *
      Assn.list wt (wTargets G) * Assn.list wtOut (wTargetsNat G)

private theorem wTargetsNat_eq_map_div_two {G : Graph} (hnn : G.IsNonneg) :
    wTargetsNat G = (wTargets G).map (· / 2) := by
  simp only [wTargetsNat, wTargets, outWts, List.map_map, List.map_flatMap]
  apply List.flatMap_congr; intro u _
  apply List.map_congr_left; intro vw hmem
  have hz : 0 ≤ vw.2 := hnn _ (mem_outEdges_iff.mp hmem)
  simp only [Function.comp_apply, encInt_nonneg_div_two hz]

theorem wadjToNat_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some wadjToNat) :
    Meets w p f ((wadjToNatSpec w).withCost fun G _ => 30 * G.m + 15) := by
  sep_enter G with hG hnn hw
  have hlen : (wTargets G).length = G.m := length_wTargets_eq hG
  have h0 : List.replicate G.m 0 =
      ((wTargets G).map (· / 2)).take 0 ++ List.replicate (G.m - 0) 0 := by simp
  sep_apply (congrArg (Assn.list wtOut) h0)
  sep_for fun i => ⟨[wt, wtOut, G.m, i], i ≤ G.m, 20 * (G.m - i) + 5,
      [Assn.list wt (wTargets G),
       Assn.list wtOut (((wTargets G).map (· / 2)).take i ++ List.replicate (G.m - i) 0)]⟩
  · sep_run
    have := set_map_take_replicate_fn (· / 2) (xs := wTargets G) (i := i) (by omega)
    simpa [hlen] using this
  · sep_run
    rw [wTargetsNat_eq_map_div_two hnn]; simp [hlen]

theorem wadjToNat_meetsO {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some wadjToNat) :
    MeetsO w p f (wadjToNatSpec w) fun G _ => G.m + 1 :=
  MeetsO.of_meets (wadjToNat_meets hp) ⟨30, fun _ => by dsimp; wr_omega⟩

/-- Convert `wTargetsNat G` to `wTargets G` when `G.IsNonneg`. -/
wram_def wadjOfNat (wt, wtOut, m) {
  for i in 0 .. m {
    x := mem[wt + i]
    mem[wtOut + i] := x + x
  }
  return 0
}

def wadjOfNatSpec (w : ℕ) : Spec Graph where
  pre G args := ⨆ (wt : ℕ) (wtOut : ℕ),
    ⌜args = [wt, wtOut, G.m] ∧ EdgesValid G ∧ G.IsNonneg ∧ 1 < 2 ^ w ∧
      (∀ e ∈ G.edges, encInt e.2.2 < 2 ^ w)⌝ *
      Assn.list wt (wTargetsNat G) * Assn.list wtOut (List.replicate G.m 0)
  post G args v := ⨆ (wt : ℕ) (wtOut : ℕ),
    ⌜args = [wt, wtOut, G.m] ∧ v = 0⌝ *
      Assn.list wt (wTargetsNat G) * Assn.list wtOut (wTargets G)

private theorem wTargets_eq_map_double {G : Graph} (hnn : G.IsNonneg) :
    wTargets G = (wTargetsNat G).map (fun x => x + x) := by
  simp only [wTargets, wTargetsNat, outWts, List.map_map, List.map_flatMap]
  apply List.flatMap_congr; intro u _
  apply List.map_congr_left; intro vw hmem
  have hz : 0 ≤ vw.2 := hnn _ (mem_outEdges_iff.mp hmem)
  simp only [Function.comp_apply, encInt, hz, ↓reduceIte]; omega

theorem wadjOfNat_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some wadjOfNat) :
    Meets w p f ((wadjOfNatSpec w).withCost fun G _ => 30 * G.m + 15) := by
  sep_enter G with hG hnn hw hfit
  have hlen : (wTargetsNat G).length = G.m := length_wTargetsNat_eq hG
  have h0 : List.replicate G.m 0 =
      ((wTargetsNat G).map fun x => x + x).take 0 ++ List.replicate (G.m - 0) 0 := by simp
  sep_apply (congrArg (Assn.list wtOut) h0)
  sep_for (fun i (x : ℕ) => ⟨[wt, wtOut, G.m, i, x], i ≤ G.m, 20 * (G.m - i) + 5,
      [Assn.list wt (wTargetsNat G),
       Assn.list wtOut (((wTargetsNat G).map fun x => x + x).take i ++
         List.replicate (G.m - i) 0)]⟩) with x
  · have hdouble_lt : (wTargetsNat G)[i]'(by omega) + (wTargetsNat G)[i]'(by omega) < 2 ^ w := by
      have hmem : ((wTargetsNat G).map fun y => y + y)[i]'(by simp [hlen]; exact hhi) ∈
          wTargets G := by
        rw [wTargets_eq_map_double hnn]; exact List.getElem_mem _
      obtain ⟨e, he, heq⟩ := (mem_wTargets_iff hG).mp hmem
      have := hfit e he
      simp only [List.getElem_map] at heq
      omega
    have hout_len : i < (((wTargetsNat G).map fun y => y + y).take i ++
        List.replicate (G.m - i) 0).length := by simp [hlen]; omega
    sep_run
    rw [hx_1]
    have := set_map_take_replicate_fn (fun y => y + y) (xs := wTargetsNat G) (i := i) (by omega)
    simpa [hlen] using this
  · sep_run
    rw [wTargets_eq_map_double hnn]; simp [hlen]

theorem wadjOfNat_meetsO {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some wadjOfNat) :
    MeetsO w p f (wadjOfNatSpec w) fun G _ => G.m + 1 :=
  MeetsO.of_meets (wadjOfNat_meets hp) ⟨30, fun _ => by dsimp; wr_omega⟩

/-! ### `adjust φ`: potential reweighting `G_φ` -/

/-- Encoded potential array for `φ : ℕ → ℤ` on `n` vertices. -/
def encPhi (n : ℕ) (φ : ℕ → ℤ) : List ℕ :=
  (List.range n).map fun v => encInt (φ v)

@[simp, sep_len] theorem length_encPhi (n : ℕ) (φ : ℕ → ℤ) : (encPhi n φ).length = n := by
  simp [encPhi]

/-- Inner loop of `graphAdjust`: reweight the outgoing edges of vertex `u` at slots
`lo .. hi - 1`, writing `encInt (w + φ u - φ v)` to `wtOut`. -/
wram_def graphAdjustVertex (zAddP zSubP : ℕ) (b, wt, phi, wtOut, u, lo, hi) {
  pu := mem[phi + u]
  for k in lo .. hi {
    v := mem[b + k]
    pv := mem[phi + v]
    w0 := mem[wt + k]
    t1 := zAddP(w0, pu)
    t2 := zSubP(t1, pv)
    mem[wtOut + k] := t2
  }
  return 0
}

/-- Outer loop of `graphAdjust`: compute `wTargets (G.adjust φ)` at `wtOut` in `O(n + m + 1)`. -/
wram_def graphAdjust (adjVP : ℕ) (o, b, wt, phi, wtOut, n) {
  for u in 0 .. n {
    lo := mem[o + u]
    hi := mem[o + u + 1]
    x := adjVP(b, wt, phi, wtOut, u, lo, hi)
  }
  return 0
}

/-- All intermediate sums `w + φ u` and final adjusted weights `w + φ u - φ v` fit in `2 ^ w`. -/
def AdjustFits (w : ℕ) (G : Graph) (φ : ℕ → ℤ) : Prop :=
  ∀ e ∈ G.edges, encInt (e.2.2 + φ e.1) < 2 ^ w ∧ encInt (e.2.2 + φ e.1 - φ e.2.1) < 2 ^ w

def graphAdjustVertexSpec (w : ℕ) : Spec (Graph × (ℕ → ℤ) × ℕ) where
  pre := fun (G, φ, u) args => ⨆ (b : ℕ) (wt : ℕ) (phi : ℕ) (wtOut : ℕ),
    ⌜args = [b, wt, phi, wtOut, u, start (outAdj G) u, start (outAdj G) (u + 1)] ∧
      EdgesValid G ∧ u < G.n ∧ 2 < 2 ^ w ∧ AdjustFits w G φ⌝ *
      Assn.list b (targets G.n (outAdj G)) *
      Assn.list wt (wTargets G) *
      Assn.list phi (encPhi G.n φ) *
      Assn.list wtOut ((wTargets (G.adjust φ)).take (start (outAdj G) u) ++
        List.replicate (G.m - start (outAdj G) u) 0)
  post := fun (G, φ, u) args v => ⨆ (b : ℕ) (wt : ℕ) (phi : ℕ) (wtOut : ℕ),
    ⌜args = [b, wt, phi, wtOut, u, start (outAdj G) u, start (outAdj G) (u + 1)] ∧ v = 0⌝ *
      Assn.list b (targets G.n (outAdj G)) *
      Assn.list wt (wTargets G) *
      Assn.list phi (encPhi G.n φ) *
      Assn.list wtOut ((wTargets (G.adjust φ)).take (start (outAdj G) (u + 1)) ++
        List.replicate (G.m - start (outAdj G) (u + 1)) 0)

private theorem set_take_wTargets_adjust {G : Graph} {φ : ℕ → ℤ} {u k : ℕ}
    (hG : EdgesValid G) (hu : u < G.n) (hlo : start (outAdj G) u ≤ k)
    (hhi : k < start (outAdj G) (u + 1)) :
    let r := k - start (outAdj G) u
    let vw := (outEdges G u).getD r (0, 0)
    ((wTargets (G.adjust φ)).take k ++ List.replicate (G.m - k) 0).set k
        (encInt (vw.2 + φ u - φ vw.1)) =
      (wTargets (G.adjust φ)).take (k + 1) ++ List.replicate (G.m - (k + 1)) 0 := by
  intro r vw
  have hr : r < (outEdges G u).length := by
    rw [start_succ, length_outAdj] at hhi; rw [length_outEdges]; omega
  have hkm : k < G.m := by
    have h1 := start_mono (outAdj G) (show u + 1 ≤ G.n by omega)
    rw [start_outAdj_n hG] at h1; omega
  have hlen : (wTargets (G.adjust φ)).length = G.m := by
    rw [length_wTargets, outAdj_adjust]; exact start_outAdj_n hG
  have hkr : start (outAdj G) u + r = k := by omega
  have hget : (wTargets (G.adjust φ))[k]'(by omega) = encInt (vw.2 + φ u - φ vw.1) := by
    rw [← List.getD_eq_getElem _ 0 (by omega), ← hkr, ← outAdj_adjust G φ]
    have hr' : r < (outEdges (G.adjust φ) u).length := by
      rw [outEdges_adjust, List.length_map]; exact hr
    rw [wTargets_getD (G := G.adjust φ) hu hr', outEdges_adjust]
    rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hr), List.getElem_map]
    simp only [vw, List.getD_eq_getElem _ _ hr]
  have h1 : (wTargets (G.adjust φ)).take (k + 1) =
      (wTargets (G.adjust φ)).take k ++ [encInt (vw.2 + φ u - φ vw.1)] := by
    rw [List.take_add_one, List.getElem?_eq_getElem (by omega), hget]; simp
  have hrem : G.m - k = 1 + (G.m - (k + 1)) := by omega
  rw [h1, hrem, List.replicate_add]
  have htk : ((wTargets (G.adjust φ)).take k).length = k := by simp [hlen]; omega
  rw [List.set_append_right _ _ (by omega), htk, Nat.sub_self]
  simp [List.append_assoc]

theorem graphAdjustVertex_meets {w : ℕ} {p : Program} {f zAddP zSubP : ℕ}
    (hp : p.procs[f]? = some (graphAdjustVertex zAddP zSubP))
    (hadd : Meets w p zAddP ((zAddSpec w).withCost fun _ _ => 35))
    (hsub : Meets w p zSubP ((zSubSpec w).withCost fun _ _ => 35)) :
    Meets w p f ((graphAdjustVertexSpec w).withCost fun x _ => 130 * x.1.outDeg x.2.2 + 25) := by
  sep_enter ⟨G, φ, u⟩ with hG hu hw hfits
  have htlen : (targets G.n (outAdj G)).length = G.m := length_targets_outAdj hG
  have hwlen : (wTargets G).length = G.m := length_wTargets_eq hG
  have hwa_len : (wTargets (G.adjust φ)).length = G.m := by
    rw [length_wTargets, outAdj_adjust]; exact start_outAdj_n hG
  have hsu1_le : start (outAdj G) (u + 1) ≤ G.m := by
    have := start_mono (outAdj G) (show u + 1 ≤ G.n by omega)
    rwa [start_outAdj_n hG] at this
  have hsu_le : start (outAdj G) u ≤ start (outAdj G) (u + 1) :=
    start_mono (outAdj G) (by omega)
  have hdeg : start (outAdj G) (u + 1) - start (outAdj G) u = G.outDeg u := by
    rw [start_succ, length_outAdj]; omega
  sep_step
  have hpu_eq : pu = encInt (φ u) := by
    rw [hpu]; simp [encPhi]
  subst hpu_eq
  sep_for (fun k (t : ℕ × ℕ × ℕ × ℕ × ℕ) =>
      ⟨[b, wt, phi, wtOut, u, start (outAdj G) u, start (outAdj G) (u + 1),
        encInt (φ u), k, t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2],
       start (outAdj G) u ≤ k ∧ k ≤ start (outAdj G) (u + 1),
       120 * (start (outAdj G) (u + 1) - k) + 5,
       [Assn.list b (targets G.n (outAdj G)),
        Assn.list wt (wTargets G),
        Assn.list phi (encPhi G.n φ),
        Assn.list wtOut ((wTargets (G.adjust φ)).take k ++ List.replicate (G.m - k) 0)]⟩)
    with ⟨v, pv, w0, t1, t2⟩
  · set r := k - start (outAdj G) u with hr_def
    have hr : r < (outEdges G u).length := by
      rw [start_succ, length_outAdj] at hhi; rw [length_outEdges]; omega
    have hkr : start (outAdj G) u + r = k := by omega
    set vw := (outEdges G u).getD r (0, 0) with hvw_def
    have hmem_e : (u, vw.1, vw.2) ∈ G.edges := by
      rw [← mem_outEdges_iff, hvw_def, List.getD_eq_getElem _ _ hr]
      exact List.getElem_mem hr
    have hv_lt : vw.1 < G.n := (hG _ hmem_e).2
    have hv_get : (targets G.n (outAdj G))[k]'(by omega) = vw.1 := by
      rw [← List.getD_eq_getElem _ 0 (by omega), ← hkr]
      exact targets_outAdj_getD hu hr
    have hw_get : (wTargets G)[k]'(by omega) = encInt vw.2 := by
      rw [← List.getD_eq_getElem _ 0 (by omega), ← hkr]
      exact wTargets_getD hu hr
    obtain ⟨hfit1, hfit2⟩ := hfits _ hmem_e
    dsimp only at hfit1 hfit2
    sep_step
    have hv_eq : v_1 = vw.1 := by rw [hv_1]; exact hv_get
    subst hv_eq
    sep_step
    have hpv_eq : pv_1 = encInt (φ vw.1) := by rw [hpv_1]; simp [encPhi]
    subst hpv_eq
    sep_step
    have hw0_eq : w0_1 = encInt vw.2 := by rw [hw0_1]; exact hw_get
    subst hw0_eq
    sep_step from (vw.2, φ u)
    sep_step from (vw.2 + φ u, φ vw.1)
    have hout_len : k < ((wTargets (G.adjust φ)).take k ++ List.replicate (G.m - k) 0).length := by
      simp [hwa_len]; omega
    sep_run
    rw [ht2_1]
    exact set_take_wTargets_adjust hG hu hlo hhi
  · sep_run

def graphAdjustSpec (w : ℕ) : Spec (Graph × (ℕ → ℤ)) where
  pre := fun (G, φ) args => ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (phi : ℕ) (wtOut : ℕ),
    ⌜args = [o, b, wt, phi, wtOut, G.n] ∧ EdgesValid G ∧ 2 < 2 ^ w ∧ AdjustFits w G φ⌝ *
      wadj o b wt G * Assn.list phi (encPhi G.n φ) * Assn.list wtOut (List.replicate G.m 0)
  post := fun (G, φ) args v => ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (phi : ℕ) (wtOut : ℕ),
    ⌜args = [o, b, wt, phi, wtOut, G.n] ∧ v = 0⌝ *
      wadj o b wt G * Assn.list phi (encPhi G.n φ) * Assn.list wtOut (wTargets (G.adjust φ))

theorem graphAdjust_meets {w : ℕ} {p : Program} {f adjVP : ℕ}
    (hp : p.procs[f]? = some (graphAdjust adjVP))
    (hvp : Meets w p adjVP ((graphAdjustVertexSpec w).withCost fun x _ => 130 * x.1.outDeg x.2.2 + 25)) :
    Meets w p f ((graphAdjustSpec w).withCost fun x _ => 135 * x.1.m + 60 * x.1.n + 30) := by
  sep_enter ⟨G, φ⟩ with hG hw hfits
  have hwadj : wadj o b wt G =
      Assn.list o (offsets G.n (outAdj G)) * Assn.list b (targets G.n (outAdj G)) *
        Assn.list wt (wTargets G) := rfl
  sep_apply hwadj
  have hwa_len : (wTargets (G.adjust φ)).length = G.m := by
    rw [length_wTargets, outAdj_adjust]; exact start_outAdj_n hG
  have h0 : List.replicate G.m 0 =
      (wTargets (G.adjust φ)).take (start (outAdj G) 0) ++
        List.replicate (G.m - start (outAdj G) 0) 0 := by simp [start_zero]
  sep_apply (congrArg (Assn.list wtOut) h0)
  sep_for (fun u (t : ℕ × ℕ × ℕ) =>
      ⟨[o, b, wt, phi, wtOut, G.n, u, t.1, t.2.1, t.2.2],
       u ≤ G.n,
       135 * (G.m - start (outAdj G) u) + 50 * (G.n - u) + 5,
       [Assn.list o (offsets G.n (outAdj G)),
        Assn.list b (targets G.n (outAdj G)),
        Assn.list wt (wTargets G),
        Assn.list phi (encPhi G.n φ),
        Assn.list wtOut ((wTargets (G.adjust φ)).take (start (outAdj G) u) ++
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
    sep_step from (G, φ, u)
  · sep_run
    · rw [start_outAdj_n hG]; simp [hwa_len]
    · rw [hwadj]; sep_entail
      rw [start_outAdj_n hG]; omega

theorem graphAdjust_meetsO {w : ℕ} {p : Program} {f adjVP zAddP zSubP : ℕ}
    (hp : p.procs[f]? = some (graphAdjust adjVP))
    (hvp : p.procs[adjVP]? = some (graphAdjustVertex zAddP zSubP))
    (hadd : p.procs[zAddP]? = some zAdd) (hsub : p.procs[zSubP]? = some zSub) :
    MeetsO w p f (graphAdjustSpec w) fun x _ => x.1.n + x.1.m + 1 :=
  MeetsO.of_meets
    (graphAdjust_meets hp (graphAdjustVertex_meets hvp (zAdd_meets hadd) (zSub_meets hsub)))
    ⟨135, fun _ => by dsimp; wr_omega⟩

/-- Compute `wTargetsNat (G.adjust φ)` (plain `ℕ` weights) when `(G.adjust φ).IsNonneg`,
composing `graphAdjust` and `wadjToNat` using a scratch buffer `wtTmp` of length `m`. -/
wram_def graphAdjustNatBuf (adjP toNatP : ℕ) (o, b, wt, phi, wtTmp, wtOut, n, m) {
  x := adjP(o, b, wt, phi, wtTmp, n)
  x := toNatP(wtTmp, wtOut, m)
  return 0
}

def graphAdjustNatSpec (w : ℕ) : Spec (Graph × (ℕ → ℤ)) where
  pre := fun (G, φ) args => ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (phi : ℕ) (wtTmp : ℕ) (wtOut : ℕ),
    ⌜args = [o, b, wt, phi, wtTmp, wtOut, G.n, G.m] ∧ EdgesValid G ∧
      (G.adjust φ).IsNonneg ∧ 2 < 2 ^ w ∧ AdjustFits w G φ⌝ *
      wadj o b wt G * Assn.list phi (encPhi G.n φ) *
      Assn.list wtTmp (List.replicate G.m 0) * Assn.list wtOut (List.replicate G.m 0)
  post := fun (G, φ) args v => ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (phi : ℕ) (wtTmp : ℕ) (wtOut : ℕ),
    ⌜args = [o, b, wt, phi, wtTmp, wtOut, G.n, G.m] ∧ v = 0⌝ *
      wadj o b wt G * Assn.list phi (encPhi G.n φ) *
      Assn.list wtTmp (wTargets (G.adjust φ)) * Assn.list wtOut (wTargetsNat (G.adjust φ))

theorem graphAdjustNatBuf_meets {w : ℕ} {p : Program} {f adjP toNatP : ℕ}
    (hp : p.procs[f]? = some (graphAdjustNatBuf adjP toNatP))
    (hadj : Meets w p adjP ((graphAdjustSpec w).withCost fun x _ => 135 * x.1.m + 60 * x.1.n + 30))
    (htn : Meets w p toNatP ((wadjToNatSpec w).withCost fun G _ => 30 * G.m + 15)) :
    Meets w p f ((graphAdjustNatSpec w).withCost fun x _ => 170 * x.1.m + 65 * x.1.n + 70) := by
  sep_enter ⟨G, φ⟩ with hG hnn hw hfits
  have hm_adj : (G.adjust φ).m = G.m := by simp [Graph.adjust, Graph.m]
  have hG_adj : EdgesValid (G.adjust φ) := fun e he => by
    simp only [Graph.adjust, List.mem_map] at he
    rcases he with ⟨e0, he0, rfl⟩; exact hG e0 he0
  sep_step from (G, φ)
  sep_step from (G.adjust φ)
  sep_run

theorem graphAdjustNatBuf_meetsO {w : ℕ} {p : Program} {f adjP toNatP adjVP zAddP zSubP : ℕ}
    (hp : p.procs[f]? = some (graphAdjustNatBuf adjP toNatP))
    (hadj : p.procs[adjP]? = some (graphAdjust adjVP))
    (hvp : p.procs[adjVP]? = some (graphAdjustVertex zAddP zSubP))
    (hadd : p.procs[zAddP]? = some zAdd) (hsub : p.procs[zSubP]? = some zSub)
    (htn : p.procs[toNatP]? = some wadjToNat) :
    MeetsO w p f (graphAdjustNatSpec w) fun x _ => x.1.n + x.1.m + 1 :=
  MeetsO.of_meets
    (graphAdjustNatBuf_meets hp
      (graphAdjust_meets hadj (graphAdjustVertex_meets hvp (zAdd_meets hadd) (zSub_meets hsub)))
      (wadjToNat_meets htn))
    ⟨170, fun _ => by dsimp; wr_omega⟩

/-! ### Module -/

/-- The weight-transforming graph operations module. Depends on `signedIntMod` (`zAdd`, `zSub`). -/
def weightOpsMod : Module String := ⟨[
  ("graphPosPart", fun _ => graphPosPart),
  ("graphPosPartNat", fun _ => graphPosPartNat),
  ("wadjToNat", fun _ => wadjToNat),
  ("wadjOfNat", fun _ => wadjOfNat),
  ("graphAdjustVertex", fun idx => graphAdjustVertex (idx "zAdd") (idx "zSub")),
  ("graphAdjust", fun idx => graphAdjust (idx "graphAdjustVertex")),
  ("graphAdjustNatBuf", fun idx => graphAdjustNatBuf (idx "graphAdjust") (idx "wadjToNat"))
]⟩

theorem weightOpsMod_noRand : weightOpsMod.NoRand := by wram_no_rand

/-- Every procedure of `weightOpsMod` meets its specification in linear time. -/
theorem weightOpsMod_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hp : weightOpsMod.Placed p idx) (hs : signedIntMod.Placed p idx) :
    MeetsO w p (idx "graphPosPart") (graphPosPartSpec w) (fun G _ => G.m + 1) ∧
    MeetsO w p (idx "graphPosPartNat") (graphPosPartNatSpec w) (fun G _ => G.m + 1) ∧
    MeetsO w p (idx "wadjToNat") (wadjToNatSpec w) (fun G _ => G.m + 1) ∧
    MeetsO w p (idx "wadjOfNat") (wadjOfNatSpec w) (fun G _ => G.m + 1) ∧
    MeetsO w p (idx "graphAdjust") (graphAdjustSpec w) (fun x _ => x.1.n + x.1.m + 1) ∧
    MeetsO w p (idx "graphAdjustNatBuf") (graphAdjustNatSpec w) (fun x _ => x.1.n + x.1.m + 1) := by
  have hpp := hp.get (n := "graphPosPart") (b := fun _ => graphPosPart) (by simp [weightOpsMod])
  have hppn := hp.get (n := "graphPosPartNat") (b := fun _ => graphPosPartNat)
    (by simp [weightOpsMod])
  have htn := hp.get (n := "wadjToNat") (b := fun _ => wadjToNat) (by simp [weightOpsMod])
  have hon := hp.get (n := "wadjOfNat") (b := fun _ => wadjOfNat) (by simp [weightOpsMod])
  have hvp := hp.get (n := "graphAdjustVertex")
    (b := fun idx => graphAdjustVertex (idx "zAdd") (idx "zSub")) (by simp [weightOpsMod])
  have hadj := hp.get (n := "graphAdjust")
    (b := fun idx => graphAdjust (idx "graphAdjustVertex")) (by simp [weightOpsMod])
  have han := hp.get (n := "graphAdjustNatBuf")
    (b := fun idx => graphAdjustNatBuf (idx "graphAdjust") (idx "wadjToNat"))
    (by simp [weightOpsMod])
  have hadd := hs.get (n := "zAdd") (b := fun _ => zAdd) (by simp [signedIntMod])
  have hsub := hs.get (n := "zSub") (b := fun _ => zSub) (by simp [signedIntMod])
  exact ⟨
    graphPosPart_meetsO hpp,
    graphPosPartNat_meetsO hppn,
    wadjToNat_meetsO htn,
    wadjOfNat_meetsO hon,
    graphAdjust_meetsO hadj hvp hadd hsub,
    graphAdjustNatBuf_meetsO han hadj hvp hadd hsub htn
  ⟩

end NegSSSP.Wram
