module

public import WordRAM.Sep.Tactic
public import WordRAM.Sep.CostSpec
public import WordRAM.Syntax
public import WordRAM.Module
public import NegSSSP.PathCover.Prog.Arena
public import NegSSSP.Dijkstra.State

/-!
# Incremental inter-layer edge construction on the shared output arena

This file implements the two inter-layer edge-building primitives for `PathCover` (Section 4.2 of
arXiv:2511.08551v1) on the shared output arena (`Arena.lean`), plus a small `scatterArr` utility:

* `addInterChain`, `addInterVertex`, `addInterFwd`: given a duplicate-free list `prevBuf` of
  target vertices `v` (representing `BoutPrev` in Case 1 forward and Case 2 backward outer),
  scans the in-edges `(a, v, w)` of `v` in `Grev` (`SameGraph Grev G.reverse`) and walks the copy
  chain `headArr[a]` to emit `(u', repArr[v], w)`. Runs in
  `O(|prevBuf| + ∑_{v ∈ prevBuf} inDeg_G(v) + |emitted edges| + 1)` — never scanning the large
  first layer `HoutBar`.
* `addInterOutVert`, `addInterRange`: given a contiguous vertex range `[nLo, nHi)` in `piArr` and
  two mark arrays (`markAllow`, `markForbid`), scans `G.outEdges (piArr[u'])` for each
  `u' ∈ [nLo, nHi)` and emits `(u', repArr[v], w)` whenever `markAllow[v] = 1` and
  `markForbid[v] = 0`. Handles Case 1 backward, Case 2 forward (both layers), and Case 2 backward
  (inner layer) in `O((nHi - nLo) + ∑_{u' ∈ [nLo, nHi)} outDeg_G(piArr[u']) + 1)`.
* `scatterArr`: writes `dst[keys[k]] := vals[k]` for `0 ≤ k < len` in `O(len + 1)` (used to
  populate `parOutArr`/`parInArr` from `dijGrowRead` outputs for `midVertsProg`).

All procedures are collected in `arenaLayerMod : Module String` with `arenaLayerMod_meetsO`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std NegSSSP.Graph NegSSSP.Wram NegSSSP.Dijkstra

namespace NegSSSP.PathCover

/-! ## `addInterChain`: walk one copy chain and emit edges `(u', y, wt)` -/

/-- Walk a 1-indexed copy chain starting at `cur` in `nextArr`, emitting `(u', y, wt)` for every
node `u'` on the chain. -/
wram_def addInterChain (addEdgeP : ℕ) (nextArr, edgeU, edgeV, edgeW, state, cur, y, wt) {
  c := cur
  while c {
    u' := c - 1
    tmp := addEdgeP(edgeU, edgeV, edgeW, state, u', y, wt)
    c := mem[nextArr + u']
  }
  return 0
}

/-- Edges emitted when walking a vertex list `xs` toward `(y, wt)`. -/
def chainEdges (xs : List ℕ) (y wt : ℕ) : List (ℕ × ℕ × ℕ) :=
  xs.map fun u' => (u', y, wt)

@[simp, sep_len] theorem length_chainEdges (xs : List ℕ) (y wt : ℕ) :
    (chainEdges xs y wt).length = xs.length := by
  simp [chainEdges]

def addInterChainSpec (w : ℕ) :
    Spec (ℕ × ℕ × List ℕ × List (ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ × List ℕ × ℕ × ℕ) where
  pre := fun (mCap, curN, nexts, edges, tankPtr, h, t, xs, y, wt) args =>
    ⨆ (nextArr : ℕ) (edgeU : ℕ) (edgeV : ℕ) (edgeW : ℕ) (state : ℕ),
      ⌜args = [nextArr, edgeU, edgeV, edgeW, state, h, y, wt] ∧
        Chain nexts h t xs ∧
        edges.length + xs.length ≤ mCap ∧ mCap < 2 ^ w ∧
        y < 2 ^ w ∧ wt < 2 ^ w ∧ 1 < 2 ^ w⌝ *
        Assn.list nextArr nexts *
        Assn.list edgeU (edges.map (·.1) ++ List.replicate (mCap - edges.length) 0) *
        Assn.list edgeV (edges.map (·.2.1) ++ List.replicate (mCap - edges.length) 0) *
        Assn.list edgeW (edges.map (·.2.2) ++ List.replicate (mCap - edges.length) 0) *
        Assn.list state [curN, edges.length, tankPtr]
  post := fun (mCap, curN, nexts, edges, tankPtr, h, _t, xs, y, wt) args r =>
    ⨆ (nextArr : ℕ) (edgeU : ℕ) (edgeV : ℕ) (edgeW : ℕ) (state : ℕ),
      let edges' := edges ++ chainEdges xs y wt
      ⌜args = [nextArr, edgeU, edgeV, edgeW, state, h, y, wt] ∧ r = 0⌝ *
        Assn.list nextArr nexts *
        Assn.list edgeU (edges'.map (·.1) ++ List.replicate (mCap - edges'.length) 0) *
        Assn.list edgeV (edges'.map (·.2.1) ++ List.replicate (mCap - edges'.length) 0) *
        Assn.list edgeW (edges'.map (·.2.2) ++ List.replicate (mCap - edges'.length) 0) *
        Assn.list state [curN, edges'.length, tankPtr]

private structure ChainLoopState where
  cur : ℕ
  tail : ℕ
  rem : List ℕ
  done : List ℕ
  u' : ℕ
  tmp : ℕ

theorem addInterChain_meets {w : ℕ} {p : Program} {f addEdgeP Ke : ℕ}
    (hp : p.procs[f]? = some (addInterChain addEdgeP))
    (hedge : Meets w p addEdgeP ((arenaAddEdgeSpec w).withCost fun _ _ => Ke)) :
    Meets w p f ((addInterChainSpec w).withCost fun x _ =>
      (Ke + 50) * x.2.2.2.2.2.2.2.1.length + 30) := by
  sep_enter ⟨mCap, curN, nexts, edges, tankPtr, h, t, xs, y, wt⟩
    with hch hmcap_le hmcap hy hwt hw1
  sep_step
  sep_while (fun s : ChainLoopState =>
    let curE := edges ++ chainEdges s.done y wt
    ⟨[nextArr, edgeU, edgeV, edgeW, state, h, y, wt, s.cur, s.u', s.tmp],
     Chain nexts s.cur s.tail s.rem ∧ s.done ++ s.rem = xs,
     (((Ke + 50) * s.rem.length + 15 : ℕ) : ℤ),
     [Assn.list nextArr nexts,
      Assn.list edgeU (curE.map (·.1) ++ List.replicate (mCap - curE.length) 0),
      Assn.list edgeV (curE.map (·.2.1) ++ List.replicate (mCap - curE.length) 0),
      Assn.list edgeW (curE.map (·.2.2) ++ List.replicate (mCap - curE.length) 0),
      Assn.list state [curN, curE.length, tankPtr]]⟩)
    (fun s => s.rem.length) from ⟨h, t, xs, [], 0, 0⟩ with s
  · rcases s with ⟨cur, tl, rem, done, u', tmp⟩
    dsimp only at hinv hinv_1 hcond
    cases rem with
    | nil => exact absurd hinv.1 hcond
    | cons x rest =>
      obtain ⟨hcur_eq, hx_lt, hrest_ch⟩ := hinv.step
      have hlen_sum : done.length + (rest.length + 1) = xs.length := by
        have := congrArg List.length hinv_1
        simp at this; omega
      have hcurE_lt : (edges ++ chainEdges done y wt).length < mCap := by
        simp; omega
      sep_words
      have hnext_le : nexts.length ≤ 2 ^ w := by
        have := hwords (List.ne_nil_of_length_pos (by omega))
        omega
      have hx_lt_w : x < 2 ^ w := by omega
      have hu'_eq : cur - 1 = x := by omega
      sep_step
      sep_step from (mCap, curN, edges ++ chainEdges done y wt, tankPtr, x, y, wt)
      sep_run
      have hce : edges ++ chainEdges done y wt ++ [(x, y, wt)] =
          edges ++ chainEdges (done ++ [x]) y wt := by
        simp [chainEdges, List.append_assoc]
      have hnxt_eq : nexts[cur - 1]'(by omega) = nexts.getD x 0 := by
        rw [← List.getD_eq_getElem _ 0 (by omega), hu'_eq]
      rw [hce, hnxt_eq]
      refine le_trans ?_ (Assn.mul_le_mul_of_le
        (Assn.le_iSup_of ⟨nexts.getD x 0, if rest = [] then 0 else tl, rest, done ++ [x], x, 0⟩ le_rfl) le_rfl)
      sep_entail
  · rcases s with ⟨cur, tl, rem, done, u', tmp⟩
    dsimp only at hinv hinv_1 hcond
    have hrem_nil : rem = [] := hinv.head_eq_zero_iff.1 hcond
    subst hrem_nil
    simp only [List.append_nil] at hinv_1
    subst hinv_1
    sep_run
  · simp [chainEdges]
  · simp [chainEdges]
  · simp [chainEdges]

/-! ## `addInterVertex` and `addInterFwd`: Case 1 forward & Case 2 backward outer -/

/-- For a single target vertex `v` with representative `y`, scan all in-edges `(a, v, w)` of `v`
in `Grev` and emit `(u', y, w)` for every copy `u'` in `headArr[a]`. -/
wram_def addInterVertex (chainP : ℕ)
    (oRev, bRev, wtRev, nextArr, headArr, markA, edgeU, edgeV, edgeW, state, v, y) {
  lo := mem[oRev + v]
  hi := mem[oRev + v + 1]
  for e in lo .. hi {
    a := mem[bRev + e]
    if mem[markA + a] {
      wt := mem[wtRev + e]
      h := mem[headArr + a]
      tmp := chainP(nextArr, edgeU, edgeV, edgeW, state, h, y, wt)
    }
  }
  return 0
}

/-- Edges emitted by `addInterVertex` over the first `k` out-edges of `v` in `Grev`,
filtered to tails `a ∈ A`. -/
def interVertexEdges (Grev : Graph) (buckets : ℕ → List ℕ) (A : Finset ℕ) (v y k : ℕ) :
    List (ℕ × ℕ × ℕ) :=
  ((outEdges Grev v).take k).flatMap fun e =>
    if e.1 ∈ A then chainEdges (buckets e.1) y e.2.toNat else []

private theorem interVertexEdges_zero (Grev : Graph) (buckets : ℕ → List ℕ) (A : Finset ℕ)
    (v y : ℕ) : interVertexEdges Grev buckets A v y 0 = [] := by
  simp [interVertexEdges]

private theorem interVertexEdges_succ {Grev : Graph} {buckets : ℕ → List ℕ} {A : Finset ℕ}
    {v y k : ℕ} (hk : k < (outEdges Grev v).length) :
    interVertexEdges Grev buckets A v y (k + 1) =
      interVertexEdges Grev buckets A v y k ++
        (if (outEdges Grev v)[k].1 ∈ A then
          chainEdges (buckets (outEdges Grev v)[k].1) y (outEdges Grev v)[k].2.toNat
        else []) := by
  unfold interVertexEdges
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.flatMap_append]
  simp

private theorem interVertexEdges_rem_length {Grev : Graph} {buckets : ℕ → List ℕ} {A : Finset ℕ}
    {v y k : ℕ} :
    (interVertexEdges Grev buckets A v y (outEdges Grev v).length).length =
      (interVertexEdges Grev buckets A v y k).length +
        (((outEdges Grev v).drop k).flatMap fun e =>
          if e.1 ∈ A then chainEdges (buckets e.1) y e.2.toNat else []).length := by
  unfold interVertexEdges
  conv_lhs => rw [List.take_length, ← List.take_append_drop k (outEdges Grev v),
    List.flatMap_append, List.length_append]

def addInterVertexSpec (w : ℕ) :
    Spec (Graph × ℕ × ℕ × List ℕ × List ℕ × List ℕ × (ℕ → List ℕ) ×
      Finset ℕ × List ℕ × List (ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ) where
  pre := fun (Grev, mCap, curN, nexts, heads, tails, buckets, A, mA, edges, tankPtr, v, y) args =>
    ⨆ (oRev : ℕ) (bRev : ℕ) (wtRev : ℕ) (nextArr : ℕ) (headArr : ℕ) (markA : ℕ)
      (edgeU : ℕ) (edgeV : ℕ) (edgeW : ℕ) (state : ℕ),
      let newE := interVertexEdges Grev buckets A v y (Grev.outDeg v)
      ⌜args = [oRev, bRev, wtRev, nextArr, headArr, markA, edgeU, edgeV, edgeW, state, v, y] ∧
        Grev.IsValid ∧ v < Grev.n ∧
        ValidBuckets Grev.n nexts heads tails buckets ∧
        ValidMarks Grev.n A mA ∧
        edges.length + newE.length ≤ mCap ∧ mCap < 2 ^ w ∧ y < 2 ^ w ∧ 1 < 2 ^ w⌝ *
        wadjNat oRev bRev wtRev Grev *
        Assn.list nextArr nexts *
        Assn.list headArr heads *
        Assn.list markA mA *
        Assn.list edgeU (edges.map (·.1) ++ List.replicate (mCap - edges.length) 0) *
        Assn.list edgeV (edges.map (·.2.1) ++ List.replicate (mCap - edges.length) 0) *
        Assn.list edgeW (edges.map (·.2.2) ++ List.replicate (mCap - edges.length) 0) *
        Assn.list state [curN, edges.length, tankPtr]
  post := fun (Grev, mCap, curN, nexts, heads, _tails, buckets, A, mA, edges, tankPtr, v, y) args r =>
    ⨆ (oRev : ℕ) (bRev : ℕ) (wtRev : ℕ) (nextArr : ℕ) (headArr : ℕ) (markA : ℕ)
      (edgeU : ℕ) (edgeV : ℕ) (edgeW : ℕ) (state : ℕ),
      let edges' := edges ++ interVertexEdges Grev buckets A v y (Grev.outDeg v)
      ⌜args = [oRev, bRev, wtRev, nextArr, headArr, markA, edgeU, edgeV, edgeW, state, v, y] ∧ r = 0⌝ *
        wadjNat oRev bRev wtRev Grev *
        Assn.list nextArr nexts *
        Assn.list headArr heads *
        Assn.list markA mA *
        Assn.list edgeU (edges'.map (·.1) ++ List.replicate (mCap - edges'.length) 0) *
        Assn.list edgeV (edges'.map (·.2.1) ++ List.replicate (mCap - edges'.length) 0) *
        Assn.list edgeW (edges'.map (·.2.2) ++ List.replicate (mCap - edges'.length) 0) *
        Assn.list state [curN, edges'.length, tankPtr]

attribute [local irreducible] wadjNat offsets targets wTargetsNat outAdj start in
theorem addInterVertex_meets {w : ℕ} {p : Program} {f chainP Kc : ℕ}
    (hp : p.procs[f]? = some (addInterVertex chainP))
    (hchain : Meets w p chainP ((addInterChainSpec w).withCost fun x _ =>
      Kc * (x.2.2.2.2.2.2.2.1.length + 1))) :
    Meets w p f ((addInterVertexSpec w).withCost fun x _ =>
      let Grev := x.1
      let buckets := x.2.2.2.2.2.2.1
      let A := x.2.2.2.2.2.2.2.1
      let v := x.2.2.2.2.2.2.2.2.2.2.2.1
      let y := x.2.2.2.2.2.2.2.2.2.2.2.2
      (Kc + 70) * (Grev.outDeg v + (interVertexEdges Grev buckets A v y (Grev.outDeg v)).length) + 50) := by
  sep_enter ⟨Grev, mCap, curN, nexts, heads, tails, buckets, A, mA, edges, tankPtr, v, y⟩
    with hv hv_lt hvb hmA hmcap_le hmcap hy hw1
  sep_apply wadjNat_eq oRev bRev wtRev Grev
  have hlenO : (offsets Grev.n (outAdj Grev)).length = Grev.n + 1 := length_offsets _ _
  have hlenT : (targets Grev.n (outAdj Grev)).length = Grev.m := length_targets_outAdj hv.1
  have hlenW : (wTargetsNat Grev).length = Grev.m := length_wTargetsNat_eq hv.1
  have hhl : heads.length = Grev.n := hvb.1
  have hml : mA.length = Grev.n := hmA.1
  have hlo_eq : (offsets Grev.n (outAdj Grev))[v]'(by omega) = start (outAdj Grev) v := by
    rw [← List.getD_eq_getElem _ 0 (by omega), offsets_getD _ (by omega)]
  have hhi_eq : (offsets Grev.n (outAdj Grev))[v + 1]'(by omega) = start (outAdj Grev) (v + 1) := by
    rw [← List.getD_eq_getElem _ 0 (by omega), offsets_getD _ (by omega)]
  have hdeg_eq : start (outAdj Grev) (v + 1) - start (outAdj Grev) v = Grev.outDeg v := by
    rw [start_succ, length_outAdj]; omega
  have hstart_le : start (outAdj Grev) v ≤ start (outAdj Grev) (v + 1) := start_mono _ (by omega)
  have hhi_le_m : start (outAdj Grev) (v + 1) ≤ Grev.m := by
    calc start (outAdj Grev) (v + 1) ≤ start (outAdj Grev) Grev.n := start_mono _ (by omega)
      _ = Grev.m := start_outAdj_n hv.1
  set newE := interVertexEdges Grev buckets A v y (Grev.outDeg v)
  sep_step; sep_step
  have hlo_s : lo = start (outAdj Grev) v := by rw [hlo, hlo_eq]
  have hhi_s : hi = start (outAdj Grev) (v + 1) := by rw [hhi, hhi_eq]
  subst hlo_s; subst hhi_s
  sep_for (fun e (s : ℕ × ℕ × ℕ × ℕ) =>
    let k := e - start (outAdj Grev) v
    let curE := edges ++ interVertexEdges Grev buckets A v y k
    let remEdges := newE.length - (interVertexEdges Grev buckets A v y k).length
    ⟨[oRev, bRev, wtRev, nextArr, headArr, markA, edgeU, edgeV, edgeW, state, v, y,
      start (outAdj Grev) v, start (outAdj Grev) (v + 1), e, s.1, s.2.1, s.2.2.1, s.2.2.2],
     start (outAdj Grev) v ≤ e ∧ e ≤ start (outAdj Grev) (v + 1),
     (((Kc + 60) * ((start (outAdj Grev) (v + 1) - e) + remEdges) + 10 : ℕ) : ℤ),
     [Assn.list oRev (offsets Grev.n (outAdj Grev)),
      Assn.list bRev (targets Grev.n (outAdj Grev)),
      Assn.list wtRev (wTargetsNat Grev),
      Assn.list nextArr nexts,
      Assn.list headArr heads,
      Assn.list markA mA,
      Assn.list edgeU (curE.map (·.1) ++ List.replicate (mCap - curE.length) 0),
      Assn.list edgeV (curE.map (·.2.1) ++ List.replicate (mCap - curE.length) 0),
      Assn.list edgeW (curE.map (·.2.2) ++ List.replicate (mCap - curE.length) 0),
      Assn.list state [curN, curE.length, tankPtr]]⟩) with ⟨a, wt, h, tmp⟩
  · have he_lt_m : e < Grev.m := by wr_omega
    set k := e - start (outAdj Grev) v
    have hk_lt : k < (outEdges Grev v).length := by rw [length_outEdges]; wr_omega
    have hk_succ : e + 1 - start (outAdj Grev) v = k + 1 := by omega
    have htgt : (targets Grev.n (outAdj Grev))[e]'(by omega) = (outEdges Grev v)[k].1 := by
      rw [← List.getD_eq_getElem _ 0 (by omega),
        show e = start (outAdj Grev) v + k by omega,
        targets_getD hv_lt (by rw [length_outAdj, ← length_outEdges]; exact hk_lt)]
      simp [outAdj, List.getElem?_eq_getElem hk_lt]
    have hwt : (wTargetsNat Grev)[e]'(by omega) = (outEdges Grev v)[k].2.toNat := by
      rw [← List.getD_eq_getElem _ 0 (by omega),
        show e = start (outAdj Grev) v + k by omega,
        wTargetsNat_getD hv_lt hk_lt, List.getD_eq_getElem _ _ hk_lt]
    have ha_lt : (outEdges Grev v)[k].1 < Grev.n := by
      have hmem := List.getElem_mem hk_lt
      unfold outEdges at hmem
      simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at hmem
      obtain ⟨ed, ⟨hed, _⟩, heq⟩ := hmem
      have hfst : ed.2.1 = (outEdges Grev v)[k].1 := congrArg Prod.fst heq
      rw [← hfst]; exact (hv.1 ed hed).2
    have hstep_iv := interVertexEdges_succ (Grev := Grev) (buckets := buckets) (A := A) (v := v) (y := y) hk_lt
    have hlen_le_tot : (interVertexEdges Grev buckets A v y (k + 1)).length ≤ newE.length := by
      have h1 := interVertexEdges_rem_length (Grev := Grev) (buckets := buckets) (A := A) (v := v) (y := y)
        (k := k + 1)
      rw [length_outEdges] at h1
      change newE.length = _ at h1; omega
    sep_step
    have ha_eq : a_1 = (outEdges Grev v)[k].1 := by rw [ha_1, htgt]
    sep_step
    · -- `mA[a_1] ≠ 0`, i.e., `(outEdges Grev v)[k].1 ∈ A`
      have hmemA : (outEdges Grev v)[k].1 ∈ A := by
        have hm := hmA.2 _ ha_lt
        rw [List.getD_eq_getElem _ 0 (by omega)] at hm
        simp only [ha_eq] at hcond
        split_ifs at hm <;> omega
      simp only [hmemA, ↓reduceIte] at hstep_iv
      have hlen_succ : (interVertexEdges Grev buckets A v y (k + 1)).length =
          (interVertexEdges Grev buckets A v y k).length + (buckets (outEdges Grev v)[k].1).length := by
        rw [hstep_iv, List.length_append, length_chainEdges]
      have hcur_add_le : (edges ++ interVertexEdges Grev buckets A v y k).length +
          (buckets (outEdges Grev v)[k].1).length ≤ mCap := by
        simp only [List.length_append]; omega
      sep_step
      have hwt_eq : wt_1 = (outEdges Grev v)[k].2.toNat := by rw [hwt_1, hwt]
      sep_step
      have hch_a := (hvb.2.2.1 (outEdges Grev v)[k].1 ha_lt).1
      have hh_val : heads[a_1]'(by omega) = heads.getD (outEdges Grev v)[k].1 0 := by
        rw [← List.getD_eq_getElem _ 0 (by omega), ha_eq]
      sep_step from (mCap, curN, nexts, edges ++ interVertexEdges Grev buckets A v y k, tankPtr,
        heads.getD (outEdges Grev v)[k].1 0, tails.getD (outEdges Grev v)[k].1 0,
        buckets (outEdges Grev v)[k].1, y, (outEdges Grev v)[k].2.toNat)
      · rw [hk_succ, hstep_iv, List.append_assoc]
      · rw [hk_succ, hstep_iv, List.append_assoc]
      · rw [hk_succ, hstep_iv, List.append_assoc]
      · rw [hk_succ, hstep_iv, List.append_assoc]
      · rw [hk_succ]
        have hdiff : ((start (outAdj Grev) (v + 1) - e) +
              (newE.length - (interVertexEdges Grev buckets A v y k).length)) =
            ((start (outAdj Grev) (v + 1) - (e + 1)) +
              (newE.length - (interVertexEdges Grev buckets A v y (k + 1)).length)) +
            ((buckets (outEdges Grev v)[k].1).length + 1) := by omega
        rw [hdiff, Nat.mul_add]
        have hmul : Kc * ((buckets (outEdges Grev v)[k].1).length + 1) + 55 ≤
            (Kc + 60) * ((buckets (outEdges Grev v)[k].1).length + 1) := by
          have hpos : 1 ≤ (buckets (outEdges Grev v)[k].1).length + 1 := Nat.succ_pos _
          have h1 : Kc * ((buckets (outEdges Grev v)[k].1).length + 1) +
              60 * ((buckets (outEdges Grev v)[k].1).length + 1) =
              (Kc + 60) * ((buckets (outEdges Grev v)[k].1).length + 1) := (Nat.add_mul ..).symm
          omega
        omega
    · -- `mA[a_1] = 0`, i.e., `(outEdges Grev v)[k].1 ∉ A`
      have hnotA : (outEdges Grev v)[k].1 ∉ A := by
        have hm := hmA.2 _ ha_lt
        rw [List.getD_eq_getElem _ 0 (by omega)] at hm
        simp only [ha_eq] at hcond
        split_ifs at hm <;> omega
      simp only [hnotA, ↓reduceIte, List.append_nil] at hstep_iv
      sep_run
      · rw [hk_succ, hstep_iv]
      · rw [hk_succ, hstep_iv]
      · rw [hk_succ, hstep_iv]
      · rw [hk_succ, hstep_iv]
      · rw [hk_succ, hstep_iv]
        have hdiff : ((start (outAdj Grev) (v + 1) - e) +
              (newE.length - (interVertexEdges Grev buckets A v y k).length)) =
            ((start (outAdj Grev) (v + 1) - (e + 1)) +
              (newE.length - (interVertexEdges Grev buckets A v y k).length)) + 1 := by omega
        rw [hdiff, Nat.mul_add_one]
        omega
  · sep_apply (wadjNat_eq oRev bRev wtRev Grev).symm
    sep_run
    · rw [hdeg_eq]
    · rw [hdeg_eq]
    · rw [hdeg_eq]
    · rw [hdeg_eq]
  · simp [interVertexEdges_zero]
  · simp [interVertexEdges_zero]
  · simp [interVertexEdges_zero]
  · simp [interVertexEdges_zero]
  · simp only [Nat.sub_self, interVertexEdges_zero, List.length_nil, Nat.sub_zero]
    rw [hdeg_eq]
    have hmul : (Kc + 60) * (Grev.outDeg v + newE.length) + Grev.outDeg v * 9 ≤
        (Kc + 70) * (Grev.outDeg v + newE.length) := by
      have h1 : Grev.outDeg v * 9 ≤ 10 * (Grev.outDeg v + newE.length) := by omega
      have h2 : (Kc + 60) * (Grev.outDeg v + newE.length) + 10 * (Grev.outDeg v + newE.length) =
          (Kc + 70) * (Grev.outDeg v + newE.length) := (Nat.add_mul ..).symm
      omega
    omega

/-- Scan every vertex `v ∈ prevBuf` (`0 ≤ k < prevLen`), read `y = repArr[v]`, and add all
inter-layer edges entering `y` from copy chains in `headArr` (for tails `a ∈ A` marked in `markA`)
via `addInterVertex`. -/
wram_def addInterFwd (vertP : ℕ)
    (oRev, bRev, wtRev, nextArr, headArr, markA, repArr, edgeU, edgeV, edgeW, state, prevBuf, prevLen) {
  for k in 0 .. prevLen {
    v := mem[prevBuf + k]
    y := mem[repArr + v]
    tmp := vertP(oRev, bRev, wtRev, nextArr, headArr, markA, edgeU, edgeV, edgeW, state, v, y)
  }
  return 0
}

/-- All edges emitted by `addInterFwd` for the first `k` elements of `prevs`. -/
def interFwdEdges (Grev : Graph) (buckets : ℕ → List ℕ) (A : Finset ℕ) (reps prevs : List ℕ)
    (k : ℕ) : List (ℕ × ℕ × ℕ) :=
  (prevs.take k).flatMap fun v => interVertexEdges Grev buckets A v (reps.getD v 0) (Grev.outDeg v)

private theorem interFwdEdges_zero (Grev : Graph) (buckets : ℕ → List ℕ) (A : Finset ℕ)
    (reps prevs : List ℕ) : interFwdEdges Grev buckets A reps prevs 0 = [] := by
  simp [interFwdEdges]

private theorem interFwdEdges_succ {Grev : Graph} {buckets : ℕ → List ℕ} {A : Finset ℕ}
    {reps prevs : List ℕ} {k : ℕ} (hk : k < prevs.length) :
    interFwdEdges Grev buckets A reps prevs (k + 1) =
      interFwdEdges Grev buckets A reps prevs k ++
        interVertexEdges Grev buckets A prevs[k] (reps.getD prevs[k] 0) (Grev.outDeg prevs[k]) := by
  unfold interFwdEdges
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.flatMap_append]
  simp

private theorem interFwdEdges_rem_length (Grev : Graph) (buckets : ℕ → List ℕ) (A : Finset ℕ)
    (reps prevs : List ℕ) {k : ℕ} :
    (interFwdEdges Grev buckets A reps prevs prevs.length).length =
      (interFwdEdges Grev buckets A reps prevs k).length +
        ((prevs.drop k).flatMap fun v =>
          interVertexEdges Grev buckets A v (reps.getD v 0) (Grev.outDeg v)).length := by
  unfold interFwdEdges
  conv_lhs => rw [List.take_length, ← List.take_append_drop k prevs,
    List.flatMap_append, List.length_append]

/-- Sum of `Grev.outDeg` over `prevs.take k`. -/
def revDegPrefix (Grev : Graph) (prevs : List ℕ) (k : ℕ) : ℕ :=
  ((prevs.take k).map Grev.outDeg).sum

private theorem revDegPrefix_succ {Grev : Graph} {prevs : List ℕ} {k : ℕ} (hk : k < prevs.length) :
    revDegPrefix Grev prevs (k + 1) = revDegPrefix Grev prevs k + Grev.outDeg prevs[k] := by
  unfold revDegPrefix
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.map_append,
    List.sum_append]
  simp

private theorem revDegPrefix_le (Grev : Graph) (prevs : List ℕ) {k : ℕ} :
    revDegPrefix Grev prevs k ≤ revDegPrefix Grev prevs prevs.length := by
  unfold revDegPrefix
  conv_rhs => rw [List.take_length, ← List.take_append_drop k prevs, List.map_append,
    List.sum_append]
  exact Nat.le_add_right _ _

def addInterFwdSpec (w : ℕ) :
    Spec (Graph × ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ × (ℕ → List ℕ) ×
      Finset ℕ × List ℕ × List (ℕ × ℕ × ℕ) × ℕ × List ℕ) where
  pre := fun (Grev, mCap, curN, nexts, heads, tails, reps, buckets, A, mA, edges, tankPtr, prevs) args =>
    ⨆ (oRev : ℕ) (bRev : ℕ) (wtRev : ℕ) (nextArr : ℕ) (headArr : ℕ) (markA : ℕ) (repArr : ℕ)
      (edgeU : ℕ) (edgeV : ℕ) (edgeW : ℕ) (state : ℕ) (prevBuf : ℕ),
      let newE := interFwdEdges Grev buckets A reps prevs prevs.length
      ⌜args = [oRev, bRev, wtRev, nextArr, headArr, markA, repArr, edgeU, edgeV, edgeW, state, prevBuf, prevs.length] ∧
        Grev.IsValid ∧ (∀ v ∈ prevs, v < Grev.n) ∧ reps.length = Grev.n ∧
        ValidBuckets Grev.n nexts heads tails buckets ∧
        ValidMarks Grev.n A mA ∧
        edges.length + newE.length ≤ mCap ∧ mCap < 2 ^ w ∧ 1 < 2 ^ w⌝ *
        wadjNat oRev bRev wtRev Grev *
        Assn.list nextArr nexts *
        Assn.list headArr heads *
        Assn.list markA mA *
        Assn.list repArr reps *
        Assn.list edgeU (edges.map (·.1) ++ List.replicate (mCap - edges.length) 0) *
        Assn.list edgeV (edges.map (·.2.1) ++ List.replicate (mCap - edges.length) 0) *
        Assn.list edgeW (edges.map (·.2.2) ++ List.replicate (mCap - edges.length) 0) *
        Assn.list state [curN, edges.length, tankPtr] *
        Assn.list prevBuf prevs
  post := fun (Grev, mCap, curN, nexts, heads, _tails, reps, buckets, A, mA, edges, tankPtr, prevs) args r =>
    ⨆ (oRev : ℕ) (bRev : ℕ) (wtRev : ℕ) (nextArr : ℕ) (headArr : ℕ) (markA : ℕ) (repArr : ℕ)
      (edgeU : ℕ) (edgeV : ℕ) (edgeW : ℕ) (state : ℕ) (prevBuf : ℕ),
      let edges' := edges ++ interFwdEdges Grev buckets A reps prevs prevs.length
      ⌜args = [oRev, bRev, wtRev, nextArr, headArr, markA, repArr, edgeU, edgeV, edgeW, state, prevBuf, prevs.length] ∧
        r = 0⌝ *
        wadjNat oRev bRev wtRev Grev *
        Assn.list nextArr nexts *
        Assn.list headArr heads *
        Assn.list markA mA *
        Assn.list repArr reps *
        Assn.list edgeU (edges'.map (·.1) ++ List.replicate (mCap - edges'.length) 0) *
        Assn.list edgeV (edges'.map (·.2.1) ++ List.replicate (mCap - edges'.length) 0) *
        Assn.list edgeW (edges'.map (·.2.2) ++ List.replicate (mCap - edges'.length) 0) *
        Assn.list state [curN, edges'.length, tankPtr] *
        Assn.list prevBuf prevs

theorem addInterFwd_meets {w : ℕ} {p : Program} {f vertP Kv : ℕ}
    (hp : p.procs[f]? = some (addInterFwd vertP))
    (hvert : Meets w p vertP ((addInterVertexSpec w).withCost fun x _ =>
      let Grev := x.1
      let buckets := x.2.2.2.2.2.2.1
      let A := x.2.2.2.2.2.2.2.1
      let v := x.2.2.2.2.2.2.2.2.2.2.2.1
      let y := x.2.2.2.2.2.2.2.2.2.2.2.2
      Kv * (Grev.outDeg v + (interVertexEdges Grev buckets A v y (Grev.outDeg v)).length + 1))) :
    Meets w p f ((addInterFwdSpec w).withCost fun x _ =>
      let Grev := x.1
      let reps := x.2.2.2.2.2.2.1
      let buckets := x.2.2.2.2.2.2.2.1
      let A := x.2.2.2.2.2.2.2.2.1
      let prevs := x.2.2.2.2.2.2.2.2.2.2.2.2
      let newE := interFwdEdges Grev buckets A reps prevs prevs.length
      (Kv + 50) * (prevs.length + revDegPrefix Grev prevs prevs.length + newE.length) + 30) := by
  sep_enter ⟨Grev, mCap, curN, nexts, heads, tails, reps, buckets, A, mA, edges, tankPtr, prevs⟩
    with hv hlt hrl hvb hmA hmcap_le hmcap hw1
  set newE := interFwdEdges Grev buckets A reps prevs prevs.length
  set totDeg := revDegPrefix Grev prevs prevs.length
  sep_for (fun k (s : ℕ × ℕ × ℕ) =>
    let curE := edges ++ interFwdEdges Grev buckets A reps prevs k
    let remWork := (prevs.length - k) + (totDeg - revDegPrefix Grev prevs k) +
      (newE.length - (interFwdEdges Grev buckets A reps prevs k).length)
    ⟨[oRev, bRev, wtRev, nextArr, headArr, markA, repArr, edgeU, edgeV, edgeW, state, prevBuf, prevs.length,
      k, s.1, s.2.1, s.2.2],
     k ≤ prevs.length,
     (((Kv + 40) * remWork + 10 : ℕ) : ℤ),
     [wadjNat oRev bRev wtRev Grev,
      Assn.list nextArr nexts,
      Assn.list headArr heads,
      Assn.list markA mA,
      Assn.list repArr reps,
      Assn.list edgeU (curE.map (·.1) ++ List.replicate (mCap - curE.length) 0),
      Assn.list edgeV (curE.map (·.2.1) ++ List.replicate (mCap - curE.length) 0),
      Assn.list edgeW (curE.map (·.2.2) ++ List.replicate (mCap - curE.length) 0),
      Assn.list state [curN, curE.length, tankPtr],
      Assn.list prevBuf prevs]⟩) with ⟨v, y, tmp⟩
  · have hvk : prevs[k] < Grev.n := hlt prevs[k] (List.getElem_mem hhi)
    have hstep_if := interFwdEdges_succ (Grev := Grev) (buckets := buckets) (A := A) (reps := reps) hhi
    have hstep_deg := revDegPrefix_succ (Grev := Grev) hhi
    have hdeg_le := revDegPrefix_le Grev prevs (k := k + 1)
    have hlen_le_tot : (interFwdEdges Grev buckets A reps prevs (k + 1)).length ≤ newE.length := by
      have h1 := interFwdEdges_rem_length Grev buckets A reps prevs (k := k + 1)
      change newE.length = _ at h1; omega
    have hlen_succ : (interFwdEdges Grev buckets A reps prevs (k + 1)).length =
        (interFwdEdges Grev buckets A reps prevs k).length +
        (interVertexEdges Grev buckets A prevs[k] (reps.getD prevs[k] 0) (Grev.outDeg prevs[k])).length := by
      rw [hstep_if, List.length_append]
    have hcur_add_le : (edges ++ interFwdEdges Grev buckets A reps prevs k).length +
        (interVertexEdges Grev buckets A prevs[k] (reps.getD prevs[k] 0) (Grev.outDeg prevs[k])).length ≤ mCap := by
      simp only [List.length_append]; omega
    sep_step
    sep_step
    have hy_val : reps[prevs[k]]'(by omega) = reps.getD prevs[k] 0 :=
      (List.getD_eq_getElem _ 0 (by omega)).symm
    sep_step from (Grev, mCap, curN, nexts, heads, tails, buckets, A, mA,
      edges ++ interFwdEdges Grev buckets A reps prevs k, tankPtr, prevs[k], reps.getD prevs[k] 0)
    · rw [hstep_if, List.append_assoc]
    · rw [hstep_if, List.append_assoc]
    · rw [hstep_if, List.append_assoc]
    · rw [hstep_if, List.append_assoc]
    · have hrem_eq : ((prevs.length - k) + (totDeg - revDegPrefix Grev prevs k) +
            (newE.length - (interFwdEdges Grev buckets A reps prevs k).length)) =
          ((prevs.length - (k + 1)) + (totDeg - revDegPrefix Grev prevs (k + 1)) +
            (newE.length - (interFwdEdges Grev buckets A reps prevs (k + 1)).length)) +
          (Grev.outDeg prevs[k] +
            (interVertexEdges Grev buckets A prevs[k] (reps.getD prevs[k] 0) (Grev.outDeg prevs[k])).length + 1) := by
        omega
      rw [hrem_eq, Nat.mul_add]
      set stepW := Grev.outDeg prevs[k] +
        (interVertexEdges Grev buckets A prevs[k] (reps.getD prevs[k] 0) (Grev.outDeg prevs[k])).length + 1
      have hpos : 1 ≤ stepW := Nat.succ_pos _
      have hmul : Kv * stepW + 35 ≤ (Kv + 40) * stepW := by
        have h1 : Kv * stepW + 40 * stepW = (Kv + 40) * stepW := (Nat.add_mul ..).symm
        omega
      omega
  · sep_run
  · simp [interFwdEdges_zero]
  · simp [interFwdEdges_zero]
  · simp [interFwdEdges_zero]
  · simp [interFwdEdges_zero]
  · simp only [Nat.sub_zero, revDegPrefix, List.take_zero, List.map_nil, List.sum_nil,
      interFwdEdges_zero, List.length_nil]
    have hmul : (Kv + 40) * (prevs.length + totDeg + newE.length) + prevs.length * 9 ≤
        (Kv + 50) * (prevs.length + totDeg + newE.length) := by
      have h1 : prevs.length * 9 ≤ 10 * (prevs.length + totDeg + newE.length) := by omega
      have h2 : (Kv + 40) * (prevs.length + totDeg + newE.length) +
          10 * (prevs.length + totDeg + newE.length) =
          (Kv + 50) * (prevs.length + totDeg + newE.length) := (Nat.add_mul ..).symm
      omega
    omega

/-! ## `addInterOutVert` and `addInterRange`: forward-scanning inter-layer passes -/

/-- For one vertex `u'` projecting to `a`, scan `G.outEdges a` and emit `(u', repArr[v], wt)`
whenever `markAllow[v] = 1` and `markForbid[v] = 0`. -/
wram_def addInterOutVert (addEdgeP : ℕ)
    (oG, bG, wtG, repArr, edgeU, edgeV, edgeW, state, markAllow, markForbid, u', a) {
  lo := mem[oG + a]
  hi := mem[oG + a + 1]
  for e in lo .. hi {
    v := mem[bG + e]
    if mem[markAllow + v] {
      if mem[markForbid + v] == 0 {
        y := mem[repArr + v]
        wt := mem[wtG + e]
        tmp := addEdgeP(edgeU, edgeV, edgeW, state, u', y, wt)
      }
    }
  }
  return 0
}

/-- Edges emitted by `addInterOutVert` for the first `k` out-edges of `a` in `G`. -/
def interOutVertEdges (G : Graph) (reps : List ℕ) (allow forbid : Finset ℕ) (u' a k : ℕ) :
    List (ℕ × ℕ × ℕ) :=
  ((outEdges G a).take k).filterMap fun e =>
    if e.1 ∈ allow ∧ e.1 ∉ forbid then some (u', reps.getD e.1 0, e.2.toNat) else none

private theorem interOutVertEdges_zero (G : Graph) (reps : List ℕ) (allow forbid : Finset ℕ) (u' a : ℕ) :
    interOutVertEdges G reps allow forbid u' a 0 = [] := by
  simp [interOutVertEdges]

private theorem interOutVertEdges_succ {G : Graph} {reps : List ℕ} {allow forbid : Finset ℕ}
    {u' a k : ℕ} (hk : k < (outEdges G a).length) :
    interOutVertEdges G reps allow forbid u' a (k + 1) =
      if (outEdges G a)[k].1 ∈ allow ∧ (outEdges G a)[k].1 ∉ forbid then
        interOutVertEdges G reps allow forbid u' a k ++
          [(u', reps.getD (outEdges G a)[k].1 0, (outEdges G a)[k].2.toNat)]
      else
        interOutVertEdges G reps allow forbid u' a k := by
  unfold interOutVertEdges
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.filterMap_append]
  simp only [List.filterMap_cons, List.filterMap_nil]
  split_ifs <;> simp

private theorem interOutVertEdges_length_mono (G : Graph) (reps : List ℕ)
    (allow forbid : Finset ℕ) (u' a : ℕ) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    (interOutVertEdges G reps allow forbid u' a k₁).length ≤
      (interOutVertEdges G reps allow forbid u' a k₂).length := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih =>
    unfold interOutVertEdges at ih ⊢
    rw [List.take_add_one, List.filterMap_append, List.length_append]
    omega

def addInterOutVertSpec (w : ℕ) :
    Spec (Graph × ℕ × ℕ × List ℕ × List ℕ × List ℕ × Finset ℕ × Finset ℕ ×
      List (ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ) where
  pre := fun (G, mCap, curN, reps, mAllow, mForbid, allow, forbid, edges, tankPtr, u', a) args =>
    ⨆ (oG : ℕ) (bG : ℕ) (wtG : ℕ) (repArr : ℕ) (edgeU : ℕ) (edgeV : ℕ) (edgeW : ℕ)
      (state : ℕ) (markAllow : ℕ) (markForbid : ℕ),
      ⌜args = [oG, bG, wtG, repArr, edgeU, edgeV, edgeW, state, markAllow, markForbid, u', a] ∧
        G.IsValid ∧ a < G.n ∧ reps.length = G.n ∧
        ValidMarks G.n allow mAllow ∧ ValidMarks G.n forbid mForbid ∧
        edges.length + (interOutVertEdges G reps allow forbid u' a (G.outDeg a)).length ≤ mCap ∧
        mCap < 2 ^ w ∧ u' < 2 ^ w ∧ 1 < 2 ^ w⌝ *
        wadjNat oG bG wtG G *
        Assn.list repArr reps *
        Assn.list edgeU (edges.map (·.1) ++ List.replicate (mCap - edges.length) 0) *
        Assn.list edgeV (edges.map (·.2.1) ++ List.replicate (mCap - edges.length) 0) *
        Assn.list edgeW (edges.map (·.2.2) ++ List.replicate (mCap - edges.length) 0) *
        Assn.list state [curN, edges.length, tankPtr] *
        Assn.list markAllow mAllow *
        Assn.list markForbid mForbid
  post := fun (G, mCap, curN, reps, mAllow, mForbid, allow, forbid, edges, tankPtr, u', a) args r =>
    ⨆ (oG : ℕ) (bG : ℕ) (wtG : ℕ) (repArr : ℕ) (edgeU : ℕ) (edgeV : ℕ) (edgeW : ℕ)
      (state : ℕ) (markAllow : ℕ) (markForbid : ℕ),
      let edges' := edges ++ interOutVertEdges G reps allow forbid u' a (G.outDeg a)
      ⌜args = [oG, bG, wtG, repArr, edgeU, edgeV, edgeW, state, markAllow, markForbid, u', a] ∧
        r = 0⌝ *
        wadjNat oG bG wtG G *
        Assn.list repArr reps *
        Assn.list edgeU (edges'.map (·.1) ++ List.replicate (mCap - edges'.length) 0) *
        Assn.list edgeV (edges'.map (·.2.1) ++ List.replicate (mCap - edges'.length) 0) *
        Assn.list edgeW (edges'.map (·.2.2) ++ List.replicate (mCap - edges'.length) 0) *
        Assn.list state [curN, edges'.length, tankPtr] *
        Assn.list markAllow mAllow *
        Assn.list markForbid mForbid

attribute [local irreducible] wadjNat offsets targets wTargetsNat outAdj start in
theorem addInterOutVert_meets {w : ℕ} {p : Program} {f addEdgeP Ke : ℕ}
    (hp : p.procs[f]? = some (addInterOutVert addEdgeP))
    (hedge : Meets w p addEdgeP ((arenaAddEdgeSpec w).withCost fun _ _ => Ke)) :
    Meets w p f ((addInterOutVertSpec w).withCost fun x _ =>
      (Ke + 70) * x.1.outDeg x.2.2.2.2.2.2.2.2.2.2.2 + 50) := by
  sep_enter ⟨G, mCap, curN, reps, mAllow, mForbid, allow, forbid, edges, tankPtr, u', a⟩
    with hv ha_lt hrl hma hmf hmcap_le hmcap hu' hw1
  sep_apply wadjNat_eq oG bG wtG G
  have hlenO : (offsets G.n (outAdj G)).length = G.n + 1 := length_offsets _ _
  have hlenT : (targets G.n (outAdj G)).length = G.m := length_targets_outAdj hv.1
  have hlenW : (wTargetsNat G).length = G.m := length_wTargetsNat_eq hv.1
  have hmal : mAllow.length = G.n := hma.1
  have hmfl : mForbid.length = G.n := hmf.1
  have hlo_eq : (offsets G.n (outAdj G))[a]'(by omega) = start (outAdj G) a := by
    rw [← List.getD_eq_getElem _ 0 (by omega), offsets_getD _ (by omega)]
  have hhi_eq : (offsets G.n (outAdj G))[a + 1]'(by omega) = start (outAdj G) (a + 1) := by
    rw [← List.getD_eq_getElem _ 0 (by omega), offsets_getD _ (by omega)]
  have hdeg_eq : start (outAdj G) (a + 1) - start (outAdj G) a = G.outDeg a := by
    rw [start_succ, length_outAdj]; omega
  have hstart_le : start (outAdj G) a ≤ start (outAdj G) (a + 1) := start_mono _ (by omega)
  have hhi_le_m : start (outAdj G) (a + 1) ≤ G.m := by
    calc start (outAdj G) (a + 1) ≤ start (outAdj G) G.n := start_mono _ (by omega)
      _ = G.m := start_outAdj_n hv.1
  sep_step; sep_step
  have hlo_s : lo = start (outAdj G) a := by rw [hlo, hlo_eq]
  have hhi_s : hi = start (outAdj G) (a + 1) := by rw [hhi, hhi_eq]
  subst hlo_s; subst hhi_s
  sep_for (fun e (s : ℕ × ℕ × ℕ × ℕ) =>
    let k := e - start (outAdj G) a
    let curE := edges ++ interOutVertEdges G reps allow forbid u' a k
    ⟨[oG, bG, wtG, repArr, edgeU, edgeV, edgeW, state, markAllow, markForbid, u', a,
      start (outAdj G) a, start (outAdj G) (a + 1), e, s.1, s.2.1, s.2.2.1, s.2.2.2],
     start (outAdj G) a ≤ e ∧ e ≤ start (outAdj G) (a + 1),
     (((Ke + 60) * (start (outAdj G) (a + 1) - e) + 10 : ℕ) : ℤ),
     [Assn.list oG (offsets G.n (outAdj G)),
      Assn.list bG (targets G.n (outAdj G)),
      Assn.list wtG (wTargetsNat G),
      Assn.list repArr reps,
      Assn.list edgeU (curE.map (·.1) ++ List.replicate (mCap - curE.length) 0),
      Assn.list edgeV (curE.map (·.2.1) ++ List.replicate (mCap - curE.length) 0),
      Assn.list edgeW (curE.map (·.2.2) ++ List.replicate (mCap - curE.length) 0),
      Assn.list state [curN, curE.length, tankPtr],
      Assn.list markAllow mAllow,
      Assn.list markForbid mForbid]⟩) with ⟨v, y, wt, tmp⟩
  · have he_lt_m : e < G.m := by wr_omega
    set k := e - start (outAdj G) a
    have hk_lt : k < (outEdges G a).length := by rw [length_outEdges]; wr_omega
    have hk_succ : e + 1 - start (outAdj G) a = k + 1 := by omega
    have htgt : (targets G.n (outAdj G))[e]'(by omega) = (outEdges G a)[k].1 := by
      rw [← List.getD_eq_getElem _ 0 (by omega),
        show e = start (outAdj G) a + k by omega,
        targets_getD ha_lt (by rw [length_outAdj, ← length_outEdges]; exact hk_lt)]
      simp [outAdj, List.getElem?_eq_getElem hk_lt]
    have hwt : (wTargetsNat G)[e]'(by omega) = (outEdges G a)[k].2.toNat := by
      rw [← List.getD_eq_getElem _ 0 (by omega),
        show e = start (outAdj G) a + k by omega,
        wTargetsNat_getD ha_lt hk_lt, List.getD_eq_getElem _ _ hk_lt]
    have hv_lt : (outEdges G a)[k].1 < G.n := by
      have hmem := List.getElem_mem hk_lt
      unfold outEdges at hmem
      simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at hmem
      obtain ⟨ed, ⟨hed, _⟩, heq⟩ := hmem
      have hfst : ed.2.1 = (outEdges G a)[k].1 := congrArg Prod.fst heq
      rw [← hfst]; exact (hv.1 ed hed).2
    have hstep_io := interOutVertEdges_succ (G := G) (reps := reps) (allow := allow)
      (forbid := forbid) (u' := u') hk_lt
    have hio_mono := interOutVertEdges_length_mono G reps allow forbid u' a
      (k₁ := k + 1) (k₂ := G.outDeg a) (by wr_omega)
    sep_step
    have hv_eq : v_1 = (outEdges G a)[k].1 := by rw [hv_1, htgt]
    have hma_v : mAllow[v_1]'(by omega) = if (outEdges G a)[k].1 ∈ allow then 1 else 0 := by
      rw [← List.getD_eq_getElem _ 0 (by omega), hv_eq]; exact hma.2 _ hv_lt
    have hmf_v : mForbid[v_1]'(by omega) = if (outEdges G a)[k].1 ∈ forbid then 1 else 0 := by
      rw [← List.getD_eq_getElem _ 0 (by omega), hv_eq]; exact hmf.2 _ hv_lt
    sep_step
    · -- `markAllow[v] != 0`
      have hin_a : (outEdges G a)[k].1 ∈ allow := by
        rw [hma_v] at hcond; split_ifs at hcond with h
        · exact h
        · exact absurd rfl hcond
      sep_step
      · -- `markForbid[v] == 0`
        have hnot_f : (outEdges G a)[k].1 ∉ forbid := by
          rw [hmf_v] at hcond_1; split_ifs at hcond_1 with h
          exact h
        simp only [hin_a, hnot_f, not_false_eq_true, and_self, ↓reduceIte] at hstep_io
        have hcur_lt_mCap : (edges ++ interOutVertEdges G reps allow forbid u' a k).length < mCap := by
          have hlen_succ := congrArg List.length hstep_io
          simp only [List.length_append, List.length_singleton] at hlen_succ ⊢
          omega
        sep_step
        sep_step
        have hy_val : reps[v_1]'(by omega) = reps.getD (outEdges G a)[k].1 0 := by
          rw [← List.getD_eq_getElem _ 0 (by omega), hv_eq]
        sep_step from (mCap, curN, edges ++ interOutVertEdges G reps allow forbid u' a k,
          tankPtr, u', reps.getD (outEdges G a)[k].1 0, (outEdges G a)[k].2.toNat)
        · rw [hk_succ, hstep_io, List.append_assoc]
        · rw [hk_succ, hstep_io, List.append_assoc]
        · rw [hk_succ, hstep_io, List.append_assoc]
        · rw [hk_succ, hstep_io, List.append_assoc]
      · -- `markForbid[v] != 0`
        have hin_f : (outEdges G a)[k].1 ∈ forbid := by
          rw [hmf_v] at hcond_1; split_ifs at hcond_1 with h
          · exact h
          · exact absurd rfl hcond_1
        simp only [hin_a, hin_f, not_true_eq_false, and_false, ↓reduceIte] at hstep_io
        sep_run
        · rw [hk_succ, hstep_io]
        · rw [hk_succ, hstep_io]
        · rw [hk_succ, hstep_io]
        · rw [hk_succ, hstep_io]
    · -- `markAllow[v] == 0`
      have hnot_a : (outEdges G a)[k].1 ∉ allow := by
        rw [hma_v] at hcond; split_ifs at hcond with h
        exact h
      simp only [hnot_a, false_and, ↓reduceIte] at hstep_io
      sep_run
      · rw [hk_succ, hstep_io]
      · rw [hk_succ, hstep_io]
      · rw [hk_succ, hstep_io]
      · rw [hk_succ, hstep_io]
  · sep_apply (wadjNat_eq oG bG wtG G).symm
    sep_run
    · rw [hdeg_eq]
    · rw [hdeg_eq]
    · rw [hdeg_eq]
    · rw [hdeg_eq]
  · simp [interOutVertEdges_zero]
  · simp [interOutVertEdges_zero]
  · simp [interOutVertEdges_zero]
  · simp [interOutVertEdges_zero]
  · rw [hdeg_eq]
    have hmul : (Ke + 60) * G.outDeg a + G.outDeg a * 9 ≤ (Ke + 70) * G.outDeg a := by
      have h1 : G.outDeg a * 9 = 9 * G.outDeg a := Nat.mul_comm _ _
      rw [h1, ← Nat.add_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    omega

/-- Scan every output vertex `u' ∈ [nLo, nHi)`, look up `a = piArr[u']`, and emit inter-layer
edges to `repArr[v]` whenever `v ∈ allow \ forbid` via `addInterOutVert`. -/
wram_def addInterRange (outVertP : ℕ)
    (oG, bG, wtG, piArr, repArr, edgeU, edgeV, edgeW, state, markAllow, markForbid, nLo, nHi) {
  for u' in nLo .. nHi {
    a := mem[piArr + u']
    tmp := outVertP(oG, bG, wtG, repArr, edgeU, edgeV, edgeW, state, markAllow, markForbid, u', a)
  }
  return 0
}

/-- Edges emitted by `addInterRange` over `u' ∈ [nLo, nLo + k)`. -/
def interRangeEdges (G : Graph) (pis reps : List ℕ) (allow forbid : Finset ℕ) (nLo k : ℕ) :
    List (ℕ × ℕ × ℕ) :=
  (List.range k).flatMap fun i =>
    interOutVertEdges G reps allow forbid (nLo + i) (pis.getD (nLo + i) 0)
      (G.outDeg (pis.getD (nLo + i) 0))

/-- Sum of `G.outDeg (pis[nLo + i])` over `0 ≤ i < k`. -/
def rangeOutDegSum (G : Graph) (pis : List ℕ) (nLo k : ℕ) : ℕ :=
  ((List.range k).map fun i => G.outDeg (pis.getD (nLo + i) 0)).sum

private theorem interRangeEdges_zero (G : Graph) (pis reps : List ℕ) (allow forbid : Finset ℕ) (nLo : ℕ) :
    interRangeEdges G pis reps allow forbid nLo 0 = [] := by
  simp [interRangeEdges]

private theorem interRangeEdges_succ (G : Graph) (pis reps : List ℕ) (allow forbid : Finset ℕ)
    (nLo k : ℕ) :
    interRangeEdges G pis reps allow forbid nLo (k + 1) =
      interRangeEdges G pis reps allow forbid nLo k ++
        interOutVertEdges G reps allow forbid (nLo + k) (pis.getD (nLo + k) 0)
          (G.outDeg (pis.getD (nLo + k) 0)) := by
  unfold interRangeEdges
  rw [List.range_succ, List.flatMap_append]
  simp

private theorem rangeOutDegSum_zero (G : Graph) (pis : List ℕ) (nLo : ℕ) :
    rangeOutDegSum G pis nLo 0 = 0 := by
  simp [rangeOutDegSum]

private theorem rangeOutDegSum_succ (G : Graph) (pis : List ℕ) (nLo k : ℕ) :
    rangeOutDegSum G pis nLo (k + 1) =
      rangeOutDegSum G pis nLo k + G.outDeg (pis.getD (nLo + k) 0) := by
  unfold rangeOutDegSum
  rw [List.range_succ, List.map_append, List.sum_append]
  simp

private theorem rangeOutDegSum_mono (G : Graph) (pis : List ℕ) (nLo : ℕ) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    rangeOutDegSum G pis nLo k₁ ≤ rangeOutDegSum G pis nLo k₂ := by
  induction k₂ with
  | zero =>
    have h0 : k₁ = 0 := by omega
    subst h0; exact le_rfl
  | succ k ih =>
    by_cases heq : k₁ = k + 1
    · subst heq; exact le_rfl
    · exact le_trans (ih (by omega)) (by rw [rangeOutDegSum_succ]; exact Nat.le_add_right _ _)

private theorem interRangeEdges_length_mono (G : Graph) (pis reps : List ℕ)
    (allow forbid : Finset ℕ) (nLo : ℕ) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    (interRangeEdges G pis reps allow forbid nLo k₁).length ≤
      (interRangeEdges G pis reps allow forbid nLo k₂).length := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih =>
    rw [interRangeEdges_succ, List.length_append]
    omega

def addInterRangeSpec (w : ℕ) :
    Spec (Graph × ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ × Finset ℕ × Finset ℕ ×
      List (ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ) where
  pre := fun (G, nCap, mCap, pis, reps, mAllow, mForbid, allow, forbid, edges, tankPtr, nLo, nHi) args =>
    ⨆ (oG : ℕ) (bG : ℕ) (wtG : ℕ) (piArr : ℕ) (repArr : ℕ) (edgeU : ℕ) (edgeV : ℕ) (edgeW : ℕ)
      (state : ℕ) (markAllow : ℕ) (markForbid : ℕ),
      ⌜args = [oG, bG, wtG, piArr, repArr, edgeU, edgeV, edgeW, state, markAllow, markForbid, nLo, nHi] ∧
        G.IsValid ∧ nLo ≤ nHi ∧ nHi ≤ pis.length ∧ pis.length ≤ nCap ∧
        (∀ u', nLo ≤ u' → u' < nHi → pis.getD u' 0 < G.n) ∧
        reps.length = G.n ∧ ValidMarks G.n allow mAllow ∧ ValidMarks G.n forbid mForbid ∧
        edges.length + (interRangeEdges G pis reps allow forbid nLo (nHi - nLo)).length ≤ mCap ∧
        nCap < 2 ^ w ∧ mCap < 2 ^ w ∧ 1 < 2 ^ w⌝ *
        wadjNat oG bG wtG G *
        Assn.list piArr (pis ++ List.replicate (nCap - pis.length) 0) *
        Assn.list repArr reps *
        Assn.list edgeU (edges.map (·.1) ++ List.replicate (mCap - edges.length) 0) *
        Assn.list edgeV (edges.map (·.2.1) ++ List.replicate (mCap - edges.length) 0) *
        Assn.list edgeW (edges.map (·.2.2) ++ List.replicate (mCap - edges.length) 0) *
        Assn.list state [pis.length, edges.length, tankPtr] *
        Assn.list markAllow mAllow *
        Assn.list markForbid mForbid
  post := fun (G, nCap, mCap, pis, reps, mAllow, mForbid, allow, forbid, edges, tankPtr, nLo, nHi) args r =>
    ⨆ (oG : ℕ) (bG : ℕ) (wtG : ℕ) (piArr : ℕ) (repArr : ℕ) (edgeU : ℕ) (edgeV : ℕ) (edgeW : ℕ)
      (state : ℕ) (markAllow : ℕ) (markForbid : ℕ),
      let edges' := edges ++ interRangeEdges G pis reps allow forbid nLo (nHi - nLo)
      ⌜args = [oG, bG, wtG, piArr, repArr, edgeU, edgeV, edgeW, state, markAllow, markForbid, nLo, nHi] ∧
        r = 0⌝ *
        wadjNat oG bG wtG G *
        Assn.list piArr (pis ++ List.replicate (nCap - pis.length) 0) *
        Assn.list repArr reps *
        Assn.list edgeU (edges'.map (·.1) ++ List.replicate (mCap - edges'.length) 0) *
        Assn.list edgeV (edges'.map (·.2.1) ++ List.replicate (mCap - edges'.length) 0) *
        Assn.list edgeW (edges'.map (·.2.2) ++ List.replicate (mCap - edges'.length) 0) *
        Assn.list state [pis.length, edges'.length, tankPtr] *
        Assn.list markAllow mAllow *
        Assn.list markForbid mForbid

theorem addInterRange_meets {w : ℕ} {p : Program} {f outVertP Ko : ℕ}
    (hp : p.procs[f]? = some (addInterRange outVertP))
    (hout : Meets w p outVertP ((addInterOutVertSpec w).withCost fun x _ =>
      Ko * (x.1.outDeg x.2.2.2.2.2.2.2.2.2.2.2 + 1))) :
    Meets w p f ((addInterRangeSpec w).withCost fun x _ =>
      let G := x.1
      let pis := x.2.2.2.1
      let nLo := x.2.2.2.2.2.2.2.2.2.2.2.1
      let nHi := x.2.2.2.2.2.2.2.2.2.2.2.2
      (Ko + 40) * ((nHi - nLo) + rangeOutDegSum G pis nLo (nHi - nLo)) + 30) := by
  sep_enter ⟨G, nCap, mCap, pis, reps, mAllow, mForbid, allow, forbid, edges, tankPtr, nLo, nHi⟩
    with hv hlo_hi hhi_le hcap_le hpi_lt hrl hma hmf hmcap_le hncap hmcap hw1
  set totDeg := rangeOutDegSum G pis nLo (nHi - nLo)
  have hpi_len : (pis ++ List.replicate (nCap - pis.length) 0).length = nCap := by simp; omega
  sep_for (fun u' (s : ℕ × ℕ) =>
    let k := u' - nLo
    let curE := edges ++ interRangeEdges G pis reps allow forbid nLo k
    let remWork := (nHi - u') + (totDeg - rangeOutDegSum G pis nLo k)
    ⟨[oG, bG, wtG, piArr, repArr, edgeU, edgeV, edgeW, state, markAllow, markForbid, nLo, nHi,
      u', s.1, s.2],
     nLo ≤ u' ∧ u' ≤ nHi,
     (((Ko + 30) * remWork + 10 : ℕ) : ℤ),
     [wadjNat oG bG wtG G,
      Assn.list piArr (pis ++ List.replicate (nCap - pis.length) 0),
      Assn.list repArr reps,
      Assn.list edgeU (curE.map (·.1) ++ List.replicate (mCap - curE.length) 0),
      Assn.list edgeV (curE.map (·.2.1) ++ List.replicate (mCap - curE.length) 0),
      Assn.list edgeW (curE.map (·.2.2) ++ List.replicate (mCap - curE.length) 0),
      Assn.list state [pis.length, curE.length, tankPtr],
      Assn.list markAllow mAllow,
      Assn.list markForbid mForbid]⟩) with ⟨a, tmp⟩
  · set k := u' - nLo
    have hk_succ : u' + 1 - nLo = k + 1 := by omega
    have hu'_eq : nLo + k = u' := by omega
    have hu'_lt_pi : u' < pis.length := by omega
    have ha_lt : pis.getD u' 0 < G.n := hpi_lt u' hlo hhi
    have hstep_ir := interRangeEdges_succ G pis reps allow forbid nLo k
    have hstep_deg := rangeOutDegSum_succ G pis nLo k
    rw [hu'_eq] at hstep_ir hstep_deg
    have hdeg_le := rangeOutDegSum_mono G pis nLo (k₁ := k + 1) (k₂ := nHi - nLo) (by omega)
    have hcur_add_le : (edges ++ interRangeEdges G pis reps allow forbid nLo k).length +
        (interOutVertEdges G reps allow forbid u' (pis.getD u' 0) (G.outDeg (pis.getD u' 0))).length ≤ mCap := by
      have h1 := interRangeEdges_length_mono G pis reps allow forbid nLo
        (k₁ := k + 1) (k₂ := nHi - nLo) (by omega)
      have h2 := congrArg List.length hstep_ir
      simp only [List.length_append] at h2 ⊢; omega
    sep_step
    have ha_val : (pis ++ List.replicate (nCap - pis.length) 0)[u']'(by omega) = pis.getD u' 0 := by
      rw [List.getElem_append_left hu'_lt_pi, List.getD_eq_getElem _ _ hu'_lt_pi]
    sep_step from (G, mCap, pis.length, reps, mAllow, mForbid, allow, forbid,
      edges ++ interRangeEdges G pis reps allow forbid nLo k, tankPtr, u', pis.getD u' 0)
    rw [hk_succ]
    have hrem_eq : ((nHi - u') + (totDeg - rangeOutDegSum G pis nLo k)) =
        ((nHi - (u' + 1)) + (totDeg - rangeOutDegSum G pis nLo (k + 1))) +
        (G.outDeg (pis.getD u' 0) + 1) := by omega
    rw [hrem_eq, Nat.mul_add]
    set stepW := G.outDeg (pis.getD u' 0) + 1
    have hpos : 1 ≤ stepW := Nat.succ_pos _
    have hmul : Ko * stepW + 25 ≤ (Ko + 30) * stepW := by
      have h1 : Ko * stepW + 30 * stepW = (Ko + 30) * stepW := (Nat.add_mul ..).symm
      omega
    omega
  · sep_run
  · simp [interRangeEdges_zero]
  · simp [interRangeEdges_zero]
  · simp [interRangeEdges_zero]
  · simp [interRangeEdges_zero]
  · simp only [Nat.sub_self, rangeOutDegSum_zero, Nat.sub_zero]
    have hmul : (Ko + 30) * ((nHi - nLo) + totDeg) + (nHi - nLo) * 9 ≤
        (Ko + 40) * ((nHi - nLo) + totDeg) := by
      have h1 : (nHi - nLo) * 9 ≤ 10 * ((nHi - nLo) + totDeg) := by omega
      have h2 : (Ko + 30) * ((nHi - nLo) + totDeg) + 10 * ((nHi - nLo) + totDeg) =
          (Ko + 40) * ((nHi - nLo) + totDeg) := (Nat.add_mul ..).symm
      omega
    omega

/-! ## `scatterArr`: scatter `(keys[k], vals[k])` into `dst[keys[k]] := vals[k]` -/

/-- Write `dst[keys[k]] := vals[k]` for `0 ≤ k < len`, in `O(len + 1)` time. -/
wram_def scatterArr (keys, vals, len, dst) {
  for k in 0 .. len {
    v := mem[keys + k]
    mem[dst + v] := mem[vals + k]
  }
  return 0
}

/-- Result of scattering the first `k` entries of `(keys, vals)` into `dst0`. -/
def scatterPrefix (dst0 keys vals : List ℕ) : ℕ → List ℕ
  | 0 => dst0
  | k + 1 => (scatterPrefix dst0 keys vals k).set (keys.getD k 0) (vals.getD k 0)

@[simp, sep_len] theorem length_scatterPrefix (dst0 keys vals : List ℕ) (k : ℕ) :
    (scatterPrefix dst0 keys vals k).length = dst0.length := by
  induction k with
  | zero => rfl
  | succ k ih => simp [scatterPrefix, ih]

theorem scatterPrefix_getD_mem {dst0 keys vals : List ℕ} (hnd : keys.Nodup)
    (hlt : ∀ v ∈ keys, v < dst0.length) {k j : ℕ} (hj : j < k) (hk : k ≤ keys.length) :
    (scatterPrefix dst0 keys vals k).getD (keys.getD j 0) 0 = vals.getD j 0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [scatterPrefix]
    have hlen : (scatterPrefix dst0 keys vals k).length = dst0.length := length_scatterPrefix ..
    have hvk_lt : keys.getD k 0 < dst0.length := by
      rw [List.getD_eq_getElem _ _ (by omega)]; exact hlt _ (List.getElem_mem (by omega))
    have hvj_lt : keys.getD j 0 < dst0.length := by
      rw [List.getD_eq_getElem _ _ (by omega)]; exact hlt _ (List.getElem_mem (by omega))
    rw [List.getD_eq_getElem _ _ (by simp [hlen]; exact hvj_lt)]
    by_cases hjk : j = k
    · subst hjk
      rw [List.getElem_set_self]
    · have hne : keys.getD j 0 ≠ keys.getD k 0 := by
        rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
        intro heq
        have := (List.nodup_iff_injective_getElem.1 hnd)
          (a₁ := ⟨j, by omega⟩) (a₂ := ⟨k, by omega⟩) heq
        have : j = k := Fin.mk.inj this; omega
      rw [List.getElem_set_ne (Ne.symm hne), ← List.getD_eq_getElem _ 0 (by omega)]
      exact ih (by omega) (by omega)

theorem scatterPrefix_getD_notMem {dst0 keys vals : List ℕ}
    (hlt : ∀ v ∈ keys, v < dst0.length) {k v : ℕ}
    (hk_le : k ≤ keys.length) (hv : v < dst0.length) (hnot : v ∉ keys.take k) :
    (scatterPrefix dst0 keys vals k).getD v 0 = dst0.getD v 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [scatterPrefix]
    have hlen : (scatterPrefix dst0 keys vals k).length = dst0.length := length_scatterPrefix ..
    have hk : k < keys.length := by omega
    have hkl : keys.getD k 0 < dst0.length := by
      rw [List.getD_eq_getElem _ _ hk]; exact hlt _ (List.getElem_mem hk)
    have hne : v ≠ keys.getD k 0 := by
      rw [List.getD_eq_getElem _ _ hk]
      intro heq; subst heq
      apply hnot
      rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.mem_append,
        List.mem_singleton]
      exact Or.inr rfl
    have hnot' : v ∉ keys.take k := fun hm => hnot (by
      rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.mem_append]
      exact Or.inl hm)
    rw [List.getD_eq_getElem _ _ (by simp [hlen]; exact hv),
      List.getElem_set_ne (Ne.symm hne), ← List.getD_eq_getElem _ 0 (by omega)]
    exact ih (by omega) hnot'

def scatterArrSpec (w : ℕ) : Spec (ℕ × List ℕ × List ℕ) where
  pre := fun (n, keys, vals) args => ⨆ (kPtr : ℕ) (vPtr : ℕ) (dst : ℕ),
    ⌜args = [kPtr, vPtr, keys.length, dst] ∧
      vals.length = keys.length ∧ keys.Nodup ∧ (∀ v ∈ keys, v < n) ∧ 1 < 2 ^ w⌝ *
      Assn.list kPtr keys * Assn.list vPtr vals * Assn.list dst (List.replicate n 0)
  post := fun (n, keys, vals) args r => ⨆ (kPtr : ℕ) (vPtr : ℕ) (dst : ℕ),
    let res := scatterPrefix (List.replicate n 0) keys vals keys.length
    ⌜args = [kPtr, vPtr, keys.length, dst] ∧ r = 0 ∧
      res.length = n ∧
      (∀ j < keys.length, res.getD (keys.getD j 0) 0 = vals.getD j 0) ∧
      (∀ v < n, v ∉ keys → res.getD v 0 = 0)⌝ *
      Assn.list kPtr keys * Assn.list vPtr vals * Assn.list dst res

theorem scatterArr_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some scatterArr) :
    Meets w p f ((scatterArrSpec w).withCost fun x _ => 35 * x.2.1.length + 20) := by
  sep_enter ⟨n, keys, vals⟩ with hvl hnd hlt hw1
  sep_for (fun k (v : ℕ) =>
    ⟨[kPtr, vPtr, keys.length, dst, k, v],
     k ≤ keys.length, 25 * (keys.length - k) + 5,
     [Assn.list kPtr keys, Assn.list vPtr vals,
      Assn.list dst (scatterPrefix (List.replicate n 0) keys vals k)]⟩) with v
  · have hvk : keys[k] < n := hlt keys[k] (List.getElem_mem hhi)
    sep_run
    rw [scatterPrefix, List.getD_eq_getElem keys 0 hhi, List.getD_eq_getElem vals 0 (by omega)]
  · sep_run
    · exact fun j hj => scatterPrefix_getD_mem hnd (by simpa using hlt) hj le_rfl
    · intro v hv hnot
      have h1 := scatterPrefix_getD_notMem (dst0 := List.replicate n 0) (keys := keys) (vals := vals)
        (by simpa using hlt) (k := keys.length) le_rfl (by simpa using hv) (by simpa using hnot)
      simpa [List.getD_eq_getElem?_getD, hv] using h1

/-! ## Module -/

def arenaLayerMod : Module String := ⟨[
  ("addInterChain", fun idx => addInterChain (idx "arenaAddEdge")),
  ("addInterVertex", fun idx => addInterVertex (idx "addInterChain")),
  ("addInterFwd", fun idx => addInterFwd (idx "addInterVertex")),
  ("addInterOutVert", fun idx => addInterOutVert (idx "arenaAddEdge")),
  ("addInterRange", fun idx => addInterRange (idx "addInterOutVert")),
  ("scatterArr", fun _ => scatterArr)
]⟩

theorem arenaLayerMod_noRand : arenaLayerMod.NoRand := by
  unfold arenaLayerMod
  wram_no_rand

structure ArenaLayerSpecs (w : ℕ) (p : Program) (idx : String → ℕ) : Prop where
  interFwd : MeetsO w p (idx "addInterFwd") (addInterFwdSpec w) fun x _ =>
    let Grev := x.1
    let reps := x.2.2.2.2.2.2.1
    let buckets := x.2.2.2.2.2.2.2.1
    let A := x.2.2.2.2.2.2.2.2.1
    let prevs := x.2.2.2.2.2.2.2.2.2.2.2.2
    prevs.length + revDegPrefix Grev prevs prevs.length +
      (interFwdEdges Grev buckets A reps prevs prevs.length).length + 1
  interRange : MeetsO w p (idx "addInterRange") (addInterRangeSpec w) fun x _ =>
    let G := x.1
    let pis := x.2.2.2.1
    let nLo := x.2.2.2.2.2.2.2.2.2.2.2.1
    let nHi := x.2.2.2.2.2.2.2.2.2.2.2.2
    (nHi - nLo) + rangeOutDegSum G pis nLo (nHi - nLo) + 1
  scatter : MeetsO w p (idx "scatterArr") (scatterArrSpec w) fun x _ => x.2.1.length + 1

theorem arenaLayerMod_meetsO {w : ℕ} {p : Program} {idx : String → ℕ}
    (hp : arenaLayerMod.Placed p idx) (ha : arenaMod.Placed p idx) :
    ArenaLayerSpecs w p idx := by
  have he := ha.get (n := "arenaAddEdge") (b := fun _ => arenaAddEdge) (by simp [arenaMod])
  have hc := hp.get (n := "addInterChain")
    (b := fun idx => addInterChain (idx "arenaAddEdge")) (by simp [arenaLayerMod])
  have hv := hp.get (n := "addInterVertex")
    (b := fun idx => addInterVertex (idx "addInterChain")) (by simp [arenaLayerMod])
  have hf := hp.get (n := "addInterFwd")
    (b := fun idx => addInterFwd (idx "addInterVertex")) (by simp [arenaLayerMod])
  have ho := hp.get (n := "addInterOutVert")
    (b := fun idx => addInterOutVert (idx "arenaAddEdge")) (by simp [arenaLayerMod])
  have hr := hp.get (n := "addInterRange")
    (b := fun idx => addInterRange (idx "addInterOutVert")) (by simp [arenaLayerMod])
  have hs := hp.get (n := "scatterArr") (b := fun _ => scatterArr) (by simp [arenaLayerMod])
  have hme := arenaAddEdge_meets (w := w) he
  have hmc : Meets w p (idx "addInterChain")
      ((addInterChainSpec w).withCost fun x _ => 120 * (x.2.2.2.2.2.2.2.1.length + 1)) :=
    Meets.withCost_mono (addInterChain_meets hc hme) fun x _ => by dsimp; wr_omega
  have hmv : Meets w p (idx "addInterVertex")
      ((addInterVertexSpec w).withCost fun x _ =>
        let Grev := x.1
        let buckets := x.2.2.2.2.2.2.1
        let A := x.2.2.2.2.2.2.2.1
        let v := x.2.2.2.2.2.2.2.2.2.2.2.1
        let y := x.2.2.2.2.2.2.2.2.2.2.2.2
        190 * (Grev.outDeg v + (interVertexEdges Grev buckets A v y (Grev.outDeg v)).length + 1)) :=
    Meets.withCost_mono (addInterVertex_meets hv hmc) fun x _ => by dsimp; wr_omega
  have hmo : Meets w p (idx "addInterOutVert")
      ((addInterOutVertSpec w).withCost fun x _ =>
        140 * (x.1.outDeg x.2.2.2.2.2.2.2.2.2.2.2 + 1)) :=
    Meets.withCost_mono (addInterOutVert_meets ho hme) fun x _ => by dsimp; wr_omega
  exact {
    interFwd := MeetsO.of_meets (addInterFwd_meets hf hmv) (by wram_dominated)
    interRange := MeetsO.of_meets (addInterRange_meets hr hmo) (by wram_dominated)
    scatter := MeetsO.of_meets (scatterArr_meets hs) (by wram_dominated)
  }

end NegSSSP.PathCover
