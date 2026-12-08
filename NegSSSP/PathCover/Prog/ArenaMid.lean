module

public import WordRAM.Sep.Tactic
public import WordRAM.Sep.CostSpec
public import WordRAM.Syntax
public import WordRAM.Module
public import NegSSSP.PathCover.Prog.Arena
public import NegSSSP.PathCover.Prog.SetOps

/-!
# Linear-time `H^mid` construction directly in the shared output arena

This file implements Case 2's middle graph `H^mid = compactInduce G Vmid M` directly in the
shared output arena (`Arena.lean`), without sorting `Vmid` or building a temporary CSR graph,
in `O(|Vmid| + outDegSum G Vmid + |M| + 1)` time:

* `midAllocVerts`: allocates `|Vmid|` consecutive vertices `[n0, n0 + |Vmid|)` projecting to
  `midVerts`, records `tmpMark[midVerts[k]] := n0 + k + 1`, and appends them to copy chains.
* `midAddEdgesVert` / `midAddEdges`: scans `G.outEdges v` for every `v ∈ midVerts` and emits
  `(tmpMark[v] - 1, tmpMark[w] - 1, wt)` whenever `tmpMark[w] != 0`.
* `midSetReps`: writes `repArr[v] := tmpMark[v] - 1` for every `v ∈ M`.
* `arenaBuildMid`: composes `midAllocVerts`, `midAddEdges`, `midSetReps`, and `clearVerts`,
  restoring `tmpMark` to all zeros.

All procedures are collected in `arenaMidMod : Module String` with `arenaMidMod_meetsO`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std NegSSSP.Graph NegSSSP.Wram

namespace NegSSSP.PathCover

/-! ## Pure helpers for `midAllocVerts`, `midAddEdges`, `midSetReps` -/

/-- `tmpMark` array mapping `midVerts[j] ↦ n0 + j + 1` for `j < k`, and `0` elsewhere. -/
def midMarkArr (n n0 : ℕ) (midVerts : List ℕ) (k : ℕ) : List ℕ :=
  (List.range n).map fun v =>
    if v ∈ midVerts.take k then n0 + (midVerts.take k).idxOf v + 1 else 0

@[simp, sep_len] theorem length_midMarkArr (n n0 : ℕ) (midVerts : List ℕ) (k : ℕ) :
    (midMarkArr n n0 midVerts k).length = n := by
  simp [midMarkArr]

theorem midMarkArr_zero (n n0 : ℕ) (midVerts : List ℕ) :
    midMarkArr n n0 midVerts 0 = List.replicate n 0 := by
  refine List.ext_getElem (by simp) fun j hj _ => ?_
  simp only [length_midMarkArr] at hj
  simp [midMarkArr]

theorem midMarkArr_set {n n0 : ℕ} {midVerts : List ℕ} (hnd : midVerts.Nodup)
    {k : ℕ} (hk : k < midVerts.length) (_hvk : midVerts[k] < n) :
    (midMarkArr n n0 midVerts k).set midVerts[k] (n0 + k + 1) =
      midMarkArr n n0 midVerts (k + 1) := by
  have hnot_tk : midVerts[k] ∉ midVerts.take k := by
    intro hmem
    obtain ⟨j, hj, hgj⟩ := List.getElem_of_mem hmem
    have hj_lt : j < k := by simp at hj; omega
    rw [List.getElem_take] at hgj
    have := (List.nodup_iff_injective_getElem.1 hnd) (a₁ := ⟨j, by omega⟩) (a₂ := ⟨k, hk⟩) hgj
    have : j = k := Fin.mk.inj this; omega
  have hlen_tk : (midVerts.take k).length = k := by simp; omega
  refine List.ext_getElem (by simp) fun j hj _ => ?_
  simp only [List.length_set, length_midMarkArr] at hj
  simp only [List.getElem_set, midMarkArr, List.getElem_map, List.getElem_range]
  have htk1 : midVerts.take (k + 1) = midVerts.take k ++ [midVerts[k]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some]
  by_cases hje : midVerts[k] = j
  · subst hje
    simp only [↓reduceIte, htk1, List.mem_append, List.mem_singleton, or_true]
    rw [List.idxOf_append_of_notMem hnot_tk, hlen_tk]
    simp
  · have hjne : j ≠ midVerts[k] := Ne.symm hje
    simp only [hje, ↓reduceIte, htk1, List.mem_append, List.mem_singleton, hjne, or_false]
    by_cases hmem : j ∈ midVerts.take k
    · simp only [hmem, ↓reduceIte]
      rw [List.idxOf_append_of_mem hmem]
    · simp only [hmem, ↓reduceIte]

theorem midMarkArr_getD_mem {n n0 : ℕ} {midVerts : List ℕ} (hnd : midVerts.Nodup)
    (hlt : ∀ v ∈ midVerts, v < n) {k : ℕ} (hk : k < midVerts.length) :
    (midMarkArr n n0 midVerts midVerts.length).getD midVerts[k] 0 = n0 + k + 1 := by
  have hvk : midVerts[k] < n := hlt _ (List.getElem_mem hk)
  rw [List.getD_eq_getElem _ _ (by simp [hvk])]
  simp only [midMarkArr, List.take_length, List.getElem_map, List.getElem_range,
    List.getElem_mem hk, ↓reduceIte]
  rw [List.Nodup.idxOf_getElem hnd k hk]

theorem midMarkArr_getD_notMem {n n0 : ℕ} {midVerts : List ℕ} {v : ℕ} (hv : v < n)
    (hnot : v ∉ midVerts) :
    (midMarkArr n n0 midVerts midVerts.length).getD v 0 = 0 := by
  rw [List.getD_eq_getElem _ _ (by simp [hv])]
  simp [midMarkArr, hnot]

/-- Updated bucket map after allocating the first `k` vertices of `midVerts` starting at `n0`. -/
def midBuckets (n0 : ℕ) (midVerts : List ℕ) (buckets0 : ℕ → List ℕ) : ℕ → (ℕ → List ℕ)
  | 0 => buckets0
  | k + 1 =>
    let b := midBuckets n0 midVerts buckets0 k
    Function.update b (midVerts.getD k 0) (b (midVerts.getD k 0) ++ [n0 + k])

theorem midBuckets_eq {n0 : ℕ} {midVerts : List ℕ} (hnd : midVerts.Nodup)
    (buckets0 : ℕ → List ℕ) {k : ℕ} (hk : k ≤ midVerts.length) (v : ℕ) :
    midBuckets n0 midVerts buckets0 k v =
      if v ∈ midVerts.take k then buckets0 v ++ [n0 + (midVerts.take k).idxOf v] else buckets0 v := by
  induction k with
  | zero => simp [midBuckets]
  | succ k ih =>
    have hlt : k < midVerts.length := by omega
    have hnot_tk : midVerts[k] ∉ midVerts.take k := by
      intro hmem
      obtain ⟨j, hj, hgj⟩ := List.getElem_of_mem hmem
      have hj_lt : j < k := by simp at hj; omega
      rw [List.getElem_take] at hgj
      have := (List.nodup_iff_injective_getElem.1 hnd) (a₁ := ⟨j, by omega⟩) (a₂ := ⟨k, hlt⟩) hgj
      have : j = k := Fin.mk.inj this; omega
    have hlen_tk : (midVerts.take k).length = k := by simp; omega
    have htk1 : midVerts.take (k + 1) = midVerts.take k ++ [midVerts[k]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some]
    simp only [midBuckets, List.getD_eq_getElem _ _ hlt]
    by_cases hvk : v = midVerts[k]
    · subst hvk
      rw [Function.update_self, ih (by omega)]
      simp only [hnot_tk, ↓reduceIte, htk1, List.mem_append, List.mem_singleton, or_true]
      rw [List.idxOf_append_of_notMem hnot_tk, hlen_tk]; simp
    · rw [Function.update_of_ne hvk, ih (by omega)]
      simp only [htk1, List.mem_append, List.mem_singleton, hvk, or_false]
      by_cases hmem : v ∈ midVerts.take k
      · simp only [hmem, ↓reduceIte]; rw [List.idxOf_append_of_mem hmem]
      · simp only [hmem, ↓reduceIte]

/-! ## `midAllocVerts` (`O(|Vmid| + 1)`) -/

/-- Allocate one output vertex per element of `midBuf[0 .. midLen - 1]`, recording
`tmpMark[v] := x + 1`. -/
wram_def midAllocVerts (addVertP : ℕ)
    (piArr, nextArr, headArr, tailArr, state, tmpMark, midBuf, midLen) {
  for k in 0 .. midLen {
    v := mem[midBuf + k]
    x := addVertP(piArr, nextArr, headArr, tailArr, state, v)
    mem[tmpMark + v] := x + 1
  }
  return 0
}

structure MidAllocRes where
  nexts : List ℕ
  heads : List ℕ
  tails : List ℕ

def midAllocVertsSpec (w : ℕ) :
    Spec (ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ × (ℕ → List ℕ) × ℕ × ℕ × List ℕ) where
  pre := fun (n, nCap, pis, nexts0, heads0, tails0, buckets0, curM, tankPtr, midVerts) args =>
    ⨆ (piArr : ℕ) (nextArr : ℕ) (headArr : ℕ) (tailArr : ℕ) (state : ℕ) (tmpMark : ℕ) (midBuf : ℕ),
      ⌜args = [piArr, nextArr, headArr, tailArr, state, tmpMark, midBuf, midVerts.length] ∧
        midVerts.Nodup ∧ (∀ v ∈ midVerts, v < n) ∧
        pis.length + midVerts.length ≤ nCap ∧ nexts0.length = nCap ∧
        ValidBuckets n nexts0 heads0 tails0 buckets0 ∧
        (∀ u < n, ∀ z ∈ buckets0 u, z < pis.length) ∧
        nCap < 2 ^ w ∧ 1 < 2 ^ w⌝ *
        Assn.list piArr (pis ++ List.replicate (nCap - pis.length) 0) *
        Assn.list nextArr nexts0 *
        Assn.list headArr heads0 *
        Assn.list tailArr tails0 *
        Assn.list state [pis.length, curM, tankPtr] *
        Assn.list tmpMark (List.replicate n 0) *
        Assn.list midBuf midVerts
  post := fun (n, nCap, pis, nexts0, _heads0, _tails0, buckets0, curM, tankPtr, midVerts) args r =>
    ⨆ (piArr : ℕ) (nextArr : ℕ) (headArr : ℕ) (tailArr : ℕ) (state : ℕ) (tmpMark : ℕ) (midBuf : ℕ)
      (res : MidAllocRes),
      let pis' := pis ++ midVerts
      let buckets' := midBuckets pis.length midVerts buckets0 midVerts.length
      ⌜args = [piArr, nextArr, headArr, tailArr, state, tmpMark, midBuf, midVerts.length] ∧ r = 0 ∧
        res.nexts.length = nCap ∧
        ValidBuckets n res.nexts res.heads res.tails buckets' ∧
        (∀ u < n, ∀ z ∈ buckets' u, z < pis'.length) ∧
        (∀ z < pis.length, (∀ v ∈ midVerts, z ∉ buckets0 v) → res.nexts.getD z 0 = nexts0.getD z 0)⌝ *
        Assn.list piArr (pis' ++ List.replicate (nCap - pis'.length) 0) *
        Assn.list nextArr res.nexts *
        Assn.list headArr res.heads *
        Assn.list tailArr res.tails *
        Assn.list state [pis'.length, curM, tankPtr] *
        Assn.list tmpMark (midMarkArr n pis.length midVerts midVerts.length) *
        Assn.list midBuf midVerts

theorem midAllocVerts_meets {w : ℕ} {p : Program} {f addVertP Kv : ℕ}
    (hp : p.procs[f]? = some (midAllocVerts addVertP))
    (hvert : Meets w p addVertP ((arenaAddVertSpec w).withCost fun _ _ => Kv)) :
    Meets w p f ((midAllocVertsSpec w).withCost fun x _ =>
      (Kv + 50) * x.2.2.2.2.2.2.2.2.2.length + 25) := by
  sep_enter ⟨n, nCap, pis, nexts0, heads0, tails0, buckets0, curM, tankPtr, midVerts⟩
    with hnd hlt hncap_le hnl hvb0 hlt0 hncap hw1
  sep_apply (congrArg (Assn.list tmpMark) (midMarkArr_zero n pis.length midVerts).symm)
  sep_for (fun k (s : ℕ × ℕ × List ℕ × List ℕ × List ℕ) =>
    let curP := pis ++ midVerts.take k
    let curB := midBuckets pis.length midVerts buckets0 k
    ⟨[piArr, nextArr, headArr, tailArr, state, tmpMark, midBuf, midVerts.length, k, s.1, s.2.1],
     k ≤ midVerts.length ∧ s.2.2.1.length = nCap ∧
       ValidBuckets n s.2.2.1 s.2.2.2.1 s.2.2.2.2 curB ∧
       (∀ u < n, ∀ z ∈ curB u, z < curP.length) ∧
       (∀ z < pis.length, (∀ v ∈ midVerts.take k, z ∉ buckets0 v) →
         s.2.2.1.getD z 0 = nexts0.getD z 0),
     (((Kv + 40) * (midVerts.length - k) + 5 : ℕ) : ℤ),
     [Assn.list piArr (curP ++ List.replicate (nCap - curP.length) 0),
      Assn.list nextArr s.2.2.1,
      Assn.list headArr s.2.2.2.1,
      Assn.list tailArr s.2.2.2.2,
      Assn.list state [curP.length, curM, tankPtr],
      Assn.list tmpMark (midMarkArr n pis.length midVerts k),
      Assn.list midBuf midVerts]⟩) with ⟨v, x, nxt, hds, tls⟩
  · have hvk : midVerts[k] < n := hlt midVerts[k] (List.getElem_mem hhi)
    have hcurP_len : (pis ++ midVerts.take k).length = pis.length + k := by simp; omega
    have hcurP_lt : (pis ++ midVerts.take k).length < nCap := by omega
    have hcurP_succ : (pis ++ midVerts.take k) ++ [midVerts[k]] = pis ++ midVerts.take (k + 1) := by
      rw [List.take_add_one, List.getElem?_eq_getElem hhi, Option.toList_some, List.append_assoc]
    have hcurB_succ : Function.update (midBuckets pis.length midVerts buckets0 k) midVerts[k]
        (midBuckets pis.length midVerts buckets0 k midVerts[k] ++ [(pis ++ midVerts.take k).length]) =
        midBuckets pis.length midVerts buckets0 (k + 1) := by
      rw [hcurP_len]; simp only [midBuckets, List.getD_eq_getElem _ _ hhi]
    sep_step
    sep_step from (n, nCap, pis ++ midVerts.take k, nxt, hds, tls,
      midBuckets pis.length midVerts buckets0 k, curM, tankPtr, midVerts[k])
    have hcurP_len1 : (pis ++ midVerts.take (k + 1)).length = (pis ++ midVerts.take k).length + 1 := by
      rw [← hcurP_succ, List.length_append, List.length_singleton]
    have hpres_next : ∀ z < pis.length, (∀ u ∈ midVerts.take (k + 1), z ∉ buckets0 u) →
        (addVertNexts nxt (tls.getD midVerts[k] 0) (pis ++ midVerts.take k).length).getD z 0 =
          nexts0.getD z 0 := by
      intro z hz hnot
      have hnot_k : z ∉ midBuckets pis.length midVerts buckets0 k midVerts[k] := by
        rw [midBuckets_eq hnd buckets0 (le_of_lt hhi)]
        have hnot_tk : midVerts[k] ∉ midVerts.take k := by
          intro hmem
          obtain ⟨j, hj, hgj⟩ := List.getElem_of_mem hmem
          have hj_lt : j < k := by simp at hj; omega
          rw [List.getElem_take] at hgj
          have := (List.nodup_iff_injective_getElem.1 hnd) (a₁ := ⟨j, by omega⟩) (a₂ := ⟨k, hhi⟩) hgj
          have : j = k := Fin.mk.inj this; omega
        simp only [hnot_tk, ↓reduceIte]
        exact hnot midVerts[k] (by
          rw [List.take_add_one, List.getElem?_eq_getElem hhi, Option.toList_some, List.mem_append,
            List.mem_singleton]; exact Or.inr rfl)
      rw [h_3 z (by rw [hcurP_len]; omega) fun y hy heq => hnot_k (heq ▸ hy)]
      exact hinv_4 z hz fun u hu => hnot u (by
        rw [List.take_add_one, List.getElem?_eq_getElem hhi, Option.toList_some, List.mem_append]
        exact Or.inl hu)
    sep_run
    · rw [hx_1, hcurP_len]; exact midMarkArr_set hnd hhi hvk
    · rw [← hcurB_succ, hcurP_len1]; exact h_2
    · rw [← hcurB_succ]; exact h_1
  · sep_step
    sep_exists piArr, nextArr, headArr, tailArr, state, tmpMark, midBuf, (⟨nxt, hds, tls⟩ : MidAllocRes)
    · simpa using hinv_3
    · simpa using hinv_4
  · simpa [midBuckets] using hlt0

/-! ## `midAddEdgesVert` and `midAddEdges` (`O(|Vmid| + outDegSum G Vmid + 1)`) -/

/-- For one vertex `v ∈ Vmid` with allocated ID `u'`, scan `G.outEdges v` and emit
`(u', tmpMark[w] - 1, wt)` whenever `tmpMark[w] != 0`. -/
wram_def midAddEdgesVert (addEdgeP : ℕ)
    (oG, bG, wtG, edgeU, edgeV, edgeW, state, tmpMark, v, u') {
  lo := mem[oG + v]
  hi := mem[oG + v + 1]
  for e in lo .. hi {
    wVert := mem[bG + e]
    tag := mem[tmpMark + wVert]
    if tag {
      v' := tag - 1
      wt := mem[wtG + e]
      tmp := addEdgeP(edgeU, edgeV, edgeW, state, u', v', wt)
    }
  }
  return 0
}

/-- Intra-layer edges of `H^mid` emitted from vertex `v` (allocated as `u'`) over its first `k`
out-edges in `G`. -/
def midVertEdges (G : Graph) (n0 : ℕ) (midVerts : List ℕ) (v u' k : ℕ) : List (ℕ × ℕ × ℕ) :=
  ((outEdges G v).take k).filterMap fun e =>
    if e.1 ∈ midVerts then some (u', n0 + midVerts.idxOf e.1, e.2.toNat) else none

private theorem midVertEdges_zero (G : Graph) (n0 : ℕ) (midVerts : List ℕ) (v u' : ℕ) :
    midVertEdges G n0 midVerts v u' 0 = [] := by
  simp [midVertEdges]

private theorem midVertEdges_succ {G : Graph} {n0 : ℕ} {midVerts : List ℕ} {v u' k : ℕ}
    (hk : k < (outEdges G v).length) :
    midVertEdges G n0 midVerts v u' (k + 1) =
      if (outEdges G v)[k].1 ∈ midVerts then
        midVertEdges G n0 midVerts v u' k ++
          [(u', n0 + midVerts.idxOf (outEdges G v)[k].1, (outEdges G v)[k].2.toNat)]
      else
        midVertEdges G n0 midVerts v u' k := by
  unfold midVertEdges
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.filterMap_append]
  simp only [List.filterMap_cons, List.filterMap_nil]
  split_ifs <;> simp

private theorem midVertEdges_length_le (G : Graph) (n0 : ℕ) (midVerts : List ℕ) (v u' k : ℕ) :
    (midVertEdges G n0 midVerts v u' k).length ≤ k := by
  unfold midVertEdges
  exact le_trans (List.length_filterMap_le _ _) (List.length_take_le _ _)

private theorem midVertEdges_length_mono (G : Graph) (n0 : ℕ) (midVerts : List ℕ) (v u' : ℕ)
    {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) (h2 : k₂ ≤ G.outDeg v) :
    (midVertEdges G n0 midVerts v u' k₁).length ≤ (midVertEdges G n0 midVerts v u' k₂).length := by
  induction k₂ with
  | zero =>
    have h0 : k₁ = 0 := by omega
    subst h0; exact le_rfl
  | succ k ih =>
    by_cases heq : k₁ = k + 1
    · subst heq; exact le_rfl
    · have hk_lt : k < (outEdges G v).length := by rw [length_outEdges]; omega
      have hstep := midVertEdges_succ (G := G) (n0 := n0) (midVerts := midVerts) (v := v) (u' := u') hk_lt
      have hle : (midVertEdges G n0 midVerts v u' k).length ≤
          (midVertEdges G n0 midVerts v u' (k + 1)).length := by
        rw [hstep]; split_ifs <;> simp
      exact le_trans (ih (by omega) (by omega)) hle

def midAddEdgesVertSpec (w : ℕ) :
    Spec (Graph × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ) where
  pre := fun (G, mCap, curN, n0, midVerts, edges, tankPtr, v, u') args =>
    ⨆ (oG : ℕ) (bG : ℕ) (wtG : ℕ) (edgeU : ℕ) (edgeV : ℕ) (edgeW : ℕ) (state : ℕ) (tmpMark : ℕ),
      ⌜args = [oG, bG, wtG, edgeU, edgeV, edgeW, state, tmpMark, v, u'] ∧
        G.IsValid ∧ v < G.n ∧ midVerts.Nodup ∧ (∀ x ∈ midVerts, x < G.n) ∧
        edges.length + (midVertEdges G n0 midVerts v u' (G.outDeg v)).length ≤ mCap ∧
        n0 + midVerts.length < 2 ^ w ∧ mCap < 2 ^ w ∧ u' < 2 ^ w ∧ 1 < 2 ^ w⌝ *
        wadjNat oG bG wtG G *
        Assn.list edgeU (edges.map (·.1) ++ List.replicate (mCap - edges.length) 0) *
        Assn.list edgeV (edges.map (·.2.1) ++ List.replicate (mCap - edges.length) 0) *
        Assn.list edgeW (edges.map (·.2.2) ++ List.replicate (mCap - edges.length) 0) *
        Assn.list state [curN, edges.length, tankPtr] *
        Assn.list tmpMark (midMarkArr G.n n0 midVerts midVerts.length)
  post := fun (G, mCap, curN, n0, midVerts, edges, tankPtr, v, u') args r =>
    ⨆ (oG : ℕ) (bG : ℕ) (wtG : ℕ) (edgeU : ℕ) (edgeV : ℕ) (edgeW : ℕ) (state : ℕ) (tmpMark : ℕ),
      let edges' := edges ++ midVertEdges G n0 midVerts v u' (G.outDeg v)
      ⌜args = [oG, bG, wtG, edgeU, edgeV, edgeW, state, tmpMark, v, u'] ∧ r = 0⌝ *
        wadjNat oG bG wtG G *
        Assn.list edgeU (edges'.map (·.1) ++ List.replicate (mCap - edges'.length) 0) *
        Assn.list edgeV (edges'.map (·.2.1) ++ List.replicate (mCap - edges'.length) 0) *
        Assn.list edgeW (edges'.map (·.2.2) ++ List.replicate (mCap - edges'.length) 0) *
        Assn.list state [curN, edges'.length, tankPtr] *
        Assn.list tmpMark (midMarkArr G.n n0 midVerts midVerts.length)

attribute [local irreducible] wadjNat offsets targets wTargetsNat outAdj start midMarkArr in
theorem midAddEdgesVert_meets {w : ℕ} {p : Program} {f addEdgeP Ke : ℕ}
    (hp : p.procs[f]? = some (midAddEdgesVert addEdgeP))
    (hedge : Meets w p addEdgeP ((arenaAddEdgeSpec w).withCost fun _ _ => Ke)) :
    Meets w p f ((midAddEdgesVertSpec w).withCost fun x _ =>
      (Ke + 70) * x.1.outDeg x.2.2.2.2.2.2.2.1 + 50) := by
  sep_enter ⟨G, mCap, curN, n0, midVerts, edges, tankPtr, v, u'⟩
    with hv hv_lt hnd hlt hmcap_le hn0_lt hmcap hu' hw1
  sep_apply wadjNat_eq oG bG wtG G
  have hlenO : (offsets G.n (outAdj G)).length = G.n + 1 := length_offsets _ _
  have hlenT : (targets G.n (outAdj G)).length = G.m := length_targets_outAdj hv.1
  have hlenW : (wTargetsNat G).length = G.m := length_wTargetsNat_eq hv.1
  have hlenM : (midMarkArr G.n n0 midVerts midVerts.length).length = G.n := length_midMarkArr ..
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
  sep_step; sep_step
  have hlo_s : lo = start (outAdj G) v := by rw [hlo, hlo_eq]
  have hhi_s : hi = start (outAdj G) (v + 1) := by rw [hhi, hhi_eq]
  subst hlo_s; subst hhi_s
  sep_for (fun e (s : ℕ × ℕ × ℕ × ℕ × ℕ) =>
    let k := e - start (outAdj G) v
    let curE := edges ++ midVertEdges G n0 midVerts v u' k
    ⟨[oG, bG, wtG, edgeU, edgeV, edgeW, state, tmpMark, v, u',
      start (outAdj G) v, start (outAdj G) (v + 1), e, s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2],
     start (outAdj G) v ≤ e ∧ e ≤ start (outAdj G) (v + 1),
     (((Ke + 60) * (start (outAdj G) (v + 1) - e) + 10 : ℕ) : ℤ),
     [Assn.list oG (offsets G.n (outAdj G)),
      Assn.list bG (targets G.n (outAdj G)),
      Assn.list wtG (wTargetsNat G),
      Assn.list edgeU (curE.map (·.1) ++ List.replicate (mCap - curE.length) 0),
      Assn.list edgeV (curE.map (·.2.1) ++ List.replicate (mCap - curE.length) 0),
      Assn.list edgeW (curE.map (·.2.2) ++ List.replicate (mCap - curE.length) 0),
      Assn.list state [curN, curE.length, tankPtr],
      Assn.list tmpMark (midMarkArr G.n n0 midVerts midVerts.length)]⟩) with ⟨wVert, tag, v', wt, tmp⟩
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
    have hw_lt : (outEdges G v)[k].1 < G.n := by
      have hmem := List.getElem_mem hk_lt
      unfold outEdges at hmem
      simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at hmem
      obtain ⟨ed, ⟨hed, _⟩, heq⟩ := hmem
      have hfst : ed.2.1 = (outEdges G v)[k].1 := congrArg Prod.fst heq
      rw [← hfst]; exact (hv.1 ed hed).2
    have hstep_mv := midVertEdges_succ (G := G) (n0 := n0) (midVerts := midVerts) (v := v) (u' := u') hk_lt
    sep_step
    have hw_eq : wVert_1 = (outEdges G v)[k].1 := by rw [hwVert_1, htgt]
    sep_step
    have htag_eq : tag_1 =
        if (outEdges G v)[k].1 ∈ midVerts then n0 + midVerts.idxOf (outEdges G v)[k].1 + 1 else 0 := by
      rw [htag_1, ← List.getD_eq_getElem _ 0 (by omega), hw_eq]
      by_cases hmem : (outEdges G v)[k].1 ∈ midVerts
      · simp only [hmem, ↓reduceIte]
        obtain ⟨j, hj, hgj⟩ := List.getElem_of_mem hmem
        have hidx : midVerts.idxOf (outEdges G v)[k].1 = j := by
          rw [← hgj]; exact List.Nodup.idxOf_getElem hnd j hj
        rw [hidx, ← hgj]
        exact midMarkArr_getD_mem hnd hlt hj
      · simp only [hmem, ↓reduceIte]
        exact midMarkArr_getD_notMem hw_lt hmem
    sep_step
    · -- `tag != 0`
      have hin_m : (outEdges G v)[k].1 ∈ midVerts := by
        rw [htag_eq] at hcond; split_ifs at hcond with h
        · exact h
        · exact absurd rfl hcond
      have htag_val : tag_1 = n0 + midVerts.idxOf (outEdges G v)[k].1 + 1 := by
        rw [htag_eq]; simp [hin_m]
      have hidx_lt : midVerts.idxOf (outEdges G v)[k].1 < midVerts.length :=
        List.idxOf_lt_length_of_mem hin_m
      simp only [hin_m, ↓reduceIte] at hstep_mv
      have hcur_lt_mCap : (edges ++ midVertEdges G n0 midVerts v u' k).length < mCap := by
        have hmono := midVertEdges_length_mono G n0 midVerts v u' (by omega : k + 1 ≤ G.outDeg v) le_rfl
        have hlen_s : (midVertEdges G n0 midVerts v u' (k + 1)).length =
            (midVertEdges G n0 midVerts v u' k).length + 1 := by rw [hstep_mv]; simp
        simp only [List.length_append]; omega
      sep_step; sep_step
      have hv'_val : tag_1 - 1 = n0 + midVerts.idxOf (outEdges G v)[k].1 := by omega
      sep_step from (mCap, curN, edges ++ midVertEdges G n0 midVerts v u' k, tankPtr,
        u', n0 + midVerts.idxOf (outEdges G v)[k].1, (outEdges G v)[k].2.toNat)
      · rw [hk_succ, hstep_mv, List.append_assoc]
      · rw [hk_succ, hstep_mv, List.append_assoc]
      · rw [hk_succ, hstep_mv, List.append_assoc]
      · rw [hk_succ, hstep_mv, List.append_assoc]
    · -- `tag == 0`
      have hnot_m : (outEdges G v)[k].1 ∉ midVerts := by
        rw [htag_eq] at hcond; split_ifs at hcond with h
        exact h
      simp only [hnot_m, ↓reduceIte] at hstep_mv
      sep_run
      · rw [hk_succ, hstep_mv]
      · rw [hk_succ, hstep_mv]
      · rw [hk_succ, hstep_mv]
      · rw [hk_succ, hstep_mv]
  · sep_apply (wadjNat_eq oG bG wtG G).symm
    sep_run
    · rw [hdeg_eq]
    · rw [hdeg_eq]
    · rw [hdeg_eq]
    · rw [hdeg_eq]
  · simp [midVertEdges_zero]
  · simp [midVertEdges_zero]
  · simp [midVertEdges_zero]
  · simp [midVertEdges_zero]
  · rw [hdeg_eq]
    have hmul : (Ke + 60) * G.outDeg v + G.outDeg v * 9 ≤ (Ke + 70) * G.outDeg v := by
      have h1 : G.outDeg v * 9 = 9 * G.outDeg v := Nat.mul_comm _ _
      rw [h1, ← Nat.add_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    omega

/-- Emit all intra-layer edges of `H^mid` by calling `midAddEdgesVert` for every `v ∈ midBuf`. -/
wram_def midAddEdges (vertEdgeP : ℕ)
    (oG, bG, wtG, edgeU, edgeV, edgeW, state, tmpMark, midBuf, midLen) {
  for k in 0 .. midLen {
    v := mem[midBuf + k]
    u' := mem[tmpMark + v] - 1
    tmp := vertEdgeP(oG, bG, wtG, edgeU, edgeV, edgeW, state, tmpMark, v, u')
  }
  return 0
}

/-- All intra-layer edges emitted by `midAddEdges` for the first `k` vertices of `midVerts`. -/
def midAllEdges (G : Graph) (n0 : ℕ) (midVerts : List ℕ) (k : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range k).flatMap fun j =>
    midVertEdges G n0 midVerts (midVerts.getD j 0) (n0 + j) (G.outDeg (midVerts.getD j 0))

/-- Sum of `G.outDeg` over `midVerts.take k`. -/
def midDegPrefix (G : Graph) (midVerts : List ℕ) (k : ℕ) : ℕ :=
  ((midVerts.take k).map G.outDeg).sum

private theorem midAllEdges_zero (G : Graph) (n0 : ℕ) (midVerts : List ℕ) :
    midAllEdges G n0 midVerts 0 = [] := by
  simp [midAllEdges]

private theorem midAllEdges_succ (G : Graph) (n0 : ℕ) (midVerts : List ℕ) (k : ℕ) :
    midAllEdges G n0 midVerts (k + 1) =
      midAllEdges G n0 midVerts k ++
        midVertEdges G n0 midVerts (midVerts.getD k 0) (n0 + k) (G.outDeg (midVerts.getD k 0)) := by
  unfold midAllEdges; rw [List.range_succ, List.flatMap_append]; simp

private theorem midDegPrefix_succ {G : Graph} {midVerts : List ℕ} {k : ℕ} (hk : k < midVerts.length) :
    midDegPrefix G midVerts (k + 1) = midDegPrefix G midVerts k + G.outDeg midVerts[k] := by
  unfold midDegPrefix
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.map_append,
    List.sum_append]
  simp

private theorem midDegPrefix_mono (G : Graph) (midVerts : List ℕ) {k₁ k₂ : ℕ}
    (h : k₁ ≤ k₂) (h2 : k₂ ≤ midVerts.length) :
    midDegPrefix G midVerts k₁ ≤ midDegPrefix G midVerts k₂ := by
  induction k₂ with
  | zero =>
    have h0 : k₁ = 0 := by omega
    subst h0; exact le_rfl
  | succ k ih =>
    by_cases heq : k₁ = k + 1
    · subst heq; exact le_rfl
    · exact le_trans (ih (by omega) (by omega))
        (by rw [midDegPrefix_succ (by omega)]; exact Nat.le_add_right _ _)

private theorem midAllEdges_length_le (G : Graph) (n0 : ℕ) (midVerts : List ℕ) {k : ℕ}
    (hk : k ≤ midVerts.length) :
    (midAllEdges G n0 midVerts k).length ≤ midDegPrefix G midVerts k := by
  induction k with
  | zero => simp [midAllEdges_zero, midDegPrefix]
  | succ k ih =>
    rw [midAllEdges_succ, List.length_append, midDegPrefix_succ (by omega),
      List.getD_eq_getElem _ _ (by omega)]
    exact Nat.add_le_add (ih (by omega)) (midVertEdges_length_le ..)

private theorem midAllEdges_length_mono (G : Graph) (n0 : ℕ) (midVerts : List ℕ)
    {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    (midAllEdges G n0 midVerts k₁).length ≤ (midAllEdges G n0 midVerts k₂).length := by
  induction k₂ with
  | zero =>
    have h0 : k₁ = 0 := by omega
    subst h0; exact le_rfl
  | succ k ih =>
    by_cases heq : k₁ = k + 1
    · subst heq; exact le_rfl
    · exact le_trans (ih (by omega))
        (by rw [midAllEdges_succ, List.length_append]; exact Nat.le_add_right _ _)

def midAddEdgesSpec (w : ℕ) :
    Spec (Graph × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ × ℕ) × ℕ) where
  pre := fun (G, mCap, curN, n0, midVerts, edges, tankPtr) args =>
    ⨆ (oG : ℕ) (bG : ℕ) (wtG : ℕ) (edgeU : ℕ) (edgeV : ℕ) (edgeW : ℕ)
      (state : ℕ) (tmpMark : ℕ) (midBuf : ℕ),
      ⌜args = [oG, bG, wtG, edgeU, edgeV, edgeW, state, tmpMark, midBuf, midVerts.length] ∧
        G.IsValid ∧ midVerts.Nodup ∧ (∀ x ∈ midVerts, x < G.n) ∧
        edges.length + (midAllEdges G n0 midVerts midVerts.length).length ≤ mCap ∧
        n0 + midVerts.length < 2 ^ w ∧ mCap < 2 ^ w ∧ 1 < 2 ^ w⌝ *
        wadjNat oG bG wtG G *
        Assn.list edgeU (edges.map (·.1) ++ List.replicate (mCap - edges.length) 0) *
        Assn.list edgeV (edges.map (·.2.1) ++ List.replicate (mCap - edges.length) 0) *
        Assn.list edgeW (edges.map (·.2.2) ++ List.replicate (mCap - edges.length) 0) *
        Assn.list state [curN, edges.length, tankPtr] *
        Assn.list tmpMark (midMarkArr G.n n0 midVerts midVerts.length) *
        Assn.list midBuf midVerts
  post := fun (G, mCap, curN, n0, midVerts, edges, tankPtr) args r =>
    ⨆ (oG : ℕ) (bG : ℕ) (wtG : ℕ) (edgeU : ℕ) (edgeV : ℕ) (edgeW : ℕ)
      (state : ℕ) (tmpMark : ℕ) (midBuf : ℕ),
      let edges' := edges ++ midAllEdges G n0 midVerts midVerts.length
      ⌜args = [oG, bG, wtG, edgeU, edgeV, edgeW, state, tmpMark, midBuf, midVerts.length] ∧
        r = 0⌝ *
        wadjNat oG bG wtG G *
        Assn.list edgeU (edges'.map (·.1) ++ List.replicate (mCap - edges'.length) 0) *
        Assn.list edgeV (edges'.map (·.2.1) ++ List.replicate (mCap - edges'.length) 0) *
        Assn.list edgeW (edges'.map (·.2.2) ++ List.replicate (mCap - edges'.length) 0) *
        Assn.list state [curN, edges'.length, tankPtr] *
        Assn.list tmpMark (midMarkArr G.n n0 midVerts midVerts.length) *
        Assn.list midBuf midVerts

attribute [local irreducible] midMarkArr in
theorem midAddEdges_meets {w : ℕ} {p : Program} {f vertEdgeP Kve : ℕ}
    (hp : p.procs[f]? = some (midAddEdges vertEdgeP))
    (hve : Meets w p vertEdgeP ((midAddEdgesVertSpec w).withCost fun x _ =>
      Kve * (x.1.outDeg x.2.2.2.2.2.2.2.1 + 1))) :
    Meets w p f ((midAddEdgesSpec w).withCost fun x _ =>
      let G := x.1
      let midVerts := x.2.2.2.2.1
      (Kve + 50) * (midVerts.length + midDegPrefix G midVerts midVerts.length) + 30) := by
  sep_enter ⟨G, mCap, curN, n0, midVerts, edges, tankPtr⟩
    with hv hnd hlt hmcap_le hn0_lt hmcap hw1
  set totDeg := midDegPrefix G midVerts midVerts.length
  have hlenM : (midMarkArr G.n n0 midVerts midVerts.length).length = G.n := length_midMarkArr ..
  sep_for (fun k (s : ℕ × ℕ × ℕ) =>
    let curE := edges ++ midAllEdges G n0 midVerts k
    let remWork := (midVerts.length - k) + (totDeg - midDegPrefix G midVerts k)
    ⟨[oG, bG, wtG, edgeU, edgeV, edgeW, state, tmpMark, midBuf, midVerts.length,
      k, s.1, s.2.1, s.2.2],
     k ≤ midVerts.length,
     (((Kve + 40) * remWork + 10 : ℕ) : ℤ),
     [wadjNat oG bG wtG G,
      Assn.list edgeU (curE.map (·.1) ++ List.replicate (mCap - curE.length) 0),
      Assn.list edgeV (curE.map (·.2.1) ++ List.replicate (mCap - curE.length) 0),
      Assn.list edgeW (curE.map (·.2.2) ++ List.replicate (mCap - curE.length) 0),
      Assn.list state [curN, curE.length, tankPtr],
      Assn.list tmpMark (midMarkArr G.n n0 midVerts midVerts.length),
      Assn.list midBuf midVerts]⟩) with ⟨v, u', tmp⟩
  · have hvk : midVerts[k] < G.n := hlt midVerts[k] (List.getElem_mem hhi)
    have hstep_me := midAllEdges_succ G n0 midVerts k
    rw [List.getD_eq_getElem _ _ hhi] at hstep_me
    have hstep_deg := midDegPrefix_succ (G := G) hhi
    have hdeg_le := midDegPrefix_mono G midVerts (by omega : k + 1 ≤ midVerts.length) le_rfl
    have hcur_add_le : (edges ++ midAllEdges G n0 midVerts k).length +
        (midVertEdges G n0 midVerts midVerts[k] (n0 + k) (G.outDeg midVerts[k])).length ≤ mCap := by
      have h1 := midAllEdges_length_mono G n0 midVerts (by omega : k + 1 ≤ midVerts.length)
      have hlen_s : (midAllEdges G n0 midVerts (k + 1)).length =
          (midAllEdges G n0 midVerts k).length +
          (midVertEdges G n0 midVerts midVerts[k] (n0 + k) (G.outDeg midVerts[k])).length := by
        rw [hstep_me, List.length_append]
      simp only [List.length_append]; omega
    have hmark_k : (midMarkArr G.n n0 midVerts midVerts.length)[midVerts[k]]'(by omega) = n0 + k + 1 := by
      rw [← List.getD_eq_getElem _ 0 (by omega)]
      exact midMarkArr_getD_mem hnd hlt hhi
    sep_step; sep_step
    have hu'_eq : u'_1 = n0 + k := by rw [hu'_1, hmark_k]; omega
    sep_step from (G, mCap, curN, n0, midVerts, edges ++ midAllEdges G n0 midVerts k, tankPtr,
      midVerts[k], n0 + k)
    · have hrem_eq : ((midVerts.length - k) + (totDeg - midDegPrefix G midVerts k)) =
          ((midVerts.length - (k + 1)) + (totDeg - midDegPrefix G midVerts (k + 1))) +
          (G.outDeg midVerts[k] + 1) := by omega
      rw [hrem_eq, Nat.mul_add]
      set stepW := G.outDeg midVerts[k] + 1
      have hpos : 1 ≤ stepW := Nat.succ_pos _
      have hmul : Kve * stepW + 35 ≤ (Kve + 40) * stepW := by
        have h1 : Kve * stepW + 40 * stepW = (Kve + 40) * stepW := (Nat.add_mul ..).symm
        omega
      omega
  · sep_run
  · simp [midAllEdges_zero]
  · simp [midAllEdges_zero]
  · simp [midAllEdges_zero]
  · simp [midAllEdges_zero]
  · simp only [Nat.sub_zero, midDegPrefix, List.take_zero, List.map_nil, List.sum_nil]
    have hmul : (Kve + 40) * (midVerts.length + totDeg) + midVerts.length * 9 ≤
        (Kve + 50) * (midVerts.length + totDeg) := by
      have h1 : midVerts.length * 9 ≤ 10 * (midVerts.length + totDeg) := by omega
      have h2 : (Kve + 40) * (midVerts.length + totDeg) + 10 * (midVerts.length + totDeg) =
          (Kve + 50) * (midVerts.length + totDeg) := (Nat.add_mul ..).symm
      omega
    omega

/-! ## `midSetReps` (`O(|M| + 1)`) -/

/-- Set `repArr[v] := tmpMark[v] - 1` for every `v ∈ mBuf[0 .. mLen - 1]`. -/
wram_def midSetReps (repArr, tmpMark, mBuf, mLen) {
  for k in 0 .. mLen {
    v := mem[mBuf + k]
    mem[repArr + v] := mem[tmpMark + v] - 1
  }
  return 0
}

/-- Representative array after writing `H^mid`'s representatives for `mVerts.take k`. -/
def midRepsArr (reps0 : List ℕ) (n0 : ℕ) (midVerts mVerts : List ℕ) (k : ℕ) : List ℕ :=
  (List.range reps0.length).map fun v =>
    if v ∈ mVerts.take k then n0 + midVerts.idxOf v else reps0.getD v 0

@[simp, sep_len] theorem length_midRepsArr (reps0 : List ℕ) (n0 : ℕ) (midVerts mVerts : List ℕ) (k : ℕ) :
    (midRepsArr reps0 n0 midVerts mVerts k).length = reps0.length := by
  simp [midRepsArr]

private theorem midRepsArr_zero (reps0 : List ℕ) (n0 : ℕ) (midVerts mVerts : List ℕ) :
    midRepsArr reps0 n0 midVerts mVerts 0 = reps0 := by
  refine List.ext_getElem (by simp) fun j _ h2 => ?_
  simp only [midRepsArr, List.take_zero, List.not_mem_nil, ↓reduceIte,
    List.getElem_map, List.getElem_range]
  exact List.getD_eq_getElem reps0 0 h2

private theorem midRepsArr_set {reps0 : List ℕ} {n0 : ℕ} {midVerts mVerts : List ℕ}
    {k : ℕ} (hk : k < mVerts.length) :
    (midRepsArr reps0 n0 midVerts mVerts k).set mVerts[k] (n0 + midVerts.idxOf mVerts[k]) =
      midRepsArr reps0 n0 midVerts mVerts (k + 1) := by
  refine List.ext_getElem (by simp) fun j hj _ => ?_
  simp only [List.length_set, length_midRepsArr] at hj
  simp only [List.getElem_set, midRepsArr, List.getElem_map, List.getElem_range,
    List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.mem_append,
    List.mem_singleton]
  by_cases hje : mVerts[k] = j
  · subst hje; simp
  · have hjne : j ≠ mVerts[k] := Ne.symm hje
    simp [hje, hjne]

def midSetRepsSpec (w : ℕ) : Spec (ℕ × ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (n, n0, reps0, midVerts, mVerts) args =>
    ⨆ (repArr : ℕ) (tmpMark : ℕ) (mBuf : ℕ),
      ⌜args = [repArr, tmpMark, mBuf, mVerts.length] ∧
        reps0.length = n ∧ midVerts.Nodup ∧ (∀ v ∈ midVerts, v < n) ∧
        (∀ v ∈ mVerts, v ∈ midVerts) ∧ 1 < 2 ^ w⌝ *
        Assn.list repArr reps0 *
        Assn.list tmpMark (midMarkArr n n0 midVerts midVerts.length) *
        Assn.list mBuf mVerts
  post := fun (n, n0, reps0, midVerts, mVerts) args r =>
    ⨆ (repArr : ℕ) (tmpMark : ℕ) (mBuf : ℕ),
      ⌜args = [repArr, tmpMark, mBuf, mVerts.length] ∧ r = 0⌝ *
        Assn.list repArr (midRepsArr reps0 n0 midVerts mVerts mVerts.length) *
        Assn.list tmpMark (midMarkArr n n0 midVerts midVerts.length) *
        Assn.list mBuf mVerts

attribute [local irreducible] midMarkArr in
theorem midSetReps_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some midSetReps) :
    Meets w p f ((midSetRepsSpec w).withCost fun x _ => 40 * x.2.2.2.2.length + 20) := by
  sep_enter ⟨n, n0, reps0, midVerts, mVerts⟩ with hrl hnd hlt hsub hw1
  have hlenM : (midMarkArr n n0 midVerts midVerts.length).length = n := length_midMarkArr ..
  sep_apply (congrArg (Assn.list repArr) (midRepsArr_zero reps0 n0 midVerts mVerts).symm)
  sep_for (fun k (v : ℕ) =>
    ⟨[repArr, tmpMark, mBuf, mVerts.length, k, v],
     k ≤ mVerts.length, 30 * (mVerts.length - k) + 5,
     [Assn.list repArr (midRepsArr reps0 n0 midVerts mVerts k),
      Assn.list tmpMark (midMarkArr n n0 midVerts midVerts.length),
      Assn.list mBuf mVerts]⟩) with v
  · have hmem : mVerts[k] ∈ midVerts := hsub _ (List.getElem_mem hhi)
    have hvk : mVerts[k] < n := hlt _ hmem
    have hmark_k : (midMarkArr n n0 midVerts midVerts.length)[mVerts[k]]'(by omega) =
        n0 + midVerts.idxOf mVerts[k] + 1 := by
      obtain ⟨j, hj, hgj⟩ := List.getElem_of_mem hmem
      have hidx : midVerts.idxOf mVerts[k] = j := by
        rw [← hgj]; exact List.Nodup.idxOf_getElem hnd j hj
      rw [hidx, ← List.getD_eq_getElem _ 0 (by omega), ← hgj]
      exact midMarkArr_getD_mem hnd hlt hj
    sep_run
    rw [hmark_k, Nat.add_sub_cancel]
    exact midRepsArr_set hhi
  · sep_run

/-! ## `arenaBuildMid`: compose the 4 steps -/

/-- Build `H^mid` directly in the shared output arena (`O(|Vmid| + outDegSum G Vmid + |M| + 1)`),
leaving `tmpMark` all zeros. -/
wram_def arenaBuildMid (allocP edgesP repsP clearP : ℕ)
    (oG, bG, wtG, piArr, nextArr, headArr, tailArr, repArr, edgeU, edgeV, edgeW, state,
     tmpMark, midBuf, midLen, mBuf, mLen) {
  tmp := allocP(piArr, nextArr, headArr, tailArr, state, tmpMark, midBuf, midLen)
  tmp := edgesP(oG, bG, wtG, edgeU, edgeV, edgeW, state, tmpMark, midBuf, midLen)
  tmp := repsP(repArr, tmpMark, mBuf, mLen)
  tmp := clearP(midBuf, midLen, tmpMark)
  return 0
}

def arenaBuildMidSpec (w : ℕ) :
    Spec (Graph × ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ ×
      (ℕ → List ℕ) × List (ℕ × ℕ × ℕ) × ℕ × List ℕ × List ℕ) where
  pre := fun (G, nCap, mCap, pis, nexts0, heads0, tails0, reps0, buckets0, edges, tankPtr,
      midVerts, mVerts) args =>
    ⨆ (oG : ℕ) (bG : ℕ) (wtG : ℕ) (piArr : ℕ) (nextArr : ℕ) (headArr : ℕ) (tailArr : ℕ)
      (repArr : ℕ) (edgeU : ℕ) (edgeV : ℕ) (edgeW : ℕ) (state : ℕ)
      (tmpMark : ℕ) (midBuf : ℕ) (mBuf : ℕ),
      ⌜args = [oG, bG, wtG, piArr, nextArr, headArr, tailArr, repArr, edgeU, edgeV, edgeW,
          state, tmpMark, midBuf, midVerts.length, mBuf, mVerts.length] ∧
        G.IsValid ∧ midVerts.Nodup ∧ (∀ v ∈ midVerts, v < G.n) ∧
        (∀ v ∈ mVerts, v ∈ midVerts) ∧
        pis.length + midVerts.length ≤ nCap ∧ nexts0.length = nCap ∧ reps0.length = G.n ∧
        edges.length + (midAllEdges G pis.length midVerts midVerts.length).length ≤ mCap ∧
        ValidBuckets G.n nexts0 heads0 tails0 buckets0 ∧
        (∀ u < G.n, ∀ z ∈ buckets0 u, z < pis.length) ∧
        nCap < 2 ^ w ∧ mCap < 2 ^ w ∧ 1 < 2 ^ w⌝ *
        wadjNat oG bG wtG G *
        Assn.list piArr (pis ++ List.replicate (nCap - pis.length) 0) *
        Assn.list nextArr nexts0 *
        Assn.list headArr heads0 *
        Assn.list tailArr tails0 *
        Assn.list repArr reps0 *
        Assn.list edgeU (edges.map (·.1) ++ List.replicate (mCap - edges.length) 0) *
        Assn.list edgeV (edges.map (·.2.1) ++ List.replicate (mCap - edges.length) 0) *
        Assn.list edgeW (edges.map (·.2.2) ++ List.replicate (mCap - edges.length) 0) *
        Assn.list state [pis.length, edges.length, tankPtr] *
        Assn.list tmpMark (List.replicate G.n 0) *
        Assn.list midBuf midVerts *
        Assn.list mBuf mVerts
  post := fun (G, nCap, mCap, pis, nexts0, _heads0, _tails0, reps0, buckets0, edges, tankPtr,
      midVerts, mVerts) args r =>
    ⨆ (oG : ℕ) (bG : ℕ) (wtG : ℕ) (piArr : ℕ) (nextArr : ℕ) (headArr : ℕ) (tailArr : ℕ)
      (repArr : ℕ) (edgeU : ℕ) (edgeV : ℕ) (edgeW : ℕ) (state : ℕ)
      (tmpMark : ℕ) (midBuf : ℕ) (mBuf : ℕ) (res : MidAllocRes),
      let pis' := pis ++ midVerts
      let buckets' := midBuckets pis.length midVerts buckets0 midVerts.length
      let edges' := edges ++ midAllEdges G pis.length midVerts midVerts.length
      let reps' := midRepsArr reps0 pis.length midVerts mVerts mVerts.length
      ⌜args = [oG, bG, wtG, piArr, nextArr, headArr, tailArr, repArr, edgeU, edgeV, edgeW,
          state, tmpMark, midBuf, midVerts.length, mBuf, mVerts.length] ∧ r = 0 ∧
        res.nexts.length = nCap ∧
        ValidBuckets G.n res.nexts res.heads res.tails buckets' ∧
        (∀ u < G.n, ∀ z ∈ buckets' u, z < pis'.length) ∧
        (∀ z < pis.length, (∀ v ∈ midVerts, z ∉ buckets0 v) → res.nexts.getD z 0 = nexts0.getD z 0)⌝ *
        wadjNat oG bG wtG G *
        Assn.list piArr (pis' ++ List.replicate (nCap - pis'.length) 0) *
        Assn.list nextArr res.nexts *
        Assn.list headArr res.heads *
        Assn.list tailArr res.tails *
        Assn.list repArr reps' *
        Assn.list edgeU (edges'.map (·.1) ++ List.replicate (mCap - edges'.length) 0) *
        Assn.list edgeV (edges'.map (·.2.1) ++ List.replicate (mCap - edges'.length) 0) *
        Assn.list edgeW (edges'.map (·.2.2) ++ List.replicate (mCap - edges'.length) 0) *
        Assn.list state [pis'.length, edges'.length, tankPtr] *
        Assn.list tmpMark (List.replicate G.n 0) *
        Assn.list midBuf midVerts *
        Assn.list mBuf mVerts

theorem arenaBuildMid_meets {w : ℕ} {p : Program} {f allocP edgesP repsP clearP Ka Ke Kr Kc : ℕ}
    (hp : p.procs[f]? = some (arenaBuildMid allocP edgesP repsP clearP))
    (halloc : Meets w p allocP ((midAllocVertsSpec w).withCost fun x _ =>
      Ka * (x.2.2.2.2.2.2.2.2.2.length + 1)))
    (hedges : Meets w p edgesP ((midAddEdgesSpec w).withCost fun x _ =>
      Ke * (x.2.2.2.2.1.length + midDegPrefix x.1 x.2.2.2.2.1 x.2.2.2.2.1.length + 1)))
    (hreps : Meets w p repsP ((midSetRepsSpec w).withCost fun x _ =>
      Kr * (x.2.2.2.2.length + 1)))
    (hclear : Meets w p clearP ((clearVertsSpec w).withCost fun x _ =>
      Kc * (x.1.length + 1))) :
    Meets w p f ((arenaBuildMidSpec w).withCost fun x _ =>
      let G := x.1
      let midVerts := x.2.2.2.2.2.2.2.2.2.2.2.1
      let mVerts := x.2.2.2.2.2.2.2.2.2.2.2.2
      (Ka + Ke + Kr + Kc + 10) *
        (midVerts.length + midDegPrefix G midVerts midVerts.length + mVerts.length + 1) + 100) := by
  sep_enter ⟨G, nCap, mCap, pis, nexts0, heads0, tails0, reps0, buckets0, edges, tankPtr,
    midVerts, mVerts⟩ with hv hnd hlt hsub hncap_le hnl hrl hmcap_le hvb0 hlt0 hncap hmcap hw1
  sep_step from (G.n, nCap, pis, nexts0, heads0, tails0, buckets0, edges.length, tankPtr, midVerts)
  sep_step from (G, mCap, (pis ++ midVerts).length, pis.length, midVerts, edges, tankPtr)
  sep_step from (G.n, pis.length, reps0, midVerts, mVerts)
  have hz_out : ∀ v < (midMarkArr G.n pis.length midVerts midVerts.length).length,
      v ∉ midVerts → (midMarkArr G.n pis.length midVerts midVerts.length).getD v 0 = 0 := by
    intro v hv_len hnot
    rw [length_midMarkArr] at hv_len
    exact midMarkArr_getD_notMem hv_len hnot
  sep_step from (midVerts, midMarkArr G.n pis.length midVerts midVerts.length)
  sep_step

/-! ## Module -/

def arenaMidMod : Module String := ⟨[
  ("midAllocVerts", fun idx => midAllocVerts (idx "arenaAddVert")),
  ("midAddEdgesVert", fun idx => midAddEdgesVert (idx "arenaAddEdge")),
  ("midAddEdges", fun idx => midAddEdges (idx "midAddEdgesVert")),
  ("midSetReps", fun _ => midSetReps),
  ("arenaBuildMid", fun idx =>
    arenaBuildMid (idx "midAllocVerts") (idx "midAddEdges") (idx "midSetReps") (idx "clearVerts"))
]⟩

theorem arenaMidMod_noRand : arenaMidMod.NoRand := by
  unfold arenaMidMod
  wram_no_rand

theorem arenaMidMod_meetsO {w : ℕ} {p : Program} {idx : String → ℕ}
    (hp : arenaMidMod.Placed p idx) (ha : arenaMod.Placed p idx) (hso : setOpsMod.Placed p idx) :
    MeetsO w p (idx "arenaBuildMid") (arenaBuildMidSpec w) fun x _ =>
      let G := x.1
      let midVerts := x.2.2.2.2.2.2.2.2.2.2.2.1
      let mVerts := x.2.2.2.2.2.2.2.2.2.2.2.2
      midVerts.length + midDegPrefix G midVerts midVerts.length + mVerts.length + 1 := by
  have hv := ha.get (n := "arenaAddVert") (b := fun _ => arenaAddVert) (by simp [arenaMod])
  have he := ha.get (n := "arenaAddEdge") (b := fun _ => arenaAddEdge) (by simp [arenaMod])
  have hcl := hso.get (n := "clearVerts") (b := fun _ => clearVerts) (by simp [setOpsMod])
  have halloc := hp.get (n := "midAllocVerts")
    (b := fun idx => midAllocVerts (idx "arenaAddVert")) (by simp [arenaMidMod])
  have hve := hp.get (n := "midAddEdgesVert")
    (b := fun idx => midAddEdgesVert (idx "arenaAddEdge")) (by simp [arenaMidMod])
  have hed := hp.get (n := "midAddEdges")
    (b := fun idx => midAddEdges (idx "midAddEdgesVert")) (by simp [arenaMidMod])
  have hsr := hp.get (n := "midSetReps") (b := fun _ => midSetReps) (by simp [arenaMidMod])
  have hbm := hp.get (n := "arenaBuildMid")
    (b := fun idx =>
      arenaBuildMid (idx "midAllocVerts") (idx "midAddEdges") (idx "midSetReps") (idx "clearVerts"))
    (by simp [arenaMidMod])
  have hma : Meets w p (idx "midAllocVerts")
      ((midAllocVertsSpec w).withCost fun x _ => 160 * (x.2.2.2.2.2.2.2.2.2.length + 1)) :=
    Meets.withCost_mono (midAllocVerts_meets halloc (arenaAddVert_meets hv)) fun _ _ => by
      dsimp; wr_omega
  have hmve : Meets w p (idx "midAddEdgesVert")
      ((midAddEdgesVertSpec w).withCost fun x _ =>
        140 * (x.1.outDeg x.2.2.2.2.2.2.2.1 + 1)) :=
    Meets.withCost_mono (midAddEdgesVert_meets hve (arenaAddEdge_meets he)) fun _ _ => by
      dsimp; wr_omega
  have hmed : Meets w p (idx "midAddEdges")
      ((midAddEdgesSpec w).withCost fun x _ =>
        190 * (x.2.2.2.2.1.length + midDegPrefix x.1 x.2.2.2.2.1 x.2.2.2.2.1.length + 1)) :=
    Meets.withCost_mono (midAddEdges_meets hed hmve) fun _ _ => by dsimp; wr_omega
  have hmsr : Meets w p (idx "midSetReps")
      ((midSetRepsSpec w).withCost fun x _ => 40 * (x.2.2.2.2.length + 1)) :=
    Meets.withCost_mono (midSetReps_meets hsr) fun _ _ => by wr_omega
  have hmcl : Meets w p (idx "clearVerts")
      ((clearVertsSpec w).withCost fun x _ => 25 * (x.1.length + 1)) :=
    Meets.withCost_mono (clearVerts_meets hcl) fun _ _ => by wr_omega
  exact MeetsO.of_meets (arenaBuildMid_meets hbm hma hmed hmsr hmcl) (by wram_dominated)

end NegSSSP.PathCover
