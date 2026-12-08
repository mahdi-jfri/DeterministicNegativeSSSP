module

public import WordRAM.Sep.Tactic
public import WordRAM.Sep.CostSpec
public import WordRAM.Syntax
public import WordRAM.Module
public import NegSSSP.PathCover.Prog.RecSpec

/-!
# Shared helpers for the four `PathCover` recursion cases

This file provides the five reusable 3-to-5-call building blocks shared across `Case1Fwd`,
`Case1Bwd`, `Case2Fwd`, and `Case2Bwd`:

* `pcAddInterMarked` (3 calls): marks a forbidden set in `tmpMark`, runs `addInterRange` on
  `[nLo, nHi)`, and clears `tmpMark` back to all zeros.
* `pcAddInterMarked2` (5 calls): marks an allow set in `tmpMark` and a forbidden set in `tmpMark2`,
  runs `addInterRange` on `[nLo, nHi)`, and clears both scratch arrays back to all zeros.
* `pcRunSmallChild` (3 calls): builds a fresh `sparseSet` for `S` in `framePtr`, runs `recP` on `S`
  with `framePtr + 3 * n`, and clears `framePtr` back to all zeros.
* `pcRunLargeChild` (3 calls): deletes `prevs` from `sparseSet ssBase n A` in place, runs `recP` on
  `A \ prevs`, and restores `prevs` into `ssBase`.
* `pcReadOutSide` / `pcReadInSide` (4 calls each): reads a finished ball + inner ball from `st1`
  (resp. `st2`) into tank-carved buffers, cleans up `(st1, st2, md)` back to `pcScratch`, computes
  `G.degSum prev`, and returns a 5-word record `[bufBall, ballLen, bufPrev, prevLen, degPrev]`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std NegSSSP.Graph NegSSSP.Wram NegSSSP.Dijkstra

namespace NegSSSP.PathCover

/-! ## `pcAddInterMarked` and `pcAddInterMarked2` -/

/-- Mark `forbBuf[0 .. forbLen - 1]` in `tmpMark`, run `addInterRange` over `[nLo, nHi)` with
`allow = markAllow`, `forbid = tmpMark`, and clear `tmpMark` back to zeros. -/
wram_def pcAddInterMarked (markP rangeP clearP : ℕ)
    (oG, bG, wtG, piArr, repArr, edgeU, edgeV, edgeW, state, markAllow, tmpMark,
     forbBuf, forbLen, nLo, nHi) {
  x := markP(forbBuf, forbLen, tmpMark, 1)
  x := rangeP(oG, bG, wtG, piArr, repArr, edgeU, edgeV, edgeW, state, markAllow, tmpMark, nLo, nHi)
  x := clearP(forbBuf, forbLen, tmpMark)
  return 0
}

def pcAddInterMarkedSpec (w : ℕ) :
    Spec (Graph × ℕ × ℕ × List ℕ × List ℕ × Finset ℕ × List ℕ × List ℕ ×
      List (ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ) where
  pre := fun (G, nCap, mCap, pis, reps, allow, mAllow, forbs, edges, tankPtr, nLo, nHi) args =>
    ⨆ (oG : ℕ) (bG : ℕ) (wtG : ℕ) (piArr : ℕ) (repArr : ℕ)
      (edgeU : ℕ) (edgeV : ℕ) (edgeW : ℕ) (state : ℕ)
      (markAllow : ℕ) (tmpMark : ℕ) (forbBuf : ℕ),
      let newE := interRangeEdges G pis reps allow forbs.toFinset nLo (nHi - nLo)
      ⌜args = [oG, bG, wtG, piArr, repArr, edgeU, edgeV, edgeW, state, markAllow, tmpMark,
          forbBuf, forbs.length, nLo, nHi] ∧
        G.IsValid ∧ pis.length ≤ nCap ∧ reps.length = G.n ∧
        ValidMarks G.n allow mAllow ∧
        (∀ v ∈ forbs, v < G.n) ∧
        nLo ≤ nHi ∧ nHi ≤ pis.length ∧
        (∀ u', nLo ≤ u' → u' < nHi → pis.getD u' 0 < G.n) ∧
        edges.length + newE.length ≤ mCap ∧ nCap < 2 ^ w ∧ mCap < 2 ^ w ∧ 1 < 2 ^ w⌝ *
        wadjNat oG bG wtG G *
        Assn.list piArr (pis ++ List.replicate (nCap - pis.length) 0) *
        Assn.list repArr reps *
        Assn.list edgeU (edges.map (·.1) ++ List.replicate (mCap - edges.length) 0) *
        Assn.list edgeV (edges.map (·.2.1) ++ List.replicate (mCap - edges.length) 0) *
        Assn.list edgeW (edges.map (·.2.2) ++ List.replicate (mCap - edges.length) 0) *
        Assn.list state [pis.length, edges.length, tankPtr] *
        Assn.list markAllow mAllow *
        Assn.list tmpMark (List.replicate G.n 0) *
        Assn.list forbBuf forbs
  post := fun (G, nCap, mCap, pis, reps, allow, mAllow, forbs, edges, tankPtr, nLo, nHi) args r =>
    ⨆ (oG : ℕ) (bG : ℕ) (wtG : ℕ) (piArr : ℕ) (repArr : ℕ)
      (edgeU : ℕ) (edgeV : ℕ) (edgeW : ℕ) (state : ℕ)
      (markAllow : ℕ) (tmpMark : ℕ) (forbBuf : ℕ),
      let edges' := edges ++ interRangeEdges G pis reps allow forbs.toFinset nLo (nHi - nLo)
      ⌜args = [oG, bG, wtG, piArr, repArr, edgeU, edgeV, edgeW, state, markAllow, tmpMark,
          forbBuf, forbs.length, nLo, nHi] ∧ r = 0⌝ *
        wadjNat oG bG wtG G *
        Assn.list piArr (pis ++ List.replicate (nCap - pis.length) 0) *
        Assn.list repArr reps *
        Assn.list edgeU (edges'.map (·.1) ++ List.replicate (mCap - edges'.length) 0) *
        Assn.list edgeV (edges'.map (·.2.1) ++ List.replicate (mCap - edges'.length) 0) *
        Assn.list edgeW (edges'.map (·.2.2) ++ List.replicate (mCap - edges'.length) 0) *
        Assn.list state [pis.length, edges'.length, tankPtr] *
        Assn.list markAllow mAllow *
        Assn.list tmpMark (List.replicate G.n 0) *
        Assn.list forbBuf forbs

theorem pcAddInterMarked_meets {w : ℕ} {p : Program} {f markP rangeP clearP Km Kr Kc : ℕ}
    (hp : p.procs[f]? = some (pcAddInterMarked markP rangeP clearP))
    (hmark : Meets w p markP ((markVertsSpec w).withCost fun x _ => Km * (x.2.1.length + 1)))
    (hrange : Meets w p rangeP ((addInterRangeSpec w).withCost fun x _ =>
      let G := x.1
      let pis := x.2.2.2.1
      let nLo := x.2.2.2.2.2.2.2.2.2.2.2.1
      let nHi := x.2.2.2.2.2.2.2.2.2.2.2.2
      Kr * ((nHi - nLo) + rangeOutDegSum G pis nLo (nHi - nLo) + 1)))
    (hclear : Meets w p clearP ((clearVertsSpec w).withCost fun x _ => Kc * (x.1.length + 1))) :
    Meets w p f ((pcAddInterMarkedSpec w).withCost fun x _ =>
      let G := x.1
      let pis := x.2.2.2.1
      let forbs := x.2.2.2.2.2.2.2.1
      let nLo := x.2.2.2.2.2.2.2.2.2.2.1
      let nHi := x.2.2.2.2.2.2.2.2.2.2.2
      (Km + Kr + Kc + 10) * (forbs.length + (nHi - nLo) + rangeOutDegSum G pis nLo (nHi - nLo) + 1) + 40) := by
  sep_enter ⟨G, nCap, mCap, pis, reps, allow, mAllow, forbs, edges, tankPtr, nLo, nHi⟩
    with hv hncap_le hrl hmA hforb_lt hlo_le hhi_le hpis_lt hmcap_le hncap hmcap hw1
  sep_step from (G.n, forbs, 1)
  have hmF : ValidMarks G.n forbs.toFinset (markArr G.n forbs.toFinset 1) :=
    validMarks_markArr G.n forbs.toFinset
  sep_step from (G, nCap, mCap, pis, reps, mAllow, markArr G.n forbs.toFinset 1, allow,
    forbs.toFinset, edges, tankPtr, nLo, nHi)
  have hclr_z := markArr_zero_outside (n := G.n) (xs := forbs) (S := forbs.toFinset) rfl
  sep_step from (forbs, markArr G.n forbs.toFinset 1)
  sep_run
  have htot : Km * (forbs.length + 1) +
      Kr * ((nHi - nLo) + rangeOutDegSum G pis nLo (nHi - nLo) + 1) +
      Kc * (forbs.length + 1) + 40 ≤
      (Km + Kr + Kc + 10) *
        (forbs.length + (nHi - nLo) + rangeOutDegSum G pis nLo (nHi - nLo) + 1) + 40 := by
    set S := forbs.length + (nHi - nLo) + rangeOutDegSum G pis nLo (nHi - nLo) + 1
    have h1 : Km * (forbs.length + 1) ≤ Km * S := Nat.mul_le_mul_left _ (by omega)
    have h2 : Kr * ((nHi - nLo) + rangeOutDegSum G pis nLo (nHi - nLo) + 1) ≤ Kr * S :=
      Nat.mul_le_mul_left _ (by omega)
    have h3 : Kc * (forbs.length + 1) ≤ Kc * S := Nat.mul_le_mul_left _ (by omega)
    have hsum : (Km + Kr + Kc + 10) * S = Km * S + Kr * S + Kc * S + 10 * S := by
      simp only [Nat.add_mul]
    omega
  omega

/-- Mark `allowBuf` in `tmpMark`, mark `forbBuf` in `tmpMark2`, run `addInterRange` over
`[nLo, nHi)`, and clear both `tmpMark` and `tmpMark2` back to zeros. -/
wram_def pcAddInterMarked2 (markP rangeP clearP : ℕ)
    (oG, bG, wtG, piArr, repArr, edgeU, edgeV, edgeW, state, tmpMark, tmpMark2,
     allowBuf, allowLen, forbBuf, forbLen, nLo, nHi) {
  x := markP(allowBuf, allowLen, tmpMark, 1)
  x := markP(forbBuf, forbLen, tmpMark2, 1)
  x := rangeP(oG, bG, wtG, piArr, repArr, edgeU, edgeV, edgeW, state, tmpMark, tmpMark2, nLo, nHi)
  x := clearP(forbBuf, forbLen, tmpMark2)
  x := clearP(allowBuf, allowLen, tmpMark)
  return 0
}

def pcAddInterMarked2Spec (w : ℕ) :
    Spec (Graph × ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ ×
      List (ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ) where
  pre := fun (G, nCap, mCap, pis, reps, allows, forbs, edges, tankPtr, nLo, nHi) args =>
    ⨆ (oG : ℕ) (bG : ℕ) (wtG : ℕ) (piArr : ℕ) (repArr : ℕ)
      (edgeU : ℕ) (edgeV : ℕ) (edgeW : ℕ) (state : ℕ)
      (tmpMark : ℕ) (tmpMark2 : ℕ) (allowBuf : ℕ) (forbBuf : ℕ),
      let newE := interRangeEdges G pis reps allows.toFinset forbs.toFinset nLo (nHi - nLo)
      ⌜args = [oG, bG, wtG, piArr, repArr, edgeU, edgeV, edgeW, state, tmpMark, tmpMark2,
          allowBuf, allows.length, forbBuf, forbs.length, nLo, nHi] ∧
        G.IsValid ∧ pis.length ≤ nCap ∧ reps.length = G.n ∧
        (∀ v ∈ allows, v < G.n) ∧ (∀ v ∈ forbs, v < G.n) ∧
        nLo ≤ nHi ∧ nHi ≤ pis.length ∧
        (∀ u', nLo ≤ u' → u' < nHi → pis.getD u' 0 < G.n) ∧
        edges.length + newE.length ≤ mCap ∧ nCap < 2 ^ w ∧ mCap < 2 ^ w ∧ 1 < 2 ^ w⌝ *
        wadjNat oG bG wtG G *
        Assn.list piArr (pis ++ List.replicate (nCap - pis.length) 0) *
        Assn.list repArr reps *
        Assn.list edgeU (edges.map (·.1) ++ List.replicate (mCap - edges.length) 0) *
        Assn.list edgeV (edges.map (·.2.1) ++ List.replicate (mCap - edges.length) 0) *
        Assn.list edgeW (edges.map (·.2.2) ++ List.replicate (mCap - edges.length) 0) *
        Assn.list state [pis.length, edges.length, tankPtr] *
        Assn.list tmpMark (List.replicate G.n 0) *
        Assn.list tmpMark2 (List.replicate G.n 0) *
        Assn.list allowBuf allows *
        Assn.list forbBuf forbs
  post := fun (G, nCap, mCap, pis, reps, allows, forbs, edges, tankPtr, nLo, nHi) args r =>
    ⨆ (oG : ℕ) (bG : ℕ) (wtG : ℕ) (piArr : ℕ) (repArr : ℕ)
      (edgeU : ℕ) (edgeV : ℕ) (edgeW : ℕ) (state : ℕ)
      (tmpMark : ℕ) (tmpMark2 : ℕ) (allowBuf : ℕ) (forbBuf : ℕ),
      let edges' := edges ++ interRangeEdges G pis reps allows.toFinset forbs.toFinset nLo (nHi - nLo)
      ⌜args = [oG, bG, wtG, piArr, repArr, edgeU, edgeV, edgeW, state, tmpMark, tmpMark2,
          allowBuf, allows.length, forbBuf, forbs.length, nLo, nHi] ∧ r = 0⌝ *
        wadjNat oG bG wtG G *
        Assn.list piArr (pis ++ List.replicate (nCap - pis.length) 0) *
        Assn.list repArr reps *
        Assn.list edgeU (edges'.map (·.1) ++ List.replicate (mCap - edges'.length) 0) *
        Assn.list edgeV (edges'.map (·.2.1) ++ List.replicate (mCap - edges'.length) 0) *
        Assn.list edgeW (edges'.map (·.2.2) ++ List.replicate (mCap - edges'.length) 0) *
        Assn.list state [pis.length, edges'.length, tankPtr] *
        Assn.list tmpMark (List.replicate G.n 0) *
        Assn.list tmpMark2 (List.replicate G.n 0) *
        Assn.list allowBuf allows *
        Assn.list forbBuf forbs

theorem pcAddInterMarked2_meets {w : ℕ} {p : Program} {f markP rangeP clearP Km Kr Kc : ℕ}
    (hp : p.procs[f]? = some (pcAddInterMarked2 markP rangeP clearP))
    (hmark : Meets w p markP ((markVertsSpec w).withCost fun x _ => Km * (x.2.1.length + 1)))
    (hrange : Meets w p rangeP ((addInterRangeSpec w).withCost fun x _ =>
      let G := x.1
      let pis := x.2.2.2.1
      let nLo := x.2.2.2.2.2.2.2.2.2.2.2.1
      let nHi := x.2.2.2.2.2.2.2.2.2.2.2.2
      Kr * ((nHi - nLo) + rangeOutDegSum G pis nLo (nHi - nLo) + 1)))
    (hclear : Meets w p clearP ((clearVertsSpec w).withCost fun x _ => Kc * (x.1.length + 1))) :
    Meets w p f ((pcAddInterMarked2Spec w).withCost fun x _ =>
      let G := x.1
      let pis := x.2.2.2.1
      let allows := x.2.2.2.2.2.1
      let forbs := x.2.2.2.2.2.2.1
      let nLo := x.2.2.2.2.2.2.2.2.2.1
      let nHi := x.2.2.2.2.2.2.2.2.2.2
      (2 * Km + Kr + 2 * Kc + 10) *
        (allows.length + forbs.length + (nHi - nLo) + rangeOutDegSum G pis nLo (nHi - nLo) + 1) + 60) := by
  sep_enter ⟨G, nCap, mCap, pis, reps, allows, forbs, edges, tankPtr, nLo, nHi⟩
    with hv hncap_le hrl hallow_lt hforb_lt hlo_le hhi_le hpis_lt hmcap_le hncap hmcap hw1
  sep_step from (G.n, allows, 1)
  sep_step from (G.n, forbs, 1)
  have hmA := validMarks_markArr G.n allows.toFinset
  have hmF := validMarks_markArr G.n forbs.toFinset
  sep_step from (G, nCap, mCap, pis, reps, markArr G.n allows.toFinset 1,
    markArr G.n forbs.toFinset 1, allows.toFinset, forbs.toFinset, edges, tankPtr, nLo, nHi)
  have hclrF := markArr_zero_outside (n := G.n) (xs := forbs) (S := forbs.toFinset) rfl
  have hclrA := markArr_zero_outside (n := G.n) (xs := allows) (S := allows.toFinset) rfl
  sep_step from (forbs, markArr G.n forbs.toFinset 1)
  sep_step from (allows, markArr G.n allows.toFinset 1)
  sep_run
  have htot : Km * (allows.length + 1) + Km * (forbs.length + 1) +
      Kr * ((nHi - nLo) + rangeOutDegSum G pis nLo (nHi - nLo) + 1) +
      Kc * (forbs.length + 1) + Kc * (allows.length + 1) + 60 ≤
      (2 * Km + Kr + 2 * Kc + 10) *
        (allows.length + forbs.length + (nHi - nLo) + rangeOutDegSum G pis nLo (nHi - nLo) + 1) + 60 := by
    set S := allows.length + forbs.length + (nHi - nLo) + rangeOutDegSum G pis nLo (nHi - nLo) + 1
    have h1 : Km * (allows.length + 1) ≤ Km * S := Nat.mul_le_mul_left _ (by omega)
    have h2 : Km * (forbs.length + 1) ≤ Km * S := Nat.mul_le_mul_left _ (by omega)
    have h3 : Kr * ((nHi - nLo) + rangeOutDegSum G pis nLo (nHi - nLo) + 1) ≤ Kr * S :=
      Nat.mul_le_mul_left _ (by omega)
    have h4 : Kc * (forbs.length + 1) ≤ Kc * S := Nat.mul_le_mul_left _ (by omega)
    have h5 : Kc * (allows.length + 1) ≤ Kc * S := Nat.mul_le_mul_left _ (by omega)
    have hsum : (2 * Km + Kr + 2 * Kc + 10) * S =
        Km * S + Km * S + Kr * S + Kc * S + Kc * S + 10 * S := by
      have : 2 * Km + Kr + 2 * Kc + 10 = Km + Km + Kr + Kc + Kc + 10 := by omega
      rw [this]; simp only [Nat.add_mul]
    omega
  omega

/-! ## `pcRunSmallChild`: build frame sparse set, recurse, clear frame -/

/-- Build `sparseSet framePtr n S` from `sBuf[0 .. sLen - 1]` (computing `degS = G.degSum S`
along the way via `ssInsertList`), run `recP` on `S` using `framePtr + 3 * n`, and clear
`framePtr` back to `3 * n` zeros. -/
wram_def pcRunSmallChild (insP recP clrP : ℕ) (ctx, state, framePtr, sBuf, sLen) {
  oG := mem[ctx + 0]
  oRev := mem[ctx + 3]
  n := mem[ctx + 6]
  degS := insP(oG, oRev, framePtr, n, 0, 0, sBuf, sLen)
  nextFrame := framePtr + 3 * n
  x := recP(ctx, state, framePtr, sLen, degS, nextFrame)
  x := clrP(framePtr, n, sLen)
  return 0
}

/-- Input for `pcRunSmallChild`: a `PcRecIn` for child `S` (with `ssBase = framePtr`,
`framePtr = framePtr + 3 * n`) together with the duplicate-free list `sList` of `S`. -/
structure SmallChildIn where
  recIn : PcRecIn
  frameBase : ℕ
  sList : List ℕ

def pcRunSmallChildSpec (w K N : ℕ) : Spec SmallChildIn where
  pre := fun x args => ⨆ (sBuf : ℕ),
    let r := x.recIn
    ⌜args = [r.c.ctx, r.state, x.frameBase, sBuf, x.sList.length] ∧
      r.ssBase = x.frameBase ∧ r.framePtr = x.frameBase + 3 * r.G.n ∧
      r.A.card < N ∧
      x.sList.Nodup ∧ x.sList.toFinset = r.A ∧
      PcRecPrePure w K r [r.c.ctx, r.state, r.ssBase, r.A.card, r.G.degSum r.A, r.framePtr]⌝ *
      pcReadOnly r.c r.G r.Grev r.dEff r.lam *
      pcScratch r.c r.G.n *
      pcArena r.c r.nCap r.mCap r.state r.pis0 r.nexts0 r.heads0 r.tails0 r.reps0 r.edges0 r.tankPtr0 *
      Assn.list x.frameBase (List.replicate ((r.A.card + 1) * (3 * r.G.n)) 0) *
      Assn.list r.tankPtr0 (List.replicate r.tankRem0 0) *
      Assn.list sBuf x.sList *
      Assn.credits (r.budget : ℤ)
  post := fun x args ret => ⨆ (sBuf : ℕ) (out : PcRecOut x.recIn.G x.recIn.dEff x.recIn.lam),
    let r := x.recIn
    ⌜args = [r.c.ctx, r.state, x.frameBase, sBuf, x.sList.length] ∧
      ret = 0 ∧
      PcRecPostPure K r [r.c.ctx, r.state, r.ssBase, r.A.card, r.G.degSum r.A, r.framePtr] 0 out⌝ *
      pcReadOnly r.c r.G r.Grev r.dEff r.lam *
      pcScratch r.c r.G.n *
      pcArena r.c r.nCap r.mCap r.state (r.pis0 ++ out.newPis) out.nexts1 out.heads1 out.tails1
        out.reps1 (r.edges0 ++ out.newEdges) (r.tankPtr0 + out.tankUsed) *
      Assn.list x.frameBase (List.replicate ((r.A.card + 1) * (3 * r.G.n)) 0) *
      Assn.list (r.tankPtr0 + out.tankUsed) (List.replicate (r.tankRem0 - out.tankUsed) 0) *
      Assn.list sBuf x.sList *
      Assn.credits ((r.budget - pcRecCharge K r.G r.dEff r.lam out.chs r.A : ℕ) : ℤ) *
      Assn.gc

attribute [local irreducible] wadjNat offsets targets wTargetsNat outAdj in
theorem pcRunSmallChild_meets {w K N : ℕ} {p : Program} {f insP recP clrP Ki Kc : ℕ}
    (hp : p.procs[f]? = some (pcRunSmallChild insP recP clrP))
    (hins : Meets w p insP ((ssInsertListSpec w).withCost fun x _ => Ki * (x.2.2.2.length + 1)))
    (hrec : Meets w p recP ((pcRecSpec w K).below pcRecMeasure N))
    (hclr : Meets w p clrP ((ssClearSpec w).withCost fun x _ => Kc * (x.2.card + 1))) :
    Meets w p f ((pcRunSmallChildSpec w K N).withCost fun x _ =>
      (Ki + Kc) * (x.sList.length + 1) + 100) := by
  sep_enter ⟨r, frameBase, sList⟩ with hss hfp hltN hnd hset hpre
  have hlen : sList.length = r.A.card := by rw [← hset, List.toFinset_card_of_nodup hnd]
  have hctxV := hpre.2.1
  have hGval : r.G.IsValid := hctxV.1
  have hrev : SameGraph r.Grev r.G.reverse := hctxV.2.2.1
  have hAsub := hpre.2.2.1
  have hltS : ∀ v ∈ sList, v < r.G.n := fun v hv =>
    Finset.mem_range.1 (hAsub (hset ▸ List.mem_toFinset.2 hv))
  have hw1 : 1 < 2 ^ w := hctxV.2.2.2.2.2.2.2.2.1
  have hw3 : 3 < 2 ^ w := by
    have := hctxV.2.2.2.1
    have := hctxV.2.2.2.2.2.2.2.2.2.2.1
    omega
  have h2m1 : 2 * r.G.m + 1 < 2 ^ w := by
    have hlam := hctxV.lam_ge_10000
    have hb := hctxV.2.2.2.2.2.2.2.2.2.2.2.1
    have h1 : 1 * (2 * r.G.m) ≤ (r.lam + 9 * Nat.clog 2 r.G.n) * (2 * r.G.m) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have hss_lt : frameBase + 3 * r.G.n < 2 ^ w := hss ▸ hpre.2.2.2.2.2.2.2.2.1
  -- Split frame block into `[frameBase, frameBase + 3*n)` and `[frameBase + 3*n, ...)`
  have hmul_eq : (r.A.card + 1) * (3 * r.G.n) = 3 * r.G.n + r.A.card * (3 * r.G.n) := by
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
  sep_apply (congrArg (fun k => Assn.list frameBase (List.replicate k 0)) hmul_eq)
  sep_apply list_replicate_split frameBase (3 * r.G.n) (r.A.card * (3 * r.G.n))
  sep_apply list_replicate_le_sparseSet_empty frameBase r.G.n
  -- Read `oG, oRev, n` from `ctx` and unpack `wadjNat` for `ssInsertList`
  sep_apply (show pcReadOnly r.c r.G r.Grev r.dEff r.lam =
    Assn.list r.c.ctx (r.c.toList r.G r.dEff r.lam) *
    wadjNat r.c.oG r.c.bG r.c.wtG r.G * wadjNat r.c.oRev r.c.bRev r.c.wtRev r.Grev from rfl)
  sep_step; sep_step; sep_step
  have hoG_eq : oG = r.c.oG := by simpa [PcCtx.toList] using hoG
  have hoRev_eq : oRev = r.c.oRev := by simpa [PcCtx.toList] using hoRev
  have hn_eq : n = r.G.n := by simpa [PcCtx.toList] using hn
  subst hoG_eq; subst hoRev_eq; subst hn_eq
  sep_apply wadjNat_eq r.c.oG r.c.bG r.c.wtG r.G
  sep_apply wadjNat_eq r.c.oRev r.c.bRev r.c.wtRev r.Grev
  have hrev_n : r.Grev.n = r.G.n := hctxV.2.2.1.1
  sep_apply (congrArg (fun k => Assn.list r.c.oRev (offsets k (outAdj r.Grev))) hrev_n)
  -- Call `ssInsertList` on empty sparse set
  have hdeg0 : r.G.degSum (∅ : Finset ℕ) = 0 := by simp [Graph.degSum]
  sep_step from (r.G, r.Grev, (∅ : Finset ℕ), sList)
  have hunion : (∅ : Finset ℕ) ∪ sList.toFinset = r.A := by simp [hset]
  sep_apply (congrArg (sparseSet frameBase r.G.n) hunion)
  -- Repack `pcReadOnly`
  sep_apply (congrArg (fun k => Assn.list r.c.oRev (offsets k (outAdj r.Grev))) hrev_n.symm)
  sep_apply (wadjNat_eq r.c.oG r.c.bG r.c.wtG r.G).symm
  sep_apply (wadjNat_eq r.c.oRev r.c.bRev r.c.wtRev r.Grev).symm
  sep_apply (show Assn.list r.c.ctx (r.c.toList r.G r.dEff r.lam) *
    wadjNat r.c.oG r.c.bG r.c.wtG r.G * wadjNat r.c.oRev r.c.bRev r.c.wtRev r.Grev =
    pcReadOnly r.c r.G r.Grev r.dEff r.lam from rfl)
  -- Compute `nextFrame := framePtr + 3 * n`
  sep_step
  -- Call `recP`
  have hrec_pre : pcRecMeasure r [r.c.ctx, r.state, r.ssBase, r.A.card, r.G.degSum r.A, r.framePtr] < N :=
    hltN
  have hdegS_eq : degS = r.G.degSum r.A := by rw [hdegS, hunion]
  have hnext_eq : nextFrame = r.framePtr := by rw [hnextFrame, hfp]
  have hpre' : PcRecPrePure w K r [r.c.ctx, r.state, frameBase, sList.length, degS, nextFrame] := by
    rw [← hss, hlen, hdegS_eq, hnext_eq]; exact hpre
  sep_step from r
  -- Call `ssClear` to restore `3 * n` zeros
  have hx0 : x = 0 := h.2.1
  have hpost' : PcRecPostPure K r [r.c.ctx, r.state, r.ssBase, r.A.card, r.G.degSum r.A, r.framePtr] 0 out := by
    rw [hss, ← hlen, ← hdegS_eq, ← hnext_eq, ← hx0]; exact h
  sep_step from (r.G.n, r.A)
  -- Rejoin `3 * n` zeros and `r.A.card * (3 * n)` zeros
  sep_apply (list_replicate_split frameBase (3 * r.G.n) (r.A.card * (3 * r.G.n))).symm
  sep_apply (congrArg (fun k => Assn.list frameBase (List.replicate k 0)) hmul_eq.symm)
  sep_step
  have hsum : (Ki + Kc) * (sList.length + 1) = Ki * (sList.length + 1) + Kc * (r.A.card + 1) := by
    rw [hlen, Nat.add_mul]
  omega

/-! ## `pcRunLargeChild`: delete `prevs` in place, recurse, restore `prevs` -/

/-- Delete `prevBuf[0 .. prevLen - 1]` from `sparseSet ssBase n A` in place (computing
`degRem = G.degSum (A \ prevs)` via `ssDeleteList`), run `recP` on `A \ prevs`, and re-insert
`prevBuf` to restore `sparseSet ssBase n A`. -/
wram_def pcRunLargeChild (delP recP insP : ℕ)
    (ctx, state, ssBase, lenA, degA, framePtr, prevBuf, prevLen) {
  oG := mem[ctx + 0]
  oRev := mem[ctx + 3]
  n := mem[ctx + 6]
  degRem := delP(oG, oRev, ssBase, n, lenA, degA, prevBuf, prevLen)
  lenRem := lenA - prevLen
  x := recP(ctx, state, ssBase, lenRem, degRem, framePtr)
  x := insP(oG, oRev, ssBase, n, lenRem, degRem, prevBuf, prevLen)
  return 0
}

structure LargeChildIn where
  recIn : PcRecIn
  parentA : Finset ℕ
  prevList : List ℕ

def pcRunLargeChildSpec (w K N : ℕ) : Spec LargeChildIn where
  pre := fun x args => ⨆ (prevBuf : ℕ),
    let r := x.recIn
    ⌜args = [r.c.ctx, r.state, r.ssBase, x.parentA.card, r.G.degSum x.parentA, r.framePtr,
        prevBuf, x.prevList.length] ∧
      x.prevList.Nodup ∧ x.prevList.toFinset ⊆ x.parentA ∧
      x.parentA ⊆ Finset.range r.G.n ∧
      r.A = x.parentA \ x.prevList.toFinset ∧
      r.A.card < N ∧
      PcRecPrePure w K r [r.c.ctx, r.state, r.ssBase, r.A.card, r.G.degSum r.A, r.framePtr]⌝ *
      pcReadOnly r.c r.G r.Grev r.dEff r.lam *
      pcScratch r.c r.G.n *
      pcArena r.c r.nCap r.mCap r.state r.pis0 r.nexts0 r.heads0 r.tails0 r.reps0 r.edges0 r.tankPtr0 *
      sparseSet r.ssBase r.G.n x.parentA *
      Assn.list r.framePtr (List.replicate (r.A.card * (3 * r.G.n)) 0) *
      Assn.list r.tankPtr0 (List.replicate r.tankRem0 0) *
      Assn.list prevBuf x.prevList *
      Assn.credits (r.budget : ℤ)
  post := fun x args ret => ⨆ (prevBuf : ℕ) (out : PcRecOut x.recIn.G x.recIn.dEff x.recIn.lam),
    let r := x.recIn
    ⌜args = [r.c.ctx, r.state, r.ssBase, x.parentA.card, r.G.degSum x.parentA, r.framePtr,
        prevBuf, x.prevList.length] ∧
      ret = 0 ∧
      PcRecPostPure K r [r.c.ctx, r.state, r.ssBase, r.A.card, r.G.degSum r.A, r.framePtr] 0 out⌝ *
      pcReadOnly r.c r.G r.Grev r.dEff r.lam *
      pcScratch r.c r.G.n *
      pcArena r.c r.nCap r.mCap r.state (r.pis0 ++ out.newPis) out.nexts1 out.heads1 out.tails1
        out.reps1 (r.edges0 ++ out.newEdges) (r.tankPtr0 + out.tankUsed) *
      sparseSet r.ssBase r.G.n x.parentA *
      Assn.list r.framePtr (List.replicate (r.A.card * (3 * r.G.n)) 0) *
      Assn.list (r.tankPtr0 + out.tankUsed) (List.replicate (r.tankRem0 - out.tankUsed) 0) *
      Assn.list prevBuf x.prevList *
      Assn.credits ((r.budget - pcRecCharge K r.G r.dEff r.lam out.chs r.A : ℕ) : ℤ) *
      Assn.gc

attribute [local irreducible] wadjNat offsets targets wTargetsNat outAdj in
theorem pcRunLargeChild_meets {w K N : ℕ} {p : Program} {f delP recP insP Kd Ki : ℕ}
    (hp : p.procs[f]? = some (pcRunLargeChild delP recP insP))
    (hdel : Meets w p delP ((ssDeleteListSpec w).withCost fun x _ => Kd * (x.2.2.2.length + 1)))
    (hrec : Meets w p recP ((pcRecSpec w K).below pcRecMeasure N))
    (hins : Meets w p insP ((ssInsertListSpec w).withCost fun x _ => Ki * (x.2.2.2.length + 1))) :
    Meets w p f ((pcRunLargeChildSpec w K N).withCost fun x _ =>
      (Kd + Ki) * (x.prevList.length + 1) + 100) := by
  sep_enter ⟨r, parentA, prevList⟩ with hnd hsub hAsub hrA hltN hpre
  have hctxV := hpre.2.1
  have hGval : r.G.IsValid := hctxV.1
  have hrev : SameGraph r.Grev r.G.reverse := hctxV.2.2.1
  have hw1 : 1 < 2 ^ w := hctxV.2.2.2.2.2.2.2.2.1
  have hw3 : 3 < 2 ^ w := by
    have := hctxV.2.2.2.1
    have := hctxV.2.2.2.2.2.2.2.2.2.2.1
    omega
  have h2m1 : 2 * r.G.m + 1 < 2 ^ w := by
    have hlam := hctxV.lam_ge_10000
    have hb := hctxV.2.2.2.2.2.2.2.2.2.2.2.1
    have h1 : 1 * (2 * r.G.m) ≤ (r.lam + 9 * Nat.clog 2 r.G.n) * (2 * r.G.m) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have hss_lt : r.ssBase + 3 * r.G.n < 2 ^ w := hpre.2.2.2.2.2.2.2.2.1
  have hltP : ∀ v ∈ prevList, v < r.G.n := fun v hv =>
    Finset.mem_range.1 (hAsub (hsub (List.mem_toFinset.2 hv)))
  have hlenP : prevList.length = prevList.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
  have hcard_rem : parentA.card - prevList.length = r.A.card := by
    rw [hrA, hlenP, Finset.card_sdiff_of_subset hsub]
  have hrev_n : r.Grev.n = r.G.n := hctxV.2.2.1.1
  -- Read `oG, oRev, n` from `ctx` and unpack `wadjNat`
  sep_apply (show pcReadOnly r.c r.G r.Grev r.dEff r.lam =
    Assn.list r.c.ctx (r.c.toList r.G r.dEff r.lam) *
    wadjNat r.c.oG r.c.bG r.c.wtG r.G * wadjNat r.c.oRev r.c.bRev r.c.wtRev r.Grev from rfl)
  sep_step; sep_step; sep_step
  have hoG_eq : oG = r.c.oG := by simpa [PcCtx.toList] using hoG
  have hoRev_eq : oRev = r.c.oRev := by simpa [PcCtx.toList] using hoRev
  have hn_eq : n = r.G.n := by simpa [PcCtx.toList] using hn
  subst hoG_eq; subst hoRev_eq; subst hn_eq
  sep_apply wadjNat_eq r.c.oG r.c.bG r.c.wtG r.G
  sep_apply wadjNat_eq r.c.oRev r.c.bRev r.c.wtRev r.Grev
  sep_apply (congrArg (fun k => Assn.list r.c.oRev (offsets k (outAdj r.Grev))) hrev_n)
  -- Call `ssDeleteList`
  sep_step from (r.G, r.Grev, parentA, prevList)
  sep_apply (congrArg (sparseSet r.ssBase r.G.n) hrA.symm)
  -- Repack `pcReadOnly`
  sep_apply (congrArg (fun k => Assn.list r.c.oRev (offsets k (outAdj r.Grev))) hrev_n.symm)
  sep_apply (wadjNat_eq r.c.oG r.c.bG r.c.wtG r.G).symm
  sep_apply (wadjNat_eq r.c.oRev r.c.bRev r.c.wtRev r.Grev).symm
  sep_apply (show Assn.list r.c.ctx (r.c.toList r.G r.dEff r.lam) *
    wadjNat r.c.oG r.c.bG r.c.wtG r.G * wadjNat r.c.oRev r.c.bRev r.c.wtRev r.Grev =
    pcReadOnly r.c r.G r.Grev r.dEff r.lam from rfl)
  -- `lenRem := lenA - prevLen`
  sep_step
  have hdegRem_eq : degRem = r.G.degSum r.A := by rw [hdegRem, ← hrA]
  have hlenRem_eq : lenRem = r.A.card := by rw [hlenRem, hcard_rem]
  -- Call `recP`
  have hrec_pre : pcRecMeasure r [r.c.ctx, r.state, r.ssBase, r.A.card, r.G.degSum r.A, r.framePtr] < N :=
    hltN
  have hpre' : PcRecPrePure w K r [r.c.ctx, r.state, r.ssBase, lenRem, degRem, r.framePtr] := by
    rw [hlenRem_eq, hdegRem_eq]; exact hpre
  sep_step from r
  have hx0 : x = 0 := h.2.1
  have hpost' : PcRecPostPure K r [r.c.ctx, r.state, r.ssBase, r.A.card, r.G.degSum r.A, r.framePtr] 0 out := by
    rw [← hlenRem_eq, ← hdegRem_eq, ← hx0]; exact h
  -- Unpack `pcReadOnly` for `ssInsertList`
  sep_apply (show pcReadOnly r.c r.G r.Grev r.dEff r.lam =
    Assn.list r.c.ctx (r.c.toList r.G r.dEff r.lam) *
    wadjNat r.c.oG r.c.bG r.c.wtG r.G * wadjNat r.c.oRev r.c.bRev r.c.wtRev r.Grev from rfl)
  sep_apply wadjNat_eq r.c.oG r.c.bG r.c.wtG r.G
  sep_apply wadjNat_eq r.c.oRev r.c.bRev r.c.wtRev r.Grev
  sep_apply (congrArg (fun k => Assn.list r.c.oRev (offsets k (outAdj r.Grev))) hrev_n)
  have hdisj : Disjoint r.A prevList.toFinset := by rw [hrA]; exact Finset.sdiff_disjoint
  sep_step from (r.G, r.Grev, r.A, prevList)
  have hrest : r.A ∪ prevList.toFinset = parentA := by
    rw [hrA, Finset.sdiff_union_of_subset hsub]
  sep_apply (congrArg (sparseSet r.ssBase r.G.n) hrest)
  sep_apply (congrArg (fun k => Assn.list r.c.oRev (offsets k (outAdj r.Grev))) hrev_n.symm)
  sep_apply (wadjNat_eq r.c.oG r.c.bG r.c.wtG r.G).symm
  sep_apply (wadjNat_eq r.c.oRev r.c.bRev r.c.wtRev r.Grev).symm
  sep_apply (show Assn.list r.c.ctx (r.c.toList r.G r.dEff r.lam) *
    wadjNat r.c.oG r.c.bG r.c.wtG r.G * wadjNat r.c.oRev r.c.bRev r.c.wtRev r.Grev =
    pcReadOnly r.c r.G r.Grev r.dEff r.lam from rfl)
  sep_step

/-! ## `pcReadOutSide` and `pcReadInSide`: read finished ball + cleanup -/

/-- Read finished out-side ball from `st1, md` into tank-carved buffers (`4 + 3 * ns` words),
clean up `(st1, st2, md)` back to zeros, write `[bufBall, ns, bufPrev, prevLen]` at `out4`,
and return `out4`. -/
wram_def pcReadOutSide (sctP readP clnP : ℕ) (ctx, state) {
  n := mem[ctx + 6]
  dEff := mem[ctx + 8]
  st1 := mem[ctx + 12]
  st2 := mem[ctx + 13]
  md := mem[ctx + 14]
  ns := sctP(st1, n)
  out4 := mem[state + 2]
  bufBall := out4 + 4
  bufPrev := bufBall + ns
  bufPar := bufPrev + ns
  mem[state + 2] := bufPar + ns
  prevLen := readP(st1, md, n, dEff, bufBall, bufPrev, bufPar)
  x := clnP(st1, st2, md, n)
  mem[out4 + 0] := bufBall
  mem[out4 + 1] := ns
  mem[out4 + 2] := bufPrev
  mem[out4 + 3] := prevLen
  return out4
}

structure ReadSideIn where
  G : Graph
  Grev : Graph
  dEff : ℕ
  lam : ℕ
  nCap : ℕ
  mCap : ℕ
  c : PcCtx
  state : ℕ
  A : Finset ℕ
  u : ℕ
  gs1 : GrowSide
  gs2 : GrowSide
  curN : ℕ
  curM : ℕ
  tankPtr : ℕ
  tankRem : ℕ

structure ReadSideOut where
  ballList : List ℕ
  prevList : List ℕ
  parList : List ℕ
  prevLen : ℕ

def pcReadOutSideSpec (w : ℕ) : Spec ReadSideIn where
  pre := fun x args =>
    let Bout := outBall x.G x.A x.u (x.dEff : ℝ) (stopOut x.G x.A x.u x.dEff x.lam (x.lam + 9 * Nat.clog 2 x.G.n))
    ⌜args = [x.c.ctx, x.state] ∧
      PcCtxValid w x.G x.Grev x.dEff x.lam x.nCap x.mCap x.c ∧
      x.A ⊆ Finset.range x.G.n ∧ x.u ∈ x.A ∧
      GrowSideInv x.G (graphWAdj x.G) x.A x.u x.dEff x.lam (x.lam + 9 * Nat.clog 2 x.G.n) x.gs1 ∧
      GrowSideInv x.G.reverse (graphWAdj x.Grev) x.A x.u x.dEff x.lam (x.lam + 9 * Nat.clog 2 x.G.n) x.gs2 ∧
      x.gs1.done = true ∧
      4 + 3 * Bout.card ≤ x.tankRem ∧
      x.tankPtr + x.tankRem < 2 ^ w⌝ *
      pcReadOnly x.c x.G x.Grev x.dEff x.lam *
      dijState x.c.st1 x.G.n (graphWAdj x.G) x.gs1.core *
      dijState x.c.st2 x.G.n (graphWAdj x.Grev) x.gs2.core *
      Assn.list x.c.md (growMeta x.gs1 ++ growMeta x.gs2) *
      Assn.list x.state [x.curN, x.curM, x.tankPtr] *
      Assn.list x.tankPtr (List.replicate x.tankRem 0)
  post := fun x args ret => ⨆ (res : ReadSideOut),
    let Bout := outBall x.G x.A x.u (x.dEff : ℝ) (stopOut x.G x.A x.u x.dEff x.lam (x.lam + 9 * Nat.clog 2 x.G.n))
    let BoutPrev := outBall x.G x.A x.u (x.dEff : ℝ) (stopOut x.G x.A x.u x.dEff x.lam (x.lam + 9 * Nat.clog 2 x.G.n) - 1)
    let bufBall := x.tankPtr + 4
    let bufPrev := bufBall + Bout.card
    let used := 4 + 3 * Bout.card
    ⌜args = [x.c.ctx, x.state] ∧ ret = x.tankPtr ∧
      GrowReadPost x.G x.A x.u x.dEff x.lam (x.lam + 9 * Nat.clog 2 x.G.n) x.gs1
        res.ballList res.prevList res.parList res.prevLen⌝ *
      pcReadOnly x.c x.G x.Grev x.dEff x.lam *
      Assn.list x.c.st1 (List.replicate (dijStateSize x.G.n) 0) *
      Assn.list x.c.st2 (List.replicate (dijStateSize x.G.n) 0) *
      Assn.list x.c.md (List.replicate 6 0) *
      Assn.list x.state [x.curN, x.curM, x.tankPtr + used] *
      Assn.list x.tankPtr [bufBall, Bout.card, bufPrev, BoutPrev.card] *
      Assn.list bufBall res.ballList *
      Assn.list bufPrev res.prevList *
      Assn.list (x.tankPtr + used) (List.replicate (x.tankRem - used) 0) *
      Assn.gc

theorem pcReadOutSide_meets {w : ℕ} {p : Program} {f sctP readP clnP Ks Kr Kc : ℕ}
    (hp : p.procs[f]? = some (pcReadOutSide sctP readP clnP))
    (hsct : Meets w p sctP ((dijSettledCountSpec w).withCost fun _ _ => Ks))
    (hread : Meets w p readP ((dijGrowReadSpec w).withCost fun x _ =>
      Kr * ((outBall x.1 x.2.2.1 x.2.2.2.1 (x.2.2.2.2.1 : ℝ)
        (stopOut x.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1)).card + 1)))
    (hcln : Meets w p clnP ((dijGrowCleanupSpec w).withCost fun x _ =>
      Kc * (seenCard x.1 x.2.2.2.1 + seenCard x.1 x.2.2.2.2.1 + 1))) :
    Meets w p f ((pcReadOutSideSpec w).withCost fun x _ =>
      let Bout := outBall x.G x.A x.u (x.dEff : ℝ) (stopOut x.G x.A x.u x.dEff x.lam (x.lam + 9 * Nat.clog 2 x.G.n))
      (Kr + Kc + 10) *
        (Bout.card + seenCard x.G.n x.gs1.core + seenCard x.G.n x.gs2.core + 1) + Ks + 200) := by
  sep_enter x with hctxV hAsub huA hgs1 hgs2 hdone hrem hfitT
  set bStop := x.lam + 9 * Nat.clog 2 x.G.n
  set Bout := outBall x.G x.A x.u (x.dEff : ℝ) (stopOut x.G x.A x.u x.dEff x.lam bStop)
  set BoutPrev := outBall x.G x.A x.u (x.dEff : ℝ) (stopOut x.G x.A x.u x.dEff x.lam bStop - 1)
  have hns_eq : x.gs1.core.sett.length = Bout.card := by
    dsimp only [Bout]
    rw [← hgs1.done_sett_eq hdone, List.toFinset_card_of_nodup hgs1.dij.sett_nodup]
  have hw1 : 1 < 2 ^ w := hctxV.2.2.2.2.2.2.2.2.1
  have hw3 : 3 < 2 ^ w := by
    have := hctxV.2.2.2.1
    have := hctxV.2.2.2.2.2.2.2.2.2.2.1
    omega
  have hst1_lt : x.c.st1 + dijStateSize x.G.n < 2 ^ w := hctxV.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hst2_lt : x.c.st2 + dijStateSize x.G.n < 2 ^ w := hctxV.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hmd_lt : x.c.md + 6 < 2 ^ w := hctxV.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  sep_apply (show pcReadOnly x.c x.G x.Grev x.dEff x.lam =
    Assn.list x.c.ctx (x.c.toList x.G x.dEff x.lam) *
    wadjNat x.c.oG x.c.bG x.c.wtG x.G * wadjNat x.c.oRev x.c.bRev x.c.wtRev x.Grev from rfl)
  sep_step; sep_step; sep_step; sep_step; sep_step
  have hn : n = x.G.n := by simpa [PcCtx.toList] using hn
  have hdEff : dEff = x.dEff := by simpa [PcCtx.toList] using hdEff
  have hst1 : st1 = x.c.st1 := by simpa [PcCtx.toList] using hst1
  have hst2 : st2 = x.c.st2 := by simpa [PcCtx.toList] using hst2
  have hmd : md = x.c.md := by simpa [PcCtx.toList] using hmd
  subst hn; subst hdEff; subst hst1; subst hst2; subst hmd
  sep_step from (x.G.n, graphWAdj x.G, x.gs1.core)
  have hns_val : ns = Bout.card := by rw [hns, hns_eq]
  subst hns_val
  have hcarve := list_replicate_zero_carve x.tankPtr (4 + 3 * Bout.card) x.tankRem hrem
  sep_apply hcarve
  have hsplit4 : 4 + 3 * Bout.card = 4 + (Bout.card + (Bout.card + Bout.card)) := by omega
  sep_apply (congrArg (fun k => Assn.list x.tankPtr (List.replicate k 0)) hsplit4)
  sep_apply list_replicate_split x.tankPtr 4 (Bout.card + (Bout.card + Bout.card))
  sep_apply list_replicate_split (x.tankPtr + 4) Bout.card (Bout.card + Bout.card)
  sep_apply list_replicate_split (x.tankPtr + 4 + Bout.card) Bout.card Bout.card
  sep_apply (show Assn.list x.c.md (growMeta x.gs1 ++ growMeta x.gs2) =
    Assn.list x.c.md (growMeta x.gs1) * Assn.list (x.c.md + 3) (growMeta x.gs2) by
      rw [Assn.list_append, length_growMeta])
  sep_step
  have hout4_val : out4 = x.tankPtr := by simpa using hout4
  subst hout4_val
  sep_step; sep_step; sep_step; sep_step
  have hbb_val : bufBall = x.tankPtr + 4 := hbufBall
  have hbp_val : bufPrev = x.tankPtr + 4 + Bout.card := by rw [hbufPrev, hbb_val]
  have hbpar_val : bufPar = x.tankPtr + 4 + Bout.card + Bout.card := by rw [hbufPar, hbp_val]
  subst hbb_val; subst hbp_val; subst hbpar_val
  have hread_pre : GrowReadPre w x.G (graphWAdj x.G) x.A x.u x.dEff x.lam bStop x.gs1
      (List.replicate Bout.card 0) (List.replicate Bout.card 0) (List.replicate Bout.card 0)
      x.c.st1 x.c.md (x.tankPtr + 4) (x.tankPtr + 4 + Bout.card)
      (x.tankPtr + 4 + Bout.card + Bout.card) :=
    ⟨hst1_lt, by omega,
     hctxV.2.2.2.2.2.2.2.2.2.2.1, hgs1, hdone, by simp [hns_eq], by simp [hns_eq],
     by simp [hns_eq], by omega, by omega, by omega⟩
  sep_step from (x.G, graphWAdj x.G, x.A, x.u, x.dEff, x.lam, bStop, x.gs1,
    List.replicate Bout.card 0, List.replicate Bout.card 0, List.replicate Bout.card 0)
  sep_apply (show Assn.list x.c.md (growMeta x.gs1) * Assn.list (x.c.md + 3) (growMeta x.gs2) =
    Assn.list x.c.md (growMeta x.gs1 ++ growMeta x.gs2) by
      rw [Assn.list_append, length_growMeta])
  have hsett1 : ∀ v ∈ x.gs1.core.sett, v < x.G.n ∧ x.gs1.core.tent v ≠ none := fun v hv =>
    ⟨hgs1.dij.sett_lt v hv, by obtain ⟨d, hd, _⟩ := hgs1.dij.sett_tent v hv; simp [hd]⟩
  have hsett2 : ∀ v ∈ x.gs2.core.sett, v < x.G.n ∧ x.gs2.core.tent v ≠ none := fun v hv =>
    ⟨hgs2.dij.sett_lt v hv, by obtain ⟨d, hd, _⟩ := hgs2.dij.sett_tent v hv; simp [hd]⟩
  have hnd1 : x.gs1.core.sett.Nodup := hgs1.dij.sett_nodup
  have hnd2 : x.gs2.core.sett.Nodup := hgs2.dij.sett_nodup
  sep_step from (x.G.n, graphWAdj x.G, graphWAdj x.Grev, x.gs1.core, x.gs2.core,
    growMeta x.gs1 ++ growMeta x.gs2)
  have hprev_eq : prevLen = BoutPrev.card := h.2.2.2.2.2.2.2.1
  sep_step; sep_step; sep_step; sep_step
  sep_apply (show Assn.list x.c.ctx (x.c.toList x.G x.dEff x.lam) *
    wadjNat x.c.oG x.c.bG x.c.wtG x.G * wadjNat x.c.oRev x.c.bRev x.c.wtRev x.Grev =
    pcReadOnly x.c x.G x.Grev x.dEff x.lam from rfl)
  sep_step
  sep_exists (⟨ballList, prevList, parList, prevLen⟩ : ReadSideOut)
  · simp only [List.set,
      show x.tankPtr + 4 + Bout.card + Bout.card + Bout.card = x.tankPtr + (4 + 3 * Bout.card) by omega]; rfl
  · rw [hprev_eq]; rfl
  · have htot : Kr * (Bout.card + 1) +
        Kc * (seenCard x.G.n x.gs1.core + seenCard x.G.n x.gs2.core + 1) + Ks + 200 ≤
        (Kr + Kc + 10) *
          (Bout.card + seenCard x.G.n x.gs1.core + seenCard x.G.n x.gs2.core + 1) + Ks + 200 := by
      set S := Bout.card + seenCard x.G.n x.gs1.core + seenCard x.G.n x.gs2.core + 1
      have h1 : Kr * (Bout.card + 1) ≤ Kr * S := Nat.mul_le_mul_left _ (by omega)
      have h2 : Kc * (seenCard x.G.n x.gs1.core + seenCard x.G.n x.gs2.core + 1) ≤ Kc * S :=
        Nat.mul_le_mul_left _ (by omega)
      have hsum : (Kr + Kc + 10) * S = Kr * S + Kc * S + 10 * S := by simp only [Nat.add_mul]
      omega
    have hbout_eq : (outBall x.G x.A x.u (x.dEff : ℝ) (stopOut x.G x.A x.u x.dEff x.lam bStop)).card = Bout.card := rfl
    rw [hbout_eq]
    omega

/-- Symmetric in-side reader: reads finished in-side ball from `st2, md + 3`, cleans up
`(st1, st2, md)` back to zeros, writes `[bufBall, ns, bufPrev, prevLen]` at `out4`,
and returns `out4`. -/
wram_def pcReadInSide (sctP readP clnP : ℕ) (ctx, state) {
  n := mem[ctx + 6]
  dEff := mem[ctx + 8]
  st1 := mem[ctx + 12]
  st2 := mem[ctx + 13]
  md := mem[ctx + 14]
  ns := sctP(st2, n)
  out4 := mem[state + 2]
  bufBall := out4 + 4
  bufPrev := bufBall + ns
  bufPar := bufPrev + ns
  mem[state + 2] := bufPar + ns
  md2 := md + 3
  prevLen := readP(st2, md2, n, dEff, bufBall, bufPrev, bufPar)
  x := clnP(st1, st2, md, n)
  mem[out4 + 0] := bufBall
  mem[out4 + 1] := ns
  mem[out4 + 2] := bufPrev
  mem[out4 + 3] := prevLen
  return out4
}

def pcReadInSideSpec (w : ℕ) : Spec ReadSideIn where
  pre := fun x args =>
    let Bin := inBall x.G x.A x.u (x.dEff : ℝ) (stopIn x.G x.A x.u x.dEff x.lam (x.lam + 9 * Nat.clog 2 x.G.n))
    ⌜args = [x.c.ctx, x.state] ∧
      PcCtxValid w x.G x.Grev x.dEff x.lam x.nCap x.mCap x.c ∧
      x.A ⊆ Finset.range x.G.n ∧ x.u ∈ x.A ∧
      GrowSideInv x.G (graphWAdj x.G) x.A x.u x.dEff x.lam (x.lam + 9 * Nat.clog 2 x.G.n) x.gs1 ∧
      GrowSideInv x.G.reverse (graphWAdj x.Grev) x.A x.u x.dEff x.lam (x.lam + 9 * Nat.clog 2 x.G.n) x.gs2 ∧
      x.gs2.done = true ∧
      4 + 3 * Bin.card ≤ x.tankRem ∧
      x.tankPtr + x.tankRem < 2 ^ w⌝ *
      pcReadOnly x.c x.G x.Grev x.dEff x.lam *
      dijState x.c.st1 x.G.n (graphWAdj x.G) x.gs1.core *
      dijState x.c.st2 x.G.n (graphWAdj x.Grev) x.gs2.core *
      Assn.list x.c.md (growMeta x.gs1 ++ growMeta x.gs2) *
      Assn.list x.state [x.curN, x.curM, x.tankPtr] *
      Assn.list x.tankPtr (List.replicate x.tankRem 0)
  post := fun x args ret => ⨆ (res : ReadSideOut),
    let Bin := inBall x.G x.A x.u (x.dEff : ℝ) (stopIn x.G x.A x.u x.dEff x.lam (x.lam + 9 * Nat.clog 2 x.G.n))
    let BinPrev := inBall x.G x.A x.u (x.dEff : ℝ) (stopIn x.G x.A x.u x.dEff x.lam (x.lam + 9 * Nat.clog 2 x.G.n) - 1)
    let bufBall := x.tankPtr + 4
    let bufPrev := bufBall + Bin.card
    let used := 4 + 3 * Bin.card
    ⌜args = [x.c.ctx, x.state] ∧ ret = x.tankPtr ∧
      GrowReadPost x.G.reverse x.A x.u x.dEff x.lam (x.lam + 9 * Nat.clog 2 x.G.n) x.gs2
        res.ballList res.prevList res.parList res.prevLen⌝ *
      pcReadOnly x.c x.G x.Grev x.dEff x.lam *
      Assn.list x.c.st1 (List.replicate (dijStateSize x.G.n) 0) *
      Assn.list x.c.st2 (List.replicate (dijStateSize x.G.n) 0) *
      Assn.list x.c.md (List.replicate 6 0) *
      Assn.list x.state [x.curN, x.curM, x.tankPtr + used] *
      Assn.list x.tankPtr [bufBall, Bin.card, bufPrev, BinPrev.card] *
      Assn.list bufBall res.ballList *
      Assn.list bufPrev res.prevList *
      Assn.list (x.tankPtr + used) (List.replicate (x.tankRem - used) 0) *
      Assn.gc

theorem pcReadInSide_meets {w : ℕ} {p : Program} {f sctP readP clnP Ks Kr Kc : ℕ}
    (hp : p.procs[f]? = some (pcReadInSide sctP readP clnP))
    (hsct : Meets w p sctP ((dijSettledCountSpec w).withCost fun _ _ => Ks))
    (hread : Meets w p readP ((dijGrowReadSpec w).withCost fun x _ =>
      Kr * ((outBall x.1 x.2.2.1 x.2.2.2.1 (x.2.2.2.2.1 : ℝ)
        (stopOut x.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1)).card + 1)))
    (hcln : Meets w p clnP ((dijGrowCleanupSpec w).withCost fun x _ =>
      Kc * (seenCard x.1 x.2.2.2.1 + seenCard x.1 x.2.2.2.2.1 + 1))) :
    Meets w p f ((pcReadInSideSpec w).withCost fun x _ =>
      let Bin := inBall x.G x.A x.u (x.dEff : ℝ) (stopIn x.G x.A x.u x.dEff x.lam (x.lam + 9 * Nat.clog 2 x.G.n))
      (Kr + Kc + 10) *
        (Bin.card + seenCard x.G.n x.gs1.core + seenCard x.G.n x.gs2.core + 1) + Ks + 200) := by
  sep_enter x with hctxV hAsub huA hgs1 hgs2 hdone hrem hfitT
  set bStop := x.lam + 9 * Nat.clog 2 x.G.n
  set Bin := inBall x.G x.A x.u (x.dEff : ℝ) (stopIn x.G x.A x.u x.dEff x.lam bStop)
  set BinPrev := inBall x.G x.A x.u (x.dEff : ℝ) (stopIn x.G x.A x.u x.dEff x.lam bStop - 1)
  have hrev_ball : outBall x.G.reverse x.A x.u (x.dEff : ℝ) (stopOut x.G.reverse x.A x.u x.dEff x.lam bStop) = Bin := by
    dsimp only [Bin]; rw [stopOut_reverse hctxV.1, outBall_reverse hctxV.1]
  have hns_eq : x.gs2.core.sett.length = Bin.card := by
    rw [← hrev_ball, ← hgs2.done_sett_eq hdone, List.toFinset_card_of_nodup hgs2.dij.sett_nodup]
  have hw1 : 1 < 2 ^ w := hctxV.2.2.2.2.2.2.2.2.1
  have hw3 : 3 < 2 ^ w := by
    have := hctxV.2.2.2.1
    have := hctxV.2.2.2.2.2.2.2.2.2.2.1
    omega
  have hst1_lt : x.c.st1 + dijStateSize x.G.n < 2 ^ w := hctxV.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hst2_lt : x.c.st2 + dijStateSize x.G.n < 2 ^ w := hctxV.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hmd_lt : x.c.md + 6 < 2 ^ w := hctxV.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  sep_apply (show pcReadOnly x.c x.G x.Grev x.dEff x.lam =
    Assn.list x.c.ctx (x.c.toList x.G x.dEff x.lam) *
    wadjNat x.c.oG x.c.bG x.c.wtG x.G * wadjNat x.c.oRev x.c.bRev x.c.wtRev x.Grev from rfl)
  sep_step; sep_step; sep_step; sep_step; sep_step
  have hn : n = x.G.n := by simpa [PcCtx.toList] using hn
  have hdEff : dEff = x.dEff := by simpa [PcCtx.toList] using hdEff
  have hst1 : st1 = x.c.st1 := by simpa [PcCtx.toList] using hst1
  have hst2 : st2 = x.c.st2 := by simpa [PcCtx.toList] using hst2
  have hmd : md = x.c.md := by simpa [PcCtx.toList] using hmd
  subst hn; subst hdEff; subst hst1; subst hst2; subst hmd
  sep_step from (x.G.n, graphWAdj x.Grev, x.gs2.core)
  have hns_val : ns = Bin.card := by rw [hns, hns_eq]
  subst hns_val
  have hcarve := list_replicate_zero_carve x.tankPtr (4 + 3 * Bin.card) x.tankRem hrem
  sep_apply hcarve
  have hsplit4 : 4 + 3 * Bin.card = 4 + (Bin.card + (Bin.card + Bin.card)) := by omega
  sep_apply (congrArg (fun k => Assn.list x.tankPtr (List.replicate k 0)) hsplit4)
  sep_apply list_replicate_split x.tankPtr 4 (Bin.card + (Bin.card + Bin.card))
  sep_apply list_replicate_split (x.tankPtr + 4) Bin.card (Bin.card + Bin.card)
  sep_apply list_replicate_split (x.tankPtr + 4 + Bin.card) Bin.card Bin.card
  sep_apply (show Assn.list x.c.md (growMeta x.gs1 ++ growMeta x.gs2) =
    Assn.list x.c.md (growMeta x.gs1) * Assn.list (x.c.md + 3) (growMeta x.gs2) by
      rw [Assn.list_append, length_growMeta])
  sep_step
  have hout4_val : out4 = x.tankPtr := by simpa using hout4
  subst hout4_val
  sep_step; sep_step; sep_step; sep_step; sep_step
  have hbb_val : bufBall = x.tankPtr + 4 := hbufBall
  have hbp_val : bufPrev = x.tankPtr + 4 + Bin.card := by rw [hbufPrev, hbb_val]
  have hbpar_val : bufPar = x.tankPtr + 4 + Bin.card + Bin.card := by rw [hbufPar, hbp_val]
  subst hbb_val; subst hbp_val; subst hbpar_val
  sep_apply (show dijState x.c.st2 x.G.n (graphWAdj x.Grev) x.gs2.core =
    dijState x.c.st2 x.G.reverse.n (graphWAdj x.Grev) x.gs2.core from rfl)
  have hread_pre : GrowReadPre w x.G.reverse (graphWAdj x.Grev) x.A x.u x.dEff x.lam bStop x.gs2
      (List.replicate Bin.card 0) (List.replicate Bin.card 0) (List.replicate Bin.card 0)
      x.c.st2 (x.c.md + 3) (x.tankPtr + 4) (x.tankPtr + 4 + Bin.card)
      (x.tankPtr + 4 + Bin.card + Bin.card) := by
    refine ⟨hst2_lt, by omega,
      ?_, hgs2, hdone, by simp [hns_eq], by simp [hns_eq], by simp [hns_eq],
      by omega, by omega, by omega⟩
    rw [show x.G.reverse.n = x.G.n from rfl, maxWeight_reverse]
    exact hctxV.2.2.2.2.2.2.2.2.2.2.1
  sep_step from (x.G.reverse, graphWAdj x.Grev, x.A, x.u, x.dEff, x.lam, bStop, x.gs2,
    List.replicate Bin.card 0, List.replicate Bin.card 0, List.replicate Bin.card 0)
  sep_apply (show dijState x.c.st2 x.G.reverse.n (graphWAdj x.Grev) x.gs2.core =
    dijState x.c.st2 x.G.n (graphWAdj x.Grev) x.gs2.core from rfl)
  sep_apply (show Assn.list x.c.md (growMeta x.gs1) * Assn.list (x.c.md + 3) (growMeta x.gs2) =
    Assn.list x.c.md (growMeta x.gs1 ++ growMeta x.gs2) by
      rw [Assn.list_append, length_growMeta])
  have hsett1 : ∀ v ∈ x.gs1.core.sett, v < x.G.n ∧ x.gs1.core.tent v ≠ none := fun v hv =>
    ⟨hgs1.dij.sett_lt v hv, by obtain ⟨d, hd, _⟩ := hgs1.dij.sett_tent v hv; simp [hd]⟩
  have hsett2 : ∀ v ∈ x.gs2.core.sett, v < x.G.n ∧ x.gs2.core.tent v ≠ none := fun v hv =>
    ⟨hgs2.dij.sett_lt v hv, by obtain ⟨d, hd, _⟩ := hgs2.dij.sett_tent v hv; simp [hd]⟩
  have hnd1 : x.gs1.core.sett.Nodup := hgs1.dij.sett_nodup
  have hnd2 : x.gs2.core.sett.Nodup := hgs2.dij.sett_nodup
  sep_step from (x.G.n, graphWAdj x.G, graphWAdj x.Grev, x.gs1.core, x.gs2.core,
    growMeta x.gs1 ++ growMeta x.gs2)
  have hpin := growRead_post_in hctxV.1 h
  have hprev_eq : prevLen = BinPrev.card := hpin.2.2.2.2.2.2.1
  sep_step; sep_step; sep_step; sep_step
  sep_apply (show Assn.list x.c.ctx (x.c.toList x.G x.dEff x.lam) *
    wadjNat x.c.oG x.c.bG x.c.wtG x.G * wadjNat x.c.oRev x.c.bRev x.c.wtRev x.Grev =
    pcReadOnly x.c x.G x.Grev x.dEff x.lam from rfl)
  sep_step
  sep_exists (⟨ballList, prevList, parList, prevLen⟩ : ReadSideOut)
  · simp only [List.set,
      show x.tankPtr + 4 + Bin.card + Bin.card + Bin.card = x.tankPtr + (4 + 3 * Bin.card) by omega]; rfl
  · rw [hprev_eq]; rfl
  · rw [hrev_ball]
    have htot : Kr * (Bin.card + 1) +
        Kc * (seenCard x.G.n x.gs1.core + seenCard x.G.n x.gs2.core + 1) + Ks + 200 ≤
        (Kr + Kc + 10) *
          (Bin.card + seenCard x.G.n x.gs1.core + seenCard x.G.n x.gs2.core + 1) + Ks + 200 := by
      set S := Bin.card + seenCard x.G.n x.gs1.core + seenCard x.G.n x.gs2.core + 1
      have h1 : Kr * (Bin.card + 1) ≤ Kr * S := Nat.mul_le_mul_left _ (by omega)
      have h2 : Kc * (seenCard x.G.n x.gs1.core + seenCard x.G.n x.gs2.core + 1) ≤ Kc * S :=
        Nat.mul_le_mul_left _ (by omega)
      have hsum : (Kr + Kc + 10) * S = Kr * S + Kc * S + 10 * S := by simp only [Nat.add_mul]
      omega
    omega

/-! ## Module -/

def caseHelpersMod : Module String := ⟨[
  ("pcAddInterMarked", fun idx =>
    pcAddInterMarked (idx "markVerts") (idx "addInterRange") (idx "clearVerts")),
  ("pcAddInterMarked2", fun idx =>
    pcAddInterMarked2 (idx "markVerts") (idx "addInterRange") (idx "clearVerts")),
  ("pcRunSmallChild", fun idx =>
    pcRunSmallChild (idx "ssInsertList") (idx "pcRec") (idx "ssClear")),
  ("pcRunLargeChild", fun idx =>
    pcRunLargeChild (idx "ssDeleteList") (idx "pcRec") (idx "ssInsertList")),
  ("pcReadOutSide", fun idx =>
    pcReadOutSide (idx "dijSettledCount") (idx "dijGrowRead") (idx "dijGrowCleanup")),
  ("pcReadInSide", fun idx =>
    pcReadInSide (idx "dijSettledCount") (idx "dijGrowRead") (idx "dijGrowCleanup"))
]⟩

theorem caseHelpersMod_noRand : caseHelpersMod.NoRand := by
  unfold caseHelpersMod
  wram_no_rand

end NegSSSP.PathCover
