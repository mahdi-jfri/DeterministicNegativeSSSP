module

public import NegSSSP.PathCover.Prog.Case2Prep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Case 2 (forward) branch of `PathCover` (`pcCase2Fwd`)

This file implements and verifies the Case 2 forward branch of `PathCover(A)` (Section 4.2 of
arXiv:2511.08551v1), factored into four small stages (each ≤ 4 calls) composed by a 4-call
wrapper:

* `pcCase2FwdPrep` (4 calls: `finInP, readBothP, clnScatP, compMidP`): finishes the in-side
  Dijkstra ball, reads both balls into `rec8`, cleans up `(st1, st2, md)` and scatters parent
  pointers, computes `M = Bout ∩ Bin` and `Vmid = midVertices` into `rec4`, and clears `parOut,
  parIn` back to zero.
* `pcCase2FwdStage1` (3 calls: `diffP, largeP, buildMidP`): computes `S1 = Bin \ BoutPrev` into
  `s1Buf`, runs the large recursive child `HinBar` on `BinBar = A \ BinPrev` (layer 2), and
  constructs `Hmid` directly in the arena (layer 1), recording `[s1Buf, s1Len, nMidLo, nMidHi]`
  in `s1Rec`.
* `pcCase2FwdStage2` (3 calls: `detachP, smallP, mergeP`): detaches `S1`'s buckets, runs the
  small recursive child `HoutTilde` on `S1` (layer 0), and merges the detached buckets back.
* `pcCase2FwdStage3` (2 calls: `interMarkP` ×2): emits the inter-layer edges from `HoutTilde`
  (`[nMidHi, nTHi)`, `forbid = S1`) and `Hmid` (`[nMidLo, nMidHi)`, `forbid = Bin`) into `A`.
* `pcCase2Fwd` (4 calls: `prepP, stage1P, stage2P, stage3P`): composes all four stages and
  assembles `PcRecPostPure` for `layeredProj (G.induce A) [HoutTilde, Hmid, HinBar]`.

All procedures are collected in `case2FwdMod : Module String` with `case2FwdMod_noRand`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std NegSSSP.Graph NegSSSP.Dijkstra NegSSSP.Wram

namespace NegSSSP.PathCover

/-! ## Pure model, set, work, and 3-layer arena-slice helpers for Case 2 (forward) -/

/-- When `Bin ⊆ A`, `(A \ BoutPrev) ∩ Bin = Bin \ BoutPrev`. -/
theorem sdiff_inter_eq_sdiff {A BoutPrev Bin : Finset ℕ} (hBin : Bin ⊆ A) :
    (A \ BoutPrev) ∩ Bin = Bin \ BoutPrev := by
  ext v; simp only [Finset.mem_inter, Finset.mem_sdiff]
  exact ⟨fun ⟨⟨_, h2⟩, h3⟩ => ⟨h3, h2⟩, fun ⟨h3, h2⟩ => ⟨⟨hBin h3, h2⟩, h3⟩⟩

/-- One-step unfolding of `pathCoverInterWorkAt` in Case 2 (forward). -/
theorem interWorkAt_case2_fwd {G : Graph} {d lam : ℝ}
    (chs : List ℕ → PathCoverChoices G d lam) (pos : List ℕ)
    {A : Finset ℕ} (hd : 0 ≤ d) (hA : A ⊆ Finset.range G.n) (hge2 : 2 ≤ A.card)
    (hfwd : G.degSum (outBall G A ((chs pos).pivot A) d (iOut G A ((chs pos).pivot A) d lam)) ≤
      G.degSum (inBall G A ((chs pos).pivot A) d (iIn G A ((chs pos).pivot A) d lam)))
    (hcase2 : ¬ ((G.degSum (outBall G A ((chs pos).pivot A) d
      (iOut G A ((chs pos).pivot A) d lam)) : ℝ) < (1 - eps lam) * (G.degSum A : ℝ))) :
    let ch := chs pos
    let u := ch.pivot A
    let io := iOut G A u d lam
    let ii := iIn G A u d lam
    let Bout := outBall G A u d io
    let BoutBar := A \ outBall G A u d (io - 1)
    let Bin := inBall G A u d ii
    let BinBar := A \ inBall G A u d (ii - 1)
    let Hmid := midGraph G (ch.parOut A) (ch.parIn A) u Bout Bin
    let HoutTilde := pathCoverAt G d lam chs (pos ++ [0]) (BoutBar ∩ Bin)
    let HinBar := pathCoverAt G d lam chs (pos ++ [1]) BinBar
    pathCoverInterWorkAt G d lam chs pos A =
      (layeredInterEdges (G.induce A) [HoutTilde, Hmid, HinBar]).length +
        pathCoverInterWorkAt G d lam chs (pos ++ [0]) (BoutBar ∩ Bin) +
        pathCoverInterWorkAt G d lam chs (pos ++ [1]) BinBar := by
  intro ch u io ii Bout BoutBar Bin BinBar Hmid HoutTilde HinBar
  have hu : u ∈ A := ch.pivot_mem A (Finset.card_pos.1 (by omega))
  have hu_lt : u < G.n := Finset.mem_range.1 (hA hu)
  have hlt1 : (BoutBar ∩ Bin).card < A.card := card_sdiff_outBall_inter_lt hu hu_lt hd
  have hlt2 : BinBar.card < A.card := card_sdiff_inBall_lt hu hu_lt hd
  dsimp only [BoutBar, Bin, BinBar, io, ii] at hlt1 hlt2
  conv_lhs => rw [pathCoverInterWorkAt]
  simp only [show A.card ≠ 0 by omega, show A.card ≠ 1 by omega, ↓reduceIte,
    ch, u, io, ii, Bout, BoutBar, Bin, BinBar, Hmid, HoutTilde, HinBar,
    hfwd, hcase2, hlt1, hlt2, ↓reduceDIte]

/-- Combine model, scan-work, inter-work, call-count, tank-charge, and credit-charge equations
for Case 2 (forward). -/
theorem case2Fwd_combine_eqs {K : ℕ} {G : Graph} {dEff lam : ℕ}
    (hd : 0 ≤ (dEff : ℝ)) {A : Finset ℕ} (hA : A ⊆ Finset.range G.n) (hge2 : 2 ≤ A.card)
    {u : ℕ} {parOutFn parInFn : ℕ → ℕ}
    (chRoot : PathCoverChoices G (dEff : ℝ) (lam : ℝ))
    (hpiv : chRoot.pivot A = u) (hpO : chRoot.parOut A = parOutFn) (hpI : chRoot.parIn A = parInFn)
    (chs0 chs1 : List ℕ → PathCoverChoices G (dEff : ℝ) (lam : ℝ))
    (hfwd : G.degSum (outBall G A u (dEff : ℝ) (iOut G A u (dEff : ℝ) (lam : ℝ))) ≤
      G.degSum (inBall G A u (dEff : ℝ) (iIn G A u (dEff : ℝ) (lam : ℝ))))
    (hcase2 : ¬ ((G.degSum (outBall G A u (dEff : ℝ) (iOut G A u (dEff : ℝ) (lam : ℝ))) : ℝ) <
      (1 - eps (lam : ℝ)) * (G.degSum A : ℝ))) :
    let io := iOut G A u (dEff : ℝ) (lam : ℝ)
    let ii := iIn G A u (dEff : ℝ) (lam : ℝ)
    let Bout := outBall G A u (dEff : ℝ) io
    let BoutBar := A \ outBall G A u (dEff : ℝ) (io - 1)
    let Bin := inBall G A u (dEff : ℝ) ii
    let BinBar := A \ inBall G A u (dEff : ℝ) (ii - 1)
    let S1 := BoutBar ∩ Bin
    let chsAll := combineChoices chRoot chs0 chs1
    let P1 := pathCoverAt G (dEff : ℝ) (lam : ℝ) chs0 [] S1
    let P2 := midGraph G parOutFn parInFn u Bout Bin
    let P3 := pathCoverAt G (dEff : ℝ) (lam : ℝ) chs1 [] BinBar
    pathCoverAt G (dEff : ℝ) (lam : ℝ) chsAll [] A = layeredProj (G.induce A) [P1, P2, P3] ∧
    pathCoverScanWorkAt G (dEff : ℝ) (lam : ℝ) chsAll [] A =
      G.degSum Bout + G.degSum Bin + G.degSum A +
        pathCoverScanWorkAt G (dEff : ℝ) (lam : ℝ) chs0 [] S1 +
        pathCoverScanWorkAt G (dEff : ℝ) (lam : ℝ) chs1 [] BinBar ∧
    pathCoverInterWorkAt G (dEff : ℝ) (lam : ℝ) chsAll [] A =
      (layeredInterEdges (G.induce A) [P1, P2, P3]).length +
        pathCoverInterWorkAt G (dEff : ℝ) (lam : ℝ) chs0 [] S1 +
        pathCoverInterWorkAt G (dEff : ℝ) (lam : ℝ) chs1 [] BinBar ∧
    pathCoverCallsAt G (dEff : ℝ) (lam : ℝ) chsAll [] A =
      1 + pathCoverCallsAt G (dEff : ℝ) (lam : ℝ) chs0 [] S1 +
        pathCoverCallsAt G (dEff : ℝ) (lam : ℝ) chs1 [] BinBar ∧
    pcTankCharge G dEff lam chsAll A =
      64 * (G.degSum Bout + G.degSum Bin + G.degSum A + 1) +
        pcTankCharge G dEff lam chs0 S1 +
        pcTankCharge G dEff lam chs1 BinBar ∧
    pcRecCharge K G dEff lam chsAll A =
      K * (Nat.log 2 G.n + 1) *
        (G.degSum Bout + G.degSum Bin + G.degSum A +
          (layeredInterEdges (G.induce A) [P1, P2, P3]).length + 1) +
        pcRecCharge K G dEff lam chs0 S1 +
        pcRecCharge K G dEff lam chs1 BinBar := by
  intro io ii Bout BoutBar Bin BinBar S1 chsAll P1 P2 P3
  have hroot : (chsAll []).pivot A = u := by simp [chsAll, hpiv]
  have hrootO : (chsAll []).parOut A = parOutFn := by simp [chsAll, hpO]
  have hrootI : (chsAll []).parIn A = parInFn := by simp [chsAll, hpI]
  have hfwd' : G.degSum (outBall G A ((chsAll []).pivot A) (dEff : ℝ)
        (iOut G A ((chsAll []).pivot A) (dEff : ℝ) (lam : ℝ))) ≤
      G.degSum (inBall G A ((chsAll []).pivot A) (dEff : ℝ)
        (iIn G A ((chsAll []).pivot A) (dEff : ℝ) (lam : ℝ))) := by rw [hroot]; exact hfwd
  have hcase2' : ¬ ((G.degSum (outBall G A ((chsAll []).pivot A) (dEff : ℝ)
      (iOut G A ((chsAll []).pivot A) (dEff : ℝ) (lam : ℝ))) : ℝ) <
      (1 - eps (lam : ℝ)) * (G.degSum A : ℝ)) := by rw [hroot]; exact hcase2
  have hP1 : pathCoverAt G (dEff : ℝ) (lam : ℝ) chsAll [0] S1 = P1 := by
    rw [pathCoverAt_shift]; exact pathCoverAt_congr fun _ => rfl
  have hP3 : pathCoverAt G (dEff : ℝ) (lam : ℝ) chsAll [1] BinBar = P3 := by
    rw [pathCoverAt_shift]; exact pathCoverAt_congr fun _ => rfl
  have hsw1 : pathCoverScanWorkAt G (dEff : ℝ) (lam : ℝ) chsAll [0] S1 =
      pathCoverScanWorkAt G (dEff : ℝ) (lam : ℝ) chs0 [] S1 := by
    rw [pathCoverScanWorkAt_shift]; exact pathCoverScanWorkAt_congr fun _ => rfl
  have hsw2 : pathCoverScanWorkAt G (dEff : ℝ) (lam : ℝ) chsAll [1] BinBar =
      pathCoverScanWorkAt G (dEff : ℝ) (lam : ℝ) chs1 [] BinBar := by
    rw [pathCoverScanWorkAt_shift]; exact pathCoverScanWorkAt_congr fun _ => rfl
  have hiw1 : pathCoverInterWorkAt G (dEff : ℝ) (lam : ℝ) chsAll [0] S1 =
      pathCoverInterWorkAt G (dEff : ℝ) (lam : ℝ) chs0 [] S1 := by
    rw [pathCoverInterWorkAt_shift]; exact pathCoverInterWorkAt_congr fun _ => rfl
  have hiw2 : pathCoverInterWorkAt G (dEff : ℝ) (lam : ℝ) chsAll [1] BinBar =
      pathCoverInterWorkAt G (dEff : ℝ) (lam : ℝ) chs1 [] BinBar := by
    rw [pathCoverInterWorkAt_shift]; exact pathCoverInterWorkAt_congr fun _ => rfl
  have hc1 : pathCoverCallsAt G (dEff : ℝ) (lam : ℝ) chsAll [0] S1 =
      pathCoverCallsAt G (dEff : ℝ) (lam : ℝ) chs0 [] S1 := by
    rw [pathCoverCallsAt_shift]; exact pathCoverCallsAt_congr fun _ => rfl
  have hc2 : pathCoverCallsAt G (dEff : ℝ) (lam : ℝ) chsAll [1] BinBar =
      pathCoverCallsAt G (dEff : ℝ) (lam : ℝ) chs1 [] BinBar := by
    rw [pathCoverCallsAt_shift]; exact pathCoverCallsAt_congr fun _ => rfl
  have hu : u ∈ A := by rw [← hroot]; exact (chsAll []).pivot_mem A (Finset.card_pos.1 (by omega))
  have hu_lt : u < G.n := Finset.mem_range.1 (hA hu)
  have hlt1 : ((A \ outBall G A u (dEff : ℝ) (iOut G A u (dEff : ℝ) (lam : ℝ) - 1)) ∩
      inBall G A u (dEff : ℝ) (iIn G A u (dEff : ℝ) (lam : ℝ))).card < A.card :=
    card_sdiff_outBall_inter_lt hu hu_lt hd
  have hlt2 : (A \ inBall G A u (dEff : ℝ) (iIn G A u (dEff : ℝ) (lam : ℝ) - 1)).card < A.card :=
    card_sdiff_inBall_lt hu hu_lt hd
  have hpc : pathCoverAt G (dEff : ℝ) (lam : ℝ) chsAll [] A = layeredProj (G.induce A) [P1, P2, P3] := by
    have h := pathCoverAt_case2_fwd chsAll [] hd hA hge2 hfwd' hcase2'
    simp only [List.nil_append, hroot, hrootO, hrootI] at h
    rwa [hP1, hP3] at h
  have hsw : pathCoverScanWorkAt G (dEff : ℝ) (lam : ℝ) chsAll [] A =
      G.degSum Bout + G.degSum Bin + G.degSum A +
        pathCoverScanWorkAt G (dEff : ℝ) (lam : ℝ) chs0 [] S1 +
        pathCoverScanWorkAt G (dEff : ℝ) (lam : ℝ) chs1 [] BinBar := by
    conv_lhs => rw [pathCoverScanWorkAt]
    simp only [show A.card ≠ 0 by omega, show A.card ≠ 1 by omega, ↓reduceIte, hroot, hfwd,
      hcase2, hlt1, hlt2, ↓reduceDIte, List.nil_append]
    rw [hsw1, hsw2]
  have hiw : pathCoverInterWorkAt G (dEff : ℝ) (lam : ℝ) chsAll [] A =
      (layeredInterEdges (G.induce A) [P1, P2, P3]).length +
        pathCoverInterWorkAt G (dEff : ℝ) (lam : ℝ) chs0 [] S1 +
        pathCoverInterWorkAt G (dEff : ℝ) (lam : ℝ) chs1 [] BinBar := by
    have h := interWorkAt_case2_fwd chsAll [] hd hA hge2 hfwd' hcase2'
    simp only [List.nil_append, hroot, hrootO, hrootI] at h
    rwa [hP1, hP3, hiw1, hiw2] at h
  have hcalls : pathCoverCallsAt G (dEff : ℝ) (lam : ℝ) chsAll [] A =
      1 + pathCoverCallsAt G (dEff : ℝ) (lam : ℝ) chs0 [] S1 +
        pathCoverCallsAt G (dEff : ℝ) (lam : ℝ) chs1 [] BinBar := by
    conv_lhs => rw [pathCoverCallsAt]
    simp only [show A.card ≠ 0 by omega, show A.card ≠ 1 by omega, ↓reduceIte, hroot, hfwd,
      hcase2, hlt1, hlt2, ↓reduceDIte, List.nil_append]
    rw [hc1, hc2]
  have htank : pcTankCharge G dEff lam chsAll A =
      64 * (G.degSum Bout + G.degSum Bin + G.degSum A + 1) +
        pcTankCharge G dEff lam chs0 S1 +
        pcTankCharge G dEff lam chs1 BinBar := by
    unfold pcTankCharge; rw [hsw, hcalls]; ring
  have hrec : pcRecCharge K G dEff lam chsAll A =
      K * (Nat.log 2 G.n + 1) *
        (G.degSum Bout + G.degSum Bin + G.degSum A +
          (layeredInterEdges (G.induce A) [P1, P2, P3]).length + 1) +
        pcRecCharge K G dEff lam chs0 S1 +
        pcRecCharge K G dEff lam chs1 BinBar := by
    unfold pcRecCharge pathCoverWorkAt; rw [hsw, hiw, hcalls]; ring
  exact ⟨hpc, hsw, hiw, hcalls, htank, hrec⟩

/-- Pure 3-layer bridge for Case 2 (forward): combines `P3 = HinBar` at `[n0, n0 + n3)`,
`P2 = Hmid` at `[n0 + n3, n0 + n3 + n2)`, `P1 = HoutTilde` at `[n0 + n3 + n2, n0 + n3 + n2 + n1)`
(with `S1` detached between `P2` and `P1`, then merged back), plus the two `interRangeEdges`
passes `e0` (over `P1`, forbid `S1`) and `e1` (over `P2`, forbid `Bin`) into an `ArenaSlice` for
`layeredProj (G.induce A) [P1, P2, P3]`. -/
theorem layer3_rev_interRange_and_slice {G : Graph} (hGval : G.IsValid) (hGnn : G.IsNonneg)
    {A Bout BoutPrev Bin BinPrev Vmid : Finset ℕ}
    (hAsub : A ⊆ Finset.range G.n)
    (hBout_sub : Bout ⊆ A) (hBoutPrev_sub : BoutPrev ⊆ Bout)
    (hBin_sub : Bin ⊆ A) (hBinPrev_sub : BinPrev ⊆ Bin)
    (hM_sub_Vmid : Bout ∩ Bin ⊆ Vmid) (hVmid_sub : Vmid ⊆ Bout ∪ Bin)
    {P1 P3 : RepProj}
    (hP1_inv : P1.IsValid (G.induce ((A \ BoutPrev) ∩ Bin)) ∧ P1.ProjIn ((A \ BoutPrev) ∩ Bin) ∧
      ∀ v, (P1.rep v).isSome ↔ v ∈ (A \ BoutPrev) ∩ Bin)
    (hP3_inv : P3.IsValid (G.induce (A \ BinPrev)) ∧ P3.ProjIn (A \ BinPrev) ∧
      ∀ v, (P3.rep v).isSome ↔ v ∈ A \ BinPrev)
    {n0 : ℕ} {pis0 newPis3 midList mList s1List newPis1 : List ℕ}
    {newEdges3 newEdges1 : List (ℕ × ℕ × ℕ)}
    {buckets0 buckets3 bucketsDet buckets1 : ℕ → List ℕ}
    {reps0 reps3 reps1 : List ℕ} {σ3 σ1 : ℕ → ℕ}
    (hpis0_len : pis0.length = n0)
    (hbuck0_nil : ∀ v ∈ A, buckets0 v = [])
    (hmid_nd : midList.Nodup) (hmid_set : midList.toFinset = Vmid)
    (hm_nd : mList.Nodup) (hm_set : mList.toFinset = Bout ∩ Bin)
    (hs1_set : s1List.toFinset = (A \ BoutPrev) ∩ Bin)
    (hslice3 : ArenaSlice G (A \ BinPrev) n0 newPis3 newEdges3 buckets0 buckets3 reps0 reps3 P3 σ3)
    (hdet_eq : ∀ v, bucketsDet v =
      if v ∈ s1List then [] else midBuckets (n0 + P3.graph.n) midList buckets3 midList.length v)
    (hslice1 : ArenaSlice G ((A \ BoutPrev) ∩ Bin) (n0 + P3.graph.n + midList.length)
      newPis1 newEdges1 bucketsDet buckets1
      (midRepsArr reps3 (n0 + P3.graph.n) midList mList mList.length) reps1 P1 σ1) :
    let S1 := (A \ BoutPrev) ∩ Bin
    let P2 := compactInduce G Vmid (Bout ∩ Bin)
    let σ2 := fun x => midList.idxOf ((Vmid.sort (· ≤ ·)).getD x 0)
    let pisAll := pis0 ++ newPis3 ++ midList ++ newPis1
    let eMid := midAllEdges G (n0 + P3.graph.n) midList midList.length
    let e0 := interRangeEdges G pisAll reps1 A S1 (n0 + P3.graph.n + P2.graph.n) P1.graph.n
    let e1 := interRangeEdges G pisAll reps1 A Bin (n0 + P3.graph.n) P2.graph.n
    let σ := rev3Bij P1.graph.n P2.graph.n P3.graph.n σ1 σ2 σ3
    let buckets2 := midBuckets (n0 + P3.graph.n) midList buckets3 midList.length
    let bEnd := fun v => if v ∈ s1List then buckets1 v ++ buckets2 v else buckets1 v
    (castEdges (e0 ++ e1)).Perm
      (mapEdgeEnds (fun x => n0 + σ x) (layeredInterEdges (G.induce A) [P1, P2, P3])) ∧
    (e0 ++ e1).length = (layeredInterEdges (G.induce A) [P1, P2, P3]).length ∧
    eMid.length = P2.graph.m ∧
    ArenaSlice G A n0 (newPis3 ++ midList ++ newPis1) (newEdges3 ++ eMid ++ newEdges1 ++ (e0 ++ e1))
      buckets0 bEnd reps0 reps1 (layeredProj (G.induce A) [P1, P2, P3]) σ := by
  intro S1 P2 σ2 pisAll eMid e0 e1 σ buckets2 bEnd
  have hS1_sub : S1 ⊆ A := Finset.Subset.trans Finset.inter_subset_right hBin_sub
  have hBinBar_sub : A \ BinPrev ⊆ A := Finset.sdiff_subset
  have hVmid_subA : Vmid ⊆ A := Finset.Subset.trans hVmid_sub (Finset.union_subset hBout_sub hBin_sub)
  have hVmid_n : Vmid ⊆ Finset.range G.n := Finset.Subset.trans hVmid_subA hAsub
  have hmidSpec := midGraph_arena_spec hGval hGnn hmid_nd hmid_set hm_nd hm_set hM_sub_Vmid hVmid_n
    (n0 + P3.graph.n) buckets3 hslice3.2.2.2.2.2.2.1
  have hP2_len : midList.length = P2.graph.n := hmidSpec.1
  have hσ2 : IsVertexBij P2.graph.n σ2 := hmidSpec.2.1
  have hP2_proj : ∀ x < P2.graph.n, midList.getD (σ2 x) 0 = P2.proj x := hmidSpec.2.2.1
  have hP2_edges : (castEdges eMid).Perm (mapEdgeEnds (fun x => n0 + P3.graph.n + σ2 x) P2.graph.edges) :=
    hmidSpec.2.2.2.1
  have hP2_m : eMid.length = P2.graph.m := by
    have := hP2_edges.length_eq; simpa [castEdges, mapEdgeEnds, Graph.m] using this
  have hP1_A : P1.IsValid (G.induce A) := RepProj.isValid_induce_mono hP1_inv.1 hS1_sub
  have hP2_A : P2.IsValid (G.induce A) :=
    compactInduce_valid hGval hVmid_subA hVmid_n
  have hP3_A : P3.IsValid (G.induce A) := RepProj.isValid_induce_mono hP3_inv.1 hBinBar_sub
  have hP1_inA : P1.ProjIn A := fun x hx => hS1_sub (hP1_inv.2.1 x hx)
  have hP2_inA : P2.ProjIn A := fun x hx =>
    hVmid_subA (compactInduce_projIn G Vmid (Bout ∩ Bin) x hx)
  have hP2_rep_iff : ∀ v, (P2.rep v).isSome ↔ v ∈ Bout ∩ Bin := fun v => by
    by_cases hv : v ∈ Bout ∩ Bin
    · simp [P2, compactInduce_rep_of_mem G hv (hM_sub_Vmid hv), hv]
    · simp [P2, compactInduce_rep_eq_none G (fun h => hv h.1), hv]
  have hS1_eq : S1 = Bin \ BoutPrev := sdiff_inter_eq_sdiff hBin_sub
  have hS1_M_union : S1 ∪ (Bout ∩ Bin) = Bin := by
    ext v; simp only [hS1_eq, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    constructor
    · rintro (⟨h, _⟩ | ⟨_, h⟩) <;> exact h
    · intro hv; by_cases hp : v ∈ BoutPrev
      · exact Or.inr ⟨hBoutPrev_sub hp, hv⟩
      · exact Or.inl ⟨hv, hp⟩
  have h1_iff : ∀ v < G.n, (v ∈ A ∧ v ∉ S1) ↔
      v ∈ A ∧ P1.rep v = none ∧ ((P2.rep v).isSome ∨ (P3.rep v).isSome) := by
    intro v _
    have hr1 := hP1_inv.2.2 v
    have hr2 := hP2_rep_iff v
    have hr3 := hP3_inv.2.2 v
    constructor
    · rintro ⟨hvA, hvS1⟩
      refine ⟨hvA, ?_, ?_⟩
      · cases h : P1.rep v with
        | none => rfl
        | some _ => exact absurd (hr1.1 (by simp [h])) hvS1
      · by_cases hvB : v ∈ Bin
        · left; apply hr2.2
          have : v ∈ S1 ∪ (Bout ∩ Bin) := by rwa [hS1_M_union]
          rcases Finset.mem_union.1 this with h | h
          · exact absurd h hvS1
          · exact h
        · right; apply hr3.2
          exact Finset.mem_sdiff.2 ⟨hvA, fun h => hvB (hBinPrev_sub h)⟩
    · rintro ⟨hvA, hr1n, _⟩
      exact ⟨hvA, fun hvS1 => by have := hr1.2 hvS1; simp [hr1n] at this⟩
  have h2_iff : ∀ v < G.n, (v ∈ A ∧ v ∉ Bin) ↔
      v ∈ A ∧ P1.rep v = none ∧ P2.rep v = none ∧ (P3.rep v).isSome := by
    intro v _
    have hr1 := hP1_inv.2.2 v
    have hr2 := hP2_rep_iff v
    have hr3 := hP3_inv.2.2 v
    constructor
    · rintro ⟨hvA, hvB⟩
      have hvS1 : v ∉ S1 := fun h => hvB (Finset.inter_subset_right h)
      have hvM : v ∉ Bout ∩ Bin := fun h => hvB (Finset.inter_subset_right h)
      refine ⟨hvA, ?_, ?_, hr3.2 (Finset.mem_sdiff.2 ⟨hvA, fun h => hvB (hBinPrev_sub h)⟩)⟩
      · cases h : P1.rep v with
        | none => rfl
        | some _ => exact absurd (hr1.1 (by simp [h])) hvS1
      · cases h : P2.rep v with
        | none => rfl
        | some _ => exact absurd (hr2.1 (by simp [h])) hvM
    · rintro ⟨hvA, hr1n, hr2n, _⟩
      refine ⟨hvA, fun hvB => ?_⟩
      have : v ∈ S1 ∪ (Bout ∩ Bin) := by rwa [hS1_M_union]
      rcases Finset.mem_union.1 this with h | h
      · have := hr1.2 h; simp [hr1n] at this
      · have := hr2.2 h; simp [hr2n] at this
  have hpis1 : ∀ x < P1.graph.n, pisAll.getD (n0 + P3.graph.n + P2.graph.n + σ1 x) 0 = P1.proj x := by
    intro x hx
    have hσ1_lt := hslice1.2.1.1 x hx
    have hlen32 : (pis0 ++ newPis3 ++ midList).length = n0 + P3.graph.n + P2.graph.n := by
      simp [List.length_append, hpis0_len, hslice3.1, hP2_len, Nat.add_assoc]
    have hidx : n0 + P3.graph.n + P2.graph.n + σ1 x < pisAll.length := by
      simp only [pisAll, List.length_append, hpis0_len, hslice3.1, hP2_len, hslice1.1]; omega
    rw [List.getD_eq_getElem _ _ hidx]
    simp only [pisAll]
    rw [List.getElem_append_right (by omega)]
    have hidx_eq : n0 + P3.graph.n + P2.graph.n + σ1 x - (pis0 ++ newPis3 ++ midList).length = σ1 x := by omega
    simp only [hidx_eq]
    have hσ1_len : σ1 x < newPis1.length := hslice1.1.symm ▸ hσ1_lt
    rw [← List.getD_eq_getElem _ 0 hσ1_len]
    exact hslice1.2.2.1 x hx
  have hpis2 : ∀ x < P2.graph.n, pisAll.getD (n0 + P3.graph.n + σ2 x) 0 = P2.proj x := by
    intro x hx
    have hσ2_lt := hσ2.1 x hx
    have hlen3 : (pis0 ++ newPis3).length = n0 + P3.graph.n := by
      simp [List.length_append, hpis0_len, hslice3.1]
    have hidx : n0 + P3.graph.n + σ2 x < pisAll.length := by
      simp only [pisAll, List.length_append, hpis0_len, hslice3.1, hP2_len]; omega
    rw [List.getD_eq_getElem _ _ hidx]
    simp only [pisAll]
    rw [List.getElem_append_left (by simp only [List.length_append, hlen3, hP2_len]; omega),
      List.getElem_append_right (by omega)]
    have hidx_eq : n0 + P3.graph.n + σ2 x - (pis0 ++ newPis3).length = σ2 x := by omega
    simp only [hidx_eq]
    have hσ2_len : σ2 x < midList.length := hP2_len.symm ▸ hσ2_lt
    rw [← List.getD_eq_getElem _ 0 hσ2_len]
    exact hP2_proj x hx
  have hr_val : ∀ v < G.n, match layeredRep [P1, P2, P3] v with
      | some y => reps1.getD v 0 = n0 + σ y
      | none => reps1.getD v 0 = reps0.getD v 0 := by
    intro v hv
    have h1 := hslice1.2.2.2.2.2.2.2 v hv
    have h2 := hmidSpec.2.2.2.2.2.2.2 v hv
    have h3 := hslice3.2.2.2.2.2.2.2 v hv
    cases hr1 : P1.rep v with
    | some x1 =>
      rw [hr1] at h1
      have hx1_lt : x1 < P1.graph.n := (hP1_inv.1.2.2 v x1 hr1).1
      simp only [layeredRep, hr1, σ, rev3Bij, hx1_lt, ↓reduceIte]
      rw [hP2_len] at h1; omega
    | none =>
      rw [hr1] at h1
      cases hr2 : P2.rep v with
      | some x2 =>
        rw [hr2] at h2
        have hx2_lt : x2 < P2.graph.n := (hP2_A.2.2 v x2 hr2).1
        simp only [layeredRep, hr1, hr2, Option.map_some, σ, rev3Bij,
          show ¬ (x2 + P1.graph.n < P1.graph.n) by omega,
          show x2 + P1.graph.n < P1.graph.n + P2.graph.n by omega, ↓reduceIte,
          show x2 + P1.graph.n - P1.graph.n = x2 by omega]
        rw [h1, h2]; dsimp only [σ2]; omega
      | none =>
        rw [hr2] at h2
        cases hr3 : P3.rep v with
        | some x3 =>
          rw [hr3] at h3
          simp only [layeredRep, hr1, hr2, hr3, Option.map_some, σ, rev3Bij,
            show ¬ (x3 + P2.graph.n + P1.graph.n < P1.graph.n) by omega,
            show ¬ (x3 + P2.graph.n + P1.graph.n < P1.graph.n + P2.graph.n) by omega, ↓reduceIte,
            show x3 + P2.graph.n + P1.graph.n - (P1.graph.n + P2.graph.n) = x3 by omega]
          rw [h1, h2, h3]
        | none =>
          rw [hr3] at h3
          simp only [layeredRep, hr1, hr2, hr3, Option.map_none]
          rw [h1, h2, h3]
  have hreps_inter : ∀ v < G.n, ∀ y, layeredRep [P1, P2, P3] v = some y → reps1.getD v 0 = n0 + σ y := by
    intro v hv y hy; have := hr_val v hv; rwa [hy] at this
  have hinter_perm : (castEdges (e0 ++ e1)).Perm
      (mapEdgeEnds (fun x => n0 + σ x) (layeredInterEdges (G.induce A) [P1, P2, P3])) :=
    interRangeEdges_perm_layer3 hGval hGnn hP1_A hP2_A hP3_A hP1_inA hP2_inA
      h1_iff h2_iff hslice1.2.1 hσ2 hslice3.2.1 hpis1 hpis2 hreps_inter
  have hinter_len : (e0 ++ e1).length = (layeredInterEdges (G.induce A) [P1, P2, P3]).length := by
    have := hinter_perm.length_eq; simpa [castEdges, mapEdgeEnds] using this
  -- Bucket invariants for `bEnd`
  have hb2_prop : ∀ v ∈ A, (buckets2 v).Nodup ∧
      ∀ z, z ∈ buckets2 v ↔
        (∃ x < P2.graph.n, P2.proj x = v ∧ z = n0 + P3.graph.n + σ2 x) ∨
        (∃ x < P3.graph.n, P3.proj x = v ∧ z = n0 + σ3 x) := by
    intro v hvA
    have hv_lt : v < G.n := Finset.mem_range.1 (hAsub hvA)
    have hb2_eq := hmidSpec.2.2.2.2.1 v hv_lt
    have hb3_prop : (buckets3 v).Nodup ∧
        ∀ z, z ∈ buckets3 v ↔ ∃ x < P3.graph.n, P3.proj x = v ∧ z = n0 + σ3 x := by
      by_cases hv3 : v ∈ A \ BinPrev
      · exact hslice3.2.2.2.2.1 v hv3
      · rw [hslice3.2.2.2.2.2.1 v hv3, hbuck0_nil v hvA]
        refine ⟨List.nodup_nil, fun z => ⟨by simp, ?_⟩⟩
        rintro ⟨x, hx, rfl, _⟩; exact absurd (hP3_inv.2.1 x hx) hv3
    by_cases hvV : v ∈ Vmid
    · have hvs := Vmid.sort (· ≤ ·)
      have hidx_eq : σ2 ((Vmid.sort (· ≤ ·)).idxOf v) = midList.idxOf v := hmidSpec.2.2.2.2.2.1 v hvV
      have hidx_lt : (Vmid.sort (· ≤ ·)).idxOf v < P2.graph.n := by
        change (Vmid.sort (· ≤ ·)).idxOf v < (Vmid.sort (· ≤ ·)).length
        exact List.idxOf_lt_length_iff.2 ((Finset.mem_sort _).2 hvV)
      have hproj_idx : P2.proj ((Vmid.sort (· ≤ ·)).idxOf v) = v := by
        change (Vmid.sort (· ≤ ·)).getD ((Vmid.sort (· ≤ ·)).idxOf v) 0 = v
        rw [List.getD_eq_getElem _ _ hidx_lt, List.getElem_idxOf hidx_lt]
      have hmid_mem : ∀ z, z = n0 + P3.graph.n + midList.idxOf v ↔
          ∃ x < P2.graph.n, P2.proj x = v ∧ z = n0 + P3.graph.n + σ2 x := by
        intro z; constructor
        · intro hz; exact ⟨(Vmid.sort (· ≤ ·)).idxOf v, hidx_lt, hproj_idx, by rw [hidx_eq]; exact hz⟩
        · rintro ⟨x, hx, hpx, rfl⟩
          have hx_eq : x = (Vmid.sort (· ≤ ·)).idxOf v := by
            have hnd_s : (Vmid.sort (· ≤ ·)).Nodup := Finset.sort_nodup _ _
            have hx_s : (Vmid.sort (· ≤ ·))[x]'hx = v := by
              have := hpx; change (Vmid.sort (· ≤ ·)).getD x 0 = v at this
              rwa [List.getD_eq_getElem _ _ hx] at this
            rw [← hx_s, List.Nodup.idxOf_getElem hnd_s x hx]
          rw [hx_eq, hidx_eq]
      have hnot_b3 : n0 + P3.graph.n + midList.idxOf v ∉ buckets3 v := by
        intro hm; obtain ⟨x, hx, _, heq⟩ := (hb3_prop.2 _).1 hm
        have := hslice3.2.1.1 x hx; omega
      simp only [buckets2, hb2_eq, hvV, ↓reduceIte]
      refine ⟨List.nodup_append.2 ⟨hb3_prop.1, List.nodup_singleton _, fun z hz z' hz' hzz => by
        subst hzz; simp only [List.mem_singleton] at hz'; subst hz'; exact hnot_b3 hz⟩, ?_⟩
      intro z; simp only [List.mem_append, List.mem_singleton, hb3_prop.2, hmid_mem, or_comm]
    · simp only [buckets2, hb2_eq, hvV, ↓reduceIte]
      refine ⟨hb3_prop.1, fun z => ?_⟩
      rw [hb3_prop.2]
      constructor
      · exact Or.inr
      · rintro (⟨x, hx, rfl, _⟩ | h)
        · exact absurd (compactInduce_projIn G Vmid (Bout ∩ Bin) x hx) hvV
        · exact h
  have hb_in : ∀ v ∈ A, (bEnd v).Nodup ∧
      ∀ z, z ∈ bEnd v ↔
        (∃ x < P1.graph.n, P1.proj x = v ∧ z = n0 + P3.graph.n + P2.graph.n + σ1 x) ∨
        (∃ x < P2.graph.n, P2.proj x = v ∧ z = n0 + P3.graph.n + σ2 x) ∨
        (∃ x < P3.graph.n, P3.proj x = v ∧ z = n0 + σ3 x) := by
    intro v hvA
    have hmem_s1 : v ∈ s1List ↔ v ∈ S1 := by rw [← List.mem_toFinset, hs1_set]
    obtain ⟨hnd2, hiff2⟩ := hb2_prop v hvA
    by_cases hv1 : v ∈ S1
    · have hv_s1 : v ∈ s1List := hmem_s1.2 hv1
      obtain ⟨hnd1, hiff1⟩ := hslice1.2.2.2.2.1 v hv1
      rw [hP2_len] at hiff1
      refine ⟨?_, ?_⟩
      · simp only [bEnd, hv_s1, ↓reduceIte]
        rw [List.nodup_append]
        refine ⟨hnd1, hnd2, fun z hz1 z' hz2 hzz => ?_⟩
        subst hzz
        obtain ⟨x1, hx1, _, hz1_eq⟩ := (hiff1 z).1 hz1
        rcases (hiff2 z).1 hz2 with ⟨x2, hx2, _, hz2_eq⟩ | ⟨x3, hx3, _, hz2_eq⟩
        · have := hσ2.1 x2 hx2; omega
        · have := hslice3.2.1.1 x3 hx3; omega
      · intro z; simp only [bEnd, hv_s1, ↓reduceIte, List.mem_append, hiff1, hiff2]
    · have hv_ns1 : v ∉ s1List := fun h => hv1 (hmem_s1.1 h)
      have hb1_eq : buckets1 v = buckets2 v := by
        rw [hslice1.2.2.2.2.2.1 v hv1, hdet_eq v]; simp [hv_ns1, buckets2]
      simp only [bEnd, hv_ns1, ↓reduceIte, hb1_eq]
      refine ⟨hnd2, fun z => ?_⟩
      rw [hiff2]
      constructor
      · exact Or.inr
      · rintro (⟨x, hx, rfl, _⟩ | h)
        · exact absurd (hP1_inv.2.1 x hx) hv1
        · exact h
  have hb_out : ∀ v, v ∉ A → bEnd v = buckets0 v := by
    intro v hvA
    have hv1 : v ∉ S1 := fun h => hvA (hS1_sub h)
    have hv_ns1 : v ∉ s1List := fun h => hv1 (by rwa [← List.mem_toFinset, hs1_set] at h)
    have hv3 : v ∉ A \ BinPrev := fun h => hvA (hBinBar_sub h)
    have hvV : v ∉ Vmid := fun h => hvA (hVmid_subA h)
    have hv_nmid : v ∉ midList := fun h => hvV (hmid_set ▸ List.mem_toFinset.2 h)
    simp only [bEnd, hv_ns1, ↓reduceIte]
    rw [hslice1.2.2.2.2.2.1 v hv1, hdet_eq v]
    simp only [hv_ns1, ↓reduceIte]
    rw [midBuckets_eq hmid_nd buckets3 le_rfl v]
    simp only [List.take_length, hv_nmid, ↓reduceIte]
    exact hslice3.2.2.2.2.2.1 v hv3
  have he1_cast : (castEdges newEdges1).Perm
      (mapEdgeEnds (fun x => n0 + P3.graph.n + P2.graph.n + σ1 x) P1.graph.edges) := by
    have := hslice1.2.2.2.1; rwa [hP2_len] at this
  exact ⟨hinter_perm, hinter_len, hP2_m,
    arenaSlice_layer3_rev hP1_A hP2_A hP3_A hslice1.1 hP2_len hslice3.1
      hslice1.2.1 hσ2 hslice3.2.1 hslice1.2.2.1 hP2_proj hslice3.2.2.1
      he1_cast hP2_edges hslice3.2.2.2.1 hinter_perm
      hb_in hb_out hslice1.2.2.2.2.2.2.1 hr_val⟩

/-! ## Stage 0: `pcCase2FwdPrep` (4 calls: `finIn + readBoth + clnScat + compMid`) -/

/-! ## Case 2 preparation: `pcCase2FwdPrep1` + `pcCase2Prep2` (shared) + `pcCase2FwdPrep` -/

/-- Part 1 of Case 2 (forward) prep: finish in-side Dijkstra and read both balls into `rec8`. -/
wram_def pcCase2FwdPrep1 (finInP readBothP : ℕ) (ctx, state, ssBase) {
  x := finInP(ctx, ssBase)
  rec8 := readBothP(ctx, state)
  return rec8
}

/-- Part 2 of Case 2 prep (shared by forward and backward): clean up `(st1, st2, md)`, scatter
parent arrays, compute `M` and `Vmid` into `rec4`, and clear `parOut, parIn`. -/
wram_def pcCase2Prep2 (clnScatP compMidP : ℕ) (ctx, state, rec8, u) {
  x := clnScatP(ctx, rec8)
  rec4 := compMidP(ctx, state, rec8, u)
  return rec4
}

/-- Prepare Case 2 (forward): calls `pcCase2FwdPrep1` and `pcCase2Prep2`, returning `rec4`. -/
wram_def pcCase2FwdPrep (prep1P prep2P : ℕ) (ctx, state, ssBase, u) {
  rec8 := prep1P(ctx, state, ssBase)
  rec4 := prep2P(ctx, state, rec8, u)
  return rec4
}

structure Case2PrepIn where
  G : Graph
  Grev : Graph
  dEff : ℕ
  lam : ℕ
  nCap : ℕ
  mCap : ℕ
  c : PcCtx
  state : ℕ
  ssBase : ℕ
  A : Finset ℕ
  u : ℕ
  gs1 : GrowSide
  gs2 : GrowSide
  curN : ℕ
  curM : ℕ
  tankPtr : ℕ
  tankRem : ℕ

structure Case2Prep1Out where
  gs2' : GrowSide
  rb : ReadBothOut

structure Case2Prep2In where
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
  rb : ReadBothOut
  curN : ℕ
  curM : ℕ
  tankPtr : ℕ
  tankRem : ℕ

structure Case2PrepOut where
  bOutL : List ℕ
  prevOutL : List ℕ
  bInL : List ℕ
  prevInL : List ℕ
  mList : List ℕ
  midList : List ℕ
  parOutFn : ℕ → ℕ
  parInFn : ℕ → ℕ

def pcCase2FwdPrep1Spec (w : ℕ) : Spec Case2PrepIn where
  pre := fun x args =>
    let bStop := x.lam + 9 * Nat.clog 2 x.G.n
    let Bout := outBall x.G x.A x.u (x.dEff : ℝ) (stopOut x.G x.A x.u x.dEff x.lam bStop)
    let Bin := inBall x.G x.A x.u (x.dEff : ℝ) (stopIn x.G x.A x.u x.dEff x.lam bStop)
    ⌜args = [x.c.ctx, x.state, x.ssBase] ∧
      PcCtxValid w x.G x.Grev x.dEff x.lam x.nCap x.mCap x.c ∧
      x.A ⊆ Finset.range x.G.n ∧ x.u ∈ x.A ∧
      GrowSideInv x.G (graphWAdj x.G) x.A x.u x.dEff x.lam bStop x.gs1 ∧
      GrowSideInv x.G.reverse (graphWAdj x.Grev) x.A x.u x.dEff x.lam bStop x.gs2 ∧
      x.gs1.done = true ∧
      8 + 3 * Bout.card + 3 * Bin.card ≤ x.tankRem ∧
      x.tankPtr + x.tankRem < 2 ^ w⌝ *
      pcReadOnly x.c x.G x.Grev x.dEff x.lam *
      dijState x.c.st1 x.G.n (graphWAdj x.G) x.gs1.core *
      dijState x.c.st2 x.G.n (graphWAdj x.Grev) x.gs2.core *
      Assn.list x.c.md (growMeta x.gs1 ++ growMeta x.gs2) *
      Assn.list x.state [x.curN, x.curM, x.tankPtr] *
      sparseSet x.ssBase x.G.n x.A *
      Assn.list x.tankPtr (List.replicate x.tankRem 0)
  post := fun x args ret => ⨆ (res : Case2Prep1Out),
    let bStop := x.lam + 9 * Nat.clog 2 x.G.n
    let io := iOut x.G x.A x.u (x.dEff : ℝ) (x.lam : ℝ)
    let ii := iIn x.G x.A x.u (x.dEff : ℝ) (x.lam : ℝ)
    let Bout := outBall x.G x.A x.u (x.dEff : ℝ) io
    let BoutPrev := outBall x.G x.A x.u (x.dEff : ℝ) (io - 1)
    let Bin := inBall x.G x.A x.u (x.dEff : ℝ) ii
    let BinPrev := inBall x.G x.A x.u (x.dEff : ℝ) (ii - 1)
    let bOut := x.tankPtr + 8
    let bOutPrev := bOut + Bout.card
    let bParOut := bOutPrev + Bout.card
    let bIn := bParOut + Bout.card
    let bInPrev := bIn + Bin.card
    let bParIn := bInPrev + Bin.card
    let usedRB := 8 + 3 * Bout.card + 3 * Bin.card
    ⌜args = [x.c.ctx, x.state, x.ssBase] ∧ ret = x.tankPtr ∧
      GrowSideInv x.G.reverse (graphWAdj x.Grev) x.A x.u x.dEff x.lam bStop res.gs2' ∧
      res.gs2'.done = true ∧
      res.gs2'.core.accesses = x.G.degSum Bin ∧
      GrowReadPost x.G x.A x.u x.dEff x.lam bStop x.gs1
        res.rb.bOutL res.rb.prevOutL res.rb.parOutL res.rb.lenOutPrev ∧
      GrowReadPost x.G.reverse x.A x.u x.dEff x.lam bStop res.gs2'
        res.rb.bInL res.rb.prevInL res.rb.parInL res.rb.lenInPrev⌝ *
      pcReadOnly x.c x.G x.Grev x.dEff x.lam *
      dijState x.c.st1 x.G.n (graphWAdj x.G) x.gs1.core *
      dijState x.c.st2 x.G.n (graphWAdj x.Grev) res.gs2'.core *
      Assn.list x.c.md (growMeta x.gs1 ++ growMeta res.gs2') *
      Assn.list x.state [x.curN, x.curM, x.tankPtr + usedRB] *
      sparseSet x.ssBase x.G.n x.A *
      Assn.list x.tankPtr [bOut, Bout.card, bOutPrev, BoutPrev.card, bIn, Bin.card, bInPrev, BinPrev.card] *
      Assn.list bOut res.rb.bOutL *
      Assn.list bOutPrev res.rb.prevOutL *
      Assn.list bParOut res.rb.parOutL *
      Assn.list bIn res.rb.bInL *
      Assn.list bInPrev res.rb.prevInL *
      Assn.list bParIn res.rb.parInL *
      Assn.list (x.tankPtr + usedRB) (List.replicate (x.tankRem - usedRB) 0) *
      Assn.gc

def pcCase2Prep2Spec (w : ℕ) : Spec Case2Prep2In where
  pre := fun x args =>
    let bStop := x.lam + 9 * Nat.clog 2 x.G.n
    let io := iOut x.G x.A x.u (x.dEff : ℝ) (x.lam : ℝ)
    let ii := iIn x.G x.A x.u (x.dEff : ℝ) (x.lam : ℝ)
    let Bout := outBall x.G x.A x.u (x.dEff : ℝ) io
    let BoutPrev := outBall x.G x.A x.u (x.dEff : ℝ) (io - 1)
    let Bin := inBall x.G x.A x.u (x.dEff : ℝ) ii
    let BinPrev := inBall x.G x.A x.u (x.dEff : ℝ) (ii - 1)
    let bOut := x.tankPtr + 8
    let bOutPrev := bOut + Bout.card
    let bParOut := bOutPrev + Bout.card
    let bIn := bParOut + Bout.card
    let bInPrev := bIn + Bin.card
    let bParIn := bInPrev + Bin.card
    let usedRB := 8 + 3 * Bout.card + 3 * Bin.card
    let usedPrep := 12 + 6 * Bout.card + 5 * Bin.card
    ⌜args = [x.c.ctx, x.state, x.tankPtr, x.u] ∧
      PcCtxValid w x.G x.Grev x.dEff x.lam x.nCap x.mCap x.c ∧
      x.A ⊆ Finset.range x.G.n ∧ x.u ∈ x.A ∧
      GrowSideInv x.G (graphWAdj x.G) x.A x.u x.dEff x.lam bStop x.gs1 ∧
      GrowSideInv x.G.reverse (graphWAdj x.Grev) x.A x.u x.dEff x.lam bStop x.gs2 ∧
      x.gs1.done = true ∧ x.gs2.done = true ∧
      GrowReadPost x.G x.A x.u x.dEff x.lam bStop x.gs1
        x.rb.bOutL x.rb.prevOutL x.rb.parOutL x.rb.lenOutPrev ∧
      GrowReadPost x.G.reverse x.A x.u x.dEff x.lam bStop x.gs2
        x.rb.bInL x.rb.prevInL x.rb.parInL x.rb.lenInPrev ∧
      usedPrep ≤ x.tankRem ∧
      x.tankPtr + x.tankRem < 2 ^ w⌝ *
      pcReadOnly x.c x.G x.Grev x.dEff x.lam *
      dijState x.c.st1 x.G.n (graphWAdj x.G) x.gs1.core *
      dijState x.c.st2 x.G.n (graphWAdj x.Grev) x.gs2.core *
      Assn.list x.c.md (growMeta x.gs1 ++ growMeta x.gs2) *
      Assn.list x.c.tmpMark (List.replicate x.G.n 0) *
      Assn.list x.c.tmpMark2 (List.replicate x.G.n 0) *
      Assn.list x.c.parOut (List.replicate x.G.n 0) *
      Assn.list x.c.parIn (List.replicate x.G.n 0) *
      Assn.list x.state [x.curN, x.curM, x.tankPtr + usedRB] *
      Assn.list x.tankPtr [bOut, Bout.card, bOutPrev, BoutPrev.card, bIn, Bin.card, bInPrev, BinPrev.card] *
      Assn.list bOut x.rb.bOutL *
      Assn.list bOutPrev x.rb.prevOutL *
      Assn.list bParOut x.rb.parOutL *
      Assn.list bIn x.rb.bInL *
      Assn.list bInPrev x.rb.prevInL *
      Assn.list bParIn x.rb.parInL *
      Assn.list (x.tankPtr + usedRB) (List.replicate (x.tankRem - usedRB) 0)
  post := fun x args ret => ⨆ (res : Case2PrepOut),
    let io := iOut x.G x.A x.u (x.dEff : ℝ) (x.lam : ℝ)
    let ii := iIn x.G x.A x.u (x.dEff : ℝ) (x.lam : ℝ)
    let Bout := outBall x.G x.A x.u (x.dEff : ℝ) io
    let BoutPrev := outBall x.G x.A x.u (x.dEff : ℝ) (io - 1)
    let Bin := inBall x.G x.A x.u (x.dEff : ℝ) ii
    let BinPrev := inBall x.G x.A x.u (x.dEff : ℝ) (ii - 1)
    let M := Bout ∩ Bin
    let Vmid := midVertices res.parOutFn res.parInFn x.u Bout Bin
    let bOut := x.tankPtr + 8
    let bOutPrev := bOut + Bout.card
    let bIn := bOutPrev + Bout.card + Bout.card
    let bInPrev := bIn + Bin.card
    let usedRB := 8 + 3 * Bout.card + 3 * Bin.card
    let rec4 := x.tankPtr + usedRB
    let mBuf := rec4 + 4
    let midBuf := mBuf + Bout.card + Bout.card + Bin.card
    let usedPrep := 12 + 6 * Bout.card + 5 * Bin.card
    ⌜args = [x.c.ctx, x.state, x.tankPtr, x.u] ∧ ret = rec4 ∧
      res.bOutL.Nodup ∧ res.bOutL.toFinset = Bout ∧ res.bOutL.length = Bout.card ∧
      res.prevOutL.Nodup ∧ res.prevOutL.toFinset = BoutPrev ∧ res.prevOutL.length = BoutPrev.card ∧
      res.bInL.Nodup ∧ res.bInL.toFinset = Bin ∧ res.bInL.length = Bin.card ∧
      res.prevInL.Nodup ∧ res.prevInL.toFinset = BinPrev ∧ res.prevInL.length = BinPrev.card ∧
      res.mList.Nodup ∧ res.mList.toFinset = M ∧ res.mList.length = M.card ∧
      res.midList.Nodup ∧ res.midList.toFinset = Vmid ∧ res.midList.length = Vmid.card ∧
      (x.G.induce Bout).IsSPT x.u res.parOutFn ∧ IsParentTree res.parOutFn x.u Bout ∧
      ((x.G.induce Bin).reverse).IsSPT x.u res.parInFn ∧ IsParentTree res.parInFn x.u Bin⌝ *
      pcReadOnly x.c x.G x.Grev x.dEff x.lam *
      pcScratch x.c x.G.n *
      Assn.list x.state [x.curN, x.curM, x.tankPtr + usedPrep] *
      Assn.list x.tankPtr [bOut, Bout.card, bOutPrev, BoutPrev.card, bIn, Bin.card, bInPrev, BinPrev.card] *
      Assn.list bOut res.bOutL *
      Assn.list bOutPrev res.prevOutL *
      Assn.list bIn res.bInL *
      Assn.list bInPrev res.prevInL *
      Assn.list rec4 [mBuf, M.card, midBuf, Vmid.card] *
      Assn.list mBuf res.mList *
      Assn.list midBuf res.midList *
      Assn.list (x.tankPtr + usedPrep) (List.replicate (x.tankRem - usedPrep) 0) *
      Assn.gc

def pcCase2FwdPrepSpec (w : ℕ) : Spec Case2PrepIn where
  pre := fun x args =>
    let bStop := x.lam + 9 * Nat.clog 2 x.G.n
    let Bout := outBall x.G x.A x.u (x.dEff : ℝ) (stopOut x.G x.A x.u x.dEff x.lam bStop)
    let Bin := inBall x.G x.A x.u (x.dEff : ℝ) (stopIn x.G x.A x.u x.dEff x.lam bStop)
    let usedPrep := 12 + 6 * Bout.card + 5 * Bin.card
    ⌜args = [x.c.ctx, x.state, x.ssBase, x.u] ∧
      PcCtxValid w x.G x.Grev x.dEff x.lam x.nCap x.mCap x.c ∧
      x.A ⊆ Finset.range x.G.n ∧ x.u ∈ x.A ∧
      GrowSideInv x.G (graphWAdj x.G) x.A x.u x.dEff x.lam bStop x.gs1 ∧
      GrowSideInv x.G.reverse (graphWAdj x.Grev) x.A x.u x.dEff x.lam bStop x.gs2 ∧
      x.gs1.done = true ∧
      usedPrep ≤ x.tankRem ∧
      x.tankPtr + x.tankRem < 2 ^ w⌝ *
      pcReadOnly x.c x.G x.Grev x.dEff x.lam *
      dijState x.c.st1 x.G.n (graphWAdj x.G) x.gs1.core *
      dijState x.c.st2 x.G.n (graphWAdj x.Grev) x.gs2.core *
      Assn.list x.c.md (growMeta x.gs1 ++ growMeta x.gs2) *
      Assn.list x.c.tmpMark (List.replicate x.G.n 0) *
      Assn.list x.c.tmpMark2 (List.replicate x.G.n 0) *
      Assn.list x.c.parOut (List.replicate x.G.n 0) *
      Assn.list x.c.parIn (List.replicate x.G.n 0) *
      Assn.list x.state [x.curN, x.curM, x.tankPtr] *
      sparseSet x.ssBase x.G.n x.A *
      Assn.list x.tankPtr (List.replicate x.tankRem 0)
  post := fun x args ret => ⨆ (res : Case2PrepOut),
    let io := iOut x.G x.A x.u (x.dEff : ℝ) (x.lam : ℝ)
    let ii := iIn x.G x.A x.u (x.dEff : ℝ) (x.lam : ℝ)
    let Bout := outBall x.G x.A x.u (x.dEff : ℝ) io
    let BoutPrev := outBall x.G x.A x.u (x.dEff : ℝ) (io - 1)
    let Bin := inBall x.G x.A x.u (x.dEff : ℝ) ii
    let BinPrev := inBall x.G x.A x.u (x.dEff : ℝ) (ii - 1)
    let M := Bout ∩ Bin
    let Vmid := midVertices res.parOutFn res.parInFn x.u Bout Bin
    let bOut := x.tankPtr + 8
    let bOutPrev := bOut + Bout.card
    let bIn := bOutPrev + Bout.card + Bout.card
    let bInPrev := bIn + Bin.card
    let usedRB := 8 + 3 * Bout.card + 3 * Bin.card
    let rec4 := x.tankPtr + usedRB
    let mBuf := rec4 + 4
    let midBuf := mBuf + Bout.card + Bout.card + Bin.card
    let usedPrep := 12 + 6 * Bout.card + 5 * Bin.card
    ⌜args = [x.c.ctx, x.state, x.ssBase, x.u] ∧ ret = rec4 ∧
      res.bOutL.Nodup ∧ res.bOutL.toFinset = Bout ∧ res.bOutL.length = Bout.card ∧
      res.prevOutL.Nodup ∧ res.prevOutL.toFinset = BoutPrev ∧ res.prevOutL.length = BoutPrev.card ∧
      res.bInL.Nodup ∧ res.bInL.toFinset = Bin ∧ res.bInL.length = Bin.card ∧
      res.prevInL.Nodup ∧ res.prevInL.toFinset = BinPrev ∧ res.prevInL.length = BinPrev.card ∧
      res.mList.Nodup ∧ res.mList.toFinset = M ∧ res.mList.length = M.card ∧
      res.midList.Nodup ∧ res.midList.toFinset = Vmid ∧ res.midList.length = Vmid.card ∧
      (x.G.induce Bout).IsSPT x.u res.parOutFn ∧ IsParentTree res.parOutFn x.u Bout ∧
      ((x.G.induce Bin).reverse).IsSPT x.u res.parInFn ∧ IsParentTree res.parInFn x.u Bin⌝ *
      pcReadOnly x.c x.G x.Grev x.dEff x.lam *
      pcScratch x.c x.G.n *
      Assn.list x.state [x.curN, x.curM, x.tankPtr + usedPrep] *
      sparseSet x.ssBase x.G.n x.A *
      Assn.list x.tankPtr [bOut, Bout.card, bOutPrev, BoutPrev.card, bIn, Bin.card, bInPrev, BinPrev.card] *
      Assn.list bOut res.bOutL *
      Assn.list bOutPrev res.prevOutL *
      Assn.list bIn res.bInL *
      Assn.list bInPrev res.prevInL *
      Assn.list rec4 [mBuf, M.card, midBuf, Vmid.card] *
      Assn.list mBuf res.mList *
      Assn.list midBuf res.midList *
      Assn.list (x.tankPtr + usedPrep) (List.replicate (x.tankRem - usedPrep) 0) *
      Assn.gc

private theorem pcCase2FwdPrep1_credit_nat
    {Kfin Krb logN degO degI cardO cardI : ℕ}
    (hlogN : 1 ≤ logN) (hcardO : cardO ≤ degO + 1) (hcardI : cardI ≤ degI + 1) :
    Kfin * logN * (degI + 1) + Krb * (cardO + cardI + 1) + 40 ≤
    (Kfin + 4 * Krb + 40) * logN * (degO + degI + 1) := by
  set S := degO + degI + 1
  have hS : 1 ≤ S := by omega
  have h1 : Kfin * logN * (degI + 1) ≤ Kfin * logN * S := Nat.mul_le_mul_left _ (by omega)
  have h2 : Krb * (cardO + cardI + 1) ≤ 4 * Krb * logN * S := by
    have ha : Krb * (cardO + cardI + 1) ≤ 4 * Krb * S := by
      calc _ ≤ Krb * (4 * S) := Nat.mul_le_mul_left _ (by omega)
        _ = 4 * Krb * S := by ring
    exact le_trans ha (mul_le_mul_log hlogN)
  have h40 : 40 ≤ 40 * logN * S := le_mul_log_S hlogN hS
  have hexp : (Kfin + 4 * Krb + 40) * logN * S =
      Kfin * logN * S + 4 * Krb * logN * S + 40 * logN * S := by ring
  omega

attribute [local irreducible] wadjNat offsets targets wTargetsNat outAdj dijState sparseSet pcReadOnly growMeta in
theorem pcCase2FwdPrep1_meets {w : ℕ} {p : Program} {f finInP readBothP Kfin Krb : ℕ}
    (hp : p.procs[f]? = some (pcCase2FwdPrep1 finInP readBothP))
    (hfin : Meets w p finInP ((pcCase2FinishInSpec w).withCost fun x _ =>
      let bStop := x.lam + 9 * Nat.clog 2 x.G.n
      let Bin := inBall x.G x.A x.u (x.dEff : ℝ) (stopIn x.G x.A x.u x.dEff x.lam bStop)
      Kfin * (Nat.log 2 x.G.n + 1) * (x.G.degSum Bin + 1)))
    (hrb : Meets w p readBothP ((pcCase2ReadBothSpec w).withCost fun x _ =>
      let bStop := x.lam + 9 * Nat.clog 2 x.G.n
      let Bout := outBall x.G x.A x.u (x.dEff : ℝ) (stopOut x.G x.A x.u x.dEff x.lam bStop)
      let Bin := inBall x.G x.A x.u (x.dEff : ℝ) (stopIn x.G x.A x.u x.dEff x.lam bStop)
      Krb * (Bout.card + Bin.card + 1))) :
    Meets w p f ((pcCase2FwdPrep1Spec w).withCost fun x _ =>
      let bStop := x.lam + 9 * Nat.clog 2 x.G.n
      let Bout := outBall x.G x.A x.u (x.dEff : ℝ) (stopOut x.G x.A x.u x.dEff x.lam bStop)
      let Bin := inBall x.G x.A x.u (x.dEff : ℝ) (stopIn x.G x.A x.u x.dEff x.lam bStop)
      (Kfin + 4 * Krb + 40) * (Nat.log 2 x.G.n + 1) * (x.G.degSum Bout + x.G.degSum Bin + 1)) := by
  sep_enter x with hctxV hAsub huA hgs1 hgs2 hdone1 hrem hfitT
  have hGval : x.G.IsValid := hctxV.1
  have hlam1 : 1 ≤ x.lam := by have := hctxV.lam_ge_10000; omega
  set bStop := x.lam + 9 * Nat.clog 2 x.G.n
  set io := iOut x.G x.A x.u (x.dEff : ℝ) (x.lam : ℝ)
  set ii := iIn x.G x.A x.u (x.dEff : ℝ) (x.lam : ℝ)
  have hstopO : stopOut x.G x.A x.u x.dEff x.lam bStop = io := stopOut_eq_iOut hlam1
  have hstopI : stopIn x.G x.A x.u x.dEff x.lam bStop = ii := stopIn_eq_iIn hlam1
  set Bout := outBall x.G x.A x.u (x.dEff : ℝ) io
  set Bin := inBall x.G x.A x.u (x.dEff : ℝ) ii
  let finIn : FinishSideIn := ⟨x.G, x.Grev, x.dEff, x.lam, x.nCap, x.mCap, x.c, x.ssBase, x.A, x.u, x.gs1, x.gs2⟩
  sep_step from finIn
  rename GrowSide => gs2'
  have hgs2'_inv : GrowSideInv x.G.reverse (graphWAdj x.Grev) x.A x.u x.dEff x.lam bStop gs2' := by assumption
  have hgs2'_done : gs2'.done = true := by assumption
  have hgs2'_acc : gs2'.core.accesses = x.G.degSum Bin := by
    have h : gs2'.core.accesses = x.G.degSum (inBall x.G x.A x.u (x.dEff : ℝ) (stopIn x.G x.A x.u x.dEff x.lam bStop)) := by assumption
    rwa [hstopI] at h
  let rbIn : ReadSideIn := ⟨x.G, x.Grev, x.dEff, x.lam, x.nCap, x.mCap, x.c, x.state, x.A, x.u,
    x.gs1, gs2', x.curN, x.curM, x.tankPtr, x.tankRem⟩
  sep_step from rbIn
  rename ReadBothOut => rb
  let out : Case2Prep1Out := ⟨gs2', rb⟩
  refine SE.ret (EvalsTo.reg _) rfl rfl ?_
  refine le_trans ?_ (Assn.mul_le_mul_of_le (Assn.le_iSup_of out le_rfl) le_rfl)
  dsimp only [argRegs, List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.getD_some, Expr.size, out, finIn, rbIn]
  sep_entail
  · have hBout_c : Bout.card ≤ x.G.degSum Bout + 1 := card_outBall_le_degSum_add_one hGval
    have hBin_c : Bin.card ≤ x.G.degSum Bin + 1 := card_inBall_le_degSum_add_one hGval
    have htot := pcCase2FwdPrep1_credit_nat (Kfin := Kfin) (Krb := Krb)
      (show 1 ≤ Nat.log 2 x.G.n + 1 by omega) hBout_c hBin_c
    rw [hstopO, hstopI]
    dsimp only [Bout, Bin] at htot ⊢
    omega

attribute [local irreducible] wadjNat offsets targets wTargetsNat outAdj scatterPrefix midVertices dijState pcReadOnly growMeta in
theorem pcCase2Prep2_meets {w : ℕ} {p : Program} {f clnScatP compMidP Kcs Kcm : ℕ}
    (hp : p.procs[f]? = some (pcCase2Prep2 clnScatP compMidP))
    (hcs : Meets w p clnScatP ((pcCase2CleanupScatterSpec w).withCost fun x _ =>
      let io := iOut x.G x.A x.u (x.dEff : ℝ) (x.lam : ℝ)
      let ii := iIn x.G x.A x.u (x.dEff : ℝ) (x.lam : ℝ)
      let Bout := outBall x.G x.A x.u (x.dEff : ℝ) io
      let Bin := inBall x.G x.A x.u (x.dEff : ℝ) ii
      Kcs * (Bout.card + Bin.card + seenCard x.G.n x.gs1.core + seenCard x.G.n x.gs2.core + 1)))
    (hcm : Meets w p compMidP ((pcCase2ComputeMidSpec w).withCost fun x _ =>
      let io := iOut x.G x.A x.u (x.dEff : ℝ) (x.lam : ℝ)
      let ii := iIn x.G x.A x.u (x.dEff : ℝ) (x.lam : ℝ)
      let Bout := outBall x.G x.A x.u (x.dEff : ℝ) io
      let Bin := inBall x.G x.A x.u (x.dEff : ℝ) ii
      Kcm * (Bout.card + Bin.card + 1))) :
    Meets w p f ((pcCase2Prep2Spec w).withCost fun x _ =>
      let io := iOut x.G x.A x.u (x.dEff : ℝ) (x.lam : ℝ)
      let ii := iIn x.G x.A x.u (x.dEff : ℝ) (x.lam : ℝ)
      let Bout := outBall x.G x.A x.u (x.dEff : ℝ) io
      let Bin := inBall x.G x.A x.u (x.dEff : ℝ) ii
      Kcs * (Bout.card + Bin.card + seenCard x.G.n x.gs1.core + seenCard x.G.n x.gs2.core + 1) +
        Kcm * (Bout.card + Bin.card + 1) + 40) := by
  sep_enter x with hctxV hAsub huA hgs1 hgs2 hdone1 hdone2 hpost1 hpost2 hrem hfitT
  have hGval : x.G.IsValid := hctxV.1
  have hlam1 : 1 ≤ x.lam := by have := hctxV.lam_ge_10000; omega
  set bStop := x.lam + 9 * Nat.clog 2 x.G.n
  set io := iOut x.G x.A x.u (x.dEff : ℝ) (x.lam : ℝ)
  set ii := iIn x.G x.A x.u (x.dEff : ℝ) (x.lam : ℝ)
  have hstopO : stopOut x.G x.A x.u x.dEff x.lam bStop = io := stopOut_eq_iOut hlam1
  have hstopI : stopIn x.G x.A x.u x.dEff x.lam bStop = ii := stopIn_eq_iIn hlam1
  set Bout := outBall x.G x.A x.u (x.dEff : ℝ) io
  set BoutPrev := outBall x.G x.A x.u (x.dEff : ℝ) (io - 1)
  set Bin := inBall x.G x.A x.u (x.dEff : ℝ) ii
  set BinPrev := inBall x.G x.A x.u (x.dEff : ℝ) (ii - 1)
  let csIn : CleanupScatterIn := ⟨x.G, x.Grev, x.dEff, x.lam, x.nCap, x.mCap, x.c, x.tankPtr,
    x.A, x.u, x.gs1, x.gs2, x.rb⟩
  have hcs_fit : x.tankPtr + 8 + Bout.card + Bout.card + Bout.card + Bin.card + Bin.card + Bin.card < 2 ^ w := by omega
  sep_step from csIn
  set parOutArr := scatterPrefix (List.replicate x.G.n 0) x.rb.bOutL x.rb.parOutL x.rb.bOutL.length
  set parInArr := scatterPrefix (List.replicate x.G.n 0) x.rb.bInL x.rb.parInL x.rb.bInL.length
  set parOutFn : ℕ → ℕ := fun v => parOutArr.getD v 0
  set parInFn : ℕ → ℕ := fun v => parInArr.getD v 0
  have hpO_len : parOutArr.length = x.G.n := by assumption
  have hpO_z : ∀ v < x.G.n, v ∉ x.rb.bOutL → parOutArr.getD v 0 = 0 := by assumption
  have hsptO : (x.G.induce Bout).IsSPT x.u parOutFn := by assumption
  have hptO : IsParentTree parOutFn x.u Bout := by assumption
  have hpI_len : parInArr.length = x.G.n := by assumption
  have hpI_z : ∀ v < x.G.n, v ∉ x.rb.bInL → parInArr.getD v 0 = 0 := by assumption
  have hsptI : ((x.G.induce Bin).reverse).IsSPT x.u parInFn := by assumption
  have hptI : IsParentTree parInFn x.u Bin := by assumption
  set usedRB := 8 + 3 * Bout.card + 3 * Bin.card
  set usedMid := 4 + 3 * Bout.card + 2 * Bin.card
  set usedPrep := 12 + 6 * Bout.card + 5 * Bin.card
  have hbO_nd : x.rb.bOutL.Nodup := hpost1.2.1
  have hbO_set : x.rb.bOutL.toFinset = Bout := by dsimp only [Bout]; rw [← hstopO]; exact hpost1.2.2.1
  have hpO_nd : x.rb.prevOutL.Nodup := hpost1.2.2.2.2.1
  have hpO_set : x.rb.prevOutL.toFinset = BoutPrev := by dsimp only [BoutPrev]; rw [← hstopO]; exact hpost1.2.2.2.2.2.1
  have hpO_lenL : x.rb.prevOutL.length = BoutPrev.card := by
    rw [← hpO_set, List.toFinset_card_of_nodup hpO_nd]
  have hpi := growRead_post_in hGval hpost2
  have hbI_nd : x.rb.bInL.Nodup := hpi.1
  have hbI_set : x.rb.bInL.toFinset = Bin := by dsimp only [Bin]; rw [← hstopI]; exact hpi.2.1
  have hpI_nd : x.rb.prevInL.Nodup := hpi.2.2.2.1
  have hpI_set : x.rb.prevInL.toFinset = BinPrev := by dsimp only [BinPrev]; rw [← hstopI]; exact hpi.2.2.2.2.1
  have hpI_lenL : x.rb.prevInL.length = BinPrev.card := by
    rw [← hpI_set, List.toFinset_card_of_nodup hpI_nd]
  have hcm_rem : 4 + 3 * Bout.card + 2 * Bin.card ≤ x.tankRem - usedRB := by
    dsimp only [usedRB]; omega
  have hcm_fit : x.tankPtr + usedRB + (x.tankRem - usedRB) < 2 ^ w := by
    dsimp only [usedRB]; omega
  let cmIn : ComputeMidIn := ⟨x.G, x.Grev, x.dEff, x.lam, x.nCap, x.mCap, x.c, x.state, x.tankPtr,
    x.A, x.u, x.rb.bOutL, x.rb.bInL, parOutArr, parInArr, x.curN, x.curM,
    x.tankPtr + usedRB, x.tankRem - usedRB⟩
  sep_step from cmIn
  rename ComputeMidOut => cm
  have hcm_facts : cm.bOutL'.Nodup ∧ cm.bOutL'.toFinset = Bout ∧ cm.bOutL'.length = Bout.card ∧
      cm.bInL'.Nodup ∧ cm.bInL'.toFinset = Bin ∧ cm.bInL'.length = Bin.card ∧
      cm.mList.Nodup ∧ cm.mList.toFinset = Bout ∩ Bin ∧ cm.mList.length = (Bout ∩ Bin).card ∧
      cm.midList.Nodup ∧ cm.midList.toFinset = midVertices parOutFn parInFn x.u Bout Bin ∧
      cm.midList.length = (midVertices parOutFn parInFn x.u Bout Bin).card :=
    ⟨by assumption, by assumption, by assumption, by assumption, by assumption, by assumption,
      by assumption, by assumption, by assumption, by assumption, by assumption, by assumption⟩
  sep_apply (show Assn.list x.c.st1 (List.replicate (dijStateSize x.G.n) 0) *
    Assn.list x.c.st2 (List.replicate (dijStateSize x.G.n) 0) *
    Assn.list x.c.md (List.replicate 6 0) *
    Assn.list x.c.tmpMark (List.replicate x.G.n 0) *
    Assn.list x.c.tmpMark2 (List.replicate x.G.n 0) *
    Assn.list x.c.parOut (List.replicate x.G.n 0) *
    Assn.list x.c.parIn (List.replicate x.G.n 0) = pcScratch x.c x.G.n from rfl)
  sep_apply (show Assn.list x.state [x.curN, x.curM, x.tankPtr + usedRB + usedMid] =
    Assn.list x.state [x.curN, x.curM, x.tankPtr + usedPrep] by
      rw [show x.tankPtr + usedRB + usedMid = x.tankPtr + usedPrep by dsimp only [usedRB, usedMid, usedPrep]; omega])
  sep_apply (show Assn.list (x.tankPtr + usedRB + usedMid) (List.replicate (x.tankRem - usedRB - usedMid) 0) =
    Assn.list (x.tankPtr + usedPrep) (List.replicate (x.tankRem - usedPrep) 0) by
      rw [show x.tankPtr + usedRB + usedMid = x.tankPtr + usedPrep by dsimp only [usedRB, usedMid, usedPrep]; omega,
        show x.tankRem - usedRB - usedMid = x.tankRem - usedPrep by dsimp only [usedRB, usedMid, usedPrep]; omega])
  let out : Case2PrepOut := ⟨cm.bOutL', x.rb.prevOutL, cm.bInL', x.rb.prevInL, cm.mList, cm.midList,
    parOutFn, parInFn⟩
  have hOut_nd1 : out.bOutL.Nodup := hcm_facts.1
  have hOut_s1 : out.bOutL.toFinset = Bout := hcm_facts.2.1
  have hOut_l1 : out.bOutL.length = Bout.card := hcm_facts.2.2.1
  have hOut_nd2 : out.prevOutL.Nodup := hpO_nd
  have hOut_s2 : out.prevOutL.toFinset = BoutPrev := hpO_set
  have hOut_l2 : out.prevOutL.length = BoutPrev.card := hpO_lenL
  have hOut_nd3 : out.bInL.Nodup := hcm_facts.2.2.2.1
  have hOut_s3 : out.bInL.toFinset = Bin := hcm_facts.2.2.2.2.1
  have hOut_l3 : out.bInL.length = Bin.card := hcm_facts.2.2.2.2.2.1
  have hOut_nd4 : out.prevInL.Nodup := hpI_nd
  have hOut_s4 : out.prevInL.toFinset = BinPrev := hpI_set
  have hOut_l4 : out.prevInL.length = BinPrev.card := hpI_lenL
  have hOut_nd5 : out.mList.Nodup := hcm_facts.2.2.2.2.2.2.1
  have hOut_s5 : out.mList.toFinset = Bout ∩ Bin := hcm_facts.2.2.2.2.2.2.2.1
  have hOut_l5 : out.mList.length = (Bout ∩ Bin).card := hcm_facts.2.2.2.2.2.2.2.2.1
  have hOut_nd6 : out.midList.Nodup := hcm_facts.2.2.2.2.2.2.2.2.2.1
  have hOut_s6 : out.midList.toFinset = midVertices out.parOutFn out.parInFn x.u Bout Bin := hcm_facts.2.2.2.2.2.2.2.2.2.2.1
  have hOut_l6 : out.midList.length = (midVertices out.parOutFn out.parInFn x.u Bout Bin).card := hcm_facts.2.2.2.2.2.2.2.2.2.2.2
  have hOut_sptO : (x.G.induce Bout).IsSPT x.u out.parOutFn := hsptO
  have hOut_ptO : IsParentTree out.parOutFn x.u Bout := hptO
  have hOut_sptI : ((x.G.induce Bin).reverse).IsSPT x.u out.parInFn := hsptI
  have hOut_ptI : IsParentTree out.parInFn x.u Bin := hptI
  refine SE.ret (EvalsTo.reg _) rfl rfl ?_
  refine le_trans ?_ (Assn.mul_le_mul_of_le (Assn.le_iSup_of out le_rfl) le_rfl)
  dsimp only [argRegs, List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.getD_some, Expr.size, out, csIn, cmIn, parOutFn, parInFn, usedRB, usedMid, usedPrep]
  sep_entail
  · dsimp only [Bout, Bin, io, ii]; omega

private theorem pcCase2FwdPrep_credit_nat
    {Kp1 Kcs Kcm logN degO degI cardO cardI seen1 seen2 : ℕ}
    (hlogN : 1 ≤ logN)
    (hcardO : cardO ≤ degO + 1) (hcardI : cardI ≤ degI + 1)
    (hseen1 : seen1 ≤ degO + 1) (hseen2 : seen2 ≤ degI + 1) :
    Kp1 * logN * (degO + degI + 1) +
      (Kcs * (cardO + cardI + seen1 + seen2 + 1) + Kcm * (cardO + cardI + 1) + 40) + 40 ≤
    (Kp1 + 6 * Kcs + 4 * Kcm + 80) * logN * (degO + degI + 1) := by
  set S := degO + degI + 1
  have hS : 1 ≤ S := by omega
  have h3 : Kcs * (cardO + cardI + seen1 + seen2 + 1) ≤ 6 * Kcs * logN * S := by
    have ha : Kcs * (cardO + cardI + seen1 + seen2 + 1) ≤ 6 * Kcs * S := by
      calc _ ≤ Kcs * (6 * S) := Nat.mul_le_mul_left _ (by omega)
        _ = 6 * Kcs * S := by ring
    exact le_trans ha (mul_le_mul_log hlogN)
  have h4 : Kcm * (cardO + cardI + 1) ≤ 4 * Kcm * logN * S := by
    have ha : Kcm * (cardO + cardI + 1) ≤ 4 * Kcm * S := by
      calc _ ≤ Kcm * (4 * S) := Nat.mul_le_mul_left _ (by omega)
        _ = 4 * Kcm * S := by ring
    exact le_trans ha (mul_le_mul_log hlogN)
  have h80 : 80 ≤ 80 * logN * S := le_mul_log_S hlogN hS
  have hexp : (Kp1 + 6 * Kcs + 4 * Kcm + 80) * logN * S =
      Kp1 * logN * S + 6 * Kcs * logN * S + 4 * Kcm * logN * S + 80 * logN * S := by ring
  omega

attribute [local irreducible] wadjNat offsets targets wTargetsNat outAdj scatterPrefix midVertices dijState sparseSet pcReadOnly pcScratch growMeta in
theorem pcCase2FwdPrep_meets {w : ℕ} {p : Program}
    {f prep1P prep2P Kp1 Kcs Kcm : ℕ}
    (hp : p.procs[f]? = some (pcCase2FwdPrep prep1P prep2P))
    (hp1 : Meets w p prep1P ((pcCase2FwdPrep1Spec w).withCost fun x _ =>
      let bStop := x.lam + 9 * Nat.clog 2 x.G.n
      let Bout := outBall x.G x.A x.u (x.dEff : ℝ) (stopOut x.G x.A x.u x.dEff x.lam bStop)
      let Bin := inBall x.G x.A x.u (x.dEff : ℝ) (stopIn x.G x.A x.u x.dEff x.lam bStop)
      Kp1 * (Nat.log 2 x.G.n + 1) * (x.G.degSum Bout + x.G.degSum Bin + 1)))
    (hp2 : Meets w p prep2P ((pcCase2Prep2Spec w).withCost fun x _ =>
      let io := iOut x.G x.A x.u (x.dEff : ℝ) (x.lam : ℝ)
      let ii := iIn x.G x.A x.u (x.dEff : ℝ) (x.lam : ℝ)
      let Bout := outBall x.G x.A x.u (x.dEff : ℝ) io
      let Bin := inBall x.G x.A x.u (x.dEff : ℝ) ii
      Kcs * (Bout.card + Bin.card + seenCard x.G.n x.gs1.core + seenCard x.G.n x.gs2.core + 1) +
        Kcm * (Bout.card + Bin.card + 1) + 40)) :
    Meets w p f ((pcCase2FwdPrepSpec w).withCost fun x _ =>
      let bStop := x.lam + 9 * Nat.clog 2 x.G.n
      let Bout := outBall x.G x.A x.u (x.dEff : ℝ) (stopOut x.G x.A x.u x.dEff x.lam bStop)
      let Bin := inBall x.G x.A x.u (x.dEff : ℝ) (stopIn x.G x.A x.u x.dEff x.lam bStop)
      (Kp1 + 6 * Kcs + 4 * Kcm + 80) *
        (Nat.log 2 x.G.n + 1) * (x.G.degSum Bout + x.G.degSum Bin + 1)) := by
  sep_enter x with hctxV hAsub huA hgs1 hgs2 hdone1 hrem hfitT
  have hGval : x.G.IsValid := hctxV.1
  have hlam1 : 1 ≤ x.lam := by have := hctxV.lam_ge_10000; omega
  set bStop := x.lam + 9 * Nat.clog 2 x.G.n
  set io := iOut x.G x.A x.u (x.dEff : ℝ) (x.lam : ℝ)
  set ii := iIn x.G x.A x.u (x.dEff : ℝ) (x.lam : ℝ)
  have hstopO : stopOut x.G x.A x.u x.dEff x.lam bStop = io := stopOut_eq_iOut hlam1
  have hstopI : stopIn x.G x.A x.u x.dEff x.lam bStop = ii := stopIn_eq_iIn hlam1
  set Bout := outBall x.G x.A x.u (x.dEff : ℝ) io
  set Bin := inBall x.G x.A x.u (x.dEff : ℝ) ii
  have hrem_rb : 8 + 3 * (outBall x.G x.A x.u (x.dEff : ℝ) (stopOut x.G x.A x.u x.dEff x.lam bStop)).card +
      3 * (inBall x.G x.A x.u (x.dEff : ℝ) (stopIn x.G x.A x.u x.dEff x.lam bStop)).card ≤ x.tankRem := by
    omega
  sep_step from x
  rename Case2Prep1Out => p1
  have hgs2'_inv : GrowSideInv x.G.reverse (graphWAdj x.Grev) x.A x.u x.dEff x.lam bStop p1.gs2' := by assumption
  have hgs2'_acc : p1.gs2'.core.accesses = x.G.degSum Bin := by assumption
  let p2In : Case2Prep2In := ⟨x.G, x.Grev, x.dEff, x.lam, x.nCap, x.mCap, x.c, x.state,
    x.A, x.u, x.gs1, p1.gs2', p1.rb, x.curN, x.curM, x.tankPtr, x.tankRem⟩
  have hrem_io : 12 + 6 * Bout.card + 5 * Bin.card ≤ x.tankRem := by
    dsimp only [Bout, Bin]; rw [← hstopO, ← hstopI]; exact hrem
  sep_step from p2In
  rename Case2PrepOut => out
  sep_step
  have hBout_c : Bout.card ≤ x.G.degSum Bout + 1 := card_outBall_le_degSum_add_one hGval
  have hBin_c : Bin.card ≤ x.G.degSum Bin + 1 := card_inBall_le_degSum_add_one hGval
  have hseen1 : seenCard x.G.n x.gs1.core ≤ x.G.degSum Bout + 1 := by
    have h1 := hgs1.done_accesses_eq hdone1
    rw [hstopO] at h1
    have h2 : seenCard x.G.n x.gs1.core ≤ x.gs1.core.accesses + 1 := seenCard_le_accesses_add_one hgs1.dij
    dsimp only [Bout] at ⊢; omega
  have hseen2 : seenCard x.G.n p1.gs2'.core ≤ x.G.degSum Bin + 1 :=
    le_trans (seenCard_le_accesses_add_one (G := x.G.reverse) hgs2'_inv.dij) (by omega)
  have htot := pcCase2FwdPrep_credit_nat (Kp1 := Kp1) (Kcs := Kcs) (Kcm := Kcm)
    (show 1 ≤ Nat.log 2 x.G.n + 1 by omega) hBout_c hBin_c hseen1 hseen2
  dsimp only [p2In]
  rw [hstopO, hstopI]
  dsimp only [Bout, Bin, io, ii] at htot ⊢
  omega

/-! ## Shared `arenaBuildMid` wrapper (reused by Case 2 forward and backward) -/

/-- Wrapper around `arenaBuildMid` that unpacks `ctx` and `rec4`, builds `Hmid` in the arena,
and returns the new arena vertex count `nMidHi`. -/
wram_def pcCase2BuildMidWrap (buildMidP : ℕ) (ctx, state, rec4) {
  oG := mem[ctx + 0]
  bG := mem[ctx + 1]
  wtG := mem[ctx + 2]
  tmpMark := mem[ctx + 15]
  piArr := mem[ctx + 19]
  nextArr := mem[ctx + 20]
  headArr := mem[ctx + 21]
  tailArr := mem[ctx + 22]
  repArr := mem[ctx + 23]
  edgeU := mem[ctx + 24]
  edgeV := mem[ctx + 25]
  edgeW := mem[ctx + 26]
  mBuf := mem[rec4 + 0]
  mLen := mem[rec4 + 1]
  midBuf := mem[rec4 + 2]
  midLen := mem[rec4 + 3]
  x := buildMidP(oG, bG, wtG, piArr, nextArr, headArr, tailArr, repArr, edgeU, edgeV, edgeW,
    state, tmpMark, midBuf, midLen, mBuf, mLen)
  nMidHi := mem[state + 0]
  return nMidHi
}

structure BuildMidWrapIn where
  G : Graph
  Grev : Graph
  dEff : ℕ
  lam : ℕ
  nCap : ℕ
  mCap : ℕ
  c : PcCtx
  state : ℕ
  rec4 : ℕ
  mBuf : ℕ
  midBuf : ℕ
  pis : List ℕ
  nexts : List ℕ
  heads : List ℕ
  tails : List ℕ
  reps : List ℕ
  buckets : ℕ → List ℕ
  edges : List (ℕ × ℕ × ℕ)
  tankPtr : ℕ
  midList : List ℕ
  mList : List ℕ

def pcCase2BuildMidWrapSpec (w : ℕ) : Spec BuildMidWrapIn where
  pre := fun x args =>
    ⌜args = [x.c.ctx, x.state, x.rec4] ∧
      PcCtxValid w x.G x.Grev x.dEff x.lam x.nCap x.mCap x.c ∧
      x.nexts.length = x.nCap ∧
      x.reps.length = x.G.n ∧
      ValidBuckets x.G.n x.nexts x.heads x.tails x.buckets ∧
      (∀ u < x.G.n, ∀ z ∈ x.buckets u, z < x.pis.length) ∧
      x.midList.Nodup ∧ (∀ v ∈ x.midList, v < x.G.n) ∧
      x.mList.Nodup ∧ (∀ v ∈ x.mList, v ∈ x.midList) ∧
      x.pis.length + x.midList.length ≤ x.nCap ∧
      x.edges.length + (midAllEdges x.G x.pis.length x.midList x.midList.length).length ≤ x.mCap⌝ *
      pcReadOnly x.c x.G x.Grev x.dEff x.lam *
      pcScratch x.c x.G.n *
      pcArena x.c x.nCap x.mCap x.state x.pis x.nexts x.heads x.tails x.reps x.edges x.tankPtr *
      Assn.list x.rec4 [x.mBuf, x.mList.length, x.midBuf, x.midList.length] *
      Assn.list x.mBuf x.mList *
      Assn.list x.midBuf x.midList
  post := fun x args ret => ⨆ (midRes : MidAllocRes),
    let nMidLo := x.pis.length
    let eMid := midAllEdges x.G nMidLo x.midList x.midList.length
    let reps2 := midRepsArr x.reps nMidLo x.midList x.mList x.mList.length
    let buckets2 := midBuckets nMidLo x.midList x.buckets x.midList.length
    ⌜args = [x.c.ctx, x.state, x.rec4] ∧
      ret = (x.pis ++ x.midList).length ∧
      midRes.nexts.length = x.nCap ∧
      ValidBuckets x.G.n midRes.nexts midRes.heads midRes.tails buckets2 ∧
      (∀ u < x.G.n, ∀ z ∈ buckets2 u, z < (x.pis ++ x.midList).length) ∧
      (∀ z < nMidLo, (∀ v ∈ x.midList, z ∉ x.buckets v) →
        midRes.nexts.getD z 0 = x.nexts.getD z 0)⌝ *
      pcReadOnly x.c x.G x.Grev x.dEff x.lam *
      pcScratch x.c x.G.n *
      pcArena x.c x.nCap x.mCap x.state (x.pis ++ x.midList) midRes.nexts midRes.heads midRes.tails
        reps2 (x.edges ++ eMid) x.tankPtr *
      Assn.list x.rec4 [x.mBuf, x.mList.length, x.midBuf, x.midList.length] *
      Assn.list x.mBuf x.mList *
      Assn.list x.midBuf x.midList *
      Assn.gc

attribute [local irreducible] wadjNat offsets targets wTargetsNat outAdj in
theorem pcCase2BuildMidWrap_meets {w : ℕ} {p : Program} {f buildMidP Kbm : ℕ}
    (hp : p.procs[f]? = some (pcCase2BuildMidWrap buildMidP))
    (hbm : Meets w p buildMidP ((arenaBuildMidSpec w).withCost fun x _ =>
      let G := x.1
      let midVerts := x.2.2.2.2.2.2.2.2.2.2.2.1
      let mVerts := x.2.2.2.2.2.2.2.2.2.2.2.2
      Kbm * (midVerts.length + midDegPrefix G midVerts midVerts.length + mVerts.length + 1))) :
    Meets w p f ((pcCase2BuildMidWrapSpec w).withCost fun x _ =>
      Kbm * (x.midList.length + midDegPrefix x.G x.midList x.midList.length + x.mList.length + 1) + 150) := by
  sep_enter x with hctxV hnlen hrlen hvb hblt hmid_nd hmid_lt hm_nd hm_sub hncap hmcap
  have hGval : x.G.IsValid := hctxV.1
  have hGnn : x.G.IsNonneg := hctxV.2.1
  have hncap_lt : x.nCap < 2 ^ w := hctxV.2.2.2.2.2.2.1
  have hmcap_lt : x.mCap < 2 ^ w := hctxV.2.2.2.2.2.2.2.1
  have hw1 : 1 < 2 ^ w := hctxV.2.2.2.2.2.2.2.2.1
  sep_apply (show pcReadOnly x.c x.G x.Grev x.dEff x.lam =
    Assn.list x.c.ctx (x.c.toList x.G x.dEff x.lam) *
    wadjNat x.c.oG x.c.bG x.c.wtG x.G * wadjNat x.c.oRev x.c.bRev x.c.wtRev x.Grev from rfl)
  sep_apply (show pcScratch x.c x.G.n =
    Assn.list x.c.st1 (List.replicate (dijStateSize x.G.n) 0) *
    Assn.list x.c.st2 (List.replicate (dijStateSize x.G.n) 0) *
    Assn.list x.c.md (List.replicate 6 0) *
    Assn.list x.c.tmpMark (List.replicate x.G.n 0) *
    Assn.list x.c.tmpMark2 (List.replicate x.G.n 0) *
    Assn.list x.c.parOut (List.replicate x.G.n 0) *
    Assn.list x.c.parIn (List.replicate x.G.n 0) from rfl)
  sep_apply (show pcArena x.c x.nCap x.mCap x.state x.pis x.nexts x.heads x.tails x.reps x.edges x.tankPtr =
    Assn.list x.c.piArr (x.pis ++ List.replicate (x.nCap - x.pis.length) 0) *
    Assn.list x.c.nextArr x.nexts * Assn.list x.c.headArr x.heads *
    Assn.list x.c.tailArr x.tails * Assn.list x.c.repArr x.reps *
    Assn.list x.c.edgeU (x.edges.map (·.1) ++ List.replicate (x.mCap - x.edges.length) 0) *
    Assn.list x.c.edgeV (x.edges.map (·.2.1) ++ List.replicate (x.mCap - x.edges.length) 0) *
    Assn.list x.c.edgeW (x.edges.map (·.2.2) ++ List.replicate (x.mCap - x.edges.length) 0) *
    Assn.list x.state [x.pis.length, x.edges.length, x.tankPtr] from rfl)
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  have hoG_v : oG = x.c.oG := by simpa [PcCtx.toList] using hoG
  have hbG_v : bG = x.c.bG := by simpa [PcCtx.toList] using hbG
  have hwtG_v : wtG = x.c.wtG := by simpa [PcCtx.toList] using hwtG
  have htmpMark_v : tmpMark = x.c.tmpMark := by simpa [PcCtx.toList] using htmpMark
  have hpiArr_v : piArr = x.c.piArr := by simpa [PcCtx.toList] using hpiArr
  have hnextArr_v : nextArr = x.c.nextArr := by simpa [PcCtx.toList] using hnextArr
  have hheadArr_v : headArr = x.c.headArr := by simpa [PcCtx.toList] using hheadArr
  have htailArr_v : tailArr = x.c.tailArr := by simpa [PcCtx.toList] using htailArr
  have hrepArr_v : repArr = x.c.repArr := by simpa [PcCtx.toList] using hrepArr
  have hedgeU_v : edgeU = x.c.edgeU := by simpa [PcCtx.toList] using hedgeU
  have hedgeV_v : edgeV = x.c.edgeV := by simpa [PcCtx.toList] using hedgeV
  have hedgeW_v : edgeW = x.c.edgeW := by simpa [PcCtx.toList] using hedgeW
  have hmBuf_v : mBuf = x.mBuf := by simpa using hmBuf
  have hmLen_v : mLen = x.mList.length := by simpa using hmLen
  have hmidBuf_v : midBuf = x.midBuf := by simpa using hmidBuf
  have hmidLen_v : midLen = x.midList.length := by simpa using hmidLen
  subst hoG_v; subst hbG_v; subst hwtG_v; subst htmpMark_v; subst hpiArr_v
  subst hnextArr_v; subst hheadArr_v; subst htailArr_v; subst hrepArr_v
  subst hedgeU_v; subst hedgeV_v; subst hedgeW_v
  subst hmBuf_v; subst hmLen_v; subst hmidBuf_v; subst hmidLen_v
  sep_step from (x.G, x.nCap, x.mCap, x.pis, x.nexts, x.heads, x.tails, x.reps, x.buckets,
    x.edges, x.tankPtr, x.midList, x.mList)
  rename MidAllocRes => midRes
  sep_step
  have hnMidHi_v : nMidHi = (x.pis ++ x.midList).length := by simpa using hnMidHi
  subst hnMidHi_v
  sep_apply (show Assn.list x.c.ctx (x.c.toList x.G x.dEff x.lam) *
    wadjNat x.c.oG x.c.bG x.c.wtG x.G * wadjNat x.c.oRev x.c.bRev x.c.wtRev x.Grev =
    pcReadOnly x.c x.G x.Grev x.dEff x.lam from rfl)
  sep_apply (show Assn.list x.c.st1 (List.replicate (dijStateSize x.G.n) 0) *
    Assn.list x.c.st2 (List.replicate (dijStateSize x.G.n) 0) *
    Assn.list x.c.md (List.replicate 6 0) *
    Assn.list x.c.tmpMark (List.replicate x.G.n 0) *
    Assn.list x.c.tmpMark2 (List.replicate x.G.n 0) *
    Assn.list x.c.parOut (List.replicate x.G.n 0) *
    Assn.list x.c.parIn (List.replicate x.G.n 0) = pcScratch x.c x.G.n from rfl)
  sep_apply (show Assn.list x.c.piArr ((x.pis ++ x.midList) ++ List.replicate (x.nCap - (x.pis ++ x.midList).length) 0) *
    Assn.list x.c.nextArr midRes.nexts * Assn.list x.c.headArr midRes.heads *
    Assn.list x.c.tailArr midRes.tails *
    Assn.list x.c.repArr (midRepsArr x.reps x.pis.length x.midList x.mList x.mList.length) *
    Assn.list x.c.edgeU ((x.edges ++ midAllEdges x.G x.pis.length x.midList x.midList.length).map (·.1) ++
      List.replicate (x.mCap - (x.edges ++ midAllEdges x.G x.pis.length x.midList x.midList.length).length) 0) *
    Assn.list x.c.edgeV ((x.edges ++ midAllEdges x.G x.pis.length x.midList x.midList.length).map (·.2.1) ++
      List.replicate (x.mCap - (x.edges ++ midAllEdges x.G x.pis.length x.midList x.midList.length).length) 0) *
    Assn.list x.c.edgeW ((x.edges ++ midAllEdges x.G x.pis.length x.midList x.midList.length).map (·.2.2) ++
      List.replicate (x.mCap - (x.edges ++ midAllEdges x.G x.pis.length x.midList x.midList.length).length) 0) *
    Assn.list x.state [(x.pis ++ x.midList).length,
      (x.edges ++ midAllEdges x.G x.pis.length x.midList x.midList.length).length, x.tankPtr] =
    pcArena x.c x.nCap x.mCap x.state (x.pis ++ x.midList) midRes.nexts midRes.heads midRes.tails
      (midRepsArr x.reps x.pis.length x.midList x.mList x.mList.length)
      (x.edges ++ midAllEdges x.G x.pis.length x.midList x.midList.length) x.tankPtr from rfl)
  sep_step

/-! ## Stage 1: `pcCase2FwdDiffLarge` + `pcCase2FwdStage1` -/

/-- Part 1 of Stage 1 (forward): computes `S1 = Bin \ BoutPrev` into `s1Buf = s1Rec + 4`,
runs `largeP` on `BinBar = A \ BinPrev` (layer 2), and returns `s1Len`. -/
wram_def pcCase2FwdDiffLarge (diffP largeP : ℕ)
    (ctx, state, ssBase, lenA, degA, framePtr, rec8) {
  bOutPrev := mem[rec8 + 2]
  lenOutPrev := mem[rec8 + 3]
  bIn := mem[rec8 + 4]
  nIn := mem[rec8 + 5]
  bInPrev := mem[rec8 + 6]
  lenInPrev := mem[rec8 + 7]
  tmpMark := mem[ctx + 15]
  s1Rec := mem[state + 2]
  s1Buf := s1Rec + 4
  mem[state + 2] := s1Buf + nIn
  s1Len := diffP(bIn, nIn, bOutPrev, lenOutPrev, tmpMark, s1Buf)
  x := largeP(ctx, state, ssBase, lenA, degA, framePtr, bInPrev, lenInPrev)
  return s1Len
}

/-- Stage 1 of Case 2 (forward): calls `pcCase2FwdDiffLarge` and `pcCase2BuildMidWrap`,
records `[s1Buf, s1Len, nMidLo, nMidHi]` at `s1Rec`, and returns `s1Rec`. -/
wram_def pcCase2FwdStage1 (diffLargeP buildMidWrapP : ℕ)
    (ctx, state, ssBase, lenA, degA, framePtr, rec8, rec4) {
  s1Rec := mem[state + 2]
  s1Len := diffLargeP(ctx, state, ssBase, lenA, degA, framePtr, rec8)
  nMidLo := mem[state + 0]
  nMidHi := buildMidWrapP(ctx, state, rec4)
  s1Buf := s1Rec + 4
  mem[s1Rec + 0] := s1Buf
  mem[s1Rec + 1] := s1Len
  mem[s1Rec + 2] := nMidLo
  mem[s1Rec + 3] := nMidHi
  return s1Rec
}

structure Case2FwdS1In where
  recIn : PcRecIn
  u : ℕ
  prep : Case2PrepOut
  b1 : ℕ

structure Case2FwdDLOut (G : Graph) (dEff lam : ℕ) where
  bInL' : List ℕ
  s1List : List ℕ
  out1 : PcRecOut G dEff lam

structure Case2FwdS1Out (G : Graph) (dEff lam : ℕ) where
  bInL' : List ℕ
  s1List : List ℕ
  out1 : PcRecOut G dEff lam
  midRes : MidAllocRes

def pcCase2FwdDiffLargeSpec (w K N : ℕ) : Spec Case2FwdS1In where
  pre := fun x args =>
    let r := x.recIn
    let io := iOut r.G r.A x.u (r.dEff : ℝ) (r.lam : ℝ)
    let ii := iIn r.G r.A x.u (r.dEff : ℝ) (r.lam : ℝ)
    let Bout := outBall r.G r.A x.u (r.dEff : ℝ) io
    let BoutPrev := outBall r.G r.A x.u (r.dEff : ℝ) (io - 1)
    let Bin := inBall r.G r.A x.u (r.dEff : ℝ) ii
    let BinPrev := inBall r.G r.A x.u (r.dEff : ℝ) (ii - 1)
    let BinBar := r.A \ BinPrev
    let bOut := r.tankPtr0 + 8
    let bOutPrev := bOut + Bout.card
    let bIn := bOutPrev + Bout.card + Bout.card
    let bInPrev := bIn + Bin.card
    let usedPrep := 12 + 6 * Bout.card + 5 * Bin.card
    ⌜args = [r.c.ctx, r.state, r.ssBase, r.A.card, r.G.degSum r.A, r.framePtr, r.tankPtr0] ∧
      PcRecPrePure w K r [r.c.ctx, r.state, r.ssBase, r.A.card, r.G.degSum r.A, r.framePtr] ∧
      r.A.card = N ∧ 2 ≤ r.A.card ∧ x.u ∈ r.A ∧
      r.G.degSum Bout ≤ r.G.degSum Bin ∧
      ¬ ((r.G.degSum Bout : ℝ) < (1 - eps (r.lam : ℝ)) * (r.G.degSum r.A : ℝ)) ∧
      x.prep.prevOutL.Nodup ∧ x.prep.prevOutL.toFinset = BoutPrev ∧ x.prep.prevOutL.length = BoutPrev.card ∧
      x.prep.bInL.Nodup ∧ x.prep.bInL.toFinset = Bin ∧ x.prep.bInL.length = Bin.card ∧
      x.prep.prevInL.Nodup ∧ x.prep.prevInL.toFinset = BinPrev ∧ x.prep.prevInL.length = BinPrev.card ∧
      (r.G.induce Bout).IsSPT x.u x.prep.parOutFn ∧ IsParentTree x.prep.parOutFn x.u Bout ∧
      ((r.G.induce Bin).reverse).IsSPT x.u x.prep.parInFn ∧ IsParentTree x.prep.parInFn x.u Bin ∧
      (∀ chs1, pcRecCharge K r.G r.dEff r.lam chs1 BinBar ≤ x.b1)⌝ *
      pcReadOnly r.c r.G r.Grev r.dEff r.lam *
      pcScratch r.c r.G.n *
      pcArena r.c r.nCap r.mCap r.state r.pis0 r.nexts0 r.heads0 r.tails0 r.reps0 r.edges0
        (r.tankPtr0 + usedPrep) *
      sparseSet r.ssBase r.G.n r.A *
      Assn.list r.framePtr (List.replicate (r.A.card * (3 * r.G.n)) 0) *
      Assn.list r.tankPtr0 [bOut, Bout.card, bOutPrev, BoutPrev.card, bIn, Bin.card, bInPrev, BinPrev.card] *
      Assn.list bOutPrev x.prep.prevOutL *
      Assn.list bIn x.prep.bInL *
      Assn.list bInPrev x.prep.prevInL *
      Assn.list (r.tankPtr0 + usedPrep) (List.replicate (r.tankRem0 - usedPrep) 0) *
      Assn.credits (x.b1 : ℤ)
  post := fun x args ret => ⨆ (dl : Case2FwdDLOut x.recIn.G x.recIn.dEff x.recIn.lam),
    let r := x.recIn
    let io := iOut r.G r.A x.u (r.dEff : ℝ) (r.lam : ℝ)
    let ii := iIn r.G r.A x.u (r.dEff : ℝ) (r.lam : ℝ)
    let Bout := outBall r.G r.A x.u (r.dEff : ℝ) io
    let BoutPrev := outBall r.G r.A x.u (r.dEff : ℝ) (io - 1)
    let Bin := inBall r.G r.A x.u (r.dEff : ℝ) ii
    let BinPrev := inBall r.G r.A x.u (r.dEff : ℝ) (ii - 1)
    let BinBar := r.A \ BinPrev
    let S1 := (r.A \ BoutPrev) ∩ Bin
    let bOut := r.tankPtr0 + 8
    let bOutPrev := bOut + Bout.card
    let bIn := bOutPrev + Bout.card + Bout.card
    let bInPrev := bIn + Bin.card
    let usedPrep := 12 + 6 * Bout.card + 5 * Bin.card
    let s1Rec := r.tankPtr0 + usedPrep
    let s1Buf := s1Rec + 4
    let used1 := usedPrep + 4 + Bin.card + dl.out1.tankUsed
    let r1 : PcRecIn := {
      G := r.G, Grev := r.Grev, dEff := r.dEff, lam := r.lam,
      nCap := r.nCap, mCap := r.mCap, c := r.c, state := r.state,
      ssBase := r.ssBase, framePtr := r.framePtr,
      A := BinBar, pis0 := r.pis0, nexts0 := r.nexts0, heads0 := r.heads0,
      tails0 := r.tails0, reps0 := r.reps0, buckets0 := r.buckets0,
      edges0 := r.edges0, tankPtr0 := r.tankPtr0 + usedPrep + 4 + Bin.card,
      tankRem0 := r.tankRem0 - (usedPrep + 4 + Bin.card), budget := x.b1 }
    ⌜args = [r.c.ctx, r.state, r.ssBase, r.A.card, r.G.degSum r.A, r.framePtr, r.tankPtr0] ∧
      ret = S1.card ∧
      dl.bInL'.Nodup ∧ dl.bInL'.toFinset = Bin ∧ dl.bInL'.length = Bin.card ∧
      dl.s1List.Nodup ∧ dl.s1List.toFinset = S1 ∧ dl.s1List.length = S1.card ∧
      PcRecPostPure K r1 [r.c.ctx, r.state, r.ssBase, BinBar.card, r.G.degSum BinBar, r.framePtr] 0 dl.out1 ∧
      used1 + 2 * S1.card ≤ r.tankRem0⌝ *
      pcReadOnly r.c r.G r.Grev r.dEff r.lam *
      pcScratch r.c r.G.n *
      pcArena r.c r.nCap r.mCap r.state (r.pis0 ++ dl.out1.newPis)
        dl.out1.nexts1 dl.out1.heads1 dl.out1.tails1 dl.out1.reps1
        (r.edges0 ++ dl.out1.newEdges) (r.tankPtr0 + used1) *
      sparseSet r.ssBase r.G.n r.A *
      Assn.list r.framePtr (List.replicate (r.A.card * (3 * r.G.n)) 0) *
      Assn.list r.tankPtr0 [bOut, Bout.card, bOutPrev, BoutPrev.card, bIn, Bin.card, bInPrev, BinPrev.card] *
      Assn.list bIn dl.bInL' *
      Assn.list s1Rec (List.replicate 4 0) *
      Assn.list s1Buf dl.s1List *
      Assn.list (r.tankPtr0 + used1) (List.replicate (r.tankRem0 - used1) 0) *
      Assn.credits ((x.b1 - pcRecCharge K r.G r.dEff r.lam dl.out1.chs BinBar : ℕ) : ℤ) *
      Assn.gc

def pcCase2FwdStage1Spec (w K N : ℕ) : Spec Case2FwdS1In where
  pre := fun x args =>
    let r := x.recIn
    let io := iOut r.G r.A x.u (r.dEff : ℝ) (r.lam : ℝ)
    let ii := iIn r.G r.A x.u (r.dEff : ℝ) (r.lam : ℝ)
    let Bout := outBall r.G r.A x.u (r.dEff : ℝ) io
    let BoutPrev := outBall r.G r.A x.u (r.dEff : ℝ) (io - 1)
    let Bin := inBall r.G r.A x.u (r.dEff : ℝ) ii
    let BinPrev := inBall r.G r.A x.u (r.dEff : ℝ) (ii - 1)
    let BinBar := r.A \ BinPrev
    let M := Bout ∩ Bin
    let Vmid := midVertices x.prep.parOutFn x.prep.parInFn x.u Bout Bin
    let bOut := r.tankPtr0 + 8
    let bOutPrev := bOut + Bout.card
    let bIn := bOutPrev + Bout.card + Bout.card
    let bInPrev := bIn + Bin.card
    let usedRB := 8 + 3 * Bout.card + 3 * Bin.card
    let rec4 := r.tankPtr0 + usedRB
    let mBuf := rec4 + 4
    let midBuf := mBuf + Bout.card + Bout.card + Bin.card
    let usedPrep := 12 + 6 * Bout.card + 5 * Bin.card
    ⌜args = [r.c.ctx, r.state, r.ssBase, r.A.card, r.G.degSum r.A, r.framePtr, r.tankPtr0, rec4] ∧
      PcRecPrePure w K r [r.c.ctx, r.state, r.ssBase, r.A.card, r.G.degSum r.A, r.framePtr] ∧
      r.A.card = N ∧ 2 ≤ r.A.card ∧ x.u ∈ r.A ∧
      r.G.degSum Bout ≤ r.G.degSum Bin ∧
      ¬ ((r.G.degSum Bout : ℝ) < (1 - eps (r.lam : ℝ)) * (r.G.degSum r.A : ℝ)) ∧
      x.prep.prevOutL.Nodup ∧ x.prep.prevOutL.toFinset = BoutPrev ∧ x.prep.prevOutL.length = BoutPrev.card ∧
      x.prep.bInL.Nodup ∧ x.prep.bInL.toFinset = Bin ∧ x.prep.bInL.length = Bin.card ∧
      x.prep.prevInL.Nodup ∧ x.prep.prevInL.toFinset = BinPrev ∧ x.prep.prevInL.length = BinPrev.card ∧
      x.prep.mList.Nodup ∧ x.prep.mList.toFinset = M ∧ x.prep.mList.length = M.card ∧
      x.prep.midList.Nodup ∧ x.prep.midList.toFinset = Vmid ∧ x.prep.midList.length = Vmid.card ∧
      (r.G.induce Bout).IsSPT x.u x.prep.parOutFn ∧ IsParentTree x.prep.parOutFn x.u Bout ∧
      ((r.G.induce Bin).reverse).IsSPT x.u x.prep.parInFn ∧ IsParentTree x.prep.parInFn x.u Bin ∧
      (∀ chs1, pcRecCharge K r.G r.dEff r.lam chs1 BinBar ≤ x.b1)⌝ *
      pcReadOnly r.c r.G r.Grev r.dEff r.lam *
      pcScratch r.c r.G.n *
      pcArena r.c r.nCap r.mCap r.state r.pis0 r.nexts0 r.heads0 r.tails0 r.reps0 r.edges0
        (r.tankPtr0 + usedPrep) *
      sparseSet r.ssBase r.G.n r.A *
      Assn.list r.framePtr (List.replicate (r.A.card * (3 * r.G.n)) 0) *
      Assn.list r.tankPtr0 [bOut, Bout.card, bOutPrev, BoutPrev.card, bIn, Bin.card, bInPrev, BinPrev.card] *
      Assn.list bOutPrev x.prep.prevOutL *
      Assn.list bIn x.prep.bInL *
      Assn.list bInPrev x.prep.prevInL *
      Assn.list rec4 [mBuf, M.card, midBuf, Vmid.card] *
      Assn.list mBuf x.prep.mList *
      Assn.list midBuf x.prep.midList *
      Assn.list (r.tankPtr0 + usedPrep) (List.replicate (r.tankRem0 - usedPrep) 0) *
      Assn.credits (x.b1 : ℤ)
  post := fun x args ret => ⨆ (s1 : Case2FwdS1Out x.recIn.G x.recIn.dEff x.recIn.lam),
    let r := x.recIn
    let io := iOut r.G r.A x.u (r.dEff : ℝ) (r.lam : ℝ)
    let ii := iIn r.G r.A x.u (r.dEff : ℝ) (r.lam : ℝ)
    let Bout := outBall r.G r.A x.u (r.dEff : ℝ) io
    let BoutPrev := outBall r.G r.A x.u (r.dEff : ℝ) (io - 1)
    let Bin := inBall r.G r.A x.u (r.dEff : ℝ) ii
    let BinPrev := inBall r.G r.A x.u (r.dEff : ℝ) (ii - 1)
    let BinBar := r.A \ BinPrev
    let S1 := (r.A \ BoutPrev) ∩ Bin
    let _M := Bout ∩ Bin
    let _Vmid := midVertices x.prep.parOutFn x.prep.parInFn x.u Bout Bin
    let bOut := r.tankPtr0 + 8
    let bOutPrev := bOut + Bout.card
    let bIn := bOutPrev + Bout.card + Bout.card
    let bInPrev := bIn + Bin.card
    let usedRB := 8 + 3 * Bout.card + 3 * Bin.card
    let rec4 := r.tankPtr0 + usedRB
    let mBuf := rec4 + 4
    let _midBuf := mBuf + Bout.card + Bout.card + Bin.card
    let usedPrep := 12 + 6 * Bout.card + 5 * Bin.card
    let s1Rec := r.tankPtr0 + usedPrep
    let s1Buf := s1Rec + 4
    let used1 := usedPrep + 4 + Bin.card + s1.out1.tankUsed
    let nMidLo := (r.pis0 ++ s1.out1.newPis).length
    let nMidHi := (r.pis0 ++ s1.out1.newPis ++ x.prep.midList).length
    let eMid := midAllEdges r.G nMidLo x.prep.midList x.prep.midList.length
    let reps2 := midRepsArr s1.out1.reps1 nMidLo x.prep.midList x.prep.mList x.prep.mList.length
    let buckets2 := midBuckets nMidLo x.prep.midList s1.out1.buckets1 x.prep.midList.length
    let r1 : PcRecIn := {
      G := r.G, Grev := r.Grev, dEff := r.dEff, lam := r.lam,
      nCap := r.nCap, mCap := r.mCap, c := r.c, state := r.state,
      ssBase := r.ssBase, framePtr := r.framePtr,
      A := BinBar, pis0 := r.pis0, nexts0 := r.nexts0, heads0 := r.heads0,
      tails0 := r.tails0, reps0 := r.reps0, buckets0 := r.buckets0,
      edges0 := r.edges0, tankPtr0 := r.tankPtr0 + usedPrep + 4 + Bin.card,
      tankRem0 := r.tankRem0 - (usedPrep + 4 + Bin.card), budget := x.b1 }
    ⌜args = [r.c.ctx, r.state, r.ssBase, r.A.card, r.G.degSum r.A, r.framePtr, r.tankPtr0, rec4] ∧
      ret = s1Rec ∧
      s1.bInL'.Nodup ∧ s1.bInL'.toFinset = Bin ∧ s1.bInL'.length = Bin.card ∧
      s1.s1List.Nodup ∧ s1.s1List.toFinset = S1 ∧ s1.s1List.length = S1.card ∧
      PcRecPostPure K r1 [r.c.ctx, r.state, r.ssBase, BinBar.card, r.G.degSum BinBar, r.framePtr] 0 s1.out1 ∧
      s1.midRes.nexts.length = r.nCap ∧
      ValidBuckets r.G.n s1.midRes.nexts s1.midRes.heads s1.midRes.tails buckets2 ∧
      (∀ u' < r.G.n, ∀ z ∈ buckets2 u', z < nMidHi) ∧
      (∀ z < nMidLo, (∀ v ∈ x.prep.midList, z ∉ s1.out1.buckets1 v) →
        s1.midRes.nexts.getD z 0 = s1.out1.nexts1.getD z 0) ∧
      used1 + 2 * S1.card ≤ r.tankRem0⌝ *
      pcReadOnly r.c r.G r.Grev r.dEff r.lam *
      pcScratch r.c r.G.n *
      pcArena r.c r.nCap r.mCap r.state (r.pis0 ++ s1.out1.newPis ++ x.prep.midList)
        s1.midRes.nexts s1.midRes.heads s1.midRes.tails reps2
        (r.edges0 ++ s1.out1.newEdges ++ eMid) (r.tankPtr0 + used1) *
      sparseSet r.ssBase r.G.n r.A *
      Assn.list r.framePtr (List.replicate (r.A.card * (3 * r.G.n)) 0) *
      Assn.list r.tankPtr0 [bOut, Bout.card, bOutPrev, BoutPrev.card, bIn, Bin.card, bInPrev, BinPrev.card] *
      Assn.list bIn s1.bInL' *
      Assn.list s1Rec [s1Buf, S1.card, nMidLo, nMidHi] *
      Assn.list s1Buf s1.s1List *
      Assn.list (r.tankPtr0 + used1) (List.replicate (r.tankRem0 - used1) 0) *
      Assn.credits ((x.b1 - pcRecCharge K r.G r.dEff r.lam s1.out1.chs BinBar : ℕ) : ℤ) *
      Assn.gc

private theorem pcCase2FwdDL_credit_nat
    {Kdf Klg degO degI cardO cardI cardOP cardIP : ℕ}
    (hcardO : cardO ≤ degO + 1) (hcardI : cardI ≤ degI + 1)
    (hcardOP : cardOP ≤ cardO) (hcardIP : cardIP ≤ cardI) :
    Kdf * (cardI + cardOP + 1) + Klg * (cardIP + 1) + 120 ≤
    (4 * Kdf + 2 * Klg + 120) * (degO + degI + 1) := by
  set S := degO + degI + 1
  have hc1 : Kdf * (cardI + cardOP + 1) ≤ 4 * Kdf * S := by
    calc _ ≤ Kdf * (4 * S) := Nat.mul_le_mul_left _ (by omega)
      _ = 4 * Kdf * S := by ring
  have hc2 : Klg * (cardIP + 1) ≤ 2 * Klg * S := by
    calc _ ≤ Klg * (2 * S) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * Klg * S := by ring
  have hexp : (4 * Kdf + 2 * Klg + 120) * S = 4 * Kdf * S + 2 * Klg * S + 120 * S := by ring
  omega

attribute [local irreducible] wadjNat offsets targets wTargetsNat outAdj scatterPrefix midVertices dijState sparseSet in
theorem pcCase2FwdDiffLarge_meets {w K N : ℕ} {p : Program}
    {f diffP largeP Kdf Klg : ℕ}
    (hp : p.procs[f]? = some (pcCase2FwdDiffLarge diffP largeP))
    (hdf : Meets w p diffP ((setDiffSpec w).withCost fun x _ => Kdf * (x.2.1.card + x.2.2.card + 1)))
    (hlg : Meets w p largeP ((pcRunLargeChildSpec w K N).withCost fun x _ => Klg * (x.prevList.length + 1))) :
    Meets w p f ((pcCase2FwdDiffLargeSpec w K N).withCost fun x _ =>
      let r := x.recIn
      let io := iOut r.G r.A x.u (r.dEff : ℝ) (r.lam : ℝ)
      let ii := iIn r.G r.A x.u (r.dEff : ℝ) (r.lam : ℝ)
      let Bout := outBall r.G r.A x.u (r.dEff : ℝ) io
      let Bin := inBall r.G r.A x.u (r.dEff : ℝ) ii
      (4 * Kdf + 2 * Klg + 120) * (r.G.degSum Bout + r.G.degSum Bin + 1)) := by
  sep_enter ⟨r, u, prep, b1⟩
    with hpre hcardN hcard2 huA hfwd hcase2 hpO_nd hpO_set hpO_len hbI_nd hbI_set hbI_len
      hpI_nd hpI_set hpI_len hsptO hptO hsptI hptI hb1_all
  have hctxV := hpre.2.1
  have hAsub := hpre.2.2.1
  have hnext_len := hpre.2.2.2.1
  have hrep_len := hpre.2.2.2.2.1
  have hvb0 := hpre.2.2.2.2.2.1
  have hbuck_lt0 := hpre.2.2.2.2.2.2.1
  have hbuck_nil0 := hpre.2.2.2.2.2.2.2.1
  have hss_lt := hpre.2.2.2.2.2.2.2.2.1
  have hfp_lt := hpre.2.2.2.2.2.2.2.2.2.1
  have htank_lt := hpre.2.2.2.2.2.2.2.2.2.2.1
  have hboundAll := hpre.2.2.2.2.2.2.2.2.2.2.2
  have hGval : r.G.IsValid := hctxV.1
  have hGnn : r.G.IsNonneg := hctxV.2.1
  have hd_nn : (0 : ℝ) ≤ (r.dEff : ℝ) := Nat.cast_nonneg r.dEff
  have hu_lt : u < r.G.n := Finset.mem_range.1 (hAsub huA)
  set io := iOut r.G r.A u (r.dEff : ℝ) (r.lam : ℝ)
  set ii := iIn r.G r.A u (r.dEff : ℝ) (r.lam : ℝ)
  set Bout := outBall r.G r.A u (r.dEff : ℝ) io
  set BoutPrev := outBall r.G r.A u (r.dEff : ℝ) (io - 1)
  set Bin := inBall r.G r.A u (r.dEff : ℝ) ii
  set BinPrev := inBall r.G r.A u (r.dEff : ℝ) (ii - 1)
  set BinBar := r.A \ BinPrev
  set S1 := (r.A \ BoutPrev) ∩ Bin
  have hBout_sub : Bout ⊆ r.A := outBall_subset_of_mem huA
  have hBoutPrev_sub : BoutPrev ⊆ Bout := outBall_mono hd_nn (Nat.sub_le io 1)
  have hBin_sub : Bin ⊆ r.A := inBall_subset_of_mem huA
  have hBinPrev_sub : BinPrev ⊆ Bin := inBall_mono hd_nn (Nat.sub_le ii 1)
  have hBinBar_sub : BinBar ⊆ r.A := Finset.sdiff_subset
  have hS1_eq : S1 = Bin \ BoutPrev := sdiff_inter_eq_sdiff hBin_sub
  have hBout_c : Bout.card ≤ r.G.degSum Bout + 1 := card_outBall_le_degSum_add_one hGval
  have hBin_c : Bin.card ≤ r.G.degSum Bin + 1 := card_inBall_le_degSum_add_one hGval
  have hBoutPrev_c : BoutPrev.card ≤ Bout.card := Finset.card_le_card hBoutPrev_sub
  have hBinPrev_c : BinPrev.card ≤ Bin.card := Finset.card_le_card hBinPrev_sub
  have hS1_c : S1.card ≤ Bin.card := by rw [hS1_eq]; exact Finset.card_le_card Finset.sdiff_subset
  have hBinBar_lt : BinBar.card < N := by rw [← hcardN]; exact card_sdiff_inBall_lt huA hu_lt hd_nn
  obtain ⟨chRoot, hpiv, hpO_ch, hpI_ch⟩ :
      ∃ ch : PathCoverChoices r.G (r.dEff : ℝ) (r.lam : ℝ),
        ch.pivot r.A = u ∧ ch.parOut r.A = prep.parOutFn ∧ ch.parIn r.A = prep.parInFn :=
    ⟨mkRootChoiceSpt hGnn (r.dEff : ℝ) (r.lam : ℝ) r.A u huA prep.parOutFn prep.parInFn hsptO hsptI,
     mkRootChoiceSpt_eqs hGnn (r.dEff : ℝ) (r.lam : ℝ) r.A u huA prep.parOutFn prep.parInFn hsptO hsptI⟩
  let chsDummy : List ℕ → PathCoverChoices r.G (r.dEff : ℝ) (r.lam : ℝ) := fun _ => chRoot
  have hBout_eq : outBall r.G r.A u (r.dEff : ℝ) (iOut r.G r.A u (r.dEff : ℝ) (r.lam : ℝ)) = Bout := rfl
  have hBoutPrev_eq : outBall r.G r.A u (r.dEff : ℝ) (iOut r.G r.A u (r.dEff : ℝ) (r.lam : ℝ) - 1) = BoutPrev := rfl
  have hBin_eq : inBall r.G r.A u (r.dEff : ℝ) (iIn r.G r.A u (r.dEff : ℝ) (r.lam : ℝ)) = Bin := rfl
  have hBinBar_eq : r.A \ inBall r.G r.A u (r.dEff : ℝ) (iIn r.G r.A u (r.dEff : ℝ) (r.lam : ℝ) - 1) = BinBar := rfl
  have hS1_eq' : (r.A \ BoutPrev) ∩ Bin = S1 := rfl
  have hbound1 : ∀ chs1,
      r.pis0.length + (pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) chs1 [] BinBar).graph.n ≤ r.nCap ∧
      r.edges0.length + (pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) chs1 [] BinBar).graph.m ≤ r.mCap ∧
      16 + 6 * Bout.card + 8 * Bin.card + pcTankCharge r.G r.dEff r.lam chs1 BinBar ≤ r.tankRem0 := by
    intro chs1
    have hcomb := case2Fwd_combine_eqs (K := K) hd_nn hAsub hcard2 chRoot hpiv hpO_ch hpI_ch
      chsDummy chs1 hfwd hcase2
    simp only [hBout_eq, hBoutPrev_eq, hBin_eq, hBinBar_eq, hS1_eq'] at hcomb
    have hb := hboundAll (combineChoices chRoot chsDummy chs1)
    have hN : (pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) chs1 [] BinBar).graph.n ≤
        (pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) (combineChoices chRoot chsDummy chs1) [] r.A).graph.n := by
      rw [hcomb.1]; simp [layeredProj, layeredN]; omega
    have hM : (pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) chs1 [] BinBar).graph.m ≤
        (pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) (combineChoices chRoot chsDummy chs1) [] r.A).graph.m := by
      rw [hcomb.1]; simp [layeredProj, Graph.m, layeredIntraEdges, List.range_succ]; omega
    have hT := hb.2.2.1; rw [hcomb.2.2.2.2.1] at hT
    exact ⟨by omega, by omega, by omega⟩
  set usedPrep := 12 + 6 * Bout.card + 5 * Bin.card
  set s1Rec := r.tankPtr0 + usedPrep
  set s1BufPtr := s1Rec + 4
  have hrem_s1 : 4 + Bin.card ≤ r.tankRem0 - usedPrep := by
    have := (hbound1 chsDummy).2.2; dsimp only [usedPrep]; omega
  sep_apply (show pcReadOnly r.c r.G r.Grev r.dEff r.lam =
    Assn.list r.c.ctx (r.c.toList r.G r.dEff r.lam) *
    wadjNat r.c.oG r.c.bG r.c.wtG r.G * wadjNat r.c.oRev r.c.bRev r.c.wtRev r.Grev from rfl)
  sep_apply (show pcScratch r.c r.G.n =
    Assn.list r.c.st1 (List.replicate (dijStateSize r.G.n) 0) *
    Assn.list r.c.st2 (List.replicate (dijStateSize r.G.n) 0) *
    Assn.list r.c.md (List.replicate 6 0) *
    Assn.list r.c.tmpMark (List.replicate r.G.n 0) *
    Assn.list r.c.tmpMark2 (List.replicate r.G.n 0) *
    Assn.list r.c.parOut (List.replicate r.G.n 0) *
    Assn.list r.c.parIn (List.replicate r.G.n 0) from rfl)
  sep_apply (show pcArena r.c r.nCap r.mCap r.state r.pis0 r.nexts0 r.heads0 r.tails0 r.reps0
      r.edges0 s1Rec =
    Assn.list r.c.piArr (r.pis0 ++ List.replicate (r.nCap - r.pis0.length) 0) *
    Assn.list r.c.nextArr r.nexts0 * Assn.list r.c.headArr r.heads0 *
    Assn.list r.c.tailArr r.tails0 * Assn.list r.c.repArr r.reps0 *
    Assn.list r.c.edgeU (r.edges0.map (·.1) ++ List.replicate (r.mCap - r.edges0.length) 0) *
    Assn.list r.c.edgeV (r.edges0.map (·.2.1) ++ List.replicate (r.mCap - r.edges0.length) 0) *
    Assn.list r.c.edgeW (r.edges0.map (·.2.2) ++ List.replicate (r.mCap - r.edges0.length) 0) *
    Assn.list r.state [r.pis0.length, r.edges0.length, s1Rec] from rfl)
  sep_apply list_replicate_zero_carve s1Rec (4 + Bin.card) (r.tankRem0 - usedPrep) hrem_s1
  sep_apply list_replicate_split s1Rec 4 Bin.card
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  have hbOutPrev_v : bOutPrev = r.tankPtr0 + 8 + Bout.card := by simpa using hbOutPrev
  have hlenOutPrev_v : lenOutPrev = BoutPrev.card := by simpa using hlenOutPrev
  have hbIn_v : bIn = r.tankPtr0 + 8 + Bout.card + Bout.card + Bout.card := by simpa using hbIn
  have hnIn_v : nIn = Bin.card := by simpa using hnIn
  have hbInPrev_v : bInPrev = r.tankPtr0 + 8 + Bout.card + Bout.card + Bout.card + Bin.card := by simpa using hbInPrev
  have hlenInPrev_v : lenInPrev = BinPrev.card := by simpa using hlenInPrev
  have htmpMark_v : tmpMark = r.c.tmpMark := by simpa [PcCtx.toList] using htmpMark
  have hs1Rec_v : s1Rec_1 = s1Rec := by simpa using hs1Rec_1
  subst hbOutPrev_v; subst hlenOutPrev_v; subst hbIn_v; subst hnIn_v
  subst hbInPrev_v; subst hlenInPrev_v; subst htmpMark_v; subst hs1Rec_v
  have hs1Rec_fit : s1Rec + 4 < 2 ^ w := by dsimp only [s1Rec, usedPrep]; omega
  have hs1Buf_fit : s1BufPtr + Bin.card < 2 ^ w := by dsimp only [s1BufPtr, s1Rec, usedPrep]; omega
  sep_step
  sep_step
  -- Call 1: `setDiff`
  sep_apply list_le_vset (a := r.tankPtr0 + 8 + Bout.card + Bout.card + Bout.card)
    (⟨hbI_nd, hbI_set⟩ : IsVertList Bin prep.bInL)
  sep_apply list_le_vset (a := r.tankPtr0 + 8 + Bout.card)
    (⟨hpO_nd, hpO_set⟩ : IsVertList BoutPrev prep.prevOutL)
  have hBin_n : Bin ⊆ Finset.range r.G.n := Finset.Subset.trans hBin_sub hAsub
  have hBoutPrev_n : BoutPrev ⊆ Finset.range r.G.n :=
    Finset.Subset.trans (Finset.Subset.trans hBoutPrev_sub hBout_sub) hAsub
  sep_step from (r.G.n, Bin, BoutPrev)
  have hs1Len_v : s1Len = S1.card := by rw [hs1Len, hS1_eq]
  subst hs1Len_v
  sep_apply (show vset (r.tankPtr0 + 8 + Bout.card + Bout.card + Bout.card) Bin =
    ⨆ l : List ℕ, ⌜IsVertList Bin l⌝ * Assn.list (r.tankPtr0 + 8 + Bout.card + Bout.card + Bout.card) l from rfl)
  rename List ℕ => bInL'
  have hbIn'_iv : IsVertList Bin bInL' := by assumption
  sep_apply (show vset s1BufPtr (Bin \ BoutPrev) =
    ⨆ l : List ℕ, ⌜IsVertList S1 l⌝ * Assn.list s1BufPtr l by rw [hS1_eq]; rfl)
  rename List ℕ => s1List
  have hs1_iv : IsVertList S1 s1List := by assumption
  -- Repack for `largeP`
  sep_apply (show Assn.list r.c.ctx (r.c.toList r.G r.dEff r.lam) *
    wadjNat r.c.oG r.c.bG r.c.wtG r.G * wadjNat r.c.oRev r.c.bRev r.c.wtRev r.Grev =
    pcReadOnly r.c r.G r.Grev r.dEff r.lam from rfl)
  sep_apply (show Assn.list r.c.st1 (List.replicate (dijStateSize r.G.n) 0) *
    Assn.list r.c.st2 (List.replicate (dijStateSize r.G.n) 0) *
    Assn.list r.c.md (List.replicate 6 0) *
    Assn.list r.c.tmpMark (List.replicate r.G.n 0) *
    Assn.list r.c.tmpMark2 (List.replicate r.G.n 0) *
    Assn.list r.c.parOut (List.replicate r.G.n 0) *
    Assn.list r.c.parIn (List.replicate r.G.n 0) = pcScratch r.c r.G.n from rfl)
  sep_apply (show Assn.list r.state ([r.pis0.length, r.edges0.length, s1Rec].set 2 (s1BufPtr + Bin.card)) =
    Assn.list r.state [r.pis0.length, r.edges0.length, r.tankPtr0 + usedPrep + 4 + Bin.card] by
      simp only [List.set, s1BufPtr, s1Rec, Nat.add_assoc])
  sep_apply (show Assn.list (s1Rec + (4 + Bin.card)) (List.replicate (r.tankRem0 - usedPrep - (4 + Bin.card)) 0) =
    Assn.list (r.tankPtr0 + usedPrep + 4 + Bin.card) (List.replicate (r.tankRem0 - (usedPrep + 4 + Bin.card)) 0) by
      rw [show s1Rec + (4 + Bin.card) = r.tankPtr0 + usedPrep + 4 + Bin.card by dsimp only [s1Rec]; omega,
        show r.tankRem0 - usedPrep - (4 + Bin.card) = r.tankRem0 - (usedPrep + 4 + Bin.card) by omega])
  sep_apply (show Assn.list r.c.piArr (r.pis0 ++ List.replicate (r.nCap - r.pis0.length) 0) *
    Assn.list r.c.nextArr r.nexts0 * Assn.list r.c.headArr r.heads0 *
    Assn.list r.c.tailArr r.tails0 * Assn.list r.c.repArr r.reps0 *
    Assn.list r.c.edgeU (r.edges0.map (·.1) ++ List.replicate (r.mCap - r.edges0.length) 0) *
    Assn.list r.c.edgeV (r.edges0.map (·.2.1) ++ List.replicate (r.mCap - r.edges0.length) 0) *
    Assn.list r.c.edgeW (r.edges0.map (·.2.2) ++ List.replicate (r.mCap - r.edges0.length) 0) *
    Assn.list r.state [r.pis0.length, r.edges0.length, r.tankPtr0 + usedPrep + 4 + Bin.card] =
    pcArena r.c r.nCap r.mCap r.state r.pis0 r.nexts0 r.heads0 r.tails0 r.reps0 r.edges0
      (r.tankPtr0 + usedPrep + 4 + Bin.card) from rfl)
  -- Split frame for `largeP`
  have hfp_split : r.A.card * (3 * r.G.n) = BinBar.card * (3 * r.G.n) + (r.A.card - BinBar.card) * (3 * r.G.n) := by
    have : BinBar.card ≤ r.A.card := Finset.card_le_card hBinBar_sub
    calc r.A.card * (3 * r.G.n) = (BinBar.card + (r.A.card - BinBar.card)) * (3 * r.G.n) := by rw [Nat.add_sub_of_le this]
      _ = BinBar.card * (3 * r.G.n) + (r.A.card - BinBar.card) * (3 * r.G.n) := Nat.add_mul ..
  sep_apply (congrArg (fun k => Assn.list r.framePtr (List.replicate k 0)) hfp_split)
  sep_apply list_replicate_split r.framePtr (BinBar.card * (3 * r.G.n)) ((r.A.card - BinBar.card) * (3 * r.G.n))
  let r1 : PcRecIn := {
    G := r.G, Grev := r.Grev, dEff := r.dEff, lam := r.lam,
    nCap := r.nCap, mCap := r.mCap, c := r.c, state := r.state,
    ssBase := r.ssBase, framePtr := r.framePtr,
    A := BinBar, pis0 := r.pis0, nexts0 := r.nexts0, heads0 := r.heads0,
    tails0 := r.tails0, reps0 := r.reps0, buckets0 := r.buckets0,
    edges0 := r.edges0, tankPtr0 := r.tankPtr0 + usedPrep + 4 + Bin.card,
    tankRem0 := r.tankRem0 - (usedPrep + 4 + Bin.card), budget := b1 }
  have hr1_pre : PcRecPrePure w K r1 [r.c.ctx, r.state, r.ssBase, BinBar.card, r.G.degSum BinBar, r.framePtr] := by
    refine ⟨rfl, hctxV, Finset.Subset.trans hBinBar_sub hAsub, hnext_len, hrep_len,
      hvb0, hbuck_lt0, fun v hv => hbuck_nil0 v (hBinBar_sub hv), hss_lt, ?_, ?_, ?_⟩
    · dsimp only [r1]
      have : BinBar.card * (3 * r.G.n) ≤ r.A.card * (3 * r.G.n) := Nat.mul_le_mul_right _ (Finset.card_le_card hBinBar_sub)
      omega
    · dsimp only [r1]; dsimp only [usedPrep]; omega
    · intro chs1
      obtain ⟨h1, h2, h3⟩ := hbound1 chs1
      dsimp only [r1, usedPrep]
      exact ⟨by omega, by omega, by omega, hb1_all chs1⟩
  let lgIn : LargeChildIn := ⟨r1, r.A, prep.prevInL⟩
  have hlg_eq : BinPrev.card = lgIn.prevList.length := hpI_len.symm
  have hlg_sub : lgIn.prevList.toFinset ⊆ lgIn.parentA := by
    dsimp only [lgIn]; rw [hpI_set]; exact Finset.Subset.trans hBinPrev_sub hBin_sub
  have hlg_A : lgIn.recIn.A = lgIn.parentA \ lgIn.prevList.toFinset := by
    dsimp only [lgIn, r1, BinBar]; rw [hpI_set]
  sep_step from lgIn
  rename PcRecOut _ _ _ => out1
  have hout1_post : PcRecPostPure K r1 [r.c.ctx, r.state, r.ssBase, BinBar.card, r.G.degSum BinBar, r.framePtr] 0 out1 := by assumption
  sep_apply (list_replicate_split r.framePtr (BinBar.card * (3 * r.G.n)) ((r.A.card - BinBar.card) * (3 * r.G.n))).symm
  sep_apply (congrArg (fun k => Assn.list r.framePtr (List.replicate k 0)) hfp_split.symm)
  set used1 := usedPrep + 4 + Bin.card + out1.tankUsed
  have hused1_fit : used1 + 2 * S1.card ≤ r.tankRem0 := by
    have ht1 : out1.tankUsed ≤ pcTankCharge r.G r.dEff r.lam out1.chs BinBar := hout1_post.2.2.2.2.2.2.2
    have hb1 := (hbound1 out1.chs).2.2
    dsimp only [used1, usedPrep]; omega
  sep_apply (show Assn.list (r.tankPtr0 + usedPrep + 4 + Bin.card + out1.tankUsed)
      (List.replicate (r.tankRem0 - (usedPrep + 4 + Bin.card) - out1.tankUsed) 0) =
    Assn.list (r.tankPtr0 + used1) (List.replicate (r.tankRem0 - used1) 0) by
      rw [show r.tankPtr0 + usedPrep + 4 + Bin.card + out1.tankUsed = r.tankPtr0 + used1 by dsimp only [used1]; omega,
        show r.tankRem0 - (usedPrep + 4 + Bin.card) - out1.tankUsed = r.tankRem0 - used1 by dsimp only [used1]; omega])
  sep_apply (show pcArena r.c r.nCap r.mCap r.state (r.pis0 ++ out1.newPis) out1.nexts1
      out1.heads1 out1.tails1 out1.reps1 (r.edges0 ++ out1.newEdges)
      (r.tankPtr0 + usedPrep + 4 + Bin.card + out1.tankUsed) =
    pcArena r.c r.nCap r.mCap r.state (r.pis0 ++ out1.newPis) out1.nexts1
      out1.heads1 out1.tails1 out1.reps1 (r.edges0 ++ out1.newEdges) (r.tankPtr0 + used1) by
      rw [show r.tankPtr0 + usedPrep + 4 + Bin.card + out1.tankUsed = r.tankPtr0 + used1 by dsimp only [used1]; omega])
  let dlOut : Case2FwdDLOut r.G r.dEff r.lam := ⟨bInL', s1List, out1⟩
  have hdl_f1 : dlOut.bInL'.Nodup := hbIn'_iv.1
  have hdl_f2 : dlOut.bInL'.toFinset = Bin := hbIn'_iv.2
  have hdl_f3 : dlOut.bInL'.length = Bin.card := hbIn'_iv.length_eq
  have hdl_f4 : dlOut.s1List.Nodup := hs1_iv.1
  have hdl_f5 : dlOut.s1List.toFinset = S1 := hs1_iv.2
  have hdl_f6 : dlOut.s1List.length = S1.card := hs1_iv.length_eq
  have hdl_f7 : PcRecPostPure K r1 [r.c.ctx, r.state, r.ssBase, BinBar.card, r.G.degSum BinBar, r.framePtr] 0 dlOut.out1 := hout1_post
  have hdl_f8 : usedPrep + 4 + Bin.card + dlOut.out1.tankUsed + 2 * S1.card ≤ r.tankRem0 := hused1_fit
  refine SE.ret (EvalsTo.reg _) rfl rfl ?_
  refine le_trans ?_ (Assn.mul_le_mul_of_le (Assn.le_iSup_of dlOut le_rfl) le_rfl)
  dsimp only [argRegs, List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.getD_some, Expr.size, dlOut, lgIn, r1]
  sep_entail
  · have hchg1 : pcRecCharge K r.G r.dEff r.lam out1.chs BinBar ≤ b1 := hb1_all out1.chs
    have htot := pcCase2FwdDL_credit_nat (Kdf := Kdf) (Klg := Klg) hBout_c hBin_c hBoutPrev_c hBinPrev_c
    rw [hpI_len, hBinBar_eq]
    dsimp only [Bout, Bin] at htot ⊢
    omega

private theorem pcCase2FwdStage1_credit_nat
    {Kdl Kbm degO degI cardO cardI cardVmid cardM degMid : ℕ}
    (hcardO : cardO ≤ degO + 1) (hcardI : cardI ≤ degI + 1)
    (hcardVmid : cardVmid ≤ cardO + cardI) (hcardM : cardM ≤ cardO)
    (hdegMid : degMid ≤ degO + degI) :
    Kdl * (degO + degI + 1) + (Kbm * (cardVmid + degMid + cardM + 1) + 150) + 100 ≤
    (Kdl + 4 * Kbm + 250) * (degO + degI + 1) := by
  set S := degO + degI + 1
  have hc3 : Kbm * (cardVmid + degMid + cardM + 1) ≤ 4 * Kbm * S := by
    calc _ ≤ Kbm * (4 * S) := Nat.mul_le_mul_left _ (by omega)
      _ = 4 * Kbm * S := by ring
  have hexp : (Kdl + 4 * Kbm + 250) * S = Kdl * S + 4 * Kbm * S + 250 * S := by ring
  omega

attribute [local irreducible] wadjNat offsets targets wTargetsNat outAdj scatterPrefix midVertices dijState sparseSet pcReadOnly pcScratch in
theorem pcCase2FwdStage1_meets {w K N : ℕ} {p : Program}
    {f diffLargeP buildMidWrapP Kdl Kbm : ℕ}
    (hp : p.procs[f]? = some (pcCase2FwdStage1 diffLargeP buildMidWrapP))
    (hdl : Meets w p diffLargeP ((pcCase2FwdDiffLargeSpec w K N).withCost fun x _ =>
      let r := x.recIn
      let io := iOut r.G r.A x.u (r.dEff : ℝ) (r.lam : ℝ)
      let ii := iIn r.G r.A x.u (r.dEff : ℝ) (r.lam : ℝ)
      let Bout := outBall r.G r.A x.u (r.dEff : ℝ) io
      let Bin := inBall r.G r.A x.u (r.dEff : ℝ) ii
      Kdl * (r.G.degSum Bout + r.G.degSum Bin + 1)))
    (hbm : Meets w p buildMidWrapP ((pcCase2BuildMidWrapSpec w).withCost fun x _ =>
      Kbm * (x.midList.length + midDegPrefix x.G x.midList x.midList.length + x.mList.length + 1) + 150)) :
    Meets w p f ((pcCase2FwdStage1Spec w K N).withCost fun x _ =>
      let r := x.recIn
      let io := iOut r.G r.A x.u (r.dEff : ℝ) (r.lam : ℝ)
      let ii := iIn r.G r.A x.u (r.dEff : ℝ) (r.lam : ℝ)
      let Bout := outBall r.G r.A x.u (r.dEff : ℝ) io
      let Bin := inBall r.G r.A x.u (r.dEff : ℝ) ii
      (Kdl + 4 * Kbm + 250) * (r.G.degSum Bout + r.G.degSum Bin + 1)) := by
  sep_enter ⟨r, u, prep, b1⟩
    with hpre hcardN hcard2 huA hfwd hcase2 hpO_nd hpO_set hpO_len hbI_nd hbI_set hbI_len
      hpI_nd hpI_set hpI_len hm_nd hm_set hm_len hmid_nd hmid_set hmid_len hsptO hptO hsptI hptI hb1_all
  have hctxV := hpre.2.1
  have hAsub := hpre.2.2.1
  have htank_lt := hpre.2.2.2.2.2.2.2.2.2.2.1
  have hboundAll := hpre.2.2.2.2.2.2.2.2.2.2.2
  have hGval : r.G.IsValid := hctxV.1
  have hGnn : r.G.IsNonneg := hctxV.2.1
  have hd_nn : (0 : ℝ) ≤ (r.dEff : ℝ) := Nat.cast_nonneg r.dEff
  set io := iOut r.G r.A u (r.dEff : ℝ) (r.lam : ℝ)
  set ii := iIn r.G r.A u (r.dEff : ℝ) (r.lam : ℝ)
  set Bout := outBall r.G r.A u (r.dEff : ℝ) io
  set BoutPrev := outBall r.G r.A u (r.dEff : ℝ) (io - 1)
  set Bin := inBall r.G r.A u (r.dEff : ℝ) ii
  set BinPrev := inBall r.G r.A u (r.dEff : ℝ) (ii - 1)
  set BinBar := r.A \ BinPrev
  set S1 := (r.A \ BoutPrev) ∩ Bin
  set M := Bout ∩ Bin
  set Vmid := midVertices prep.parOutFn prep.parInFn u Bout Bin
  have hBout_sub : Bout ⊆ r.A := outBall_subset_of_mem huA
  have hBin_sub : Bin ⊆ r.A := inBall_subset_of_mem huA
  have hBout_c : Bout.card ≤ r.G.degSum Bout + 1 := card_outBall_le_degSum_add_one hGval
  have hBin_c : Bin.card ≤ r.G.degSum Bin + 1 := card_inBall_le_degSum_add_one hGval
  have hVmid_sub : Vmid ⊆ Bout ∪ Bin := midVertices_subset_union hptO hptI
  have hVmid_c : Vmid.card ≤ Bout.card + Bin.card := midVertices_card_le hptO hptI
  have hM_c : M.card ≤ Bout.card := Finset.card_le_card Finset.inter_subset_left
  have hM_sub_Vmid : M ⊆ Vmid := inter_subset_midVertices _ _ _ _ _
  have hVmid_n : Vmid ⊆ Finset.range r.G.n :=
    Finset.Subset.trans hVmid_sub (Finset.Subset.trans (Finset.union_subset hBout_sub hBin_sub) hAsub)
  obtain ⟨chRoot, hpiv, hpO_ch, hpI_ch⟩ :
      ∃ ch : PathCoverChoices r.G (r.dEff : ℝ) (r.lam : ℝ),
        ch.pivot r.A = u ∧ ch.parOut r.A = prep.parOutFn ∧ ch.parIn r.A = prep.parInFn :=
    ⟨mkRootChoiceSpt hGnn (r.dEff : ℝ) (r.lam : ℝ) r.A u huA prep.parOutFn prep.parInFn hsptO hsptI,
     mkRootChoiceSpt_eqs hGnn (r.dEff : ℝ) (r.lam : ℝ) r.A u huA prep.parOutFn prep.parInFn hsptO hsptI⟩
  let chsDummy : List ℕ → PathCoverChoices r.G (r.dEff : ℝ) (r.lam : ℝ) := fun _ => chRoot
  have hBout_eq : outBall r.G r.A u (r.dEff : ℝ) (iOut r.G r.A u (r.dEff : ℝ) (r.lam : ℝ)) = Bout := rfl
  have hBoutPrev_eq : outBall r.G r.A u (r.dEff : ℝ) (iOut r.G r.A u (r.dEff : ℝ) (r.lam : ℝ) - 1) = BoutPrev := rfl
  have hBin_eq : inBall r.G r.A u (r.dEff : ℝ) (iIn r.G r.A u (r.dEff : ℝ) (r.lam : ℝ)) = Bin := rfl
  have hBinBar_eq : r.A \ inBall r.G r.A u (r.dEff : ℝ) (iIn r.G r.A u (r.dEff : ℝ) (r.lam : ℝ) - 1) = BinBar := rfl
  have hS1_eq' : (r.A \ BoutPrev) ∩ Bin = S1 := rfl
  set Pmid := compactInduce r.G Vmid M
  set usedPrep := 12 + 6 * Bout.card + 5 * Bin.card
  set usedRB := 8 + 3 * Bout.card + 3 * Bin.card
  set rec4 := r.tankPtr0 + usedRB
  set s1Rec := r.tankPtr0 + usedPrep
  set s1BufPtr := s1Rec + 4
  -- Read `s1Rec := mem[state + 2]`
  sep_apply (show pcArena r.c r.nCap r.mCap r.state r.pis0 r.nexts0 r.heads0 r.tails0 r.reps0
      r.edges0 s1Rec =
    Assn.list r.c.piArr (r.pis0 ++ List.replicate (r.nCap - r.pis0.length) 0) *
    Assn.list r.c.nextArr r.nexts0 * Assn.list r.c.headArr r.heads0 *
    Assn.list r.c.tailArr r.tails0 * Assn.list r.c.repArr r.reps0 *
    Assn.list r.c.edgeU (r.edges0.map (·.1) ++ List.replicate (r.mCap - r.edges0.length) 0) *
    Assn.list r.c.edgeV (r.edges0.map (·.2.1) ++ List.replicate (r.mCap - r.edges0.length) 0) *
    Assn.list r.c.edgeW (r.edges0.map (·.2.2) ++ List.replicate (r.mCap - r.edges0.length) 0) *
    Assn.list r.state [r.pis0.length, r.edges0.length, s1Rec] from rfl)
  sep_step
  have hs1Rec_v : s1Rec_1 = s1Rec := by simpa using hs1Rec_1
  subst hs1Rec_v
  sep_apply (show Assn.list r.c.piArr (r.pis0 ++ List.replicate (r.nCap - r.pis0.length) 0) *
    Assn.list r.c.nextArr r.nexts0 * Assn.list r.c.headArr r.heads0 *
    Assn.list r.c.tailArr r.tails0 * Assn.list r.c.repArr r.reps0 *
    Assn.list r.c.edgeU (r.edges0.map (·.1) ++ List.replicate (r.mCap - r.edges0.length) 0) *
    Assn.list r.c.edgeV (r.edges0.map (·.2.1) ++ List.replicate (r.mCap - r.edges0.length) 0) *
    Assn.list r.c.edgeW (r.edges0.map (·.2.2) ++ List.replicate (r.mCap - r.edges0.length) 0) *
    Assn.list r.state [r.pis0.length, r.edges0.length, s1Rec] =
    pcArena r.c r.nCap r.mCap r.state r.pis0 r.nexts0 r.heads0 r.tails0 r.reps0
      r.edges0 s1Rec from rfl)
  -- Call 1: `pcCase2FwdDiffLarge`
  let dlIn : Case2FwdS1In := ⟨r, u, prep, b1⟩
  sep_step from dlIn
  rename Case2FwdDLOut _ _ _ => dl
  set out1 := dl.out1
  set used1 := usedPrep + 4 + Bin.card + out1.tankUsed
  let r1 : PcRecIn := {
    G := r.G, Grev := r.Grev, dEff := r.dEff, lam := r.lam,
    nCap := r.nCap, mCap := r.mCap, c := r.c, state := r.state,
    ssBase := r.ssBase, framePtr := r.framePtr,
    A := BinBar, pis0 := r.pis0, nexts0 := r.nexts0, heads0 := r.heads0,
    tails0 := r.tails0, reps0 := r.reps0, buckets0 := r.buckets0,
    edges0 := r.edges0, tankPtr0 := r.tankPtr0 + usedPrep + 4 + Bin.card,
    tankRem0 := r.tankRem0 - (usedPrep + 4 + Bin.card), budget := b1 }
  have hdl_p : dl.bInL'.Nodup ∧ dl.bInL'.toFinset = Bin ∧ dl.bInL'.length = Bin.card ∧
      dl.s1List.Nodup ∧ dl.s1List.toFinset = S1 ∧ dl.s1List.length = S1.card ∧
      PcRecPostPure K r1 [r.c.ctx, r.state, r.ssBase, BinBar.card, r.G.degSum BinBar, r.framePtr] 0 out1 ∧
      used1 + 2 * S1.card ≤ r.tankRem0 :=
    ⟨by assumption, by assumption, by assumption, by assumption, by assumption, by assumption,
      by assumption, by assumption⟩
  have hs1Len_v : s1Len = S1.card := by simpa [dlIn] using hs1Len
  subst hs1Len_v
  have hout1_post := hdl_p.2.2.2.2.2.2.1
  have hused1_fit := hdl_p.2.2.2.2.2.2.2
  -- Read `nMidLo := mem[state + 0]`
  sep_apply (show pcArena r.c r.nCap r.mCap r.state (r.pis0 ++ out1.newPis) out1.nexts1
      out1.heads1 out1.tails1 out1.reps1 (r.edges0 ++ out1.newEdges) (r.tankPtr0 + used1) =
    Assn.list r.c.piArr ((r.pis0 ++ out1.newPis) ++ List.replicate (r.nCap - (r.pis0 ++ out1.newPis).length) 0) *
    Assn.list r.c.nextArr out1.nexts1 * Assn.list r.c.headArr out1.heads1 *
    Assn.list r.c.tailArr out1.tails1 * Assn.list r.c.repArr out1.reps1 *
    Assn.list r.c.edgeU ((r.edges0 ++ out1.newEdges).map (·.1) ++ List.replicate (r.mCap - (r.edges0 ++ out1.newEdges).length) 0) *
    Assn.list r.c.edgeV ((r.edges0 ++ out1.newEdges).map (·.2.1) ++ List.replicate (r.mCap - (r.edges0 ++ out1.newEdges).length) 0) *
    Assn.list r.c.edgeW ((r.edges0 ++ out1.newEdges).map (·.2.2) ++ List.replicate (r.mCap - (r.edges0 ++ out1.newEdges).length) 0) *
    Assn.list r.state [(r.pis0 ++ out1.newPis).length, (r.edges0 ++ out1.newEdges).length, r.tankPtr0 + used1] from rfl)
  sep_step
  have hnMidLo_v : nMidLo = (r.pis0 ++ out1.newPis).length := by simpa using hnMidLo
  subst hnMidLo_v
  sep_apply (show Assn.list r.c.piArr ((r.pis0 ++ out1.newPis) ++ List.replicate (r.nCap - (r.pis0 ++ out1.newPis).length) 0) *
    Assn.list r.c.nextArr out1.nexts1 * Assn.list r.c.headArr out1.heads1 *
    Assn.list r.c.tailArr out1.tails1 * Assn.list r.c.repArr out1.reps1 *
    Assn.list r.c.edgeU ((r.edges0 ++ out1.newEdges).map (·.1) ++ List.replicate (r.mCap - (r.edges0 ++ out1.newEdges).length) 0) *
    Assn.list r.c.edgeV ((r.edges0 ++ out1.newEdges).map (·.2.1) ++ List.replicate (r.mCap - (r.edges0 ++ out1.newEdges).length) 0) *
    Assn.list r.c.edgeW ((r.edges0 ++ out1.newEdges).map (·.2.2) ++ List.replicate (r.mCap - (r.edges0 ++ out1.newEdges).length) 0) *
    Assn.list r.state [(r.pis0 ++ out1.newPis).length, (r.edges0 ++ out1.newEdges).length, r.tankPtr0 + used1] =
    pcArena r.c r.nCap r.mCap r.state (r.pis0 ++ out1.newPis) out1.nexts1
      out1.heads1 out1.tails1 out1.reps1 (r.edges0 ++ out1.newEdges) (r.tankPtr0 + used1) from rfl)
  -- Call 2: `pcCase2BuildMidWrap`
  have hout1_slice := hout1_post.2.2.1
  have hout1_nlen : out1.nexts1.length = r.nCap := hout1_post.2.2.2.1
  have hout1_rlen : out1.reps1.length = r.G.n := hout1_slice.2.2.2.2.2.2.1
  have hout1_vb := hout1_post.2.2.2.2.1
  have hout1_blt := hout1_post.2.2.2.2.2.1
  have hmidSpec := midGraph_arena_spec hGval hGnn hmid_nd hmid_set hm_nd hm_set hM_sub_Vmid hVmid_n
    (r.pis0 ++ out1.newPis).length out1.buckets1 hout1_rlen
  have hmid_lt : ∀ v ∈ prep.midList, v < r.G.n := fun v hv =>
    Finset.mem_range.1 (hVmid_n (hmid_set ▸ List.mem_toFinset.2 hv))
  have hm_sub_mid : ∀ v ∈ prep.mList, v ∈ prep.midList := fun v hv => by
    rw [← List.mem_toFinset, hmid_set]
    exact hM_sub_Vmid (hm_set ▸ List.mem_toFinset.2 hv)
  have hcomb1 := case2Fwd_combine_eqs (K := K) hd_nn hAsub hcard2 chRoot hpiv hpO_ch hpI_ch
    chsDummy out1.chs hfwd hcase2
  simp only [hBout_eq, hBoutPrev_eq, hBin_eq, hBinBar_eq, hS1_eq'] at hcomb1
  have hb1_act := hboundAll (combineChoices chRoot chsDummy out1.chs)
  have hncap_mid : (r.pis0 ++ out1.newPis).length + prep.midList.length ≤ r.nCap := by
    have hN : (pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) (combineChoices chRoot chsDummy out1.chs) [] r.A).graph.n =
        (pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) chsDummy [] S1).graph.n + Pmid.graph.n +
        (pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) out1.chs [] BinBar).graph.n := by
      rw [hcomb1.1]; simp [layeredProj, layeredN, midGraph, Pmid, Vmid, M]; omega
    have h1 := hout1_slice.1; dsimp only [r1] at h1
    have h2 : prep.midList.length = Pmid.graph.n := hmidSpec.1
    rw [List.length_append, h1, h2]; omega
  have hmcap_mid : (r.edges0 ++ out1.newEdges).length +
      (midAllEdges r.G (r.pis0 ++ out1.newPis).length prep.midList prep.midList.length).length ≤ r.mCap := by
    have hM : (pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) out1.chs [] BinBar).graph.m + Pmid.graph.m ≤
        (pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) (combineChoices chRoot chsDummy out1.chs) [] r.A).graph.m := by
      rw [hcomb1.1]; simp [layeredProj, Graph.m, layeredIntraEdges, List.range_succ, midGraph, Pmid, Vmid, M]; omega
    have heMid_len : (midAllEdges r.G (r.pis0 ++ out1.newPis).length prep.midList prep.midList.length).length = Pmid.graph.m := by
      have := hmidSpec.2.2.2.1.length_eq; simpa [castEdges, mapEdgeEnds, Graph.m, Pmid] using this
    have h1 := hout1_slice.edges_length; dsimp only [r1] at h1
    rw [List.length_append, h1, heMid_len]; omega
  let bmIn : BuildMidWrapIn := {
    G := r.G, Grev := r.Grev, dEff := r.dEff, lam := r.lam, nCap := r.nCap, mCap := r.mCap,
    c := r.c, state := r.state, rec4 := rec4, mBuf := rec4 + 4,
    midBuf := rec4 + 4 + Bout.card + Bout.card + Bin.card,
    pis := r.pis0 ++ out1.newPis, nexts := out1.nexts1, heads := out1.heads1, tails := out1.tails1,
    reps := out1.reps1, buckets := out1.buckets1, edges := r.edges0 ++ out1.newEdges,
    tankPtr := r.tankPtr0 + used1, midList := prep.midList, mList := prep.mList }
  sep_apply (show Assn.list rec4 [rec4 + 4, M.card, rec4 + 4 + Bout.card + Bout.card + Bin.card, Vmid.card] =
    Assn.list bmIn.rec4 [bmIn.mBuf, bmIn.mList.length, bmIn.midBuf, bmIn.midList.length] by
      rw [hm_len, hmid_len])
  sep_step from bmIn
  rename MidAllocRes => midRes
  have hmid_f1 : midRes.nexts.length = r.nCap := by assumption
  have hmid_f2 : ValidBuckets r.G.n midRes.nexts midRes.heads midRes.tails
      (midBuckets (r.pis0 ++ out1.newPis).length prep.midList out1.buckets1 prep.midList.length) := by assumption
  have hmid_f3 : ∀ u' < r.G.n,
      ∀ z ∈ midBuckets (r.pis0 ++ out1.newPis).length prep.midList out1.buckets1 prep.midList.length u',
        z < (r.pis0 ++ out1.newPis ++ prep.midList).length := by assumption
  have hmid_f4 : ∀ z < (r.pis0 ++ out1.newPis).length,
      (∀ v ∈ prep.midList, z ∉ out1.buckets1 v) →
        midRes.nexts.getD z 0 = out1.nexts1.getD z 0 := by assumption
  have hnMidHi_v : nMidHi = (r.pis0 ++ out1.newPis ++ prep.midList).length := by simpa [bmIn] using hnMidHi
  subst hnMidHi_v
  have hs1Rec_fit : s1Rec + 4 < 2 ^ w := by dsimp only [s1Rec, usedPrep]; dsimp only [used1, usedPrep] at hused1_fit; omega
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_apply (show Assn.list s1Rec
      (((((List.replicate 4 0).set 0 s1BufPtr).set 1 S1.card).set 2 (r.pis0 ++ out1.newPis).length).set 3
        (r.pis0 ++ out1.newPis ++ prep.midList).length) =
    Assn.list s1Rec [s1BufPtr, S1.card, (r.pis0 ++ out1.newPis).length,
      (r.pis0 ++ out1.newPis ++ prep.midList).length] from rfl)
  let s1Out : Case2FwdS1Out r.G r.dEff r.lam := ⟨dl.bInL', dl.s1List, out1, midRes⟩
  have hs1_f1 : s1Out.bInL'.Nodup := hdl_p.1
  have hs1_f2 : s1Out.bInL'.toFinset = Bin := hdl_p.2.1
  have hs1_f3 : s1Out.bInL'.length = Bin.card := hdl_p.2.2.1
  have hs1_f4 : s1Out.s1List.Nodup := hdl_p.2.2.2.1
  have hs1_f5 : s1Out.s1List.toFinset = S1 := hdl_p.2.2.2.2.1
  have hs1_f6 : s1Out.s1List.length = S1.card := hdl_p.2.2.2.2.2.1
  have hs1_f7 : PcRecPostPure K r1
      [r.c.ctx, r.state, r.ssBase, BinBar.card, r.G.degSum BinBar, r.framePtr] 0 s1Out.out1 := hout1_post
  have hs1_f8 : s1Out.midRes.nexts.length = r.nCap := hmid_f1
  have hs1_f9 : ValidBuckets r.G.n s1Out.midRes.nexts s1Out.midRes.heads s1Out.midRes.tails
      (midBuckets (r.pis0 ++ s1Out.out1.newPis).length prep.midList s1Out.out1.buckets1 prep.midList.length) :=
    hmid_f2
  have hs1_f10 : ∀ u' < r.G.n,
      ∀ z ∈ midBuckets (r.pis0 ++ s1Out.out1.newPis).length prep.midList s1Out.out1.buckets1 prep.midList.length u',
        z < (r.pis0 ++ s1Out.out1.newPis ++ prep.midList).length := hmid_f3
  have hs1_f11 : ∀ z < (r.pis0 ++ s1Out.out1.newPis).length,
      (∀ v ∈ prep.midList, z ∉ s1Out.out1.buckets1 v) →
        s1Out.midRes.nexts.getD z 0 = s1Out.out1.nexts1.getD z 0 := hmid_f4
  have hs1_f12 : usedPrep + 4 + Bin.card + s1Out.out1.tankUsed + 2 * S1.card ≤ r.tankRem0 := hused1_fit
  refine SE.ret (EvalsTo.reg _) rfl rfl ?_
  refine le_trans ?_ (Assn.mul_le_mul_of_le (Assn.le_iSup_of s1Out le_rfl) le_rfl)
  dsimp only [argRegs, List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.getD_some, Expr.size, s1Out, dlIn, bmIn, s1BufPtr, s1Rec, rec4, usedRB, usedPrep, used1, out1]
  sep_entail
  · have hdegMid : midDegPrefix r.G prep.midList prep.midList.length ≤ r.G.degSum Bout + r.G.degSum Bin := by
      calc midDegPrefix r.G prep.midList prep.midList.length
          ≤ r.G.degSum (Bout ∪ Bin) := midDegPrefix_le_degSum hmid_nd (hmid_set ▸ hVmid_sub)
        _ ≤ r.G.degSum Bout + r.G.degSum Bin := by
            have h := Finset.sum_union_inter (s₁ := Bout) (s₂ := Bin) (f := r.G.deg)
            unfold Graph.degSum; omega
    have htot := pcCase2FwdStage1_credit_nat (Kdl := Kdl) (Kbm := Kbm)
      hBout_c hBin_c hVmid_c hM_c hdegMid
    have hm_eq : prep.midList.length + midDegPrefix r.G prep.midList prep.midList.length + prep.mList.length + 1 =
        Vmid.card + midDegPrefix r.G prep.midList prep.midList.length + M.card + 1 := by
      rw [hmid_len, hm_len]
    rw [hm_eq]
    dsimp only [Bout, Bin, io, ii] at htot ⊢
    omega

/-! ## Stage 2: `pcCase2FwdStage2` (3 calls: `detach + small + merge`) -/

/-- Stage 2 of Case 2 (forward): detaches `S1`'s arena buckets into tank-carved `savedH, savedT`,
runs the small recursive child `HoutTilde` on `S1` (layer 0), and merges `savedH, savedT` back. -/
wram_def pcCase2FwdStage2 (detachP smallP mergeP : ℕ) (ctx, state, framePtr, s1Rec) {
  s1Buf := mem[s1Rec + 0]
  s1Len := mem[s1Rec + 1]
  nextArr := mem[ctx + 20]
  headArr := mem[ctx + 21]
  tailArr := mem[ctx + 22]
  savedH := mem[state + 2]
  savedT := savedH + s1Len
  mem[state + 2] := savedT + s1Len
  x := detachP(headArr, tailArr, s1Buf, s1Len, savedH, savedT)
  x := smallP(ctx, state, framePtr, s1Buf, s1Len)
  x := mergeP(nextArr, headArr, tailArr, s1Buf, s1Len, savedH, savedT)
  return 0
}

structure Case2FwdS2In where
  recIn : PcRecIn
  u : ℕ
  prep : Case2PrepOut
  s1 : Case2FwdS1Out recIn.G recIn.dEff recIn.lam
  b0 : ℕ

structure Case2FwdS2Out (G : Graph) (dEff lam : ℕ) where
  out0 : PcRecOut G dEff lam
  mres : MergeRes

def pcCase2FwdStage2Spec (w K N : ℕ) : Spec Case2FwdS2In where
  pre := fun x args =>
    let r := x.recIn
    let io := iOut r.G r.A x.u (r.dEff : ℝ) (r.lam : ℝ)
    let ii := iIn r.G r.A x.u (r.dEff : ℝ) (r.lam : ℝ)
    let Bout := outBall r.G r.A x.u (r.dEff : ℝ) io
    let BoutPrev := outBall r.G r.A x.u (r.dEff : ℝ) (io - 1)
    let Bin := inBall r.G r.A x.u (r.dEff : ℝ) ii
    let BinPrev := inBall r.G r.A x.u (r.dEff : ℝ) (ii - 1)
    let BinBar := r.A \ BinPrev
    let S1 := (r.A \ BoutPrev) ∩ Bin
    let usedPrep := 12 + 6 * Bout.card + 5 * Bin.card
    let s1Rec := r.tankPtr0 + usedPrep
    let s1Buf := s1Rec + 4
    let used1 := usedPrep + 4 + Bin.card + x.s1.out1.tankUsed
    let nMidLo := (r.pis0 ++ x.s1.out1.newPis).length
    let nMidHi := (r.pis0 ++ x.s1.out1.newPis ++ x.prep.midList).length
    let eMid := midAllEdges r.G nMidLo x.prep.midList x.prep.midList.length
    let reps2 := midRepsArr x.s1.out1.reps1 nMidLo x.prep.midList x.prep.mList x.prep.mList.length
    let buckets2 := midBuckets nMidLo x.prep.midList x.s1.out1.buckets1 x.prep.midList.length
    ⌜args = [r.c.ctx, r.state, r.framePtr, s1Rec] ∧
      PcRecPrePure w K r [r.c.ctx, r.state, r.ssBase, r.A.card, r.G.degSum r.A, r.framePtr] ∧
      r.A.card = N ∧ 2 ≤ r.A.card ∧ x.u ∈ r.A ∧
      r.G.degSum Bout ≤ r.G.degSum Bin ∧
      ¬ ((r.G.degSum Bout : ℝ) < (1 - eps (r.lam : ℝ)) * (r.G.degSum r.A : ℝ)) ∧
      x.s1.s1List.Nodup ∧ x.s1.s1List.toFinset = S1 ∧ x.s1.s1List.length = S1.card ∧
      x.prep.midList.Nodup ∧ x.prep.midList.toFinset = midVertices x.prep.parOutFn x.prep.parInFn x.u Bout Bin ∧
      x.prep.mList.Nodup ∧ x.prep.mList.toFinset = Bout ∩ Bin ∧
      (r.G.induce Bout).IsSPT x.u x.prep.parOutFn ∧ IsParentTree x.prep.parOutFn x.u Bout ∧
      ((r.G.induce Bin).reverse).IsSPT x.u x.prep.parInFn ∧ IsParentTree x.prep.parInFn x.u Bin ∧
      ArenaSlice r.G BinBar r.pis0.length x.s1.out1.newPis x.s1.out1.newEdges r.buckets0
        x.s1.out1.buckets1 r.reps0 x.s1.out1.reps1
        (pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) x.s1.out1.chs [] BinBar) x.s1.out1.σ ∧
      x.s1.out1.tankUsed ≤ pcTankCharge r.G r.dEff r.lam x.s1.out1.chs BinBar ∧
      x.s1.midRes.nexts.length = r.nCap ∧
      ValidBuckets r.G.n x.s1.midRes.nexts x.s1.midRes.heads x.s1.midRes.tails buckets2 ∧
      (∀ u' < r.G.n, ∀ z ∈ buckets2 u', z < nMidHi) ∧
      used1 + 2 * S1.card ≤ r.tankRem0 ∧
      (∀ chs0, pcRecCharge K r.G r.dEff r.lam chs0 S1 ≤ x.b0)⌝ *
      pcReadOnly r.c r.G r.Grev r.dEff r.lam *
      pcScratch r.c r.G.n *
      pcArena r.c r.nCap r.mCap r.state (r.pis0 ++ x.s1.out1.newPis ++ x.prep.midList)
        x.s1.midRes.nexts x.s1.midRes.heads x.s1.midRes.tails reps2
        (r.edges0 ++ x.s1.out1.newEdges ++ eMid) (r.tankPtr0 + used1) *
      Assn.list r.framePtr (List.replicate (r.A.card * (3 * r.G.n)) 0) *
      Assn.list s1Rec [s1Buf, S1.card, nMidLo, nMidHi] *
      Assn.list s1Buf x.s1.s1List *
      Assn.list (r.tankPtr0 + used1) (List.replicate (r.tankRem0 - used1) 0) *
      Assn.credits (x.b0 : ℤ)
  post := fun x args ret => ⨆ (s2 : Case2FwdS2Out x.recIn.G x.recIn.dEff x.recIn.lam),
    let r := x.recIn
    let io := iOut r.G r.A x.u (r.dEff : ℝ) (r.lam : ℝ)
    let ii := iIn r.G r.A x.u (r.dEff : ℝ) (r.lam : ℝ)
    let Bout := outBall r.G r.A x.u (r.dEff : ℝ) io
    let BoutPrev := outBall r.G r.A x.u (r.dEff : ℝ) (io - 1)
    let Bin := inBall r.G r.A x.u (r.dEff : ℝ) ii
    let S1 := (r.A \ BoutPrev) ∩ Bin
    let usedPrep := 12 + 6 * Bout.card + 5 * Bin.card
    let s1Rec := r.tankPtr0 + usedPrep
    let s1Buf := s1Rec + 4
    let used1 := usedPrep + 4 + Bin.card + x.s1.out1.tankUsed
    let used2 := used1 + 2 * S1.card + s2.out0.tankUsed
    let nMidLo := (r.pis0 ++ x.s1.out1.newPis).length
    let nMidHi := (r.pis0 ++ x.s1.out1.newPis ++ x.prep.midList).length
    let eMid := midAllEdges r.G nMidLo x.prep.midList x.prep.midList.length
    let reps2 := midRepsArr x.s1.out1.reps1 nMidLo x.prep.midList x.prep.mList x.prep.mList.length
    let buckets2 := midBuckets nMidLo x.prep.midList x.s1.out1.buckets1 x.prep.midList.length
    let bucketsDet := fun v => if v ∈ x.s1.s1List then [] else buckets2 v
    let headsDet := (List.range r.G.n).map fun v => if v ∈ x.s1.s1List then 0 else x.s1.midRes.heads.getD v 0
    let tailsDet := (List.range r.G.n).map fun v => if v ∈ x.s1.s1List then 0 else x.s1.midRes.tails.getD v 0
    let r0 : PcRecIn := {
      G := r.G, Grev := r.Grev, dEff := r.dEff, lam := r.lam,
      nCap := r.nCap, mCap := r.mCap, c := r.c, state := r.state,
      ssBase := r.framePtr, framePtr := r.framePtr + 3 * r.G.n,
      A := S1, pis0 := r.pis0 ++ x.s1.out1.newPis ++ x.prep.midList,
      nexts0 := x.s1.midRes.nexts, heads0 := headsDet, tails0 := tailsDet,
      reps0 := reps2, buckets0 := bucketsDet,
      edges0 := r.edges0 ++ x.s1.out1.newEdges ++ eMid,
      tankPtr0 := r.tankPtr0 + used1 + 2 * S1.card,
      tankRem0 := r.tankRem0 - (used1 + 2 * S1.card), budget := x.b0 }
    let bEnd := fun v => if v ∈ x.s1.s1List then s2.out0.buckets1 v ++ buckets2 v else s2.out0.buckets1 v
    ⌜args = [r.c.ctx, r.state, r.framePtr, s1Rec] ∧ ret = 0 ∧
      PcRecPostPure K r0 [r.c.ctx, r.state, r.framePtr, S1.card, r.G.degSum S1, r.framePtr + 3 * r.G.n] 0 s2.out0 ∧
      s2.mres.nexts.length = r.nCap ∧
      ValidBuckets r.G.n s2.mres.nexts s2.mres.heads s2.mres.tails bEnd ∧
      (∀ z < r.nCap, (∀ v ∈ x.s1.s1List, z ∉ s2.out0.buckets1 v) →
        s2.mres.nexts.getD z 0 = s2.out0.nexts1.getD z 0) ∧
      used2 ≤ r.tankRem0⌝ *
      pcReadOnly r.c r.G r.Grev r.dEff r.lam *
      pcScratch r.c r.G.n *
      pcArena r.c r.nCap r.mCap r.state (r.pis0 ++ x.s1.out1.newPis ++ x.prep.midList ++ s2.out0.newPis)
        s2.mres.nexts s2.mres.heads s2.mres.tails s2.out0.reps1
        (r.edges0 ++ x.s1.out1.newEdges ++ eMid ++ s2.out0.newEdges) (r.tankPtr0 + used2) *
      Assn.list r.framePtr (List.replicate (r.A.card * (3 * r.G.n)) 0) *
      Assn.list s1Rec [s1Buf, S1.card, nMidLo, nMidHi] *
      Assn.list s1Buf x.s1.s1List *
      Assn.list (r.tankPtr0 + used2) (List.replicate (r.tankRem0 - used2) 0) *
      Assn.credits ((x.b0 - pcRecCharge K r.G r.dEff r.lam s2.out0.chs S1 : ℕ) : ℤ) *
      Assn.gc

attribute [local irreducible] wadjNat offsets targets wTargetsNat outAdj in
theorem pcCase2FwdStage2_meets {w K N : ℕ} {p : Program}
    {f detachP smallP mergeP Kdet Ksm Kmrg : ℕ}
    (hp : p.procs[f]? = some (pcCase2FwdStage2 detachP smallP mergeP))
    (hdet : Meets w p detachP ((arenaDetachSpec w).withCost fun x _ => Kdet * (x.2.2.2.length + 1)))
    (hsm : Meets w p smallP ((pcRunSmallChildSpec w K N).withCost fun x _ => Ksm * (x.sList.length + 1)))
    (hmrg : Meets w p mergeP ((arenaMergeSpec w).withCost fun x _ => Kmrg * (x.2.2.2.2.2.1.length + 1))) :
    Meets w p f ((pcCase2FwdStage2Spec w K N).withCost fun x _ =>
      let r := x.recIn
      let io := iOut r.G r.A x.u (r.dEff : ℝ) (r.lam : ℝ)
      let ii := iIn r.G r.A x.u (r.dEff : ℝ) (r.lam : ℝ)
      let BoutPrev := outBall r.G r.A x.u (r.dEff : ℝ) (io - 1)
      let Bin := inBall r.G r.A x.u (r.dEff : ℝ) ii
      let S1 := (r.A \ BoutPrev) ∩ Bin
      (Kdet + Ksm + Kmrg) * (S1.card + 1) + 180) := by
  sep_enter ⟨r, u, prep, s1, b0⟩
    with hpre hcardN hcard2 huA hfwd hcase2 hs1_nd hs1_set hs1_len hmid_nd hmid_set hm_nd hm_set
      hsptO hptO hsptI hptI hout1_slice hout1_tank hmid_nlen hmid_vb hmid_blt hused1_fit hb0_all
  have hctxV := hpre.2.1
  have hAsub := hpre.2.2.1
  have hfp_lt := hpre.2.2.2.2.2.2.2.2.2.1
  have htank_lt := hpre.2.2.2.2.2.2.2.2.2.2.1
  have hboundAll := hpre.2.2.2.2.2.2.2.2.2.2.2
  have hGval : r.G.IsValid := hctxV.1
  have hGnn : r.G.IsNonneg := hctxV.2.1
  have hd_nn : (0 : ℝ) ≤ (r.dEff : ℝ) := Nat.cast_nonneg r.dEff
  have hw1 : 1 < 2 ^ w := hctxV.2.2.2.2.2.2.2.2.1
  have hu_lt : u < r.G.n := Finset.mem_range.1 (hAsub huA)
  set io := iOut r.G r.A u (r.dEff : ℝ) (r.lam : ℝ)
  set ii := iIn r.G r.A u (r.dEff : ℝ) (r.lam : ℝ)
  set Bout := outBall r.G r.A u (r.dEff : ℝ) io
  set BoutPrev := outBall r.G r.A u (r.dEff : ℝ) (io - 1)
  set Bin := inBall r.G r.A u (r.dEff : ℝ) ii
  set BinPrev := inBall r.G r.A u (r.dEff : ℝ) (ii - 1)
  set BinBar := r.A \ BinPrev
  set S1 := (r.A \ BoutPrev) ∩ Bin
  set M := Bout ∩ Bin
  set Vmid := midVertices prep.parOutFn prep.parInFn u Bout Bin
  have hBout_sub : Bout ⊆ r.A := outBall_subset_of_mem huA
  have hBin_sub : Bin ⊆ r.A := inBall_subset_of_mem huA
  have hS1_sub : S1 ⊆ r.A := Finset.Subset.trans Finset.inter_subset_right hBin_sub
  have hS1_lt : S1.card < N := by rw [← hcardN]; exact card_sdiff_outBall_inter_lt huA hu_lt hd_nn
  have hBout_c : Bout.card ≤ r.G.degSum Bout + 1 := card_outBall_le_degSum_add_one hGval
  have hBin_c : Bin.card ≤ r.G.degSum Bin + 1 := card_inBall_le_degSum_add_one hGval
  have hS1_c : S1.card ≤ Bin.card := Finset.card_le_card Finset.inter_subset_right
  have hVmid_sub : Vmid ⊆ Bout ∪ Bin := midVertices_subset_union hptO hptI
  have hM_sub_Vmid : M ⊆ Vmid := inter_subset_midVertices _ _ _ _ _
  have hVmid_n : Vmid ⊆ Finset.range r.G.n :=
    Finset.Subset.trans hVmid_sub (Finset.Subset.trans (Finset.union_subset hBout_sub hBin_sub) hAsub)
  have hs1_lt : ∀ v ∈ s1.s1List, v < r.G.n := fun v hv =>
    Finset.mem_range.1 (hAsub (hS1_sub (hs1_set ▸ List.mem_toFinset.2 hv)))
  set usedPrep := 12 + 6 * Bout.card + 5 * Bin.card
  set s1Rec := r.tankPtr0 + usedPrep
  set s1Buf := s1Rec + 4
  set out1 := s1.out1
  set used1 := usedPrep + 4 + Bin.card + out1.tankUsed
  set nMidLo := (r.pis0 ++ out1.newPis).length
  set nMidHi := (r.pis0 ++ out1.newPis ++ prep.midList).length
  set eMid := midAllEdges r.G nMidLo prep.midList prep.midList.length
  set reps2 := midRepsArr out1.reps1 nMidLo prep.midList prep.mList prep.mList.length
  set buckets2 := midBuckets nMidLo prep.midList out1.buckets1 prep.midList.length
  set Pmid := compactInduce r.G Vmid M
  have hmidSpec := midGraph_arena_spec hGval hGnn hmid_nd hmid_set hm_nd hm_set hM_sub_Vmid hVmid_n
    nMidLo out1.buckets1 hout1_slice.2.2.2.2.2.2.1
  obtain ⟨chRoot, hpiv, hpO_ch, hpI_ch⟩ :
      ∃ ch : PathCoverChoices r.G (r.dEff : ℝ) (r.lam : ℝ),
        ch.pivot r.A = u ∧ ch.parOut r.A = prep.parOutFn ∧ ch.parIn r.A = prep.parInFn :=
    ⟨mkRootChoiceSpt hGnn (r.dEff : ℝ) (r.lam : ℝ) r.A u huA prep.parOutFn prep.parInFn hsptO hsptI,
     mkRootChoiceSpt_eqs hGnn (r.dEff : ℝ) (r.lam : ℝ) r.A u huA prep.parOutFn prep.parInFn hsptO hsptI⟩
  have hBout_eq : outBall r.G r.A u (r.dEff : ℝ) (iOut r.G r.A u (r.dEff : ℝ) (r.lam : ℝ)) = Bout := rfl
  have hBoutPrev_eq : outBall r.G r.A u (r.dEff : ℝ) (iOut r.G r.A u (r.dEff : ℝ) (r.lam : ℝ) - 1) = BoutPrev := rfl
  have hBin_eq : inBall r.G r.A u (r.dEff : ℝ) (iIn r.G r.A u (r.dEff : ℝ) (r.lam : ℝ)) = Bin := rfl
  have hBinBar_eq : r.A \ inBall r.G r.A u (r.dEff : ℝ) (iIn r.G r.A u (r.dEff : ℝ) (r.lam : ℝ) - 1) = BinBar := rfl
  have hS1_eq' : (r.A \ BoutPrev) ∩ Bin = S1 := rfl
  -- Unpack `pcReadOnly` and `pcArena` for `detachP`
  sep_apply (show pcReadOnly r.c r.G r.Grev r.dEff r.lam =
    Assn.list r.c.ctx (r.c.toList r.G r.dEff r.lam) *
    wadjNat r.c.oG r.c.bG r.c.wtG r.G * wadjNat r.c.oRev r.c.bRev r.c.wtRev r.Grev from rfl)
  sep_apply (show pcArena r.c r.nCap r.mCap r.state (r.pis0 ++ out1.newPis ++ prep.midList)
      s1.midRes.nexts s1.midRes.heads s1.midRes.tails reps2
      (r.edges0 ++ out1.newEdges ++ eMid) (r.tankPtr0 + used1) =
    Assn.list r.c.piArr ((r.pis0 ++ out1.newPis ++ prep.midList) ++ List.replicate (r.nCap - nMidHi) 0) *
    Assn.list r.c.nextArr s1.midRes.nexts * Assn.list r.c.headArr s1.midRes.heads *
    Assn.list r.c.tailArr s1.midRes.tails * Assn.list r.c.repArr reps2 *
    Assn.list r.c.edgeU ((r.edges0 ++ out1.newEdges ++ eMid).map (·.1) ++
      List.replicate (r.mCap - (r.edges0 ++ out1.newEdges ++ eMid).length) 0) *
    Assn.list r.c.edgeV ((r.edges0 ++ out1.newEdges ++ eMid).map (·.2.1) ++
      List.replicate (r.mCap - (r.edges0 ++ out1.newEdges ++ eMid).length) 0) *
    Assn.list r.c.edgeW ((r.edges0 ++ out1.newEdges ++ eMid).map (·.2.2) ++
      List.replicate (r.mCap - (r.edges0 ++ out1.newEdges ++ eMid).length) 0) *
    Assn.list r.state [nMidHi, (r.edges0 ++ out1.newEdges ++ eMid).length, r.tankPtr0 + used1] from rfl)
  set savedHPtr := r.tankPtr0 + used1
  set savedTPtr := savedHPtr + S1.card
  sep_apply list_replicate_zero_carve savedHPtr (2 * S1.card) (r.tankRem0 - used1) (by omega)
  sep_apply (congrArg (fun k => Assn.list savedHPtr (List.replicate k 0)) (show 2 * S1.card = S1.card + S1.card by omega))
  sep_apply list_replicate_split savedHPtr S1.card S1.card
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  have hs1Buf_v : s1Buf_1 = s1Buf := by simpa using hs1Buf_1
  have hs1Len_v : s1Len = S1.card := by simpa using hs1Len
  have hnextArr_v : nextArr = r.c.nextArr := by simpa [PcCtx.toList] using hnextArr
  have hheadArr_v : headArr = r.c.headArr := by simpa [PcCtx.toList] using hheadArr
  have htailArr_v : tailArr = r.c.tailArr := by simpa [PcCtx.toList] using htailArr
  have hsavedH_v : savedH = savedHPtr := by simpa using hsavedH
  subst hs1Buf_v; subst hs1Len_v; subst hnextArr_v; subst hheadArr_v; subst htailArr_v; subst hsavedH_v
  have hsavedH_fit : savedHPtr + S1.card < 2 ^ w := by dsimp only [savedHPtr]; omega
  have hsavedT_fit : savedTPtr + S1.card < 2 ^ w := by dsimp only [savedTPtr, savedHPtr]; omega
  sep_step
  have hsavedT_v : savedT = savedTPtr := by simpa [savedTPtr, savedHPtr] using hsavedT
  subst hsavedT_v
  sep_step
  -- Call 1: `arenaDetach`
  have hheads2_len : s1.midRes.heads.length = r.G.n := hmid_vb.1
  have htails2_len : s1.midRes.tails.length = r.G.n := hmid_vb.2.1
  have hs1_len' : S1.card = s1.s1List.length := hs1_len.symm
  sep_step from (r.G.n, s1.midRes.heads, s1.midRes.tails, s1.s1List)
  -- Repack `pcReadOnly` and `pcArena` for `smallP`
  set headsDet := (List.range r.G.n).map fun v => if v ∈ s1.s1List then 0 else s1.midRes.heads.getD v 0
  set tailsDet := (List.range r.G.n).map fun v => if v ∈ s1.s1List then 0 else s1.midRes.tails.getD v 0
  set sHList := s1.s1List.map fun v => s1.midRes.heads.getD v 0
  set sTList := s1.s1List.map fun v => s1.midRes.tails.getD v 0
  let bucketsDet : ℕ → List ℕ := fun v => if v ∈ s1.s1List then [] else buckets2 v
  have hdet_vb_ch := validBuckets_detach (xs := s1.s1List) hmid_vb
  sep_apply (show Assn.list r.c.ctx (r.c.toList r.G r.dEff r.lam) *
    wadjNat r.c.oG r.c.bG r.c.wtG r.G * wadjNat r.c.oRev r.c.bRev r.c.wtRev r.Grev =
    pcReadOnly r.c r.G r.Grev r.dEff r.lam from rfl)
  sep_apply (show Assn.list r.state ([nMidHi, (r.edges0 ++ out1.newEdges ++ eMid).length, savedHPtr].set 2 (savedTPtr + S1.card)) =
    Assn.list r.state [nMidHi, (r.edges0 ++ out1.newEdges ++ eMid).length, r.tankPtr0 + used1 + 2 * S1.card] by
      simp only [List.set, savedTPtr, savedHPtr, show r.tankPtr0 + used1 + S1.card + S1.card =
        r.tankPtr0 + used1 + 2 * S1.card by omega])
  sep_apply (show Assn.list (savedHPtr + 2 * S1.card) (List.replicate (r.tankRem0 - used1 - 2 * S1.card) 0) =
    Assn.list (r.tankPtr0 + used1 + 2 * S1.card) (List.replicate (r.tankRem0 - (used1 + 2 * S1.card)) 0) by
      rw [Nat.sub_sub])
  sep_apply (show Assn.list r.c.piArr ((r.pis0 ++ out1.newPis ++ prep.midList) ++ List.replicate (r.nCap - nMidHi) 0) *
    Assn.list r.c.nextArr s1.midRes.nexts * Assn.list r.c.headArr headsDet *
    Assn.list r.c.tailArr tailsDet * Assn.list r.c.repArr reps2 *
    Assn.list r.c.edgeU ((r.edges0 ++ out1.newEdges ++ eMid).map (·.1) ++
      List.replicate (r.mCap - (r.edges0 ++ out1.newEdges ++ eMid).length) 0) *
    Assn.list r.c.edgeV ((r.edges0 ++ out1.newEdges ++ eMid).map (·.2.1) ++
      List.replicate (r.mCap - (r.edges0 ++ out1.newEdges ++ eMid).length) 0) *
    Assn.list r.c.edgeW ((r.edges0 ++ out1.newEdges ++ eMid).map (·.2.2) ++
      List.replicate (r.mCap - (r.edges0 ++ out1.newEdges ++ eMid).length) 0) *
    Assn.list r.state [nMidHi, (r.edges0 ++ out1.newEdges ++ eMid).length, r.tankPtr0 + used1 + 2 * S1.card] =
    pcArena r.c r.nCap r.mCap r.state (r.pis0 ++ out1.newPis ++ prep.midList)
      s1.midRes.nexts headsDet tailsDet reps2 (r.edges0 ++ out1.newEdges ++ eMid)
      (r.tankPtr0 + used1 + 2 * S1.card) from rfl)
  -- Split frame for `smallP` on `S1` (`S1.card + 1 ≤ r.A.card`)
  have hfp_split : r.A.card * (3 * r.G.n) =
      (S1.card + 1) * (3 * r.G.n) + (r.A.card - (S1.card + 1)) * (3 * r.G.n) := by
    calc r.A.card * (3 * r.G.n) = ((S1.card + 1) + (r.A.card - (S1.card + 1))) * (3 * r.G.n) := by
            rw [Nat.add_sub_of_le (by omega)]
      _ = (S1.card + 1) * (3 * r.G.n) + (r.A.card - (S1.card + 1)) * (3 * r.G.n) := Nat.add_mul ..
  sep_apply (congrArg (fun k => Assn.list r.framePtr (List.replicate k 0)) hfp_split)
  sep_apply list_replicate_split r.framePtr ((S1.card + 1) * (3 * r.G.n))
    ((r.A.card - (S1.card + 1)) * (3 * r.G.n))
  -- Call 2: `pcRunSmallChild` on `S1`
  let r0 : PcRecIn := {
    G := r.G, Grev := r.Grev, dEff := r.dEff, lam := r.lam,
    nCap := r.nCap, mCap := r.mCap, c := r.c, state := r.state,
    ssBase := r.framePtr, framePtr := r.framePtr + 3 * r.G.n,
    A := S1, pis0 := r.pis0 ++ out1.newPis ++ prep.midList,
    nexts0 := s1.midRes.nexts, heads0 := headsDet, tails0 := tailsDet,
    reps0 := reps2, buckets0 := bucketsDet,
    edges0 := r.edges0 ++ out1.newEdges ++ eMid,
    tankPtr0 := r.tankPtr0 + used1 + 2 * S1.card,
    tankRem0 := r.tankRem0 - (used1 + 2 * S1.card), budget := b0 }
  have hr0_pre : PcRecPrePure w K r0 [r.c.ctx, r.state, r.framePtr, S1.card, r.G.degSum S1, r.framePtr + 3 * r.G.n] := by
    refine ⟨rfl, hctxV, Finset.Subset.trans hS1_sub hAsub, hmid_nlen, hmidSpec.2.2.2.2.2.2.1,
      hdet_vb_ch.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u' hu' z hz; dsimp only [r0, bucketsDet] at hz ⊢; split_ifs at hz
      · simp at hz
      · exact hmid_blt u' hu' z hz
    · intro v hv; dsimp only [r0, bucketsDet]
      have : v ∈ s1.s1List := by rw [← List.mem_toFinset, hs1_set]; exact hv
      simp [this]
    · dsimp only [r0]
      have : 1 * (3 * r.G.n) ≤ r.A.card * (3 * r.G.n) := Nat.mul_le_mul_right _ (by omega)
      omega
    · dsimp only [r0]
      have : (S1.card + 1) * (3 * r.G.n) ≤ r.A.card * (3 * r.G.n) := Nat.mul_le_mul_right _ (by omega)
      have hmul : (S1.card + 1) * (3 * r.G.n) = 3 * r.G.n + S1.card * (3 * r.G.n) := by ring
      omega
    · dsimp only [r0]; omega
    · intro chs0
      have hcomb := case2Fwd_combine_eqs (K := K) hd_nn hAsub hcard2 chRoot hpiv hpO_ch hpI_ch
        chs0 out1.chs hfwd hcase2
      simp only [hBout_eq, hBoutPrev_eq, hBin_eq, hBinBar_eq, hS1_eq'] at hcomb
      have hb := hboundAll (combineChoices chRoot chs0 out1.chs)
      have hN : (pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) (combineChoices chRoot chs0 out1.chs) [] r.A).graph.n =
          (pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) chs0 [] S1).graph.n + Pmid.graph.n +
          (pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) out1.chs [] BinBar).graph.n := by
        rw [hcomb.1]; simp [layeredProj, layeredN, midGraph, Pmid, Vmid, M]; omega
      have hM : (pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) chs0 [] S1).graph.m + Pmid.graph.m +
          (pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) out1.chs [] BinBar).graph.m ≤
          (pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) (combineChoices chRoot chs0 out1.chs) [] r.A).graph.m := by
        rw [hcomb.1]; simp [layeredProj, Graph.m, layeredIntraEdges, List.range_succ, midGraph, Pmid, Vmid, M]; omega
      have hpis2 : (r.pis0 ++ out1.newPis ++ prep.midList).length =
          r.pis0.length + (pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) out1.chs [] BinBar).graph.n + Pmid.graph.n := by
        simp only [List.length_append, hout1_slice.1, hmidSpec.1, Pmid, M]
      have heMid_len : eMid.length = Pmid.graph.m := by
        have := hmidSpec.2.2.2.1.length_eq; simpa [castEdges, mapEdgeEnds, Graph.m, Pmid, eMid] using this
      have hedg2 : (r.edges0 ++ out1.newEdges ++ eMid).length =
          r.edges0.length + (pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) out1.chs [] BinBar).graph.m + Pmid.graph.m := by
        simp only [List.length_append, hout1_slice.edges_length, heMid_len]
      have hT := hb.2.2.1; rw [hcomb.2.2.2.2.1] at hT
      dsimp only [r0]
      exact ⟨by omega, by omega, by dsimp only [used1, usedPrep]; omega, hb0_all chs0⟩
  let smIn : SmallChildIn := ⟨r0, r.framePtr, s1.s1List⟩
  sep_step from smIn
  rename PcRecOut _ _ _ => out0
  have hout0_post : PcRecPostPure K r0
      [r.c.ctx, r.state, r.framePtr, S1.card, r.G.degSum S1, r.framePtr + 3 * r.G.n] 0 out0 := by assumption
  -- Reassemble frame
  sep_apply (list_replicate_split r.framePtr ((S1.card + 1) * (3 * r.G.n))
    ((r.A.card - (S1.card + 1)) * (3 * r.G.n))).symm
  sep_apply (congrArg (fun k => Assn.list r.framePtr (List.replicate k 0)) hfp_split.symm)
  -- Call 3: `arenaMerge`
  set used2 := used1 + 2 * S1.card + out0.tankUsed
  have hused2_le : used2 ≤ r.tankRem0 := by
    have ht0 : out0.tankUsed ≤ pcTankCharge r.G r.dEff r.lam out0.chs S1 := hout0_post.2.2.2.2.2.2.2
    have hrem0 := (hr0_pre.2.2.2.2.2.2.2.2.2.2.2 out0.chs).2.2.1
    dsimp only [r0, used2] at hrem0 ⊢; omega
  sep_apply (show pcArena r.c r.nCap r.mCap r.state (r.pis0 ++ out1.newPis ++ prep.midList ++ out0.newPis)
      out0.nexts1 out0.heads1 out0.tails1 out0.reps1
      (r.edges0 ++ out1.newEdges ++ eMid ++ out0.newEdges)
      (r.tankPtr0 + used1 + 2 * S1.card + out0.tankUsed) =
    Assn.list r.c.piArr ((r.pis0 ++ out1.newPis ++ prep.midList ++ out0.newPis) ++
      List.replicate (r.nCap - (r.pis0 ++ out1.newPis ++ prep.midList ++ out0.newPis).length) 0) *
    Assn.list r.c.nextArr out0.nexts1 * Assn.list r.c.headArr out0.heads1 *
    Assn.list r.c.tailArr out0.tails1 * Assn.list r.c.repArr out0.reps1 *
    Assn.list r.c.edgeU ((r.edges0 ++ out1.newEdges ++ eMid ++ out0.newEdges).map (·.1) ++
      List.replicate (r.mCap - (r.edges0 ++ out1.newEdges ++ eMid ++ out0.newEdges).length) 0) *
    Assn.list r.c.edgeV ((r.edges0 ++ out1.newEdges ++ eMid ++ out0.newEdges).map (·.2.1) ++
      List.replicate (r.mCap - (r.edges0 ++ out1.newEdges ++ eMid ++ out0.newEdges).length) 0) *
    Assn.list r.c.edgeW ((r.edges0 ++ out1.newEdges ++ eMid ++ out0.newEdges).map (·.2.2) ++
      List.replicate (r.mCap - (r.edges0 ++ out1.newEdges ++ eMid ++ out0.newEdges).length) 0) *
    Assn.list r.state [(r.pis0 ++ out1.newPis ++ prep.midList ++ out0.newPis).length,
      (r.edges0 ++ out1.newEdges ++ eMid ++ out0.newEdges).length,
      r.tankPtr0 + used1 + 2 * S1.card + out0.tankUsed] from rfl)
  have hout0_slice := hout0_post.2.2.1
  have hout0_nlen : out0.nexts1.length = r.nCap := hout0_post.2.2.2.1
  have hout0_vb := hout0_post.2.2.2.2.1
  have hsH_len : sHList.length = s1.s1List.length := List.length_map ..
  have hsT_len : sTList.length = s1.s1List.length := List.length_map ..
  have hmerge_disj12 : ∀ u' < r.G.n, ∀ v ∈ s1.s1List, ∀ z ∈ out0.buckets1 u', z ∉ buckets2 v := by
    intro u' hu' v hv z hz0 hz2
    have hz2_lt : z < nMidHi := hmid_blt v (hs1_lt v hv) z hz2
    by_cases hu'S : u' ∈ S1
    · obtain ⟨x0, _, _, hz0_eq⟩ := (hout0_slice.2.2.2.2.1 u' hu'S).2 z |>.1 hz0
      dsimp only [r0, nMidHi] at hz0_eq hz2_lt; omega
    · rw [hout0_slice.2.2.2.2.2.1 u' hu'S] at hz0
      dsimp only [r0, bucketsDet] at hz0
      split_ifs at hz0 with hu'mem
      · simp at hz0
      · exact hmid_vb.2.2.2 u' hu' v (hs1_lt v hv) (fun heq => hu'mem (heq ▸ hv)) z hz0 hz2
  have hmerge_disj22 : ∀ v₁ ∈ s1.s1List, ∀ v₂ ∈ s1.s1List, v₁ ≠ v₂ →
      ∀ z ∈ buckets2 v₁, z ∉ buckets2 v₂ := fun v₁ hv₁ v₂ hv₂ hne =>
    hmid_vb.2.2.2 v₁ (hs1_lt v₁ hv₁) v₂ (hs1_lt v₂ hv₂) hne
  have hmerge_chains : ∀ j < s1.s1List.length,
      Chain out0.nexts1 (sHList.getD j 0) (sTList.getD j 0) (buckets2 (s1.s1List.getD j 0)) ∧
      (buckets2 (s1.s1List.getD j 0)).Nodup := by
    intro j hj
    have hvj_lt : s1.s1List.getD j 0 < r.G.n :=
      hs1_lt _ (by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj)
    refine ⟨(hdet_vb_ch.2 j hj hvj_lt).mono (by rw [hout0_nlen, hmid_nlen]) ?_,
      (hmid_vb.2.2.1 _ hvj_lt).2⟩
    intro z hz
    exact hout0_post.2.2.2.2.2.2.1 z (hmid_blt _ hvj_lt z hz) fun w hw => by
      dsimp only [r0, bucketsDet]
      have : w ∈ s1.s1List := by rw [← List.mem_toFinset, hs1_set]; exact hw
      simp [this]
  sep_step from (r.G.n, r.nCap, out0.nexts1, out0.heads1, out0.tails1, s1.s1List,
    sHList, sTList, out0.buckets1, buckets2)
  rename MergeRes => mres
  -- Repack `pcArena` and remaining tank
  sep_apply (show Assn.list (r.tankPtr0 + used1 + 2 * S1.card + out0.tankUsed)
      (List.replicate (r.tankRem0 - (used1 + 2 * S1.card) - out0.tankUsed) 0) =
    Assn.list (r.tankPtr0 + used2) (List.replicate (r.tankRem0 - used2) 0) by
      rw [show r.tankPtr0 + used1 + 2 * S1.card + out0.tankUsed = r.tankPtr0 + used2 by dsimp only [used2]; omega,
        show r.tankRem0 - (used1 + 2 * S1.card) - out0.tankUsed = r.tankRem0 - used2 by dsimp only [used2]; omega])
  sep_apply (show Assn.list r.c.piArr ((r.pis0 ++ out1.newPis ++ prep.midList ++ out0.newPis) ++
      List.replicate (r.nCap - (r.pis0 ++ out1.newPis ++ prep.midList ++ out0.newPis).length) 0) *
    Assn.list r.c.nextArr mres.nexts * Assn.list r.c.headArr mres.heads *
    Assn.list r.c.tailArr mres.tails * Assn.list r.c.repArr out0.reps1 *
    Assn.list r.c.edgeU ((r.edges0 ++ out1.newEdges ++ eMid ++ out0.newEdges).map (·.1) ++
      List.replicate (r.mCap - (r.edges0 ++ out1.newEdges ++ eMid ++ out0.newEdges).length) 0) *
    Assn.list r.c.edgeV ((r.edges0 ++ out1.newEdges ++ eMid ++ out0.newEdges).map (·.2.1) ++
      List.replicate (r.mCap - (r.edges0 ++ out1.newEdges ++ eMid ++ out0.newEdges).length) 0) *
    Assn.list r.c.edgeW ((r.edges0 ++ out1.newEdges ++ eMid ++ out0.newEdges).map (·.2.2) ++
      List.replicate (r.mCap - (r.edges0 ++ out1.newEdges ++ eMid ++ out0.newEdges).length) 0) *
    Assn.list r.state [(r.pis0 ++ out1.newPis ++ prep.midList ++ out0.newPis).length,
      (r.edges0 ++ out1.newEdges ++ eMid ++ out0.newEdges).length,
      r.tankPtr0 + used1 + 2 * S1.card + out0.tankUsed] =
    pcArena r.c r.nCap r.mCap r.state (r.pis0 ++ out1.newPis ++ prep.midList ++ out0.newPis)
      mres.nexts mres.heads mres.tails out0.reps1
      (r.edges0 ++ out1.newEdges ++ eMid ++ out0.newEdges) (r.tankPtr0 + used2) by
      rw [show r.tankPtr0 + used1 + 2 * S1.card + out0.tankUsed = r.tankPtr0 + used2 by dsimp only [used2]; omega]; rfl)
  let s2Out : Case2FwdS2Out r.G r.dEff r.lam := ⟨out0, mres⟩
  refine SE.ret (EvalsTo.const (by omega)) rfl rfl ?_
  refine le_trans ?_ (Assn.mul_le_mul_of_le (Assn.le_iSup_of s2Out le_rfl) le_rfl)
  dsimp only [argRegs, List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.getD_some, Expr.size, s2Out, smIn, r0]
  sep_entail
  · have hchg0 : pcRecCharge K r.G r.dEff r.lam out0.chs S1 ≤ b0 := hb0_all out0.chs
    rw [hs1_len]
    have hdist : (Kdet + Ksm + Kmrg) * (S1.card + 1) =
        Kdet * (S1.card + 1) + Ksm * (S1.card + 1) + Kmrg * (S1.card + 1) := by ring
    dsimp only [S1, BoutPrev, Bin, io, ii] at hdist hchg0 ⊢
    omega

/-! ## Stage 3: `pcCase2FwdStage3` (2 calls: `pcAddInterMarked` ×2) -/

/-- Stage 3 of Case 2 (forward): adds inter-layer edges from `HoutTilde` (`[nMidHi, nTHi)`,
`forbid = S1`) and `Hmid` (`[nMidLo, nMidHi)`, `forbid = Bin`) into `A`. -/
wram_def pcCase2FwdStage3 (interMarkP : ℕ) (ctx, state, ssBase, rec8, s1Rec) {
  s1Buf := mem[s1Rec + 0]
  s1Len := mem[s1Rec + 1]
  nMidLo := mem[s1Rec + 2]
  nMidHi := mem[s1Rec + 3]
  bIn := mem[rec8 + 4]
  nIn := mem[rec8 + 5]
  nTHi := mem[state + 0]
  oG := mem[ctx + 0]
  bG := mem[ctx + 1]
  wtG := mem[ctx + 2]
  tmpMark := mem[ctx + 15]
  piArr := mem[ctx + 19]
  repArr := mem[ctx + 23]
  edgeU := mem[ctx + 24]
  edgeV := mem[ctx + 25]
  edgeW := mem[ctx + 26]
  x := interMarkP(oG, bG, wtG, piArr, repArr, edgeU, edgeV, edgeW, state, ssBase, tmpMark,
    s1Buf, s1Len, nMidHi, nTHi)
  x := interMarkP(oG, bG, wtG, piArr, repArr, edgeU, edgeV, edgeW, state, ssBase, tmpMark,
    bIn, nIn, nMidLo, nMidHi)
  return 0
}

structure Case2FwdS3In where
  G : Graph
  Grev : Graph
  dEff : ℕ
  lam : ℕ
  nCap : ℕ
  mCap : ℕ
  c : PcCtx
  state : ℕ
  ssBase : ℕ
  rec8 : ℕ
  s1Rec : ℕ
  A : Finset ℕ
  pis : List ℕ
  nexts : List ℕ
  heads : List ℕ
  tails : List ℕ
  reps : List ℕ
  edges : List (ℕ × ℕ × ℕ)
  tankPtr : ℕ
  bOut : ℕ
  nOut : ℕ
  bOutPrev : ℕ
  lenOutPrev : ℕ
  bIn : ℕ
  bInPrev : ℕ
  lenInPrev : ℕ
  s1Buf : ℕ
  nMidLo : ℕ
  nMidHi : ℕ
  bInL : List ℕ
  s1List : List ℕ

def pcCase2FwdStage3Spec (w : ℕ) : Spec Case2FwdS3In where
  pre := fun x args =>
    let e0 := interRangeEdges x.G x.pis x.reps x.A x.s1List.toFinset x.nMidHi (x.pis.length - x.nMidHi)
    let e1 := interRangeEdges x.G x.pis x.reps x.A x.bInL.toFinset x.nMidLo (x.nMidHi - x.nMidLo)
    ⌜args = [x.c.ctx, x.state, x.ssBase, x.rec8, x.s1Rec] ∧
      PcCtxValid w x.G x.Grev x.dEff x.lam x.nCap x.mCap x.c ∧
      x.pis.length ≤ x.nCap ∧ x.reps.length = x.G.n ∧
      (∀ v ∈ x.s1List, v < x.G.n) ∧ (∀ v ∈ x.bInL, v < x.G.n) ∧
      x.nMidLo ≤ x.nMidHi ∧ x.nMidHi ≤ x.pis.length ∧
      (∀ u', x.nMidLo ≤ u' → u' < x.pis.length → x.pis.getD u' 0 < x.G.n) ∧
      x.edges.length + (e0 ++ e1).length ≤ x.mCap⌝ *
      pcReadOnly x.c x.G x.Grev x.dEff x.lam *
      pcScratch x.c x.G.n *
      pcArena x.c x.nCap x.mCap x.state x.pis x.nexts x.heads x.tails x.reps x.edges x.tankPtr *
      sparseSet x.ssBase x.G.n x.A *
      Assn.list x.rec8 [x.bOut, x.nOut, x.bOutPrev, x.lenOutPrev, x.bIn, x.bInL.length, x.bInPrev, x.lenInPrev] *
      Assn.list x.bIn x.bInL *
      Assn.list x.s1Rec [x.s1Buf, x.s1List.length, x.nMidLo, x.nMidHi] *
      Assn.list x.s1Buf x.s1List
  post := fun x args ret =>
    let e0 := interRangeEdges x.G x.pis x.reps x.A x.s1List.toFinset x.nMidHi (x.pis.length - x.nMidHi)
    let e1 := interRangeEdges x.G x.pis x.reps x.A x.bInL.toFinset x.nMidLo (x.nMidHi - x.nMidLo)
    ⌜args = [x.c.ctx, x.state, x.ssBase, x.rec8, x.s1Rec] ∧ ret = 0⌝ *
      pcReadOnly x.c x.G x.Grev x.dEff x.lam *
      pcScratch x.c x.G.n *
      pcArena x.c x.nCap x.mCap x.state x.pis x.nexts x.heads x.tails x.reps
        (x.edges ++ (e0 ++ e1)) x.tankPtr *
      sparseSet x.ssBase x.G.n x.A *
      Assn.list x.rec8 [x.bOut, x.nOut, x.bOutPrev, x.lenOutPrev, x.bIn, x.bInL.length, x.bInPrev, x.lenInPrev] *
      Assn.list x.bIn x.bInL *
      Assn.list x.s1Rec [x.s1Buf, x.s1List.length, x.nMidLo, x.nMidHi] *
      Assn.list x.s1Buf x.s1List

attribute [local irreducible] wadjNat offsets targets wTargetsNat outAdj in
theorem pcCase2FwdStage3_meets {w : ℕ} {p : Program} {f interMarkP Kmrk : ℕ}
    (hp : p.procs[f]? = some (pcCase2FwdStage3 interMarkP))
    (hmrk : Meets w p interMarkP ((pcAddInterMarkedSpec w).withCost fun x _ =>
      let G := x.1
      let pis := x.2.2.2.1
      let forbs := x.2.2.2.2.2.2.2.1
      let nLo := x.2.2.2.2.2.2.2.2.2.2.1
      let nHi := x.2.2.2.2.2.2.2.2.2.2.2
      Kmrk * (forbs.length + (nHi - nLo) + rangeOutDegSum G pis nLo (nHi - nLo) + 1))) :
    Meets w p f ((pcCase2FwdStage3Spec w).withCost fun x _ =>
      Kmrk * (x.s1List.length + (x.pis.length - x.nMidHi) +
        rangeOutDegSum x.G x.pis x.nMidHi (x.pis.length - x.nMidHi) + 1) +
      Kmrk * (x.bInL.length + (x.nMidHi - x.nMidLo) +
        rangeOutDegSum x.G x.pis x.nMidLo (x.nMidHi - x.nMidLo) + 1) + 160) := by
  sep_enter x with hctxV hpis_le hrl hs1_lt hbI_lt hlo_le hhi_le hpis_lt hmcap_le
  have hGval : x.G.IsValid := hctxV.1
  have hncap_lt : x.nCap < 2 ^ w := hctxV.2.2.2.2.2.2.1
  have hmcap_lt : x.mCap < 2 ^ w := hctxV.2.2.2.2.2.2.2.1
  have hw1 : 1 < 2 ^ w := hctxV.2.2.2.2.2.2.2.2.1
  sep_apply (show pcReadOnly x.c x.G x.Grev x.dEff x.lam =
    Assn.list x.c.ctx (x.c.toList x.G x.dEff x.lam) *
    wadjNat x.c.oG x.c.bG x.c.wtG x.G * wadjNat x.c.oRev x.c.bRev x.c.wtRev x.Grev from rfl)
  sep_apply (show pcScratch x.c x.G.n =
    Assn.list x.c.st1 (List.replicate (dijStateSize x.G.n) 0) *
    Assn.list x.c.st2 (List.replicate (dijStateSize x.G.n) 0) *
    Assn.list x.c.md (List.replicate 6 0) *
    Assn.list x.c.tmpMark (List.replicate x.G.n 0) *
    Assn.list x.c.tmpMark2 (List.replicate x.G.n 0) *
    Assn.list x.c.parOut (List.replicate x.G.n 0) *
    Assn.list x.c.parIn (List.replicate x.G.n 0) from rfl)
  sep_apply (show pcArena x.c x.nCap x.mCap x.state x.pis x.nexts x.heads x.tails x.reps x.edges x.tankPtr =
    Assn.list x.c.piArr (x.pis ++ List.replicate (x.nCap - x.pis.length) 0) *
    Assn.list x.c.nextArr x.nexts * Assn.list x.c.headArr x.heads *
    Assn.list x.c.tailArr x.tails * Assn.list x.c.repArr x.reps *
    Assn.list x.c.edgeU (x.edges.map (·.1) ++ List.replicate (x.mCap - x.edges.length) 0) *
    Assn.list x.c.edgeV (x.edges.map (·.2.1) ++ List.replicate (x.mCap - x.edges.length) 0) *
    Assn.list x.c.edgeW (x.edges.map (·.2.2) ++ List.replicate (x.mCap - x.edges.length) 0) *
    Assn.list x.state [x.pis.length, x.edges.length, x.tankPtr] from rfl)
  sep_apply (show sparseSet x.ssBase x.G.n x.A =
    ⨆ ssRaw : SparseSetRaw, ⌜IsSparseSet x.G.n x.A ssRaw⌝ *
      Assn.list x.ssBase ssRaw.mark * Assn.list (x.ssBase + x.G.n) ssRaw.elems *
      Assn.list (x.ssBase + 2 * x.G.n) ssRaw.pos from rfl)
  have hss_inv : IsSparseSet x.G.n x.A ssRaw := by assumption
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  have hs1Buf_v : s1Buf = x.s1Buf := by simpa using hs1Buf
  have hs1Len_v : s1Len = x.s1List.length := by simpa using hs1Len
  have hnMidLo_v : nMidLo = x.nMidLo := by simpa using hnMidLo
  have hnMidHi_v : nMidHi = x.nMidHi := by simpa using hnMidHi
  have hbIn_v : bIn = x.bIn := by simpa using hbIn
  have hnIn_v : nIn = x.bInL.length := by simpa using hnIn
  have hnTHi_v : nTHi = x.pis.length := by simpa using hnTHi
  have hoG_v : oG = x.c.oG := by simpa [PcCtx.toList] using hoG
  have hbG_v : bG = x.c.bG := by simpa [PcCtx.toList] using hbG
  have hwtG_v : wtG = x.c.wtG := by simpa [PcCtx.toList] using hwtG
  have htmpMark_v : tmpMark = x.c.tmpMark := by simpa [PcCtx.toList] using htmpMark
  have hpiArr_v : piArr = x.c.piArr := by simpa [PcCtx.toList] using hpiArr
  have hrepArr_v : repArr = x.c.repArr := by simpa [PcCtx.toList] using hrepArr
  have hedgeU_v : edgeU = x.c.edgeU := by simpa [PcCtx.toList] using hedgeU
  have hedgeV_v : edgeV = x.c.edgeV := by simpa [PcCtx.toList] using hedgeV
  have hedgeW_v : edgeW = x.c.edgeW := by simpa [PcCtx.toList] using hedgeW
  subst hs1Buf_v; subst hs1Len_v; subst hnMidLo_v; subst hnMidHi_v
  subst hbIn_v; subst hnIn_v; subst hnTHi_v
  subst hoG_v; subst hbG_v; subst hwtG_v; subst htmpMark_v; subst hpiArr_v
  subst hrepArr_v; subst hedgeU_v; subst hedgeV_v; subst hedgeW_v
  have hmAllow : ValidMarks x.G.n x.A ssRaw.mark := hss_inv.2.1
  set e0 := interRangeEdges x.G x.pis x.reps x.A x.s1List.toFinset x.nMidHi (x.pis.length - x.nMidHi)
  set e1 := interRangeEdges x.G x.pis x.reps x.A x.bInL.toFinset x.nMidLo (x.nMidHi - x.nMidLo)
  have hm0 : x.edges.length + e0.length ≤ x.mCap := by
    rw [List.length_append] at hmcap_le; omega
  have hpis_lt0 : ∀ u', x.nMidHi ≤ u' → u' < x.pis.length → x.pis.getD u' 0 < x.G.n := fun u' h1 h2 =>
    hpis_lt u' (by omega) h2
  sep_step from (x.G, x.nCap, x.mCap, x.pis, x.reps, x.A, ssRaw.mark, x.s1List,
    x.edges, x.tankPtr, x.nMidHi, x.pis.length)
  have hm1 : (x.edges ++ e0).length + e1.length ≤ x.mCap := by
    simp only [List.length_append] at hmcap_le ⊢; omega
  have hpis_lt1 : ∀ u', x.nMidLo ≤ u' → u' < x.nMidHi → x.pis.getD u' 0 < x.G.n := fun u' h1 h2 =>
    hpis_lt u' h1 (by omega)
  sep_step from (x.G, x.nCap, x.mCap, x.pis, x.reps, x.A, ssRaw.mark, x.bInL,
    x.edges ++ e0, x.tankPtr, x.nMidLo, x.nMidHi)
  -- Repack everything
  sep_apply lists_le_sparseSet hss_inv
  sep_apply (show Assn.list x.c.ctx (x.c.toList x.G x.dEff x.lam) *
    wadjNat x.c.oG x.c.bG x.c.wtG x.G * wadjNat x.c.oRev x.c.bRev x.c.wtRev x.Grev =
    pcReadOnly x.c x.G x.Grev x.dEff x.lam from rfl)
  sep_apply (show Assn.list x.c.st1 (List.replicate (dijStateSize x.G.n) 0) *
    Assn.list x.c.st2 (List.replicate (dijStateSize x.G.n) 0) *
    Assn.list x.c.md (List.replicate 6 0) *
    Assn.list x.c.tmpMark (List.replicate x.G.n 0) *
    Assn.list x.c.tmpMark2 (List.replicate x.G.n 0) *
    Assn.list x.c.parOut (List.replicate x.G.n 0) *
    Assn.list x.c.parIn (List.replicate x.G.n 0) = pcScratch x.c x.G.n from rfl)
  have he_assoc : x.edges ++ e0 ++ e1 = x.edges ++ (e0 ++ e1) := List.append_assoc ..
  sep_apply (show Assn.list x.c.piArr (x.pis ++ List.replicate (x.nCap - x.pis.length) 0) *
    Assn.list x.c.nextArr x.nexts * Assn.list x.c.headArr x.heads *
    Assn.list x.c.tailArr x.tails * Assn.list x.c.repArr x.reps *
    Assn.list x.c.edgeU ((x.edges ++ e0 ++ e1).map (·.1) ++ List.replicate (x.mCap - (x.edges ++ e0 ++ e1).length) 0) *
    Assn.list x.c.edgeV ((x.edges ++ e0 ++ e1).map (·.2.1) ++ List.replicate (x.mCap - (x.edges ++ e0 ++ e1).length) 0) *
    Assn.list x.c.edgeW ((x.edges ++ e0 ++ e1).map (·.2.2) ++ List.replicate (x.mCap - (x.edges ++ e0 ++ e1).length) 0) *
    Assn.list x.state [x.pis.length, (x.edges ++ e0 ++ e1).length, x.tankPtr] =
    pcArena x.c x.nCap x.mCap x.state x.pis x.nexts x.heads x.tails x.reps (x.edges ++ (e0 ++ e1)) x.tankPtr by
      rw [he_assoc]; rfl)
  sep_step

/-! ## Top-level Case 2 (forward): 4-call composition -/

/-- Case 2 (forward) branch of `PathCover`. -/
wram_def pcCase2Fwd (prepP stage1P stage2P stage3P : ℕ)
    (ctx, state, ssBase, lenA, degA, framePtr, u) {
  rec8 := mem[state + 2]
  rec4 := prepP(ctx, state, ssBase, u)
  s1Rec := stage1P(ctx, state, ssBase, lenA, degA, framePtr, rec8, rec4)
  x := stage2P(ctx, state, framePtr, s1Rec)
  x := stage3P(ctx, state, ssBase, rec8, s1Rec)
  return 0
}

structure Case2FwdIn where
  recIn : PcRecIn
  u : ℕ
  gs1 : GrowSide
  gs2 : GrowSide
  preCost : ℕ

def pcCase2FwdSpec (w K Kpre N : ℕ) : Spec Case2FwdIn where
  pre := fun x args =>
    let r := x.recIn
    let bStop := r.lam + 9 * Nat.clog 2 r.G.n
    let Bout := outBall r.G r.A x.u (r.dEff : ℝ) (stopOut r.G r.A x.u r.dEff r.lam bStop)
    let Bin := inBall r.G r.A x.u (r.dEff : ℝ) (stopIn r.G r.A x.u r.dEff r.lam bStop)
    ⌜args = [r.c.ctx, r.state, r.ssBase, r.A.card, r.G.degSum r.A, r.framePtr, x.u] ∧
      PcRecPrePure w K r [r.c.ctx, r.state, r.ssBase, r.A.card, r.G.degSum r.A, r.framePtr] ∧
      r.A.card = N ∧ 2 ≤ r.A.card ∧ x.u ∈ r.A ∧
      GrowSideInv r.G (graphWAdj r.G) r.A x.u r.dEff r.lam bStop x.gs1 ∧
      GrowSideInv r.G.reverse (graphWAdj r.Grev) r.A x.u r.dEff r.lam bStop x.gs2 ∧
      x.gs1.done = true ∧
      r.G.degSum Bout ≤ r.G.degSum Bin ∧
      ¬ ((r.G.degSum Bout : ℝ) < (1 - eps (r.lam : ℝ)) * (r.G.degSum r.A : ℝ)) ∧
      x.preCost ≤ Kpre * (Nat.log 2 r.G.n + 1) * (r.G.degSum Bout + 1)⌝ *
      pcReadOnly r.c r.G r.Grev r.dEff r.lam *
      dijState r.c.st1 r.G.n (graphWAdj r.G) x.gs1.core *
      dijState r.c.st2 r.G.n (graphWAdj r.Grev) x.gs2.core *
      Assn.list r.c.md (growMeta x.gs1 ++ growMeta x.gs2) *
      Assn.list r.c.tmpMark (List.replicate r.G.n 0) *
      Assn.list r.c.tmpMark2 (List.replicate r.G.n 0) *
      Assn.list r.c.parOut (List.replicate r.G.n 0) *
      Assn.list r.c.parIn (List.replicate r.G.n 0) *
      pcArena r.c r.nCap r.mCap r.state r.pis0 r.nexts0 r.heads0 r.tails0 r.reps0 r.edges0 r.tankPtr0 *
      sparseSet r.ssBase r.G.n r.A *
      Assn.list r.framePtr (List.replicate (r.A.card * (3 * r.G.n)) 0) *
      Assn.list r.tankPtr0 (List.replicate r.tankRem0 0) *
      Assn.credits ((r.budget - x.preCost : ℕ) : ℤ)
  post := fun x args ret =>
    ⨆ (out : PcRecOut x.recIn.G x.recIn.dEff x.recIn.lam),
      let r := x.recIn
      ⌜args = [r.c.ctx, r.state, r.ssBase, r.A.card, r.G.degSum r.A, r.framePtr, x.u] ∧
        PcRecPostPure K r [r.c.ctx, r.state, r.ssBase, r.A.card, r.G.degSum r.A, r.framePtr] ret out⌝ *
      pcReadOnly r.c r.G r.Grev r.dEff r.lam *
      pcScratch r.c r.G.n *
      pcArena r.c r.nCap r.mCap r.state (r.pis0 ++ out.newPis) out.nexts1 out.heads1 out.tails1
        out.reps1 (r.edges0 ++ out.newEdges) (r.tankPtr0 + out.tankUsed) *
      sparseSet r.ssBase r.G.n r.A *
      Assn.list r.framePtr (List.replicate (r.A.card * (3 * r.G.n)) 0) *
      Assn.list (r.tankPtr0 + out.tankUsed) (List.replicate (r.tankRem0 - out.tankUsed) 0) *
      Assn.credits ((r.budget - pcRecCharge K r.G r.dEff r.lam out.chs r.A : ℕ) : ℤ) *
      Assn.gc

private theorem case2Fwd_credit_nat
    {K Kpre Kp Ks1 Ks2 Kmrk logN degO degI degA cardO cardI cardS1 cardVmid nP1 rDeg1 rDeg2 nI preCost : ℕ}
    (hK : Kpre + Kp + Ks1 + 2 * Ks2 + 12 * Kmrk + 450 ≤ K)
    (hlogN : 1 ≤ logN)
    (hcardO : cardO ≤ degO + 1)
    (hcardI : cardI ≤ degI + 1)
    (hcardS1 : cardS1 ≤ cardI)
    (hcardVmid : cardVmid ≤ cardO + cardI)
    (hnP1 : nP1 ≤ cardS1 + 4 * degA)
    (hrDeg1 : rDeg1 ≤ 4 * degA)
    (hrDeg2 : rDeg2 ≤ degO + degI)
    (hpre : preCost ≤ Kpre * logN * (degO + 1)) :
    preCost + Kp * logN * (degO + degI + 1) + Ks1 * (degO + degI + 1) +
      (Ks2 * (cardS1 + 1) + 180) +
      (Kmrk * (cardS1 + nP1 + rDeg1 + 1) + Kmrk * (cardI + cardVmid + rDeg2 + 1) + 160) + 100 ≤
      K * logN * (degO + degI + degA + nI + 1) := by
  set S0 := degO + degI + 1
  set SAll := degO + degI + degA + nI + 1
  have hSAll : 1 ≤ SAll := by omega
  have hpre1 : preCost ≤ Kpre * logN * SAll :=
    le_trans hpre (Nat.mul_le_mul_left _ (by omega))
  have hp1 : Kp * logN * S0 ≤ Kp * logN * SAll :=
    Nat.mul_le_mul_left _ (by omega)
  have hs1 : Ks1 * S0 ≤ Ks1 * logN * SAll :=
    le_trans (Nat.mul_le_mul_left _ (by omega : S0 ≤ SAll)) (mul_le_mul_log hlogN)
  have hs2 : Ks2 * (cardS1 + 1) ≤ 2 * Ks2 * logN * SAll := by
    have : Ks2 * (cardS1 + 1) ≤ 2 * Ks2 * SAll := by
      calc _ ≤ Ks2 * (2 * SAll) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * Ks2 * SAll := by ring
    exact le_trans this (mul_le_mul_log hlogN)
  have hm1 : Kmrk * (cardS1 + nP1 + rDeg1 + 1) ≤ 8 * Kmrk * logN * SAll := by
    have : Kmrk * (cardS1 + nP1 + rDeg1 + 1) ≤ 8 * Kmrk * SAll := by
      calc _ ≤ Kmrk * (8 * SAll) := Nat.mul_le_mul_left _ (by omega)
        _ = 8 * Kmrk * SAll := by ring
    exact le_trans this (mul_le_mul_log hlogN)
  have hm2 : Kmrk * (cardI + cardVmid + rDeg2 + 1) ≤ 4 * Kmrk * logN * SAll := by
    have : Kmrk * (cardI + cardVmid + rDeg2 + 1) ≤ 4 * Kmrk * SAll := by
      calc _ ≤ Kmrk * (4 * SAll) := Nat.mul_le_mul_left _ (by omega)
        _ = 4 * Kmrk * SAll := by ring
    exact le_trans this (mul_le_mul_log hlogN)
  have h450 : 450 ≤ 450 * logN * SAll := le_mul_log_S hlogN hSAll
  have hmulK : (Kpre + Kp + Ks1 + 2 * Ks2 + 12 * Kmrk + 450) * logN * SAll ≤ K * logN * SAll :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hK)
  have hexp : (Kpre + Kp + Ks1 + 2 * Ks2 + 12 * Kmrk + 450) * logN * SAll =
      Kpre * logN * SAll + Kp * logN * SAll + Ks1 * logN * SAll +
      2 * Ks2 * logN * SAll + 8 * Kmrk * logN * SAll + 4 * Kmrk * logN * SAll +
      450 * logN * SAll := by ring
  omega

private def pcArenaBody2F (c : PcCtx) (nCap mCap : ℕ)
    (pis nexts heads tails reps : List ℕ) (edges : List (ℕ × ℕ × ℕ)) : Assn :=
  Assn.list c.piArr (pis ++ List.replicate (nCap - pis.length) 0) *
  Assn.list c.nextArr nexts * Assn.list c.headArr heads *
  Assn.list c.tailArr tails * Assn.list c.repArr reps *
  Assn.list c.edgeU (edges.map (·.1) ++ List.replicate (mCap - edges.length) 0) *
  Assn.list c.edgeV (edges.map (·.2.1) ++ List.replicate (mCap - edges.length) 0) *
  Assn.list c.edgeW (edges.map (·.2.2) ++ List.replicate (mCap - edges.length) 0)

private theorem pcArena_eq_body2F (c : PcCtx) (nCap mCap state : ℕ)
    (pis nexts heads tails reps : List ℕ) (edges : List (ℕ × ℕ × ℕ)) (tankPtr : ℕ) :
    pcArena c nCap mCap state pis nexts heads tails reps edges tankPtr =
      pcArenaBody2F c nCap mCap pis nexts heads tails reps edges *
      Assn.list state [pis.length, edges.length, tankPtr] := rfl

attribute [local irreducible] wadjNat offsets targets wTargetsNat outAdj scatterPrefix midVertices
  dijState sparseSet pcReadOnly growMeta pcArenaBody2F in
theorem pcCase2Fwd_meets {w K Kpre N : ℕ} {p : Program}
    {f prepP stage1P stage2P stage3P Kp Ks1 Ks2 Kmrk : ℕ}
    (hp : p.procs[f]? = some (pcCase2Fwd prepP stage1P stage2P stage3P))
    (hprep : Meets w p prepP ((pcCase2FwdPrepSpec w).withCost fun x _ =>
      let bStop := x.lam + 9 * Nat.clog 2 x.G.n
      let Bout := outBall x.G x.A x.u (x.dEff : ℝ) (stopOut x.G x.A x.u x.dEff x.lam bStop)
      let Bin := inBall x.G x.A x.u (x.dEff : ℝ) (stopIn x.G x.A x.u x.dEff x.lam bStop)
      Kp * (Nat.log 2 x.G.n + 1) * (x.G.degSum Bout + x.G.degSum Bin + 1)))
    (hs1 : Meets w p stage1P ((pcCase2FwdStage1Spec w K N).withCost fun x _ =>
      let r := x.recIn
      let io := iOut r.G r.A x.u (r.dEff : ℝ) (r.lam : ℝ)
      let ii := iIn r.G r.A x.u (r.dEff : ℝ) (r.lam : ℝ)
      let Bout := outBall r.G r.A x.u (r.dEff : ℝ) io
      let Bin := inBall r.G r.A x.u (r.dEff : ℝ) ii
      Ks1 * (r.G.degSum Bout + r.G.degSum Bin + 1)))
    (hs2 : Meets w p stage2P ((pcCase2FwdStage2Spec w K N).withCost fun x _ =>
      let r := x.recIn
      let io := iOut r.G r.A x.u (r.dEff : ℝ) (r.lam : ℝ)
      let ii := iIn r.G r.A x.u (r.dEff : ℝ) (r.lam : ℝ)
      let BoutPrev := outBall r.G r.A x.u (r.dEff : ℝ) (io - 1)
      let Bin := inBall r.G r.A x.u (r.dEff : ℝ) ii
      let S1 := (r.A \ BoutPrev) ∩ Bin
      Ks2 * (S1.card + 1) + 180))
    (hs3 : Meets w p stage3P ((pcCase2FwdStage3Spec w).withCost fun x _ =>
      Kmrk * (x.s1List.length + (x.pis.length - x.nMidHi) +
        rangeOutDegSum x.G x.pis x.nMidHi (x.pis.length - x.nMidHi) + 1) +
      Kmrk * (x.bInL.length + (x.nMidHi - x.nMidLo) +
        rangeOutDegSum x.G x.pis x.nMidLo (x.nMidHi - x.nMidLo) + 1) + 160))
    (hK : Kpre + Kp + Ks1 + 2 * Ks2 + 12 * Kmrk + 450 ≤ K) :
    Meets w p f (pcCase2FwdSpec w K Kpre N) := by
  sep_enter ⟨r, u, gs1, gs2, preCost⟩
    with hpre hcardN hcard2 huA hgs1 hgs2 hdone1 hfwd hcase2 hpreCost
  have hctxV := hpre.2.1
  have hAsub := hpre.2.2.1
  have hbuck_nil0 := hpre.2.2.2.2.2.2.2.1
  have htank_lt := hpre.2.2.2.2.2.2.2.2.2.2.1
  have hboundAll := hpre.2.2.2.2.2.2.2.2.2.2.2
  have hGval : r.G.IsValid := hctxV.1
  have hGnn : r.G.IsNonneg := hctxV.2.1
  have hlam1 : 1 ≤ r.lam := by have := hctxV.lam_ge_10000; omega
  have hlam_pos : (0 : ℝ) < (r.lam : ℝ) := hctxV.lam_pos_real
  have hlam_ge : 10000 * (Real.logb 2 (r.G.n : ℝ)) ^ 4 ≤ (r.lam : ℝ) :=
    lam_ge_ten_thousand_log_pow4 hctxV.2.2.2.2.2.1
  have hd_nn : (0 : ℝ) ≤ (r.dEff : ℝ) := Nat.cast_nonneg r.dEff
  set bStop := r.lam + 9 * Nat.clog 2 r.G.n
  set io := iOut r.G r.A u (r.dEff : ℝ) (r.lam : ℝ)
  set ii := iIn r.G r.A u (r.dEff : ℝ) (r.lam : ℝ)
  have hstopO : stopOut r.G r.A u r.dEff r.lam bStop = io := stopOut_eq_iOut hlam1
  have hstopI : stopIn r.G r.A u r.dEff r.lam bStop = ii := stopIn_eq_iIn hlam1
  set Bout := outBall r.G r.A u (r.dEff : ℝ) io
  set BoutPrev := outBall r.G r.A u (r.dEff : ℝ) (io - 1)
  set Bin := inBall r.G r.A u (r.dEff : ℝ) ii
  set BinPrev := inBall r.G r.A u (r.dEff : ℝ) (ii - 1)
  set BinBar := r.A \ BinPrev
  set S1 := (r.A \ BoutPrev) ∩ Bin
  have hfwd_io : r.G.degSum Bout ≤ r.G.degSum Bin := by simpa [hstopO, hstopI] using hfwd
  have hcase2_io : ¬ ((r.G.degSum Bout : ℝ) < (1 - eps (r.lam : ℝ)) * (r.G.degSum r.A : ℝ)) := by
    simpa [hstopO] using hcase2
  have hpreCost_io : preCost ≤ Kpre * (Nat.log 2 r.G.n + 1) * (r.G.degSum Bout + 1) := by
    simpa [hstopO] using hpreCost
  have hBout_sub : Bout ⊆ r.A := outBall_subset_of_mem huA
  have hBoutPrev_sub : BoutPrev ⊆ Bout := outBall_mono hd_nn (Nat.sub_le io 1)
  have hBin_sub : Bin ⊆ r.A := inBall_subset_of_mem huA
  have hBinPrev_sub : BinPrev ⊆ Bin := inBall_mono hd_nn (Nat.sub_le ii 1)
  have hBinBar_sub : BinBar ⊆ r.A := Finset.sdiff_subset
  have hS1_sub : S1 ⊆ r.A := Finset.Subset.trans Finset.inter_subset_right hBin_sub
  have hBout_c : Bout.card ≤ r.G.degSum Bout + 1 := card_outBall_le_degSum_add_one hGval
  have hBin_c : Bin.card ≤ r.G.degSum Bin + 1 := card_inBall_le_degSum_add_one hGval
  have hS1_c : S1.card ≤ Bin.card := Finset.card_le_card Finset.inter_subset_right
  set logN := Nat.log 2 r.G.n + 1
  have hlogN : 1 ≤ logN := Nat.succ_pos _
  -- Tank check for `prep` using any dummy choice
  have hrem_prep : 12 + 6 * Bout.card + 5 * Bin.card ≤ r.tankRem0 := by
    obtain ⟨chD, hpivD⟩ : ∃ ch : PathCoverChoices r.G (r.dEff : ℝ) (r.lam : ℝ), ch.pivot r.A = u :=
      ⟨mkRootChoice hGnn (r.dEff : ℝ) (r.lam : ℝ) r.A u huA,
       mkRootChoice_pivot hGnn (r.dEff : ℝ) (r.lam : ℝ) r.A u huA⟩
    have hcombD := case2Fwd_combine_eqs (K := K) hd_nn hAsub hcard2 chD hpivD rfl rfl
      (fun _ => chD) (fun _ => chD) hfwd_io hcase2_io
    have hT := (hboundAll (combineChoices chD (fun _ => chD) (fun _ => chD))).2.2.1
    rw [hcombD.2.2.2.2.1] at hT; dsimp only [Bout, Bin, io, ii] at hBout_c hBin_c ⊢; omega
  -- Read `rec8 := mem[state + 2]`
  sep_apply pcArena_eq_body2F r.c r.nCap r.mCap r.state r.pis0 r.nexts0 r.heads0 r.tails0 r.reps0
    r.edges0 r.tankPtr0
  sep_step
  have hrec8_v : rec8 = r.tankPtr0 := by simpa using hrec8
  subst hrec8_v
  -- Call 1: `pcCase2FwdPrep`
  let prepIn : Case2PrepIn := ⟨r.G, r.Grev, r.dEff, r.lam, r.nCap, r.mCap, r.c, r.state, r.ssBase,
    r.A, u, gs1, gs2, r.pis0.length, r.edges0.length, r.tankPtr0, r.tankRem0⟩
  have hrem_prep' : 12 + 6 * (outBall r.G r.A u (r.dEff : ℝ) (stopOut r.G r.A u r.dEff r.lam bStop)).card +
      5 * (inBall r.G r.A u (r.dEff : ℝ) (stopIn r.G r.A u r.dEff r.lam bStop)).card ≤ r.tankRem0 := by
    rw [hstopO, hstopI]; exact hrem_prep
  sep_step from prepIn
  rename Case2PrepOut => prep
  have hprep_p : prep.bOutL.Nodup ∧ prep.bOutL.toFinset = Bout ∧ prep.bOutL.length = Bout.card ∧
      prep.prevOutL.Nodup ∧ prep.prevOutL.toFinset = BoutPrev ∧ prep.prevOutL.length = BoutPrev.card ∧
      prep.bInL.Nodup ∧ prep.bInL.toFinset = Bin ∧ prep.bInL.length = Bin.card ∧
      prep.prevInL.Nodup ∧ prep.prevInL.toFinset = BinPrev ∧ prep.prevInL.length = BinPrev.card ∧
      prep.mList.Nodup ∧ prep.mList.toFinset = Bout ∩ Bin ∧ prep.mList.length = (Bout ∩ Bin).card ∧
      prep.midList.Nodup ∧ prep.midList.toFinset = midVertices prep.parOutFn prep.parInFn u Bout Bin ∧
      prep.midList.length = (midVertices prep.parOutFn prep.parInFn u Bout Bin).card ∧
      (r.G.induce Bout).IsSPT u prep.parOutFn ∧ IsParentTree prep.parOutFn u Bout ∧
      ((r.G.induce Bin).reverse).IsSPT u prep.parInFn ∧ IsParentTree prep.parInFn u Bin :=
    ⟨by assumption, by assumption, by assumption, by assumption, by assumption, by assumption,
     by assumption, by assumption, by assumption, by assumption, by assumption, by assumption,
     by assumption, by assumption, by assumption, by assumption, by assumption, by assumption,
     by assumption, by assumption, by assumption, by assumption⟩
  set usedPrep := 12 + 6 * Bout.card + 5 * Bin.card
  set Vmid := midVertices prep.parOutFn prep.parInFn u Bout Bin
  have hVmid_sub : Vmid ⊆ Bout ∪ Bin := midVertices_subset_union hprep_p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hprep_p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hVmid_c : Vmid.card ≤ Bout.card + Bin.card :=
    midVertices_card_le hprep_p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hprep_p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  -- Repack `pcArena`
  sep_apply (pcArena_eq_body2F r.c r.nCap r.mCap r.state r.pis0 r.nexts0 r.heads0 r.tails0 r.reps0
    r.edges0 (r.tankPtr0 + usedPrep)).symm
  -- Build exact root choice with `parOutFn, parInFn`
  obtain ⟨chRoot, hpiv, hpO_ch, hpI_ch⟩ :
      ∃ ch : PathCoverChoices r.G (r.dEff : ℝ) (r.lam : ℝ),
        ch.pivot r.A = u ∧ ch.parOut r.A = prep.parOutFn ∧ ch.parIn r.A = prep.parInFn :=
    ⟨mkRootChoiceSpt hGnn (r.dEff : ℝ) (r.lam : ℝ) r.A u huA prep.parOutFn prep.parInFn
      hprep_p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hprep_p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     mkRootChoiceSpt_eqs hGnn (r.dEff : ℝ) (r.lam : ℝ) r.A u huA prep.parOutFn prep.parInFn
      hprep_p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hprep_p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  let chsDummy : List ℕ → PathCoverChoices r.G (r.dEff : ℝ) (r.lam : ℝ) := fun _ => chRoot
  have hBout_eq : outBall r.G r.A u (r.dEff : ℝ) (iOut r.G r.A u (r.dEff : ℝ) (r.lam : ℝ)) = Bout := rfl
  have hBoutPrev_eq : outBall r.G r.A u (r.dEff : ℝ) (iOut r.G r.A u (r.dEff : ℝ) (r.lam : ℝ) - 1) = BoutPrev := rfl
  have hBin_eq : inBall r.G r.A u (r.dEff : ℝ) (iIn r.G r.A u (r.dEff : ℝ) (r.lam : ℝ)) = Bin := rfl
  have hBinBar_eq : r.A \ inBall r.G r.A u (r.dEff : ℝ) (iIn r.G r.A u (r.dEff : ℝ) (r.lam : ℝ) - 1) = BinBar := rfl
  have hS1_eq' : (r.A \ BoutPrev) ∩ Bin = S1 := rfl
  -- Budget `b1` for Stage 1 (`HinBar`)
  set cP := Kp * logN * (r.G.degSum Bout + r.G.degSum Bin + 1)
  set cS1 := Ks1 * (r.G.degSum Bout + r.G.degSum Bin + 1)
  set b1 := r.budget - (preCost + cP + cS1 + 40)
  have hb1_all : ∀ chs1, pcRecCharge K r.G r.dEff r.lam chs1 BinBar ≤ b1 := by
    intro chs1
    have hcomb := case2Fwd_combine_eqs (K := K) hd_nn hAsub hcard2 chRoot hpiv hpO_ch hpI_ch
      chsDummy chs1 hfwd_io hcase2_io
    simp only [hBout_eq, hBoutPrev_eq, hBin_eq, hBinBar_eq, hS1_eq'] at hcomb
    have hb := (hboundAll (combineChoices chRoot chsDummy chs1)).2.2.2
    rw [hcomb.2.2.2.2.2] at hb
    have htot := case2Fwd_credit_nat (Ks2 := Ks2) (Kmrk := Kmrk)
      (cardO := Bout.card) (cardI := Bin.card) (cardS1 := S1.card) (cardVmid := Vmid.card)
      (nP1 := 0) (rDeg1 := 0) (rDeg2 := 0) (degA := r.G.degSum r.A)
      (nI := (layeredInterEdges (r.G.induce r.A)
        [pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) chsDummy [] S1,
         midGraph r.G prep.parOutFn prep.parInFn u Bout Bin,
         pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) chs1 [] BinBar]).length)
      hK hlogN hBout_c hBin_c hS1_c hVmid_c (by omega) (by omega) (by omega) hpreCost_io
    dsimp only [b1, cP, cS1, logN] at htot ⊢; omega
  -- Call 2: `pcCase2FwdStage1`
  let s1In : Case2FwdS1In := ⟨r, u, prep, b1⟩
  sep_step from s1In
  rename Case2FwdS1Out _ _ _ => s1
  set out1 := s1.out1
  have hs1_p : s1.bInL'.Nodup ∧ s1.bInL'.toFinset = Bin ∧ s1.bInL'.length = Bin.card ∧
      s1.s1List.Nodup ∧ s1.s1List.toFinset = S1 ∧ s1.s1List.length = S1.card ∧
      s1.midRes.nexts.length = r.nCap ∧
      ValidBuckets r.G.n s1.midRes.nexts s1.midRes.heads s1.midRes.tails
        (midBuckets (r.pis0 ++ out1.newPis).length prep.midList out1.buckets1 prep.midList.length) ∧
      (∀ u' < r.G.n, ∀ z ∈ midBuckets (r.pis0 ++ out1.newPis).length prep.midList out1.buckets1 prep.midList.length u',
        z < (r.pis0 ++ out1.newPis ++ prep.midList).length) ∧
      (∀ z < (r.pis0 ++ out1.newPis).length, (∀ v ∈ prep.midList, z ∉ out1.buckets1 v) →
        s1.midRes.nexts.getD z 0 = out1.nexts1.getD z 0) ∧
      usedPrep + 4 + Bin.card + out1.tankUsed + 2 * S1.card ≤ r.tankRem0 :=
    ⟨by assumption, by assumption, by assumption, by assumption, by assumption, by assumption,
     by assumption, by assumption, by assumption, by assumption, by assumption⟩
  have hout1_post : PcRecPostPure K
      { G := r.G, Grev := r.Grev, dEff := r.dEff, lam := r.lam, nCap := r.nCap, mCap := r.mCap,
        c := r.c, state := r.state, ssBase := r.ssBase, framePtr := r.framePtr, A := BinBar,
        pis0 := r.pis0, nexts0 := r.nexts0, heads0 := r.heads0, tails0 := r.tails0,
        reps0 := r.reps0, buckets0 := r.buckets0, edges0 := r.edges0,
        tankPtr0 := r.tankPtr0 + usedPrep + 4 + Bin.card,
        tankRem0 := r.tankRem0 - (usedPrep + 4 + Bin.card), budget := b1 }
      [r.c.ctx, r.state, r.ssBase, BinBar.card, r.G.degSum BinBar, r.framePtr] 0 out1 := by assumption
  have hout1_slice := hout1_post.2.2.1
  have hout1_tank := hout1_post.2.2.2.2.2.2.2
  -- Budget `b0` for Stage 2 (`HoutTilde`)
  set cS2 := Ks2 * (S1.card + 1) + 180
  set b0 := r.budget - (preCost + cP + cS1 + cS2 + 60 + pcRecCharge K r.G r.dEff r.lam out1.chs BinBar)
  have hb0_all : ∀ chs0, pcRecCharge K r.G r.dEff r.lam chs0 S1 ≤ b0 := by
    intro chs0
    have hcomb := case2Fwd_combine_eqs (K := K) hd_nn hAsub hcard2 chRoot hpiv hpO_ch hpI_ch
      chs0 out1.chs hfwd_io hcase2_io
    simp only [hBout_eq, hBoutPrev_eq, hBin_eq, hBinBar_eq, hS1_eq'] at hcomb
    have hb := (hboundAll (combineChoices chRoot chs0 out1.chs)).2.2.2
    rw [hcomb.2.2.2.2.2] at hb
    have htot := case2Fwd_credit_nat (Kmrk := Kmrk)
      (cardO := Bout.card) (cardI := Bin.card) (cardS1 := S1.card) (cardVmid := Vmid.card)
      (nP1 := 0) (rDeg1 := 0) (rDeg2 := 0) (degA := r.G.degSum r.A)
      (nI := (layeredInterEdges (r.G.induce r.A)
        [pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) chs0 [] S1,
         midGraph r.G prep.parOutFn prep.parInFn u Bout Bin,
         pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) out1.chs [] BinBar]).length)
      hK hlogN hBout_c hBin_c hS1_c hVmid_c (by omega) (by omega) (by omega) hpreCost_io
    dsimp only [b0, cP, cS1, cS2, logN] at htot ⊢; omega
  -- Call 3: `pcCase2FwdStage2`
  let s2In : Case2FwdS2In := ⟨r, u, prep, s1, b0⟩
  sep_step from s2In
  rename Case2FwdS2Out _ _ _ => s2
  set out0 := s2.out0
  set mres := s2.mres
  -- Set up pure 3-layer bridge
  set P1 := pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) out0.chs [] S1
  set P2 := compactInduce r.G Vmid (Bout ∩ Bin)
  set P3 := pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) out1.chs [] BinBar
  have hP1_inv := pathCoverAt_invariants hGval hGnn hd_nn hlam_pos out0.chs [] S1
    (Finset.Subset.trans hS1_sub hAsub)
  have hP3_inv := pathCoverAt_invariants hGval hGnn hd_nn hlam_pos out1.chs [] BinBar
    (Finset.Subset.trans hBinBar_sub hAsub)
  set nMidLo := (r.pis0 ++ out1.newPis).length
  set nMidHi := (r.pis0 ++ out1.newPis ++ prep.midList).length
  set eMid := midAllEdges r.G nMidLo prep.midList prep.midList.length
  set used1 := usedPrep + 4 + Bin.card + out1.tankUsed
  set usedAll := used1 + 2 * S1.card + out0.tankUsed
  have hout0_post : PcRecPostPure K
      { G := r.G, Grev := r.Grev, dEff := r.dEff, lam := r.lam, nCap := r.nCap, mCap := r.mCap,
        c := r.c, state := r.state, ssBase := r.framePtr, framePtr := r.framePtr + 3 * r.G.n,
        A := S1, pis0 := r.pis0 ++ out1.newPis ++ prep.midList,
        nexts0 := s1.midRes.nexts,
        heads0 := (List.range r.G.n).map fun v => if v ∈ s1.s1List then 0 else s1.midRes.heads.getD v 0,
        tails0 := (List.range r.G.n).map fun v => if v ∈ s1.s1List then 0 else s1.midRes.tails.getD v 0,
        reps0 := midRepsArr out1.reps1 nMidLo prep.midList prep.mList prep.mList.length,
        buckets0 := fun v => if v ∈ s1.s1List then [] else midBuckets nMidLo prep.midList out1.buckets1 prep.midList.length v,
        edges0 := r.edges0 ++ out1.newEdges ++ eMid,
        tankPtr0 := r.tankPtr0 + used1 + 2 * S1.card,
        tankRem0 := r.tankRem0 - (used1 + 2 * S1.card), budget := b0 }
      [r.c.ctx, r.state, r.framePtr, S1.card, r.G.degSum S1, r.framePtr + 3 * r.G.n] 0 out0 := by assumption
  have hmres_nlen : mres.nexts.length = r.nCap := by assumption
  have hmres_vb : ValidBuckets r.G.n mres.nexts mres.heads mres.tails
      (fun v => if v ∈ s1.s1List then out0.buckets1 v ++
        midBuckets nMidLo prep.midList out1.buckets1 prep.midList.length v else out0.buckets1 v) := by assumption
  have hmres_pres : ∀ z < r.nCap, (∀ v ∈ s1.s1List, z ∉ out0.buckets1 v) →
      mres.nexts.getD z 0 = out0.nexts1.getD z 0 := by assumption
  have husedAll_le : usedAll ≤ r.tankRem0 := by assumption
  have hout0_slice := hout0_post.2.2.1
  have hnMidLo_eq : nMidLo = r.pis0.length + P3.graph.n := by
    dsimp only [nMidLo]; rw [List.length_append, hout1_slice.1]
  have hout0_slice' : ArenaSlice r.G S1 (r.pis0.length + P3.graph.n + prep.midList.length)
      out0.newPis out0.newEdges
      (fun v => if v ∈ s1.s1List then [] else
        midBuckets (r.pis0.length + P3.graph.n) prep.midList out1.buckets1 prep.midList.length v)
      out0.buckets1
      (midRepsArr out1.reps1 (r.pis0.length + P3.graph.n) prep.midList prep.mList prep.mList.length)
      out0.reps1 P1 out0.σ := by
    have h := hout0_slice
    dsimp only at h
    rw [List.length_append] at h
    change ArenaSlice r.G S1 (nMidLo + prep.midList.length) out0.newPis out0.newEdges
      (fun v => if v ∈ s1.s1List then [] else midBuckets nMidLo prep.midList out1.buckets1 prep.midList.length v)
      out0.buckets1 (midRepsArr out1.reps1 nMidLo prep.midList prep.mList prep.mList.length)
      out0.reps1 P1 out0.σ at h
    rwa [hnMidLo_eq] at h
  have hbridge := layer3_rev_interRange_and_slice hGval hGnn hAsub hBout_sub hBoutPrev_sub
    hBin_sub hBinPrev_sub (inter_subset_midVertices _ _ _ _ _) hVmid_sub hP1_inv hP3_inv rfl hbuck_nil0
    hprep_p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hprep_p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hprep_p.2.2.2.2.2.2.2.2.2.2.2.2.1 hprep_p.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hs1_p.2.2.2.2.1 hout1_slice (fun _ => rfl) hout0_slice'
  set chsAll := combineChoices chRoot out0.chs out1.chs
  have hcombAll := case2Fwd_combine_eqs (K := K) hd_nn hAsub hcard2 chRoot hpiv hpO_ch hpI_ch
    out0.chs out1.chs hfwd_io hcase2_io
  have hP2_eq : midGraph r.G prep.parOutFn prep.parInFn u Bout Bin = P2 := rfl
  simp only [hBout_eq, hBoutPrev_eq, hBin_eq, hBinBar_eq, hS1_eq', hP2_eq] at hcombAll
  have hboundAct := hboundAll chsAll
  set pisAll := r.pis0 ++ out1.newPis ++ prep.midList ++ out0.newPis
  have hmidSpec := midGraph_arena_spec hGval hGnn hprep_p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hprep_p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hprep_p.2.2.2.2.2.2.2.2.2.2.2.2.1
    hprep_p.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (inter_subset_midVertices _ _ _ _ _)
    (Finset.Subset.trans hVmid_sub (Finset.Subset.trans (Finset.union_subset hBout_sub hBin_sub) hAsub))
    (r.pis0.length + P3.graph.n) out1.buckets1 hout1_slice.2.2.2.2.2.2.1
  have hP2_len : prep.midList.length = P2.graph.n := hmidSpec.1
  have hnMidHi_eq : nMidHi = r.pis0.length + P3.graph.n + P2.graph.n := by
    have h1 : nMidHi = nMidLo + prep.midList.length := List.length_append ..
    rw [h1, hnMidLo_eq, hP2_len]
  have hsub1 : pisAll.length - nMidHi = P1.graph.n := by
    have h1 : pisAll.length = nMidHi + out0.newPis.length := List.length_append ..
    rw [h1, hout0_slice'.1]; omega
  have hsub2 : nMidHi - nMidLo = P2.graph.n := by omega
  -- Call 4: `pcCase2FwdStage3`
  let s3In : Case2FwdS3In := {
    G := r.G, Grev := r.Grev, dEff := r.dEff, lam := r.lam, nCap := r.nCap, mCap := r.mCap,
    c := r.c, state := r.state, ssBase := r.ssBase, rec8 := r.tankPtr0, s1Rec := r.tankPtr0 + usedPrep,
    A := r.A, pis := pisAll, nexts := mres.nexts, heads := mres.heads, tails := mres.tails,
    reps := out0.reps1, edges := r.edges0 ++ out1.newEdges ++ eMid ++ out0.newEdges,
    tankPtr := r.tankPtr0 + usedAll,
    bOut := r.tankPtr0 + 8, nOut := Bout.card, bOutPrev := r.tankPtr0 + 8 + Bout.card,
    lenOutPrev := BoutPrev.card, bIn := r.tankPtr0 + 8 + Bout.card + Bout.card + Bout.card,
    bInPrev := r.tankPtr0 + 8 + Bout.card + Bout.card + Bout.card + Bin.card,
    lenInPrev := BinPrev.card, s1Buf := r.tankPtr0 + usedPrep + 4,
    nMidLo := nMidLo, nMidHi := nMidHi, bInL := s1.bInL', s1List := s1.s1List }
  set e0 := interRangeEdges r.G pisAll out0.reps1 r.A S1 nMidHi (pisAll.length - nMidHi)
  set e1 := interRangeEdges r.G pisAll out0.reps1 r.A Bin nMidLo (nMidHi - nMidLo)
  have he0_eq : e0 = interRangeEdges r.G pisAll out0.reps1 r.A S1 (r.pis0.length + P3.graph.n + P2.graph.n) P1.graph.n := by
    dsimp only [e0]; rw [hsub1, hnMidHi_eq]
  have he1_eq : e1 = interRangeEdges r.G pisAll out0.reps1 r.A Bin (r.pis0.length + P3.graph.n) P2.graph.n := by
    dsimp only [e1]; rw [hsub2, hnMidLo_eq]
  have heInter_len : (e0 ++ e1).length = (layeredInterEdges (r.G.induce r.A) [P1, P2, P3]).length := by
    rw [he0_eq, he1_eq]; exact hbridge.2.1
  have hpisAll_le : pisAll.length ≤ r.nCap := by
    have hn := hboundAct.1; rw [hcombAll.1] at hn
    have hN : (layeredProj (r.G.induce r.A) [P1, P2, P3]).graph.n = P1.graph.n + P2.graph.n + P3.graph.n := by
      simp [layeredProj, layeredN]; omega
    rw [hN] at hn
    have hlen : pisAll.length = r.pis0.length + out1.newPis.length + prep.midList.length + out0.newPis.length := by
      simp only [pisAll, List.length_append]
    rw [hout1_slice.1, hP2_len, hout0_slice.1] at hlen; omega
  have hrl0 : out0.reps1.length = r.G.n := hout0_slice.2.2.2.2.2.2.1
  have hs1_lt : ∀ v ∈ s1.s1List, v < r.G.n := fun v hv =>
    Finset.mem_range.1 (hAsub (hS1_sub (hs1_p.2.2.2.2.1 ▸ List.mem_toFinset.2 hv)))
  have hbIn'_lt : ∀ v ∈ s1.bInL', v < r.G.n := fun v hv =>
    Finset.mem_range.1 (hAsub (hBin_sub (hs1_p.2.1 ▸ List.mem_toFinset.2 hv)))
  have hlo_le : nMidLo ≤ nMidHi := by simp only [nMidLo, nMidHi, List.length_append]; omega
  have hhi_le : nMidHi ≤ pisAll.length := by simp only [nMidHi, pisAll, List.length_append]; omega
  have hpis_range_lt : ∀ u', nMidLo ≤ u' → u' < pisAll.length → pisAll.getD u' 0 < r.G.n := by
    intro u' hlo hhi
    by_cases hlt : u' < nMidHi
    · have hk : u' - nMidLo < prep.midList.length := by dsimp only [nMidLo, nMidHi] at hlt ⊢; rw [List.length_append] at hlt; omega
      rw [List.getD_eq_getElem _ _ hhi]
      simp only [pisAll]
      rw [List.getElem_append_left (by dsimp only [nMidHi] at hlt; exact hlt),
        List.getElem_append_right (by dsimp only [nMidLo] at hlo; exact hlo)]
      exact Finset.mem_range.1 (Finset.Subset.trans hVmid_sub (Finset.Subset.trans (Finset.union_subset hBout_sub hBin_sub) hAsub)
        (hprep_p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ List.mem_toFinset.2 (List.getElem_mem hk)))
    · have hk : u' - nMidHi < P1.graph.n := by omega
      obtain ⟨x, hx, hσx⟩ := hout0_slice.2.1.2.2 (u' - nMidHi) hk
      rw [List.getD_eq_getElem _ _ hhi]
      simp only [pisAll]
      rw [List.getElem_append_right (by dsimp only [nMidHi] at hlt; omega)]
      have hidx_eq : u' - (r.pis0 ++ out1.newPis ++ prep.midList).length = out0.σ x := by dsimp only [nMidHi] at hσx ⊢; omega
      simp only [hidx_eq]
      have hσ0_len : out0.σ x < out0.newPis.length := hout0_slice.1.symm ▸ hout0_slice.2.1.1 x hx
      rw [← List.getD_eq_getElem _ 0 hσ0_len, hout0_slice.2.2.1 x hx]
      exact Finset.mem_range.1 (hAsub (hS1_sub (hP1_inv.2.1 x hx)))
  have hmcap_s3 : (r.edges0 ++ out1.newEdges ++ eMid ++ out0.newEdges).length +
      (interRangeEdges r.G pisAll out0.reps1 r.A s1.s1List.toFinset nMidHi (pisAll.length - nMidHi) ++
       interRangeEdges r.G pisAll out0.reps1 r.A s1.bInL'.toFinset nMidLo (nMidHi - nMidLo)).length ≤ r.mCap := by
    rw [hs1_p.2.2.2.2.1, hs1_p.2.1]
    change (r.edges0 ++ out1.newEdges ++ eMid ++ out0.newEdges).length + (e0 ++ e1).length ≤ r.mCap
    have hm := hboundAct.2.1; rw [hcombAll.1] at hm
    have hM_all : (layeredProj (r.G.induce r.A) [P1, P2, P3]).graph.m =
        P1.graph.m + P2.graph.m + P3.graph.m + (layeredInterEdges (r.G.induce r.A) [P1, P2, P3]).length := by
      simp [layeredProj, Graph.m, layeredIntraEdges, List.range_succ]; omega
    rw [hM_all] at hm
    have heMid_m : eMid.length = P2.graph.m := by dsimp only [eMid]; rw [hnMidLo_eq]; exact hbridge.2.2.1
    simp only [List.length_append, hout1_slice.edges_length, hout0_slice'.edges_length, heMid_m, heInter_len] at *
    dsimp only [P1, P3] at hm ⊢
    omega
  sep_apply (show Assn.list (r.tankPtr0 + usedPrep) [r.tankPtr0 + usedPrep + 4, S1.card, nMidLo, nMidHi] =
    Assn.list s3In.s1Rec [s3In.s1Buf, s3In.s1List.length, s3In.nMidLo, s3In.nMidHi] by
      rw [hs1_p.2.2.2.2.2.1])
  sep_apply (show Assn.list r.tankPtr0 [s3In.bOut, s3In.nOut, s3In.bOutPrev, s3In.lenOutPrev,
      s3In.bIn, Bin.card, s3In.bInPrev, s3In.lenInPrev] =
    Assn.list s3In.rec8 [s3In.bOut, s3In.nOut, s3In.bOutPrev, s3In.lenOutPrev,
      s3In.bIn, s3In.bInL.length, s3In.bInPrev, s3In.lenInPrev] by
      rw [hs1_p.2.2.1])
  sep_step from s3In
  -- Assemble `PcRecOut` and `PcRecPostPure`
  set newPisAll := out1.newPis ++ prep.midList ++ out0.newPis
  set newEdgesAll := out1.newEdges ++ eMid ++ out0.newEdges ++ (e0 ++ e1)
  have hpis_assoc : pisAll = r.pis0 ++ newPisAll := by simp [pisAll, newPisAll, List.append_assoc]
  have hedges_assoc : r.edges0 ++ out1.newEdges ++ eMid ++ out0.newEdges ++
      (interRangeEdges r.G pisAll out0.reps1 r.A s1.s1List.toFinset nMidHi (pisAll.length - nMidHi) ++
       interRangeEdges r.G pisAll out0.reps1 r.A s1.bInL'.toFinset nMidLo (nMidHi - nMidLo)) =
      r.edges0 ++ newEdgesAll := by
    rw [hs1_p.2.2.2.2.1, hs1_p.2.1]; simp [newEdgesAll, e0, e1, List.append_assoc]
  sep_apply (show pcArena r.c r.nCap r.mCap r.state pisAll mres.nexts mres.heads mres.tails out0.reps1
      (r.edges0 ++ out1.newEdges ++ eMid ++ out0.newEdges ++
        (interRangeEdges r.G pisAll out0.reps1 r.A s1.s1List.toFinset nMidHi (pisAll.length - nMidHi) ++
         interRangeEdges r.G pisAll out0.reps1 r.A s1.bInL'.toFinset nMidLo (nMidHi - nMidLo)))
      (r.tankPtr0 + usedAll) =
    pcArena r.c r.nCap r.mCap r.state (r.pis0 ++ newPisAll) mres.nexts mres.heads mres.tails out0.reps1
      (r.edges0 ++ newEdgesAll) (r.tankPtr0 + usedAll) by rw [hedges_assoc, hpis_assoc])
  let σ2 := fun x => prep.midList.idxOf ((Vmid.sort (· ≤ ·)).getD x 0)
  let buckets2 := midBuckets nMidLo prep.midList out1.buckets1 prep.midList.length
  let outAll : PcRecOut r.G r.dEff r.lam := {
    chs := chsAll, σ := rev3Bij P1.graph.n P2.graph.n P3.graph.n out0.σ σ2 out1.σ,
    newPis := newPisAll, nexts1 := mres.nexts, heads1 := mres.heads, tails1 := mres.tails,
    reps1 := out0.reps1,
    buckets1 := fun v => if v ∈ s1.s1List then out0.buckets1 v ++ buckets2 v else out0.buckets1 v,
    newEdges := newEdgesAll, tankUsed := usedAll }
  have hsliceAll : ArenaSlice r.G r.A r.pis0.length newPisAll newEdgesAll r.buckets0
      outAll.buckets1 r.reps0 out0.reps1 (layeredProj (r.G.induce r.A) [P1, P2, P3])
      (rev3Bij P1.graph.n P2.graph.n P3.graph.n out0.σ σ2 out1.σ) := by
    dsimp only [newPisAll, newEdgesAll, outAll, buckets2, eMid]
    rw [he0_eq, he1_eq, hnMidLo_eq]
    exact hbridge.2.2.2
  have hbuck_lt_all : ∀ u' < r.G.n, ∀ z ∈ outAll.buckets1 u', z < (r.pis0 ++ newPisAll).length := by
    intro u' hu' z hz; dsimp only [outAll] at hz; split_ifs at hz with hu'm
    · rcases List.mem_append.1 hz with h0 | h2
      · rw [← hpis_assoc]; exact hout0_post.2.2.2.2.2.1 u' hu' z h0
      · have hlt := hs1_p.2.2.2.2.2.2.2.2.1 u' hu' z h2
        rw [← hpis_assoc]; dsimp only [pisAll]; rw [List.length_append]; omega
    · rw [← hpis_assoc]; exact hout0_post.2.2.2.2.2.1 u' hu' z hz
  have hnexts_pres : ∀ z < r.pis0.length, (∀ v ∈ r.A, z ∉ r.buckets0 v) →
      mres.nexts.getD z 0 = r.nexts0.getD z 0 := by
    intro z hz hnot
    have hz_cap : z < r.nCap := by have := hboundAct.1; omega
    have h1 := hout1_post.2.2.2.2.2.2.1 z hz fun v hv => hnot v (hBinBar_sub hv)
    have h2 := hs1_p.2.2.2.2.2.2.2.2.2.1 z (by simp only [nMidLo, List.length_append]; omega) fun v hv hmem => by
      have hvV : v ∈ Vmid := hprep_p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ List.mem_toFinset.2 hv
      have hvA : v ∈ r.A := Finset.union_subset hBout_sub hBin_sub (hVmid_sub hvV)
      by_cases hv3 : v ∈ BinBar
      · obtain ⟨x, _, _, hzeq⟩ := (hout1_slice.2.2.2.2.1 v hv3).2 z |>.1 hmem
        dsimp only at hzeq; omega
      · rw [hout1_slice.2.2.2.2.2.1 v hv3] at hmem; exact hnot v hvA hmem
    have h3 := hout0_post.2.2.2.2.2.2.1 z (by simp only [List.length_append]; omega) fun v hv => by
      have : v ∈ s1.s1List := by rw [← List.mem_toFinset, hs1_p.2.2.2.2.1]; exact hv
      simp [this]
    have h4 := hmres_pres z hz_cap fun v hv hmem => by
      obtain ⟨x, _, _, hzeq⟩ := (hout0_slice'.2.2.2.2.1 v (hs1_p.2.2.2.2.1 ▸ List.mem_toFinset.2 hv)).2 z |>.1 hmem
      omega
    rw [h4, h3, h2, h1]
  have htank_all : usedAll ≤ pcTankCharge r.G r.dEff r.lam chsAll r.A := by
    have ht1 : out1.tankUsed ≤ pcTankCharge r.G r.dEff r.lam out1.chs BinBar := hout1_tank
    have ht0 : out0.tankUsed ≤ pcTankCharge r.G r.dEff r.lam out0.chs S1 := hout0_post.2.2.2.2.2.2.2
    rw [hcombAll.2.2.2.2.1]; dsimp only [usedAll, used1, usedPrep]; omega
  have hpostAll : PcRecPostPure K r
      [r.c.ctx, r.state, r.ssBase, r.A.card, r.G.degSum r.A, r.framePtr] 0 outAll :=
    ⟨rfl, rfl, by rw [hcombAll.1]; exact hsliceAll, hmres_nlen, hmres_vb, hbuck_lt_all, hnexts_pres, htank_all⟩
  refine SE.ret (EvalsTo.const (by omega)) rfl rfl ?_
  refine le_trans ?_ (Assn.mul_le_mul_of_le (Assn.le_iSup_of outAll le_rfl) le_rfl)
  dsimp only [argRegs, List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.getD_some, Expr.size, outAll, prepIn, s1In, s2In, s3In]
  sep_entail
  · -- Credit arithmetic via `case2Fwd_credit_nat`
    have hdegS1_le : r.G.degSum S1 ≤ r.G.degSum r.A := Finset.sum_le_sum_of_subset hS1_sub
    have hnP1_le : P1.graph.n ≤ S1.card + 4 * r.G.degSum r.A := by
      have h1 := pathCoverAt_n_le hGval hGnn hd_nn hlam_pos hlam_ge out0.chs [] (Finset.Subset.trans hS1_sub hAsub)
      dsimp only [P1]; omega
    have hsumDeg1 : ∑ x ∈ Finset.range P1.graph.n, r.G.deg (P1.proj x) ≤ 4 * r.G.degSum r.A := by
      have hR := lemma_4_10_le_four_at hGval hGnn hd_nn hlam_pos hlam_ge out0.chs [] (Finset.Subset.trans hS1_sub hAsub)
      have hN : ∑ x ∈ Finset.range P1.graph.n, r.G.deg (P1.proj x) ≤ 4 * r.G.degSum S1 := by exact_mod_cast hR
      omega
    have hpis_g1 : ∀ x < P1.graph.n, pisAll.getD (nMidHi + out0.σ x) 0 = P1.proj x := by
      intro x hx
      have hσ0_lt := hout0_slice.2.1.1 x hx
      have hlen_p : pisAll.length = nMidHi + out0.newPis.length := by simp only [pisAll, nMidHi, List.length_append]
      have hidx : nMidHi + out0.σ x < pisAll.length := by rw [hlen_p, hout0_slice.1]; omega
      rw [List.getD_eq_getElem _ _ hidx]; simp only [pisAll]
      rw [List.getElem_append_right (by dsimp only [nMidHi]; omega)]
      have hidx_eq : nMidHi + out0.σ x - (r.pis0 ++ out1.newPis ++ prep.midList).length = out0.σ x := by
        dsimp only [nMidHi]; omega
      simp only [hidx_eq]
      have hσ0_len : out0.σ x < out0.newPis.length := hout0_slice.1.symm ▸ hσ0_lt
      rw [← List.getD_eq_getElem _ 0 hσ0_len, hout0_slice.2.2.1 x hx]
    have hrDeg1 : rangeOutDegSum r.G pisAll nMidHi P1.graph.n ≤ 4 * r.G.degSum r.A :=
      le_trans (rangeOutDegSum_le_sum_deg hout0_slice.2.1 hpis_g1) hsumDeg1
    have hpis_g2 : ∀ x < P2.graph.n, pisAll.getD (nMidLo + σ2 x) 0 = P2.proj x := by
      intro x hx
      have hσ2_lt := hmidSpec.2.1.1 x hx
      have hlen3 : (r.pis0 ++ out1.newPis).length = nMidLo := rfl
      have hidx : nMidLo + σ2 x < pisAll.length := by
        have hlen : pisAll.length = nMidLo + prep.midList.length + out0.newPis.length := by
          simp only [pisAll, nMidLo, List.length_append]
        have hlt : σ2 x < P2.graph.n := hσ2_lt
        omega
      rw [List.getD_eq_getElem _ _ hidx]; simp only [pisAll]
      have hlt_left : nMidLo + σ2 x < (r.pis0 ++ out1.newPis ++ prep.midList).length := by
        have hlt : σ2 x < P2.graph.n := hσ2_lt
        rw [List.length_append, hlen3, hP2_len]; omega
      rw [List.getElem_append_left hlt_left, List.getElem_append_right (by omega)]
      have hidx_eq : nMidLo + σ2 x - (r.pis0 ++ out1.newPis).length = σ2 x := by omega
      simp only [hidx_eq]
      have hσ2_len : σ2 x < prep.midList.length := hP2_len.symm ▸ hσ2_lt
      rw [← List.getD_eq_getElem _ 0 hσ2_len]
      exact hmidSpec.2.2.1 x hx
    have hrDeg2 : rangeOutDegSum r.G pisAll nMidLo P2.graph.n ≤ r.G.degSum Bout + r.G.degSum Bin := by
      calc rangeOutDegSum r.G pisAll nMidLo P2.graph.n
          ≤ ∑ x ∈ Finset.range P2.graph.n, r.G.deg (P2.proj x) :=
            rangeOutDegSum_le_sum_deg hmidSpec.2.1 hpis_g2
        _ = r.G.degSum Vmid := compactInduce_sum_proj r.G Vmid (Bout ∩ Bin) r.G.deg
        _ ≤ r.G.degSum (Bout ∪ Bin) := Finset.sum_le_sum_of_subset hVmid_sub
        _ ≤ r.G.degSum Bout + r.G.degSum Bin := by
            have h := Finset.sum_union_inter (s₁ := Bout) (s₂ := Bin) (f := r.G.deg)
            unfold Graph.degSum; omega
    have hchg1 : pcRecCharge K r.G r.dEff r.lam out1.chs BinBar ≤ b1 := hb1_all out1.chs
    have hchg0 : pcRecCharge K r.G r.dEff r.lam out0.chs S1 ≤ b0 := hb0_all out0.chs
    have hcomb_eq' : pcRecCharge K r.G r.dEff r.lam chsAll r.A =
        K * logN * (r.G.degSum Bout + r.G.degSum Bin + r.G.degSum r.A +
          (layeredInterEdges (r.G.induce r.A) [P1, P2, P3]).length + 1) +
        pcRecCharge K r.G r.dEff r.lam out0.chs S1 +
        pcRecCharge K r.G r.dEff r.lam out1.chs BinBar := hcombAll.2.2.2.2.2
    have hbud_eq := hboundAct.2.2.2
    have htot := case2Fwd_credit_nat
      (nI := (layeredInterEdges (r.G.induce r.A) [P1, P2, P3]).length)
      hK hlogN hBout_c hBin_c hS1_c hVmid_c hnP1_le hrDeg1 hrDeg2 hpreCost_io
    have hP2_card : P2.graph.n = Vmid.card := Finset.length_sort _
    have hmrk2_eq : Kmrk * (Bin.card + P2.graph.n + rangeOutDegSum r.G pisAll nMidLo P2.graph.n + 1) =
        Kmrk * (Bin.card + Vmid.card + rangeOutDegSum r.G pisAll nMidLo P2.graph.n + 1) := by
      rw [hP2_card]
    have hsum_le : preCost + cP + cS1 + cS2 +
        (Kmrk * (S1.card + P1.graph.n + rangeOutDegSum r.G pisAll nMidHi P1.graph.n + 1) +
         Kmrk * (Bin.card + P2.graph.n + rangeOutDegSum r.G pisAll nMidLo P2.graph.n + 1) + 160) +
        pcRecCharge K r.G r.dEff r.lam out0.chs S1 +
        pcRecCharge K r.G r.dEff r.lam out1.chs BinBar + 100 ≤
        pcRecCharge K r.G r.dEff r.lam chsAll r.A := by
      rw [hcomb_eq', hmrk2_eq]; dsimp only [cP, cS1, cS2]
      clear * - htot
      omega
    have hBout_io : outBall r.G r.A u (r.dEff : ℝ) io = Bout := rfl
    have hBin_ii : inBall r.G r.A u (r.dEff : ℝ) ii = Bin := rfl
    have hlogN_eq : Nat.log 2 r.G.n + 1 = logN := rfl
    have hcP_eq : Kp * logN * (r.G.degSum Bout + r.G.degSum Bin + 1) = cP := rfl
    have hcS1_eq : Ks1 * (r.G.degSum Bout + r.G.degSum Bin + 1) = cS1 := rfl
    have hcS2_eq : Ks2 * (S1.card + 1) + 180 = cS2 := rfl
    have hb1_eq : b1 = r.budget - (preCost + cP + cS1 + 40) := rfl
    have hb0_eq : b0 = r.budget - (preCost + cP + cS1 + cS2 + 60 + pcRecCharge K r.G r.dEff r.lam out1.chs BinBar) := rfl
    rw [hstopO, hstopI, hs1_p.2.2.1, hs1_p.2.2.2.2.2.1, hsub1, hsub2]
    simp only [hBout_eq, hBoutPrev_eq, hBin_eq, hBinBar_eq, hS1_eq', hBout_io, hBin_ii,
      hlogN_eq, hcP_eq, hcS1_eq, hcS2_eq]
    clear * - hsum_le hbud_eq hchg0 hchg1 hb0_eq hb1_eq
    omega

/-! ## Module -/

def case2FwdMod : Module String := ⟨[
  ("pcCase2FwdPrep1", fun idx =>
    pcCase2FwdPrep1 (idx "pcCase2FinishIn") (idx "pcCase2ReadBoth")),
  ("pcCase2Prep2", fun idx =>
    pcCase2Prep2 (idx "pcCase2CleanupScatter") (idx "pcCase2ComputeMid")),
  ("pcCase2FwdPrep", fun idx =>
    pcCase2FwdPrep (idx "pcCase2FwdPrep1") (idx "pcCase2Prep2")),
  ("pcCase2BuildMidWrap", fun idx =>
    pcCase2BuildMidWrap (idx "arenaBuildMid")),
  ("pcCase2FwdDiffLarge", fun idx =>
    pcCase2FwdDiffLarge (idx "setDiff") (idx "pcRunLargeChild")),
  ("pcCase2FwdStage1", fun idx =>
    pcCase2FwdStage1 (idx "pcCase2FwdDiffLarge") (idx "pcCase2BuildMidWrap")),
  ("pcCase2FwdStage2", fun idx =>
    pcCase2FwdStage2 (idx "arenaDetach") (idx "pcRunSmallChild") (idx "arenaMerge")),
  ("pcCase2FwdStage3", fun idx =>
    pcCase2FwdStage3 (idx "pcAddInterMarked")),
  ("pcCase2Fwd", fun idx =>
    pcCase2Fwd (idx "pcCase2FwdPrep") (idx "pcCase2FwdStage1")
      (idx "pcCase2FwdStage2") (idx "pcCase2FwdStage3"))
]⟩

theorem case2FwdMod_noRand : case2FwdMod.NoRand := by
  unfold case2FwdMod
  wram_no_rand

end NegSSSP.PathCover
