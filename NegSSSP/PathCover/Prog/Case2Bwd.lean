module

public import WordRAM.Sep.Tactic
public import WordRAM.Sep.CostSpec
public import WordRAM.Syntax
public import WordRAM.Module
public import NegSSSP.PathCover.Prog.Case2Fwd

/-!
# Case 2 (backward) of `PathCover`: `pcCase2Bwd`

Handles the branch where `¬ (deg_G(B^out) ≤ deg_G(B^in))` and
`¬ (deg_G(B^in) < (1 - ε(λ)) * deg_G(A))`.

Model structure (nested 2-layer × 2-layer):
* `S2 = B^out ∩ (A \ B^in_{i-1}) = B^out \ B^in_{i-1}` (small child 1, `HinTilde`).
* `Hmid = midGraph G parOutFn parInFn u Bout Bin = compactInduce G Vmid (Bout ∩ Bin)`.
* `Hout = layeredProj (G.induce A) [Hmid, HinTilde]` (inner 2-layer: `HinTilde` allocated first
  at `[n0, nMidLo)`, `Hmid` second at `[nMidLo, nMidHi)`, inner inter-layer edges emitted from
  `[nMidLo, nMidHi)` with `allow = Bout, forbid = Bin` via `pcAddInterMarked2`).
* `BoutBar = A \ B^out_{i-1}` (large child 0, `HoutBar`).
* `H_all = layeredProj (G.induce A) [HoutBar, Hout]` (outer 2-layer: detach `Bout ∪ Bin` via
  `setUnion + arenaDetach`, run `HoutBar` at `[nMidHi, nAll)`, emit outer inter-layer edges via
  `addInterFwd` on `BoutPrev` with `markA = ssBase`, merge `Bout ∪ Bin` back).

All stages are kept to ≤ 3 calls and reuse `pcCase2Prep2` and `pcCase2BuildMidWrap` from
`Case2Fwd.lean`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std NegSSSP.Graph NegSSSP.Wram NegSSSP.Dijkstra

namespace NegSSSP.PathCover

/-! ## Pure model, set, work, and nested 2-layer arena-slice helpers for Case 2 (backward) -/

/-- When `Bout ⊆ A`, `Bout ∩ (A \ BinPrev) = Bout \ BinPrev`. -/
theorem inter_sdiff_eq_sdiff {A Bout BinPrev : Finset ℕ} (hBout : Bout ⊆ A) :
    Bout ∩ (A \ BinPrev) = Bout \ BinPrev := by
  ext v; simp only [Finset.mem_inter, Finset.mem_sdiff]
  exact ⟨fun ⟨h1, _, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨h1, hBout h1, h3⟩⟩

/-- One-step unfolding of `pathCoverInterWorkAt` in Case 2 (backward). -/
theorem interWorkAt_case2_bwd {G : Graph} {d lam : ℝ}
    (chs : List ℕ → PathCoverChoices G d lam) (pos : List ℕ)
    {A : Finset ℕ} (hd : 0 ≤ d) (hA : A ⊆ Finset.range G.n) (hcard : 2 ≤ A.card)
    (hbwd : ¬ (G.degSum (outBall G A ((chs pos).pivot A) d (iOut G A ((chs pos).pivot A) d lam)) ≤
      G.degSum (inBall G A ((chs pos).pivot A) d (iIn G A ((chs pos).pivot A) d lam))))
    (hcase2 : ¬ ((G.degSum (inBall G A ((chs pos).pivot A) d
        (iIn G A ((chs pos).pivot A) d lam)) : ℝ) < (1 - eps lam) * (G.degSum A : ℝ))) :
    let ch := chs pos
    let u := ch.pivot A
    let Bout := outBall G A u d (iOut G A u d lam)
    let BoutBar := A \ outBall G A u d (iOut G A u d lam - 1)
    let Bin := inBall G A u d (iIn G A u d lam)
    let BinBar := A \ inBall G A u d (iIn G A u d lam - 1)
    let Hmid := midGraph G (ch.parOut A) (ch.parIn A) u Bout Bin
    let HoutBar := pathCoverAt G d lam chs (pos ++ [0]) BoutBar
    let HinTilde := pathCoverAt G d lam chs (pos ++ [1]) (Bout ∩ BinBar)
    let Hout := layeredProj (G.induce A) [Hmid, HinTilde]
    pathCoverInterWorkAt G d lam chs pos A =
      (layeredInterEdges (G.induce A) [HoutBar, Hout]).length +
      (layeredInterEdges (G.induce A) [Hmid, HinTilde]).length +
      pathCoverInterWorkAt G d lam chs (pos ++ [0]) BoutBar +
      pathCoverInterWorkAt G d lam chs (pos ++ [1]) (Bout ∩ BinBar) := by
  have hu : (chs pos).pivot A ∈ A := (chs pos).pivot_mem A (Finset.card_pos.1 (by omega))
  have hu_lt : (chs pos).pivot A < G.n := Finset.mem_range.1 (hA hu)
  have h0 : A.card ≠ 0 := by omega
  have h1 : A.card ≠ 1 := by omega
  have hlt0 := card_sdiff_outBall_lt (i := iOut G A ((chs pos).pivot A) d lam - 1) hu hu_lt hd
  have hlt1 := card_inter_sdiff_inBall_lt (i := iIn G A ((chs pos).pivot A) d lam - 1)
    (B := outBall G A ((chs pos).pivot A) d (iOut G A ((chs pos).pivot A) d lam)) hu hu_lt hd
  dsimp only
  conv_lhs => rw [pathCoverInterWorkAt]
  simp only [h0, h1, hbwd, hcase2, hlt0, hlt1, ↓reduceIte, ↓reduceDIte]

/-- Combined model/work/calls/tank/charge identities for Case 2 (backward) with `combineChoices`. -/
theorem case2Bwd_combine_eqs {K : ℕ} {G : Graph} {dEff lam : ℕ}
    {A : Finset ℕ} {u : ℕ} {parOutFn parInFn : ℕ → ℕ}
    (hd : (0 : ℝ) ≤ (dEff : ℝ)) (hA : A ⊆ Finset.range G.n) (hcard : 2 ≤ A.card)
    (chRoot : PathCoverChoices G (dEff : ℝ) (lam : ℝ))
    (hpiv : chRoot.pivot A = u) (hpO : chRoot.parOut A = parOutFn) (hpI : chRoot.parIn A = parInFn)
    (chs0 chs1 : List ℕ → PathCoverChoices G (dEff : ℝ) (lam : ℝ))
    (hbwd : ¬ (G.degSum (outBall G A u (dEff : ℝ) (iOut G A u (dEff : ℝ) (lam : ℝ))) ≤
      G.degSum (inBall G A u (dEff : ℝ) (iIn G A u (dEff : ℝ) (lam : ℝ)))))
    (hcase2 : ¬ ((G.degSum (inBall G A u (dEff : ℝ) (iIn G A u (dEff : ℝ) (lam : ℝ))) : ℝ) <
      (1 - eps (lam : ℝ)) * (G.degSum A : ℝ))) :
    let chs := combineChoices chRoot chs0 chs1
    let Bout := outBall G A u (dEff : ℝ) (iOut G A u (dEff : ℝ) (lam : ℝ))
    let BoutBar := A \ outBall G A u (dEff : ℝ) (iOut G A u (dEff : ℝ) (lam : ℝ) - 1)
    let Bin := inBall G A u (dEff : ℝ) (iIn G A u (dEff : ℝ) (lam : ℝ))
    let S2 := Bout ∩ (A \ inBall G A u (dEff : ℝ) (iIn G A u (dEff : ℝ) (lam : ℝ) - 1))
    let Hmid := midGraph G parOutFn parInFn u Bout Bin
    let HoutBar := pathCoverAt G (dEff : ℝ) (lam : ℝ) chs0 [] BoutBar
    let HinTilde := pathCoverAt G (dEff : ℝ) (lam : ℝ) chs1 [] S2
    let Hout := layeredProj (G.induce A) [Hmid, HinTilde]
    pathCoverAt G (dEff : ℝ) (lam : ℝ) chs [] A = layeredProj (G.induce A) [HoutBar, Hout] ∧
    pathCoverScanWorkAt G (dEff : ℝ) (lam : ℝ) chs [] A =
      G.degSum Bout + G.degSum Bin + G.degSum A +
      pathCoverScanWorkAt G (dEff : ℝ) (lam : ℝ) chs0 [] BoutBar +
      pathCoverScanWorkAt G (dEff : ℝ) (lam : ℝ) chs1 [] S2 ∧
    pathCoverInterWorkAt G (dEff : ℝ) (lam : ℝ) chs [] A =
      (layeredInterEdges (G.induce A) [HoutBar, Hout]).length +
      (layeredInterEdges (G.induce A) [Hmid, HinTilde]).length +
      pathCoverInterWorkAt G (dEff : ℝ) (lam : ℝ) chs0 [] BoutBar +
      pathCoverInterWorkAt G (dEff : ℝ) (lam : ℝ) chs1 [] S2 ∧
    pathCoverCallsAt G (dEff : ℝ) (lam : ℝ) chs [] A =
      1 + pathCoverCallsAt G (dEff : ℝ) (lam : ℝ) chs0 [] BoutBar +
      pathCoverCallsAt G (dEff : ℝ) (lam : ℝ) chs1 [] S2 ∧
    pcTankCharge G dEff lam chs A =
      64 * (G.degSum Bout + G.degSum Bin + G.degSum A + 1) +
      pcTankCharge G dEff lam chs0 BoutBar + pcTankCharge G dEff lam chs1 S2 ∧
    pcRecCharge K G dEff lam chs A =
      K * (Nat.log 2 G.n + 1) * (G.degSum Bout + G.degSum Bin + G.degSum A +
        (layeredInterEdges (G.induce A) [HoutBar, Hout]).length +
        (layeredInterEdges (G.induce A) [Hmid, HinTilde]).length + 1) +
      pcRecCharge K G dEff lam chs0 BoutBar + pcRecCharge K G dEff lam chs1 S2 := by
  set chs := combineChoices chRoot chs0 chs1
  have hroot : chs [] = chRoot := rfl
  have hshift0 : ∀ q, chs ([] ++ [0] ++ q) = chs0 q := fun _ => rfl
  have hshift1 : ∀ q, chs ([] ++ [1] ++ q) = chs1 q := fun _ => rfl
  have hbwd' : ¬ (G.degSum (outBall G A ((chs []).pivot A) (dEff : ℝ) (iOut G A ((chs []).pivot A) (dEff : ℝ) (lam : ℝ))) ≤
      G.degSum (inBall G A ((chs []).pivot A) (dEff : ℝ) (iIn G A ((chs []).pivot A) (dEff : ℝ) (lam : ℝ)))) := by
    rwa [hroot, hpiv]
  have hcase2' : ¬ ((G.degSum (inBall G A ((chs []).pivot A) (dEff : ℝ)
      (iIn G A ((chs []).pivot A) (dEff : ℝ) (lam : ℝ))) : ℝ) < (1 - eps (lam : ℝ)) * (G.degSum A : ℝ)) := by
    rwa [hroot, hpiv]
  have hpc := pathCoverAt_case2_bwd chs [] hd hA hcard hbwd' hcase2'
  have hsw := scanWorkAt_case2_bwd chs [] hd hA hcard hbwd' hcase2'
  have hiw := interWorkAt_case2_bwd chs [] hd hA hcard hbwd' hcase2'
  have hca := pathCoverCallsAt_case2_bwd chs [] hd hA hcard hbwd' hcase2'
  have hpc0 : ∀ B, pathCoverAt G (dEff : ℝ) (lam : ℝ) chs ([] ++ [0]) B =
      pathCoverAt G (dEff : ℝ) (lam : ℝ) chs0 [] B := fun B => by
    rw [pathCoverAt_shift]; exact pathCoverAt_congr fun _ => rfl
  have hpc1 : ∀ B, pathCoverAt G (dEff : ℝ) (lam : ℝ) chs ([] ++ [1]) B =
      pathCoverAt G (dEff : ℝ) (lam : ℝ) chs1 [] B := fun B => by
    rw [pathCoverAt_shift]; exact pathCoverAt_congr fun _ => rfl
  have hsw0 : ∀ B, pathCoverScanWorkAt G (dEff : ℝ) (lam : ℝ) chs ([] ++ [0]) B =
      pathCoverScanWorkAt G (dEff : ℝ) (lam : ℝ) chs0 [] B := fun B => by
    rw [pathCoverScanWorkAt_shift]; exact pathCoverScanWorkAt_congr fun _ => rfl
  have hsw1 : ∀ B, pathCoverScanWorkAt G (dEff : ℝ) (lam : ℝ) chs ([] ++ [1]) B =
      pathCoverScanWorkAt G (dEff : ℝ) (lam : ℝ) chs1 [] B := fun B => by
    rw [pathCoverScanWorkAt_shift]; exact pathCoverScanWorkAt_congr fun _ => rfl
  have hiw0 : ∀ B, pathCoverInterWorkAt G (dEff : ℝ) (lam : ℝ) chs ([] ++ [0]) B =
      pathCoverInterWorkAt G (dEff : ℝ) (lam : ℝ) chs0 [] B := fun B => by
    rw [pathCoverInterWorkAt_shift]; exact pathCoverInterWorkAt_congr fun _ => rfl
  have hiw1 : ∀ B, pathCoverInterWorkAt G (dEff : ℝ) (lam : ℝ) chs ([] ++ [1]) B =
      pathCoverInterWorkAt G (dEff : ℝ) (lam : ℝ) chs1 [] B := fun B => by
    rw [pathCoverInterWorkAt_shift]; exact pathCoverInterWorkAt_congr fun _ => rfl
  have hca0 : ∀ B, pathCoverCallsAt G (dEff : ℝ) (lam : ℝ) chs ([] ++ [0]) B =
      pathCoverCallsAt G (dEff : ℝ) (lam : ℝ) chs0 [] B := fun B => by
    rw [pathCoverCallsAt_shift]; exact pathCoverCallsAt_congr fun _ => rfl
  have hca1 : ∀ B, pathCoverCallsAt G (dEff : ℝ) (lam : ℝ) chs ([] ++ [1]) B =
      pathCoverCallsAt G (dEff : ℝ) (lam : ℝ) chs1 [] B := fun B => by
    rw [pathCoverCallsAt_shift]; exact pathCoverCallsAt_congr fun _ => rfl
  dsimp only at hpc hsw hiw hca ⊢
  rw [hroot, hpiv, hpO, hpI, hpc0, hpc1] at hpc hiw
  rw [hroot, hpiv, hsw0, hsw1] at hsw
  rw [hiw0, hiw1] at hiw
  rw [hroot, hpiv, hca0, hca1] at hca
  refine ⟨hpc, hsw, hiw, hca, ?_, ?_⟩
  · unfold pcTankCharge; rw [hsw, hca]; ring
  · unfold pcRecCharge pathCoverWorkAt; rw [hsw, hiw, hca]; ring

/-- Inner 2-layer bridge for Case 2 (backward): combines `HinTilde` (`P2`, allocated first at
`[n0, n0 + P2.graph.n)` on `S2 = Bout ∩ (A \ BinPrev)`) and `Hmid` (`P1 = compactInduce G Vmid M`,
allocated second at `[n0 + P2.graph.n, n0 + P2.graph.n + P1.graph.n)`) with the inner inter-layer
edges `interRangeEdges G pisMid repsMid Bout Bin (n0 + P2.graph.n) P1.graph.n` into an
`ArenaSlice` for `Hout = layeredProj (G.induce A) [P1, P2]` over `Bout ∪ Bin`. -/
theorem layer2_bwd_inner_and_slice {G : Graph} (hGval : G.IsValid) (hGnn : G.IsNonneg)
    {A Bout Bin BinPrev Vmid : Finset ℕ}
    (hAsub : A ⊆ Finset.range G.n)
    (hBout_sub : Bout ⊆ A) (hBin_sub : Bin ⊆ A) (hBinPrev_sub : BinPrev ⊆ Bin)
    (hM_sub_Vmid : Bout ∩ Bin ⊆ Vmid) (hVmid_sub : Vmid ⊆ Bout ∪ Bin)
    {P2 : RepProj}
    (hP2_inv : P2.IsValid (G.induce (Bout ∩ (A \ BinPrev))) ∧ P2.ProjIn (Bout ∩ (A \ BinPrev)) ∧
      (∀ v, (P2.rep v).isSome ↔ v ∈ Bout ∩ (A \ BinPrev)))
    {n0 : ℕ} {pis0 newPis2 midList mList : List ℕ}
    {newEdges2 : List (ℕ × ℕ × ℕ)}
    {buckets0 buckets2 : ℕ → List ℕ}
    {reps0 reps2 : List ℕ} {σ2 : ℕ → ℕ}
    (hpis0_len : pis0.length = n0)
    (hbuck0_nil : ∀ v ∈ A, buckets0 v = [])
    (hmid_nd : midList.Nodup) (hmid_set : midList.toFinset = Vmid)
    (hm_nd : mList.Nodup) (hm_set : mList.toFinset = Bout ∩ Bin)
    (hslice2 : ArenaSlice G (Bout ∩ (A \ BinPrev)) n0 newPis2 newEdges2 buckets0 buckets2 reps0 reps2 P2 σ2) :
    let P1 := compactInduce G Vmid (Bout ∩ Bin)
    let σ1 := fun x => midList.idxOf ((Vmid.sort (· ≤ ·)).getD x 0)
    let pisMid := pis0 ++ newPis2 ++ midList
    let eMid := midAllEdges G (n0 + P2.graph.n) midList midList.length
    let repsMid := midRepsArr reps2 (n0 + P2.graph.n) midList mList mList.length
    let bucketsMid := midBuckets (n0 + P2.graph.n) midList buckets2 midList.length
    let eInner := interRangeEdges G pisMid repsMid Bout Bin (n0 + P2.graph.n) P1.graph.n
    let Hout := layeredProj (G.induce A) [P1, P2]
    let σOut := swapBij P1.graph.n P2.graph.n σ1 σ2
    (Hout.IsValid (G.induce A) ∧ Hout.ProjIn (Bout ∪ Bin) ∧ (∀ v, (Hout.rep v).isSome ↔ v ∈ Bout)) ∧
    eMid.length = P1.graph.m ∧
    (castEdges eInner).Perm (mapEdgeEnds (fun x => n0 + σOut x) (layeredInterEdges (G.induce A) [P1, P2])) ∧
    eInner.length = (layeredInterEdges (G.induce A) [P1, P2]).length ∧
    ArenaSlice G (Bout ∪ Bin) n0 (newPis2 ++ midList) (newEdges2 ++ eMid ++ eInner)
      buckets0 bucketsMid reps0 repsMid Hout σOut := by
  set S2 := Bout ∩ (A \ BinPrev)
  set P1 := compactInduce G Vmid (Bout ∩ Bin)
  set σ1 := fun x => midList.idxOf ((Vmid.sort (· ≤ ·)).getD x 0)
  set pisMid := pis0 ++ newPis2 ++ midList
  set eMid := midAllEdges G (n0 + P2.graph.n) midList midList.length
  set repsMid := midRepsArr reps2 (n0 + P2.graph.n) midList mList mList.length
  set bucketsMid := midBuckets (n0 + P2.graph.n) midList buckets2 midList.length
  set eInner := interRangeEdges G pisMid repsMid Bout Bin (n0 + P2.graph.n) P1.graph.n
  set Hout := layeredProj (G.induce A) [P1, P2]
  set σOut := swapBij P1.graph.n P2.graph.n σ1 σ2
  have hS2_eq : S2 = Bout \ BinPrev := inter_sdiff_eq_sdiff hBout_sub
  have hS2_sub_Bout : S2 ⊆ Bout := Finset.inter_subset_left
  have hS2_subA : S2 ⊆ A := Finset.Subset.trans hS2_sub_Bout hBout_sub
  have hU_subA : Bout ∪ Bin ⊆ A := Finset.union_subset hBout_sub hBin_sub
  have hVmid_subA : Vmid ⊆ A := Finset.Subset.trans hVmid_sub hU_subA
  have hVmid_n : Vmid ⊆ Finset.range G.n := Finset.Subset.trans hVmid_subA hAsub
  have hmidSpec := midGraph_arena_spec hGval hGnn hmid_nd hmid_set hm_nd hm_set hM_sub_Vmid hVmid_n
    (n0 + P2.graph.n) buckets2 hslice2.2.2.2.2.2.2.1
  have hP1_len : midList.length = P1.graph.n := hmidSpec.1
  have hσ1 : IsVertexBij P1.graph.n σ1 := hmidSpec.2.1
  have hP1_proj : ∀ x < P1.graph.n, midList.getD (σ1 x) 0 = P1.proj x := hmidSpec.2.2.1
  have hP1_edges : (castEdges eMid).Perm (mapEdgeEnds (fun x => n0 + P2.graph.n + σ1 x) P1.graph.edges) :=
    hmidSpec.2.2.2.1
  have hP1_m : eMid.length = P1.graph.m := by
    have := hP1_edges.length_eq; simpa [castEdges, mapEdgeEnds, Graph.m] using this
  have hP1_A : P1.IsValid (G.induce A) := compactInduce_valid hGval hVmid_subA hVmid_n
  have hP2_A : P2.IsValid (G.induce A) := RepProj.isValid_induce_mono hP2_inv.1 hS2_subA
  have hP1_inU : P1.ProjIn (Bout ∪ Bin) := fun x hx =>
    hVmid_sub (compactInduce_projIn G Vmid (Bout ∩ Bin) x hx)
  have hP2_inU : P2.ProjIn (Bout ∪ Bin) := fun x hx =>
    Finset.mem_union_left _ (hS2_sub_Bout (hP2_inv.2.1 x hx))
  have hP1_inA : P1.ProjIn A := fun x hx => hU_subA (hP1_inU x hx)
  have hP1_rep_iff : ∀ v, (P1.rep v).isSome ↔ v ∈ Bout ∩ Bin := fun v => by
    by_cases hv : v ∈ Bout ∩ Bin
    · simp [P1, compactInduce_rep_of_mem G hv (hM_sub_Vmid hv), hv]
    · simp [P1, compactInduce_rep_eq_none G (fun h => hv h.1), hv]
  have hHout_valid : Hout.IsValid (G.induce A) :=
    layeredProj_valid (hGval.induce A) fun P hP => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
      rcases hP with rfl | rfl <;> assumption
  have hHout_projU : Hout.ProjIn (Bout ∪ Bin) :=
    layeredProj_projIn fun P hP => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
      rcases hP with rfl | rfl <;> assumption
  have hHout_rep_iff : ∀ v, (Hout.rep v).isSome ↔ v ∈ Bout := by
    intro v
    have h1 := hP1_rep_iff v
    have h2 := hP2_inv.2.2 v
    change (layeredRep [P1, P2] v).isSome ↔ v ∈ Bout
    cases hr1 : P1.rep v with
    | some _ =>
      have hvM : v ∈ Bout ∩ Bin := h1.1 (by simp [hr1])
      simp [layeredRep, hr1, (Finset.mem_inter.1 hvM).1]
    | none =>
      cases hr2 : P2.rep v with
      | some _ =>
        have hvS2 : v ∈ S2 := h2.1 (by simp [hr2])
        simp [layeredRep, hr1, hr2, hS2_sub_Bout hvS2]
      | none =>
        simp only [layeredRep, hr1, hr2, Option.map_none, Option.isSome_none, Bool.false_eq_true, false_iff]
        intro hvO
        by_cases hvI : v ∈ Bin
        · have := h1.2 (Finset.mem_inter.2 ⟨hvO, hvI⟩); simp [hr1] at this
        · have hvS2 : v ∈ S2 := by
            rw [hS2_eq]; exact Finset.mem_sdiff.2 ⟨hvO, fun h => hvI (hBinPrev_sub h)⟩
          have := h2.2 hvS2; simp [hr2] at this
  have hallow_iff : ∀ v < G.n, (v ∈ Bout ∧ v ∉ Bin) ↔ v ∈ A ∧ P1.rep v = none ∧ (P2.rep v).isSome := by
    intro v _
    have hr1 := hP1_rep_iff v
    have hr2 := hP2_inv.2.2 v
    constructor
    · rintro ⟨hvO, hvI⟩
      refine ⟨hBout_sub hvO, ?_, hr2.2 (by rw [hS2_eq]; exact Finset.mem_sdiff.2 ⟨hvO, fun h => hvI (hBinPrev_sub h)⟩)⟩
      cases h : P1.rep v with
      | none => rfl
      | some _ => exact absurd (Finset.mem_inter.1 (hr1.1 (by simp [h]))).2 hvI
    · rintro ⟨_, hr1n, hr2s⟩
      have hvS2 : v ∈ S2 := hr2.1 hr2s
      have hvO : v ∈ Bout := hS2_sub_Bout hvS2
      refine ⟨hvO, fun hvI => ?_⟩
      have := hr1.2 (Finset.mem_inter.2 ⟨hvO, hvI⟩); simp [hr1n] at this
  have hpis1 : ∀ x < P1.graph.n, pisMid.getD (n0 + P2.graph.n + σ1 x) 0 = P1.proj x := by
    intro x hx
    have hσ1_lt := hσ1.1 x hx
    have hlen2 : (pis0 ++ newPis2).length = n0 + P2.graph.n := by
      simp [List.length_append, hpis0_len, hslice2.1]
    have hidx : n0 + P2.graph.n + σ1 x < pisMid.length := by
      simp only [pisMid, List.length_append, hpis0_len, hslice2.1, hP1_len]; omega
    rw [List.getD_eq_getElem _ _ hidx]
    simp only [pisMid]
    rw [List.getElem_append_right (by omega)]
    have hidx_eq : n0 + P2.graph.n + σ1 x - (pis0 ++ newPis2).length = σ1 x := by omega
    simp only [hidx_eq]
    have hσ1_len : σ1 x < midList.length := hP1_len.symm ▸ hσ1_lt
    rw [← List.getD_eq_getElem _ 0 hσ1_len]
    exact hP1_proj x hx
  have hreps_inter : ∀ v ∈ Bout, v ∉ Bin → ∀ y, P2.rep v = some y → repsMid.getD v 0 = n0 + σ2 y := by
    intro v hvO hvI y hr2
    have hv : v < G.n := Finset.mem_range.1 (hAsub (hBout_sub hvO))
    have hr1 : P1.rep v = none := ((hallow_iff v hv).1 ⟨hvO, hvI⟩).2.1
    have h1 := hmidSpec.2.2.2.2.2.2.2 v hv
    have h2 := hslice2.2.2.2.2.2.2.2 v hv
    rw [hr1] at h1; rw [hr2] at h2
    exact h1.trans h2
  have hinter_perm : (castEdges eInner).Perm
      (mapEdgeEnds (fun x => n0 + σOut x) (layeredInterEdges (G.induce A) [P1, P2])) :=
    interRangeEdges_perm_layer2 hGval hGnn hP1_A hP2_A hP1_inA hallow_iff hσ1 hslice2.2.1 hpis1 hreps_inter
  have hinter_len : eInner.length = (layeredInterEdges (G.induce A) [P1, P2]).length := by
    have := hinter_perm.length_eq; simpa [castEdges, mapEdgeEnds] using this
  -- Bucket invariants for `bucketsMid` on `Bout ∪ Bin`
  have hb_in : ∀ v ∈ Bout ∪ Bin, (bucketsMid v).Nodup ∧
      ∀ z, z ∈ bucketsMid v ↔
        (∃ x < P1.graph.n, P1.proj x = v ∧ z = n0 + P2.graph.n + σ1 x) ∨
        (∃ x < P2.graph.n, P2.proj x = v ∧ z = n0 + σ2 x) := by
    intro v hvU
    have hvA : v ∈ A := hU_subA hvU
    have hv_lt : v < G.n := Finset.mem_range.1 (hAsub hvA)
    have hbM_eq := hmidSpec.2.2.2.2.1 v hv_lt
    have hb2_prop : (buckets2 v).Nodup ∧
        ∀ z, z ∈ buckets2 v ↔ ∃ x < P2.graph.n, P2.proj x = v ∧ z = n0 + σ2 x := by
      by_cases hv2 : v ∈ S2
      · exact hslice2.2.2.2.2.1 v hv2
      · rw [hslice2.2.2.2.2.2.1 v hv2, hbuck0_nil v hvA]
        refine ⟨List.nodup_nil, fun z => ⟨by simp, ?_⟩⟩
        rintro ⟨x, hx, rfl, _⟩; exact absurd (hP2_inv.2.1 x hx) hv2
    by_cases hvV : v ∈ Vmid
    · have hidx_eq : σ1 ((Vmid.sort (· ≤ ·)).idxOf v) = midList.idxOf v := hmidSpec.2.2.2.2.2.1 v hvV
      have hidx_lt : (Vmid.sort (· ≤ ·)).idxOf v < P1.graph.n := by
        change (Vmid.sort (· ≤ ·)).idxOf v < (Vmid.sort (· ≤ ·)).length
        exact List.idxOf_lt_length_iff.2 ((Finset.mem_sort _).2 hvV)
      have hproj_idx : P1.proj ((Vmid.sort (· ≤ ·)).idxOf v) = v := by
        change (Vmid.sort (· ≤ ·)).getD ((Vmid.sort (· ≤ ·)).idxOf v) 0 = v
        rw [List.getD_eq_getElem _ _ hidx_lt, List.getElem_idxOf hidx_lt]
      have hmid_mem : ∀ z, z = n0 + P2.graph.n + midList.idxOf v ↔
          ∃ x < P1.graph.n, P1.proj x = v ∧ z = n0 + P2.graph.n + σ1 x := by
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
      have hnot_b2 : n0 + P2.graph.n + midList.idxOf v ∉ buckets2 v := by
        intro hm; obtain ⟨x, hx, _, heq⟩ := (hb2_prop.2 _).1 hm
        have := hslice2.2.1.1 x hx; omega
      simp only [bucketsMid, hbM_eq, hvV, ↓reduceIte]
      refine ⟨List.nodup_append.2 ⟨hb2_prop.1, List.nodup_singleton _, fun z hz z' hz' hzz => by
        subst hzz; simp only [List.mem_singleton] at hz'; subst hz'; exact hnot_b2 hz⟩, ?_⟩
      intro z; simp only [List.mem_append, List.mem_singleton, hb2_prop.2, hmid_mem, or_comm]
    · simp only [bucketsMid, hbM_eq, hvV, ↓reduceIte]
      refine ⟨hb2_prop.1, fun z => ?_⟩
      rw [hb2_prop.2]
      constructor
      · exact Or.inr
      · rintro (⟨x, hx, rfl, _⟩ | h)
        · exact absurd (compactInduce_projIn G Vmid (Bout ∩ Bin) x hx) hvV
        · exact h
  have hb_out : ∀ v, v ∉ Bout ∪ Bin → bucketsMid v = buckets0 v := by
    intro v hvU
    have hvS2 : v ∉ S2 := fun h => hvU (Finset.mem_union_left _ (hS2_sub_Bout h))
    have hvV : v ∉ Vmid := fun h => hvU (hVmid_sub h)
    have hnotin : v ∉ midList := fun hm => hvV (hmid_set ▸ List.mem_toFinset.2 hm)
    have hbm : bucketsMid v = buckets2 v := by
      dsimp only [bucketsMid]
      rw [midBuckets_eq hmid_nd buckets2 le_rfl v, List.take_length]
      simp [hnotin]
    rw [hbm, hslice2.2.2.2.2.2.1 v hvS2]
  have hr_val : ∀ v < G.n, match layeredRep [P1, P2] v with
      | some y => repsMid.getD v 0 = n0 + σOut y
      | none => repsMid.getD v 0 = reps0.getD v 0 := by
    intro v hv
    have h1 := hmidSpec.2.2.2.2.2.2.2 v hv
    have h2 := hslice2.2.2.2.2.2.2.2 v hv
    cases hr1 : P1.rep v with
    | some x1 =>
      rw [hr1] at h1
      have hx1_lt : x1 < P1.graph.n := (hP1_A.2.2 v x1 hr1).1
      simp only [layeredRep, hr1, σOut, swapBij, hx1_lt, ↓reduceIte]
      rw [h1]; dsimp only [σ1]; omega
    | none =>
      rw [hr1] at h1
      cases hr2 : P2.rep v with
      | some x2 =>
        rw [hr2] at h2
        simp only [layeredRep, hr1, hr2, Option.map_some, σOut, swapBij,
          show ¬ (x2 + P1.graph.n < P1.graph.n) by omega, ↓reduceIte,
          show x2 + P1.graph.n - P1.graph.n = x2 by omega]
        rw [h1, h2]
      | none =>
        rw [hr2] at h2
        simp only [layeredRep, hr1, hr2, Option.map_none]
        rw [h1, h2]
  have hb_in_A : ∀ v ∈ A, (bucketsMid v).Nodup ∧
      ∀ z, z ∈ bucketsMid v ↔
        (∃ x < P1.graph.n, P1.proj x = v ∧ z = n0 + P2.graph.n + σ1 x) ∨
        (∃ x < P2.graph.n, P2.proj x = v ∧ z = n0 + σ2 x) := by
    intro v hvA
    by_cases hvU : v ∈ Bout ∪ Bin
    · exact hb_in v hvU
    · rw [hb_out v hvU, hbuck0_nil v hvA]
      refine ⟨List.nodup_nil, fun z => ⟨by simp, ?_⟩⟩
      rintro (⟨x, hx, rfl, _⟩ | ⟨x, hx, rfl, _⟩)
      · exact absurd (hP1_inU x hx) hvU
      · exact absurd (hP2_inU x hx) hvU
  have hsliceA := arenaSlice_layer2_swap hP1_A hP2_A hP1_len hslice2.1 hσ1 hslice2.2.1 hP1_proj hslice2.2.2.1
      hP1_edges hslice2.2.2.2.1 hinter_perm hb_in_A (fun v hv => hb_out v (fun h => hv (hU_subA h)))
      hmidSpec.2.2.2.2.2.2.1 hr_val
  have hsliceOut : ArenaSlice G (Bout ∪ Bin) n0 (newPis2 ++ midList) (newEdges2 ++ eMid ++ eInner)
      buckets0 bucketsMid reps0 repsMid Hout σOut :=
    ⟨hsliceA.1, hsliceA.2.1, hsliceA.2.2.1, hsliceA.2.2.2.1, fun v hvU => hsliceA.2.2.2.2.1 v (hU_subA hvU), hb_out,
     hsliceA.2.2.2.2.2.2.1, hsliceA.2.2.2.2.2.2.2⟩
  exact ⟨⟨hHout_valid, hHout_projU, hHout_rep_iff⟩, hP1_m, hinter_perm, hinter_len, hsliceOut⟩

/-- Outer 2-layer bridge for Case 2 (backward): combines `Hout` (`P2`, allocated first at
`[n0, n0 + P2.graph.n)` with buckets in `Bout ∪ Bin` and representatives on `Bout`) and
`HoutBar` (`P1`, allocated second at `[n0 + P2.graph.n, n0 + P2.graph.n + P1.graph.n)` on
`A \ BoutPrev`) with the outer inter-layer edges `interFwdEdges Grev b1 A r1 prevOutL prevOutL.length`. -/
theorem layer2_bwd_outer_and_slice {G Grev : Graph} (hGval : G.IsValid) (hGnn : G.IsNonneg)
    (hGrev : SameGraph Grev G.reverse)
    {A Bout BoutPrev Bin : Finset ℕ} (hAsub : A ⊆ Finset.range G.n)
    (hBout_sub_A : Bout ⊆ A) (hBoutPrev_sub_Bout : BoutPrev ⊆ Bout) (hBin_sub_A : Bin ⊆ A)
    {uList prevList : List ℕ}
    (hu_set : uList.toFinset = Bout ∪ Bin) (hprev_nd : prevList.Nodup) (hprev_set : prevList.toFinset = BoutPrev)
    {P1 P2 : RepProj}
    (hP1_inv : P1.IsValid (G.induce (A \ BoutPrev)) ∧ P1.ProjIn (A \ BoutPrev) ∧
      (∀ v, (P1.rep v).isSome ↔ v ∈ A \ BoutPrev))
    (hP2_inv : P2.IsValid (G.induce A) ∧ P2.ProjIn (Bout ∪ Bin) ∧ (∀ v, (P2.rep v).isSome ↔ v ∈ Bout))
    {n0 : ℕ} {pis1 pis2 : List ℕ} {e1 e2 : List (ℕ × ℕ × ℕ)}
    {b0 b2 b1 : ℕ → List ℕ} {r0 r2 r1 : List ℕ} {σ1 σ2 : ℕ → ℕ}
    (hslice2 : ArenaSlice G (Bout ∪ Bin) n0 pis2 e2 b0 b2 r0 r2 P2 σ2)
    (hslice1 : ArenaSlice G (A \ BoutPrev) (n0 + pis2.length) pis1 e1
      (fun v => if v ∈ uList then [] else b2 v) b1 r2 r1 P1 σ1)
    (hdisj12 : ∀ u' < G.n, ∀ v ∈ uList, ∀ z ∈ b1 u', z ∉ b2 v) :
    let σ := swapBij P1.graph.n P2.graph.n σ1 σ2
    let eInter := interFwdEdges Grev b1 A r1 prevList prevList.length
    let bEnd := fun v => if v ∈ uList then b1 v ++ b2 v else b1 v
    (∀ a ∈ A, (b1 a).Nodup ∧
      ∀ z, z ∈ b1 a ↔ ∃ x < P1.graph.n, P1.proj x = a ∧ z = n0 + P2.graph.n + σ1 x) ∧
    (castEdges eInter).Perm
      (mapEdgeEnds (fun x => n0 + σ x) (layeredInterEdges (G.induce A) [P1, P2])) ∧
    ArenaSlice G A n0 (pis2 ++ pis1) (e2 ++ e1 ++ eInter) b0 bEnd r0 r1
      (layeredProj (G.induce A) [P1, P2]) σ := by
  set BoutBar := A \ BoutPrev
  set bucketsDet : ℕ → List ℕ := fun v => if v ∈ uList then [] else b2 v
  have hBoutPrev_sub_A : BoutPrev ⊆ A := Finset.Subset.trans hBoutPrev_sub_Bout hBout_sub_A
  have hBoutBar_sub_A : BoutBar ⊆ A := Finset.sdiff_subset
  have hP1_validA : P1.IsValid (G.induce A) := RepProj.isValid_induce_mono hP1_inv.1 hBoutBar_sub_A
  have hP2_validA : P2.IsValid (G.induce A) := hP2_inv.1
  rcases hslice2 with ⟨h2_n, h2_bij, h2_proj, h2_edges, h2_bin, h2_bout, h2_rlen, h2_rval⟩
  rcases hslice1 with ⟨h1_n, h1_bij, h1_proj, h1_edges, h1_bin, h1_bout, h1_rlen, h1_rval⟩
  have hA_sdiff_Bar : A \ BoutBar = BoutPrev := by
    dsimp only [BoutBar]; ext v; simp only [Finset.mem_sdiff]
    exact ⟨fun ⟨hvA, hnot⟩ => by by_contra hnp; exact hnot ⟨hvA, hnp⟩,
      fun hvp => ⟨hBoutPrev_sub_A hvp, fun h => h.2 hvp⟩⟩
  have hbuck_b1 : ∀ a ∈ A, (b1 a).Nodup ∧
      ∀ z, z ∈ b1 a ↔ ∃ x < P1.graph.n, P1.proj x = a ∧ z = n0 + P2.graph.n + σ1 x := by
    intro a ha
    by_cases haB : a ∈ BoutBar
    · exact h2_n ▸ h1_bin a haB
    · have ha_prev : a ∈ BoutPrev := by rw [← hA_sdiff_Bar]; exact Finset.mem_sdiff.2 ⟨ha, haB⟩
      have ha_u : a ∈ uList := List.mem_toFinset.1 (hu_set ▸ Finset.mem_union_left _ (hBoutPrev_sub_Bout ha_prev))
      have hb_nil : b1 a = [] := by rw [h1_bout a haB]; simp [bucketsDet, ha_u]
      rw [hb_nil]
      refine ⟨List.nodup_nil, fun z => ?_⟩
      simp only [List.not_mem_nil, false_iff, not_exists, not_and]
      intro x hx hpx _
      exact haB (hpx ▸ hP1_inv.2.1 x hx)
  have hreps_r1 : ∀ v ∈ A \ BoutBar, ∀ y, P2.rep v = some y → r1.getD v 0 = n0 + σ2 y := by
    intro v hv y hy
    have hv_lt : v < G.n := Finset.mem_range.1 (hAsub (Finset.mem_sdiff.1 hv).1)
    have hv_notBar : v ∉ BoutBar := (Finset.mem_sdiff.1 hv).2
    have hP1_none : P1.rep v = none := by
      cases h : P1.rep v with
      | none => rfl
      | some x => exact absurd ((hP1_inv.2.2 v).1 (by simp [h])) hv_notBar
    have hr1_eq := h1_rval v hv_lt; rw [hP1_none] at hr1_eq
    have hr2_eq := h2_rval v hv_lt; rw [hy] at hr2_eq
    rw [hr1_eq, hr2_eq]
  have hinter_perm_rev :=
    interFwdEdges_perm_layer2 hGval hGnn hAsub hBoutBar_sub_A hP1_validA hP2_validA
      hP1_inv.2.1 hP1_inv.2.2
      (fun v hv => (hP2_inv.2.2 v).2 (hBoutPrev_sub_Bout (hA_sdiff_Bar ▸ hv)))
      h1_bij h2_bij hbuck_b1 hreps_r1 hprev_nd (by rw [hprev_set, hA_sdiff_Bar])
  have hinter_perm :
      (castEdges (interFwdEdges Grev b1 A r1 prevList prevList.length)).Perm
        (mapEdgeEnds (fun x => n0 + swapBij P1.graph.n P2.graph.n σ1 σ2 x)
          (layeredInterEdges (G.induce A) [P1, P2])) :=
    ((sameGraph_interFwdEdges_perm hGrev b1 A r1 prevList).map _).trans hinter_perm_rev
  have hslice_all : ArenaSlice G A n0 (pis2 ++ pis1)
      (e2 ++ e1 ++ interFwdEdges Grev b1 A r1 prevList prevList.length)
      b0 (fun v => if v ∈ uList then b1 v ++ b2 v else b1 v) r0 r1
      (layeredProj (G.induce A) [P1, P2]) (swapBij P1.graph.n P2.graph.n σ1 σ2) := by
    refine arenaSlice_layer2_swap hP1_validA hP2_validA h1_n h2_n h1_bij h2_bij h1_proj h2_proj
      (h2_n ▸ h1_edges) h2_edges hinter_perm ?_ ?_ h1_rlen ?_
    · intro v hvA
      by_cases hvU : v ∈ Bout ∪ Bin
      · have hv_u : v ∈ uList := List.mem_toFinset.1 (hu_set ▸ hvU)
        simp only [hv_u, ↓reduceIte]
        have h1p := hbuck_b1 v hvA
        have h2p := h2_bin v hvU
        refine ⟨List.nodup_append.2 ⟨h1p.1, h2p.1, fun z hz1 z' hz2 hzz => by
          subst hzz; exact hdisj12 v (Finset.mem_range.1 (hAsub hvA)) v hv_u z hz1 hz2⟩, ?_⟩
        intro z; simp only [List.mem_append, h1p.2, h2p.2]
      · have hv_nu : v ∉ uList := fun h => hvU (hu_set ▸ List.mem_toFinset.2 h)
        simp only [hv_nu, ↓reduceIte]
        have h1p := hbuck_b1 v hvA
        refine ⟨h1p.1, fun z => ?_⟩
        rw [h1p.2]
        exact ⟨Or.inl, fun h => h.elim id fun ⟨x, hx, hpx, _⟩ => absurd (hpx ▸ hP2_inv.2.1 x hx) hvU⟩
    · intro v hvA
      have hv_nu : v ∉ uList := fun h => hvA (Finset.union_subset hBout_sub_A hBin_sub_A (hu_set ▸ List.mem_toFinset.2 h))
      have hv_notBar : v ∉ BoutBar := fun h => hvA (hBoutBar_sub_A h)
      have hv_notU : v ∉ Bout ∪ Bin := fun h => hvA (Finset.union_subset hBout_sub_A hBin_sub_A h)
      simp only [hv_nu, ↓reduceIte]
      rw [h1_bout v hv_notBar]
      simp only [bucketsDet, hv_nu, ↓reduceIte]
      exact h2_bout v hv_notU
    · intro v hv
      have h1r := h1_rval v hv
      have h2r := h2_rval v hv
      cases hr1 : P1.rep v with
      | some x1 =>
        rw [hr1] at h1r
        have hx1_lt : x1 < P1.graph.n := (hP1_inv.1.2.2 v x1 hr1).1
        simp only [layeredRep, hr1, swapBij, hx1_lt, ↓reduceIte]
        rw [h2_n] at h1r; omega
      | none =>
        rw [hr1] at h1r
        cases hr2 : P2.rep v with
        | some x2 =>
          rw [hr2] at h2r
          simp only [layeredRep, hr1, hr2, Option.map_some, swapBij,
            show ¬ (x2 + P1.graph.n < P1.graph.n) by omega, ↓reduceIte,
            show x2 + P1.graph.n - P1.graph.n = x2 by omega]
          rw [h1r, h2r]
        | none =>
          rw [hr2] at h2r
          simp only [layeredRep, hr1, hr2, Option.map_none]
          rw [h1r, h2r]
  exact ⟨hbuck_b1, hinter_perm, hslice_all⟩

/-- Pure `ℕ` credit arithmetic for `pcCase2Bwd`. -/
private theorem case2Bwd_credit_nat
    {K Kpre Kp Ks1 Ks2 Ks3 logN degO degI degA nI_out nI_in preCost : ℕ}
    (hK : Kpre + Kp + Ks1 + Ks2 + Ks3 + 120 ≤ K)
    (hlogN : 1 ≤ logN)
    (hpre : preCost ≤ Kpre * logN * (degI + 1)) :
    preCost +
      Kp * logN * (degO + degI + 1) +
      Ks1 * (degO + degI + 1) +
      Ks2 * (degO + degI + 1) +
      Ks3 * (degO + degI + nI_out + 1) + 120 ≤
    K * logN * (degO + degI + degA + nI_out + nI_in + 1) := by
  set S := degO + degI + degA + nI_out + nI_in + 1
  have hS : 1 ≤ S := by omega
  have h1 : preCost ≤ Kpre * logN * S :=
    le_trans hpre (Nat.mul_le_mul_left _ (by omega))
  have h2 : Kp * logN * (degO + degI + 1) ≤ Kp * logN * S :=
    Nat.mul_le_mul_left _ (by omega)
  have h3 : Ks1 * (degO + degI + 1) ≤ Ks1 * logN * S :=
    le_trans (Nat.mul_le_mul_left _ (by omega)) (mul_le_mul_log hlogN)
  have h4 : Ks2 * (degO + degI + 1) ≤ Ks2 * logN * S :=
    le_trans (Nat.mul_le_mul_left _ (by omega)) (mul_le_mul_log hlogN)
  have h5 : Ks3 * (degO + degI + nI_out + 1) ≤ Ks3 * logN * S :=
    le_trans (Nat.mul_le_mul_left _ (by omega)) (mul_le_mul_log hlogN)
  have h120 : 120 ≤ 120 * logN * S := le_mul_log_S hlogN hS
  have hK_le : (Kpre + Kp + Ks1 + Ks2 + Ks3 + 120) * logN * S ≤ K * logN * S :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hK)
  have hexp : (Kpre + Kp + Ks1 + Ks2 + Ks3 + 120) * logN * S =
      Kpre * logN * S + Kp * logN * S + Ks1 * logN * S + Ks2 * logN * S +
      Ks3 * logN * S + 120 * logN * S := by ring
  omega

/-! ## Case 2 (backward) preparation: `pcCase2BwdPrep1` + `pcCase2BwdPrep` (reuses `pcCase2Prep2`) -/

/-- Part 1 of Case 2 (backward) prep: finish out-side Dijkstra and read both balls into `rec8`. -/
wram_def pcCase2BwdPrep1 (finOutP readBothP : ℕ) (ctx, state, ssBase) {
  x := finOutP(ctx, ssBase)
  rec8 := readBothP(ctx, state)
  return rec8
}

/-- Prepare Case 2 (backward): calls `pcCase2BwdPrep1` and shared `pcCase2Prep2`, returning `rec4`. -/
wram_def pcCase2BwdPrep (prep1P prep2P : ℕ) (ctx, state, ssBase, u) {
  rec8 := prep1P(ctx, state, ssBase)
  rec4 := prep2P(ctx, state, rec8, u)
  return rec4
}

structure Case2BwdPrep1Out where
  gs1' : GrowSide
  rb : ReadBothOut

def pcCase2BwdPrep1Spec (w : ℕ) : Spec Case2PrepIn where
  pre := fun x args =>
    let bStop := x.lam + 9 * Nat.clog 2 x.G.n
    let Bout := outBall x.G x.A x.u (x.dEff : ℝ) (stopOut x.G x.A x.u x.dEff x.lam bStop)
    let Bin := inBall x.G x.A x.u (x.dEff : ℝ) (stopIn x.G x.A x.u x.dEff x.lam bStop)
    ⌜args = [x.c.ctx, x.state, x.ssBase] ∧
      PcCtxValid w x.G x.Grev x.dEff x.lam x.nCap x.mCap x.c ∧
      x.A ⊆ Finset.range x.G.n ∧ x.u ∈ x.A ∧
      GrowSideInv x.G (graphWAdj x.G) x.A x.u x.dEff x.lam bStop x.gs1 ∧
      GrowSideInv x.G.reverse (graphWAdj x.Grev) x.A x.u x.dEff x.lam bStop x.gs2 ∧
      x.gs2.done = true ∧
      8 + 3 * Bout.card + 3 * Bin.card ≤ x.tankRem ∧
      x.tankPtr + x.tankRem < 2 ^ w⌝ *
      pcReadOnly x.c x.G x.Grev x.dEff x.lam *
      dijState x.c.st1 x.G.n (graphWAdj x.G) x.gs1.core *
      dijState x.c.st2 x.G.n (graphWAdj x.Grev) x.gs2.core *
      Assn.list x.c.md (growMeta x.gs1 ++ growMeta x.gs2) *
      Assn.list x.state [x.curN, x.curM, x.tankPtr] *
      sparseSet x.ssBase x.G.n x.A *
      Assn.list x.tankPtr (List.replicate x.tankRem 0)
  post := fun x args ret => ⨆ (res : Case2BwdPrep1Out),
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
      GrowSideInv x.G (graphWAdj x.G) x.A x.u x.dEff x.lam bStop res.gs1' ∧
      res.gs1'.done = true ∧
      res.gs1'.core.accesses = x.G.degSum Bout ∧
      GrowReadPost x.G x.A x.u x.dEff x.lam bStop res.gs1'
        res.rb.bOutL res.rb.prevOutL res.rb.parOutL res.rb.lenOutPrev ∧
      GrowReadPost x.G.reverse x.A x.u x.dEff x.lam bStop x.gs2
        res.rb.bInL res.rb.prevInL res.rb.parInL res.rb.lenInPrev⌝ *
      pcReadOnly x.c x.G x.Grev x.dEff x.lam *
      dijState x.c.st1 x.G.n (graphWAdj x.G) res.gs1'.core *
      dijState x.c.st2 x.G.n (graphWAdj x.Grev) x.gs2.core *
      Assn.list x.c.md (growMeta res.gs1' ++ growMeta x.gs2) *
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

def pcCase2BwdPrepSpec (w : ℕ) : Spec Case2PrepIn where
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
      x.gs2.done = true ∧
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

private theorem pcCase2BwdPrep1_credit_nat
    {Kfin Krb logN degO degI cardO cardI : ℕ}
    (hlogN : 1 ≤ logN) (hcardO : cardO ≤ degO + 1) (hcardI : cardI ≤ degI + 1) :
    (Kfin * logN * (degO + 1) + 120) + Krb * (cardO + cardI + 1) + 40 ≤
    (Kfin + 4 * Krb + 160) * logN * (degO + degI + 1) := by
  set S := degO + degI + 1
  have hS : 1 ≤ S := by omega
  have h1 : Kfin * logN * (degO + 1) ≤ Kfin * logN * S := Nat.mul_le_mul_left _ (by omega)
  have h2 : Krb * (cardO + cardI + 1) ≤ 4 * Krb * logN * S := by
    have ha : Krb * (cardO + cardI + 1) ≤ 4 * Krb * S := by
      calc _ ≤ Krb * (4 * S) := Nat.mul_le_mul_left _ (by omega)
        _ = 4 * Krb * S := by ring
    exact le_trans ha (mul_le_mul_log hlogN)
  have h160 : 160 ≤ 160 * logN * S := le_mul_log_S hlogN hS
  have hexp : (Kfin + 4 * Krb + 160) * logN * S =
      Kfin * logN * S + 4 * Krb * logN * S + 160 * logN * S := by ring
  omega

attribute [local irreducible] wadjNat offsets targets wTargetsNat outAdj dijState sparseSet pcReadOnly growMeta in
theorem pcCase2BwdPrep1_meets {w : ℕ} {p : Program} {f finOutP readBothP Kfin Krb : ℕ}
    (hp : p.procs[f]? = some (pcCase2BwdPrep1 finOutP readBothP))
    (hfin : Meets w p finOutP ((pcCase2FinishOutSpec w).withCost fun x _ =>
      let bStop := x.lam + 9 * Nat.clog 2 x.G.n
      let Bout := outBall x.G x.A x.u (x.dEff : ℝ) (stopOut x.G x.A x.u x.dEff x.lam bStop)
      Kfin * (Nat.log 2 x.G.n + 1) * (x.G.degSum Bout + 1) + 120))
    (hrb : Meets w p readBothP ((pcCase2ReadBothSpec w).withCost fun x _ =>
      let bStop := x.lam + 9 * Nat.clog 2 x.G.n
      let Bout := outBall x.G x.A x.u (x.dEff : ℝ) (stopOut x.G x.A x.u x.dEff x.lam bStop)
      let Bin := inBall x.G x.A x.u (x.dEff : ℝ) (stopIn x.G x.A x.u x.dEff x.lam bStop)
      Krb * (Bout.card + Bin.card + 1))) :
    Meets w p f ((pcCase2BwdPrep1Spec w).withCost fun x _ =>
      let bStop := x.lam + 9 * Nat.clog 2 x.G.n
      let Bout := outBall x.G x.A x.u (x.dEff : ℝ) (stopOut x.G x.A x.u x.dEff x.lam bStop)
      let Bin := inBall x.G x.A x.u (x.dEff : ℝ) (stopIn x.G x.A x.u x.dEff x.lam bStop)
      (Kfin + 4 * Krb + 160) * (Nat.log 2 x.G.n + 1) * (x.G.degSum Bout + x.G.degSum Bin + 1)) := by
  sep_enter x with hctxV hAsub huA hgs1 hgs2 hdone2 hrem hfitT
  have hGval : x.G.IsValid := hctxV.1
  have hlam1 : 1 ≤ x.lam := by have := hctxV.lam_ge_10000; omega
  set bStop := x.lam + 9 * Nat.clog 2 x.G.n
  set io := iOut x.G x.A x.u (x.dEff : ℝ) (x.lam : ℝ)
  set ii := iIn x.G x.A x.u (x.dEff : ℝ) (x.lam : ℝ)
  have hstopO : stopOut x.G x.A x.u x.dEff x.lam bStop = io := stopOut_eq_iOut hlam1
  have hstopI : stopIn x.G x.A x.u x.dEff x.lam bStop = ii := stopIn_eq_iIn hlam1
  set Bout := outBall x.G x.A x.u (x.dEff : ℝ) io
  set Bin := inBall x.G x.A x.u (x.dEff : ℝ) ii
  let finOut : FinishSideIn := ⟨x.G, x.Grev, x.dEff, x.lam, x.nCap, x.mCap, x.c, x.ssBase, x.A, x.u, x.gs1, x.gs2⟩
  sep_step from finOut
  rename GrowSide => gs1'
  have hgs1'_inv : GrowSideInv x.G (graphWAdj x.G) x.A x.u x.dEff x.lam bStop gs1' := by assumption
  have hgs1'_done : gs1'.done = true := by assumption
  have hgs1'_acc : gs1'.core.accesses = x.G.degSum Bout := by
    have h : gs1'.core.accesses = x.G.degSum (outBall x.G x.A x.u (x.dEff : ℝ) (stopOut x.G x.A x.u x.dEff x.lam bStop)) := by assumption
    rwa [hstopO] at h
  let rbIn : ReadSideIn := ⟨x.G, x.Grev, x.dEff, x.lam, x.nCap, x.mCap, x.c, x.state, x.A, x.u,
    gs1', x.gs2, x.curN, x.curM, x.tankPtr, x.tankRem⟩
  sep_step from rbIn
  rename ReadBothOut => rb
  let out : Case2BwdPrep1Out := ⟨gs1', rb⟩
  refine SE.ret (EvalsTo.reg _) rfl rfl ?_
  refine le_trans ?_ (Assn.mul_le_mul_of_le (Assn.le_iSup_of out le_rfl) le_rfl)
  dsimp only [argRegs, List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.getD_some, Expr.size, out, finOut, rbIn]
  sep_entail
  · have hBout_c : Bout.card ≤ x.G.degSum Bout + 1 := card_outBall_le_degSum_add_one hGval
    have hBin_c : Bin.card ≤ x.G.degSum Bin + 1 := card_inBall_le_degSum_add_one hGval
    have htot := pcCase2BwdPrep1_credit_nat (Kfin := Kfin) (Krb := Krb)
      (show 1 ≤ Nat.log 2 x.G.n + 1 by omega) hBout_c hBin_c
    rw [hstopO, hstopI]
    dsimp only [Bout, Bin] at htot ⊢
    omega

private theorem pcCase2BwdPrep_credit_nat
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
theorem pcCase2BwdPrep_meets {w : ℕ} {p : Program}
    {f prep1P prep2P Kp1 Kcs Kcm : ℕ}
    (hp : p.procs[f]? = some (pcCase2BwdPrep prep1P prep2P))
    (hp1 : Meets w p prep1P ((pcCase2BwdPrep1Spec w).withCost fun x _ =>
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
    Meets w p f ((pcCase2BwdPrepSpec w).withCost fun x _ =>
      let bStop := x.lam + 9 * Nat.clog 2 x.G.n
      let Bout := outBall x.G x.A x.u (x.dEff : ℝ) (stopOut x.G x.A x.u x.dEff x.lam bStop)
      let Bin := inBall x.G x.A x.u (x.dEff : ℝ) (stopIn x.G x.A x.u x.dEff x.lam bStop)
      (Kp1 + 6 * Kcs + 4 * Kcm + 80) *
        (Nat.log 2 x.G.n + 1) * (x.G.degSum Bout + x.G.degSum Bin + 1)) := by
  sep_enter x with hctxV hAsub huA hgs1 hgs2 hdone2 hrem hfitT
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
  rename Case2BwdPrep1Out => p1
  have hgs1'_inv : GrowSideInv x.G (graphWAdj x.G) x.A x.u x.dEff x.lam bStop p1.gs1' := by assumption
  have hgs1'_acc : p1.gs1'.core.accesses = x.G.degSum Bout := by assumption
  let p2In : Case2Prep2In := ⟨x.G, x.Grev, x.dEff, x.lam, x.nCap, x.mCap, x.c, x.state,
    x.A, x.u, p1.gs1', x.gs2, p1.rb, x.curN, x.curM, x.tankPtr, x.tankRem⟩
  have hrem_io : 12 + 6 * Bout.card + 5 * Bin.card ≤ x.tankRem := by
    dsimp only [Bout, Bin]; rw [← hstopO, ← hstopI]; exact hrem
  sep_step from p2In
  rename Case2PrepOut => out
  sep_step
  have hBout_c : Bout.card ≤ x.G.degSum Bout + 1 := card_outBall_le_degSum_add_one hGval
  have hBin_c : Bin.card ≤ x.G.degSum Bin + 1 := card_inBall_le_degSum_add_one hGval
  have hseen1 : seenCard x.G.n p1.gs1'.core ≤ x.G.degSum Bout + 1 :=
    le_trans (seenCard_le_accesses_add_one hgs1'_inv.dij) (by omega)
  have hseen2 : seenCard x.G.n x.gs2.core ≤ x.G.degSum Bin + 1 := by
    have h1 := hgs2.done_accesses_eq hdone2
    have h2 : seenCard x.G.n x.gs2.core ≤ x.gs2.core.accesses + 1 :=
      seenCard_le_accesses_add_one (G := x.G.reverse) hgs2.dij
    have hrev_b : outBall x.G.reverse x.A x.u (x.dEff : ℝ)
        (stopOut x.G.reverse x.A x.u x.dEff x.lam bStop) = Bin := by
      rw [stopOut_reverse hGval, hstopI, outBall_reverse hGval]
    have hdeg_rev : x.G.reverse.degSum Bin = x.G.degSum Bin :=
      x.G.degSum_reverse Bin
    rw [hrev_b, hdeg_rev] at h1
    omega
  have htot := pcCase2BwdPrep_credit_nat (Kp1 := Kp1) (Kcs := Kcs) (Kcm := Kcm)
    (show 1 ≤ Nat.log 2 x.G.n + 1 by omega) hBout_c hBin_c hseen1 hseen2
  dsimp only [p2In]
  rw [hstopO, hstopI]
  dsimp only [Bout, Bin, io, ii] at htot ⊢
  omega

/-! ## Stage 1: `pcCase2BwdDiffSmall` + `pcCase2BwdStage1` (builds `HinTilde` + `Hmid`) -/

/-- Part 1 of Stage 1 (backward): computes `S2 = Bout \ BinPrev` into `s2Buf = s2Rec + 4`,
runs `smallP` on `S2` (child 1: `HinTilde`), and returns `s2Len`. -/
wram_def pcCase2BwdDiffSmall (diffP smallP : ℕ)
    (ctx, state, framePtr, rec8) {
  bOut := mem[rec8 + 0]
  nOut := mem[rec8 + 1]
  bInPrev := mem[rec8 + 6]
  lenInPrev := mem[rec8 + 7]
  tmpMark := mem[ctx + 15]
  s2Rec := mem[state + 2]
  s2Buf := s2Rec + 4
  mem[state + 2] := s2Buf + nOut
  s2Len := diffP(bOut, nOut, bInPrev, lenInPrev, tmpMark, s2Buf)
  x := smallP(ctx, state, framePtr, s2Buf, s2Len)
  return s2Len
}

/-- Stage 1 of Case 2 (backward): calls `pcCase2BwdDiffSmall` and shared `pcCase2BuildMidWrap`,
records `[s2Buf, s2Len, nMidLo, nMidHi]` at `s2Rec`, and returns `s2Rec`. -/
wram_def pcCase2BwdStage1 (diffSmallP buildMidWrapP : ℕ)
    (ctx, state, framePtr, rec8, rec4) {
  s2Rec := mem[state + 2]
  s2Len := diffSmallP(ctx, state, framePtr, rec8)
  nMidLo := mem[state + 0]
  nMidHi := buildMidWrapP(ctx, state, rec4)
  s2Buf := s2Rec + 4
  mem[s2Rec + 0] := s2Buf
  mem[s2Rec + 1] := s2Len
  mem[s2Rec + 2] := nMidLo
  mem[s2Rec + 3] := nMidHi
  return s2Rec
}

structure Case2BwdS1In where
  recIn : PcRecIn
  u : ℕ
  prep : Case2PrepOut
  b1 : ℕ

structure Case2BwdDSOut (G : Graph) (dEff lam : ℕ) where
  bOutL' : List ℕ
  s2List : List ℕ
  out1 : PcRecOut G dEff lam

structure Case2BwdS1Out (G : Graph) (dEff lam : ℕ) where
  bOutL' : List ℕ
  s2List : List ℕ
  out1 : PcRecOut G dEff lam
  midRes : MidAllocRes

def pcCase2BwdDiffSmallSpec (w K N : ℕ) : Spec Case2BwdS1In where
  pre := fun x args =>
    let r := x.recIn
    let io := iOut r.G r.A x.u (r.dEff : ℝ) (r.lam : ℝ)
    let ii := iIn r.G r.A x.u (r.dEff : ℝ) (r.lam : ℝ)
    let Bout := outBall r.G r.A x.u (r.dEff : ℝ) io
    let BoutPrev := outBall r.G r.A x.u (r.dEff : ℝ) (io - 1)
    let Bin := inBall r.G r.A x.u (r.dEff : ℝ) ii
    let BinPrev := inBall r.G r.A x.u (r.dEff : ℝ) (ii - 1)
    let S2 := Bout ∩ (r.A \ BinPrev)
    let bOut := r.tankPtr0 + 8
    let bOutPrev := bOut + Bout.card
    let bIn := bOutPrev + Bout.card + Bout.card
    let bInPrev := bIn + Bin.card
    let usedPrep := 12 + 6 * Bout.card + 5 * Bin.card
    ⌜args = [r.c.ctx, r.state, r.framePtr, r.tankPtr0] ∧
      PcRecPrePure w K r [r.c.ctx, r.state, r.ssBase, r.A.card, r.G.degSum r.A, r.framePtr] ∧
      r.A.card = N ∧ 2 ≤ r.A.card ∧ x.u ∈ r.A ∧
      ¬ (r.G.degSum Bout ≤ r.G.degSum Bin) ∧
      ¬ ((r.G.degSum Bin : ℝ) < (1 - eps (r.lam : ℝ)) * (r.G.degSum r.A : ℝ)) ∧
      x.prep.bOutL.Nodup ∧ x.prep.bOutL.toFinset = Bout ∧ x.prep.bOutL.length = Bout.card ∧
      x.prep.prevInL.Nodup ∧ x.prep.prevInL.toFinset = BinPrev ∧ x.prep.prevInL.length = BinPrev.card ∧
      (r.G.induce Bout).IsSPT x.u x.prep.parOutFn ∧ IsParentTree x.prep.parOutFn x.u Bout ∧
      ((r.G.induce Bin).reverse).IsSPT x.u x.prep.parInFn ∧ IsParentTree x.prep.parInFn x.u Bin ∧
      (∀ chs1, pcRecCharge K r.G r.dEff r.lam chs1 S2 ≤ x.b1)⌝ *
      pcReadOnly r.c r.G r.Grev r.dEff r.lam *
      pcScratch r.c r.G.n *
      pcArena r.c r.nCap r.mCap r.state r.pis0 r.nexts0 r.heads0 r.tails0 r.reps0 r.edges0
        (r.tankPtr0 + usedPrep) *
      Assn.list r.framePtr (List.replicate (r.A.card * (3 * r.G.n)) 0) *
      Assn.list r.tankPtr0 [bOut, Bout.card, bOutPrev, BoutPrev.card, bIn, Bin.card, bInPrev, BinPrev.card] *
      Assn.list bOut x.prep.bOutL *
      Assn.list bInPrev x.prep.prevInL *
      Assn.list (r.tankPtr0 + usedPrep) (List.replicate (r.tankRem0 - usedPrep) 0) *
      Assn.credits (x.b1 : ℤ)
  post := fun x args ret => ⨆ (ds : Case2BwdDSOut x.recIn.G x.recIn.dEff x.recIn.lam),
    let r := x.recIn
    let io := iOut r.G r.A x.u (r.dEff : ℝ) (r.lam : ℝ)
    let ii := iIn r.G r.A x.u (r.dEff : ℝ) (r.lam : ℝ)
    let Bout := outBall r.G r.A x.u (r.dEff : ℝ) io
    let BoutPrev := outBall r.G r.A x.u (r.dEff : ℝ) (io - 1)
    let Bin := inBall r.G r.A x.u (r.dEff : ℝ) ii
    let BinPrev := inBall r.G r.A x.u (r.dEff : ℝ) (ii - 1)
    let S2 := Bout ∩ (r.A \ BinPrev)
    let bOut := r.tankPtr0 + 8
    let bOutPrev := bOut + Bout.card
    let bIn := bOutPrev + Bout.card + Bout.card
    let bInPrev := bIn + Bin.card
    let usedPrep := 12 + 6 * Bout.card + 5 * Bin.card
    let s2Rec := r.tankPtr0 + usedPrep
    let s2Buf := s2Rec + 4
    let used1 := usedPrep + 4 + Bout.card + ds.out1.tankUsed
    let r1 : PcRecIn := {
      G := r.G, Grev := r.Grev, dEff := r.dEff, lam := r.lam,
      nCap := r.nCap, mCap := r.mCap, c := r.c, state := r.state,
      ssBase := r.framePtr, framePtr := r.framePtr + 3 * r.G.n,
      A := S2, pis0 := r.pis0, nexts0 := r.nexts0, heads0 := r.heads0,
      tails0 := r.tails0, reps0 := r.reps0, buckets0 := r.buckets0,
      edges0 := r.edges0, tankPtr0 := r.tankPtr0 + usedPrep + 4 + Bout.card,
      tankRem0 := r.tankRem0 - (usedPrep + 4 + Bout.card), budget := x.b1 }
    ⌜args = [r.c.ctx, r.state, r.framePtr, r.tankPtr0] ∧
      ret = S2.card ∧
      ds.bOutL'.Nodup ∧ ds.bOutL'.toFinset = Bout ∧ ds.bOutL'.length = Bout.card ∧
      ds.s2List.Nodup ∧ ds.s2List.toFinset = S2 ∧ ds.s2List.length = S2.card ∧
      PcRecPostPure K r1 [r.c.ctx, r.state, r.framePtr, S2.card, r.G.degSum S2, r.framePtr + 3 * r.G.n] 0 ds.out1 ∧
      used1 + 4 + 3 * Bout.card + 3 * Bin.card ≤ r.tankRem0⌝ *
      pcReadOnly r.c r.G r.Grev r.dEff r.lam *
      pcScratch r.c r.G.n *
      pcArena r.c r.nCap r.mCap r.state (r.pis0 ++ ds.out1.newPis)
        ds.out1.nexts1 ds.out1.heads1 ds.out1.tails1 ds.out1.reps1
        (r.edges0 ++ ds.out1.newEdges) (r.tankPtr0 + used1) *
      Assn.list r.framePtr (List.replicate (r.A.card * (3 * r.G.n)) 0) *
      Assn.list r.tankPtr0 [bOut, Bout.card, bOutPrev, BoutPrev.card, bIn, Bin.card, bInPrev, BinPrev.card] *
      Assn.list bOut ds.bOutL' *
      Assn.list s2Rec (List.replicate 4 0) *
      Assn.list s2Buf ds.s2List *
      Assn.list (r.tankPtr0 + used1) (List.replicate (r.tankRem0 - used1) 0) *
      Assn.credits ((x.b1 - pcRecCharge K r.G r.dEff r.lam ds.out1.chs S2 : ℕ) : ℤ) *
      Assn.gc

def pcCase2BwdStage1Spec (w K N : ℕ) : Spec Case2BwdS1In where
  pre := fun x args =>
    let r := x.recIn
    let io := iOut r.G r.A x.u (r.dEff : ℝ) (r.lam : ℝ)
    let ii := iIn r.G r.A x.u (r.dEff : ℝ) (r.lam : ℝ)
    let Bout := outBall r.G r.A x.u (r.dEff : ℝ) io
    let BoutPrev := outBall r.G r.A x.u (r.dEff : ℝ) (io - 1)
    let Bin := inBall r.G r.A x.u (r.dEff : ℝ) ii
    let BinPrev := inBall r.G r.A x.u (r.dEff : ℝ) (ii - 1)
    let S2 := Bout ∩ (r.A \ BinPrev)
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
    ⌜args = [r.c.ctx, r.state, r.framePtr, r.tankPtr0, rec4] ∧
      PcRecPrePure w K r [r.c.ctx, r.state, r.ssBase, r.A.card, r.G.degSum r.A, r.framePtr] ∧
      r.A.card = N ∧ 2 ≤ r.A.card ∧ x.u ∈ r.A ∧
      ¬ (r.G.degSum Bout ≤ r.G.degSum Bin) ∧
      ¬ ((r.G.degSum Bin : ℝ) < (1 - eps (r.lam : ℝ)) * (r.G.degSum r.A : ℝ)) ∧
      x.prep.bOutL.Nodup ∧ x.prep.bOutL.toFinset = Bout ∧ x.prep.bOutL.length = Bout.card ∧
      x.prep.prevInL.Nodup ∧ x.prep.prevInL.toFinset = BinPrev ∧ x.prep.prevInL.length = BinPrev.card ∧
      x.prep.mList.Nodup ∧ x.prep.mList.toFinset = M ∧ x.prep.mList.length = M.card ∧
      x.prep.midList.Nodup ∧ x.prep.midList.toFinset = Vmid ∧ x.prep.midList.length = Vmid.card ∧
      (r.G.induce Bout).IsSPT x.u x.prep.parOutFn ∧ IsParentTree x.prep.parOutFn x.u Bout ∧
      ((r.G.induce Bin).reverse).IsSPT x.u x.prep.parInFn ∧ IsParentTree x.prep.parInFn x.u Bin ∧
      (∀ chs1, pcRecCharge K r.G r.dEff r.lam chs1 S2 ≤ x.b1)⌝ *
      pcReadOnly r.c r.G r.Grev r.dEff r.lam *
      pcScratch r.c r.G.n *
      pcArena r.c r.nCap r.mCap r.state r.pis0 r.nexts0 r.heads0 r.tails0 r.reps0 r.edges0
        (r.tankPtr0 + usedPrep) *
      Assn.list r.framePtr (List.replicate (r.A.card * (3 * r.G.n)) 0) *
      Assn.list r.tankPtr0 [bOut, Bout.card, bOutPrev, BoutPrev.card, bIn, Bin.card, bInPrev, BinPrev.card] *
      Assn.list bOut x.prep.bOutL *
      Assn.list bInPrev x.prep.prevInL *
      Assn.list rec4 [mBuf, M.card, midBuf, Vmid.card] *
      Assn.list mBuf x.prep.mList *
      Assn.list midBuf x.prep.midList *
      Assn.list (r.tankPtr0 + usedPrep) (List.replicate (r.tankRem0 - usedPrep) 0) *
      Assn.credits (x.b1 : ℤ)
  post := fun x args ret => ⨆ (s1 : Case2BwdS1Out x.recIn.G x.recIn.dEff x.recIn.lam),
    let r := x.recIn
    let io := iOut r.G r.A x.u (r.dEff : ℝ) (r.lam : ℝ)
    let ii := iIn r.G r.A x.u (r.dEff : ℝ) (r.lam : ℝ)
    let Bout := outBall r.G r.A x.u (r.dEff : ℝ) io
    let BoutPrev := outBall r.G r.A x.u (r.dEff : ℝ) (io - 1)
    let Bin := inBall r.G r.A x.u (r.dEff : ℝ) ii
    let BinPrev := inBall r.G r.A x.u (r.dEff : ℝ) (ii - 1)
    let S2 := Bout ∩ (r.A \ BinPrev)
    let bOut := r.tankPtr0 + 8
    let bOutPrev := bOut + Bout.card
    let bIn := bOutPrev + Bout.card + Bout.card
    let bInPrev := bIn + Bin.card
    let usedRB := 8 + 3 * Bout.card + 3 * Bin.card
    let rec4 := r.tankPtr0 + usedRB
    let usedPrep := 12 + 6 * Bout.card + 5 * Bin.card
    let s2Rec := r.tankPtr0 + usedPrep
    let s2Buf := s2Rec + 4
    let used1 := usedPrep + 4 + Bout.card + s1.out1.tankUsed
    let nMidLo := (r.pis0 ++ s1.out1.newPis).length
    let nMidHi := (r.pis0 ++ s1.out1.newPis ++ x.prep.midList).length
    let eMid := midAllEdges r.G nMidLo x.prep.midList x.prep.midList.length
    let reps2 := midRepsArr s1.out1.reps1 nMidLo x.prep.midList x.prep.mList x.prep.mList.length
    let buckets2 := midBuckets nMidLo x.prep.midList s1.out1.buckets1 x.prep.midList.length
    let r1 : PcRecIn := {
      G := r.G, Grev := r.Grev, dEff := r.dEff, lam := r.lam,
      nCap := r.nCap, mCap := r.mCap, c := r.c, state := r.state,
      ssBase := r.framePtr, framePtr := r.framePtr + 3 * r.G.n,
      A := S2, pis0 := r.pis0, nexts0 := r.nexts0, heads0 := r.heads0,
      tails0 := r.tails0, reps0 := r.reps0, buckets0 := r.buckets0,
      edges0 := r.edges0, tankPtr0 := r.tankPtr0 + usedPrep + 4 + Bout.card,
      tankRem0 := r.tankRem0 - (usedPrep + 4 + Bout.card), budget := x.b1 }
    ⌜args = [r.c.ctx, r.state, r.framePtr, r.tankPtr0, rec4] ∧
      ret = s2Rec ∧
      s1.bOutL'.Nodup ∧ s1.bOutL'.toFinset = Bout ∧ s1.bOutL'.length = Bout.card ∧
      s1.s2List.Nodup ∧ s1.s2List.toFinset = S2 ∧ s1.s2List.length = S2.card ∧
      PcRecPostPure K r1 [r.c.ctx, r.state, r.framePtr, S2.card, r.G.degSum S2, r.framePtr + 3 * r.G.n] 0 s1.out1 ∧
      s1.midRes.nexts.length = r.nCap ∧
      ValidBuckets r.G.n s1.midRes.nexts s1.midRes.heads s1.midRes.tails buckets2 ∧
      (∀ u' < r.G.n, ∀ z ∈ buckets2 u', z < nMidHi) ∧
      (∀ z < nMidLo, (∀ v ∈ x.prep.midList, z ∉ s1.out1.buckets1 v) →
        s1.midRes.nexts.getD z 0 = s1.out1.nexts1.getD z 0) ∧
      used1 + 4 + 3 * Bout.card + 3 * Bin.card ≤ r.tankRem0⌝ *
      pcReadOnly r.c r.G r.Grev r.dEff r.lam *
      pcScratch r.c r.G.n *
      pcArena r.c r.nCap r.mCap r.state (r.pis0 ++ s1.out1.newPis ++ x.prep.midList)
        s1.midRes.nexts s1.midRes.heads s1.midRes.tails reps2
        (r.edges0 ++ s1.out1.newEdges ++ eMid) (r.tankPtr0 + used1) *
      Assn.list r.framePtr (List.replicate (r.A.card * (3 * r.G.n)) 0) *
      Assn.list r.tankPtr0 [bOut, Bout.card, bOutPrev, BoutPrev.card, bIn, Bin.card, bInPrev, BinPrev.card] *
      Assn.list bOut s1.bOutL' *
      Assn.list s2Rec [s2Buf, S2.card, nMidLo, nMidHi] *
      Assn.list s2Buf s1.s2List *
      Assn.list (r.tankPtr0 + used1) (List.replicate (r.tankRem0 - used1) 0) *
      Assn.credits ((x.b1 - pcRecCharge K r.G r.dEff r.lam s1.out1.chs S2 : ℕ) : ℤ) *
      Assn.gc

private theorem pcCase2BwdDS_credit_nat
    {Kdf Ksm degO degI cardO cardI cardIP cardS2 : ℕ}
    (hcardO : cardO ≤ degO + 1) (hcardI : cardI ≤ degI + 1)
    (hcardIP : cardIP ≤ cardI) (hcardS2 : cardS2 ≤ cardO) :
    Kdf * (cardO + cardIP + 1) + Ksm * (cardS2 + 1) + 120 ≤
    (4 * Kdf + 2 * Ksm + 120) * (degO + degI + 1) := by
  set S := degO + degI + 1
  have hc1 : Kdf * (cardO + cardIP + 1) ≤ 4 * Kdf * S := by
    calc _ ≤ Kdf * (4 * S) := Nat.mul_le_mul_left _ (by omega)
      _ = 4 * Kdf * S := by ring
  have hc2 : Ksm * (cardS2 + 1) ≤ 2 * Ksm * S := by
    calc _ ≤ Ksm * (2 * S) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * Ksm * S := by ring
  have hexp : (4 * Kdf + 2 * Ksm + 120) * S = 4 * Kdf * S + 2 * Ksm * S + 120 * S := by ring
  omega

attribute [local irreducible] wadjNat offsets targets wTargetsNat outAdj scatterPrefix midVertices dijState sparseSet in
theorem pcCase2BwdDiffSmall_meets {w K N : ℕ} {p : Program}
    {f diffP smallP Kdf Ksm : ℕ}
    (hp : p.procs[f]? = some (pcCase2BwdDiffSmall diffP smallP))
    (hdf : Meets w p diffP ((setDiffSpec w).withCost fun x _ => Kdf * (x.2.1.card + x.2.2.card + 1)))
    (hsm : Meets w p smallP ((pcRunSmallChildSpec w K N).withCost fun x _ => Ksm * (x.sList.length + 1))) :
    Meets w p f ((pcCase2BwdDiffSmallSpec w K N).withCost fun x _ =>
      let r := x.recIn
      let io := iOut r.G r.A x.u (r.dEff : ℝ) (r.lam : ℝ)
      let ii := iIn r.G r.A x.u (r.dEff : ℝ) (r.lam : ℝ)
      let Bout := outBall r.G r.A x.u (r.dEff : ℝ) io
      let Bin := inBall r.G r.A x.u (r.dEff : ℝ) ii
      (4 * Kdf + 2 * Ksm + 120) * (r.G.degSum Bout + r.G.degSum Bin + 1)) := by
  sep_enter ⟨r, u, prep, b1⟩
    with hpre hcardN hcard2 huA hbwd hcase2 hbO_nd hbO_set hbO_len
      hpI_nd hpI_set hpI_len hsptO hptO hsptI hptI hb1_all
  have hctxV := hpre.2.1
  have hAsub := hpre.2.2.1
  have hnext_len := hpre.2.2.2.1
  have hrep_len := hpre.2.2.2.2.1
  have hvb0 := hpre.2.2.2.2.2.1
  have hbuck_lt0 := hpre.2.2.2.2.2.2.1
  have hbuck_nil0 := hpre.2.2.2.2.2.2.2.1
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
  set BoutBar := r.A \ BoutPrev
  set S2 := Bout ∩ (r.A \ BinPrev)
  have hBout_sub : Bout ⊆ r.A := outBall_subset_of_mem huA
  have hBin_sub : Bin ⊆ r.A := inBall_subset_of_mem huA
  have hBinPrev_sub : BinPrev ⊆ Bin := inBall_mono hd_nn (Nat.sub_le ii 1)
  have hS2_eq : S2 = Bout \ BinPrev := inter_sdiff_eq_sdiff hBout_sub
  have hS2_sub : S2 ⊆ r.A := Finset.Subset.trans Finset.inter_subset_left hBout_sub
  have hBout_c : Bout.card ≤ r.G.degSum Bout + 1 := card_outBall_le_degSum_add_one hGval
  have hBin_c : Bin.card ≤ r.G.degSum Bin + 1 := card_inBall_le_degSum_add_one hGval
  have hBinPrev_c : BinPrev.card ≤ Bin.card := Finset.card_le_card hBinPrev_sub
  have hS2_c : S2.card ≤ Bout.card := Finset.card_le_card Finset.inter_subset_left
  have hS2_lt_A : S2.card < r.A.card :=
    card_inter_sdiff_inBall_lt (i := ii - 1) (B := Bout) huA hu_lt hd_nn
  have hS2_lt : S2.card < N := hcardN ▸ hS2_lt_A
  obtain ⟨chRoot, hpiv, hpO_ch, hpI_ch⟩ :
      ∃ ch : PathCoverChoices r.G (r.dEff : ℝ) (r.lam : ℝ),
        ch.pivot r.A = u ∧ ch.parOut r.A = prep.parOutFn ∧ ch.parIn r.A = prep.parInFn :=
    ⟨mkRootChoiceSpt hGnn (r.dEff : ℝ) (r.lam : ℝ) r.A u huA prep.parOutFn prep.parInFn hsptO hsptI,
     mkRootChoiceSpt_eqs hGnn (r.dEff : ℝ) (r.lam : ℝ) r.A u huA prep.parOutFn prep.parInFn hsptO hsptI⟩
  let chsDummy : List ℕ → PathCoverChoices r.G (r.dEff : ℝ) (r.lam : ℝ) := fun _ => chRoot
  have hBout_eq : outBall r.G r.A u (r.dEff : ℝ) (iOut r.G r.A u (r.dEff : ℝ) (r.lam : ℝ)) = Bout := rfl
  have hBin_eq : inBall r.G r.A u (r.dEff : ℝ) (iIn r.G r.A u (r.dEff : ℝ) (r.lam : ℝ)) = Bin := rfl
  have hBinPrev_eq : inBall r.G r.A u (r.dEff : ℝ) (iIn r.G r.A u (r.dEff : ℝ) (r.lam : ℝ) - 1) = BinPrev := rfl
  have hBoutBar_eq : r.A \ outBall r.G r.A u (r.dEff : ℝ) (iOut r.G r.A u (r.dEff : ℝ) (r.lam : ℝ) - 1) = BoutBar := rfl
  have hS2_eq' : Bout ∩ (r.A \ BinPrev) = S2 := rfl
  have hbound1 : ∀ chs1,
      r.pis0.length + (pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) chs1 [] S2).graph.n ≤ r.nCap ∧
      r.edges0.length + (pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) chs1 [] S2).graph.m ≤ r.mCap ∧
      20 + 10 * Bout.card + 8 * Bin.card + pcTankCharge r.G r.dEff r.lam chs1 S2 ≤ r.tankRem0 := by
    intro chs1
    have hcomb := case2Bwd_combine_eqs (K := K) hd_nn hAsub hcard2 chRoot hpiv hpO_ch hpI_ch
      chsDummy chs1 hbwd hcase2
    simp only [hBout_eq, hBin_eq, hBinPrev_eq, hBoutBar_eq, hS2_eq'] at hcomb
    have hb := hboundAll (combineChoices chRoot chsDummy chs1)
    have hN : (pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) chs1 [] S2).graph.n ≤
        (pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) (combineChoices chRoot chsDummy chs1) [] r.A).graph.n := by
      rw [hcomb.1]; simp [layeredProj, layeredN]; omega
    have hM : (pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) chs1 [] S2).graph.m ≤
        (pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) (combineChoices chRoot chsDummy chs1) [] r.A).graph.m := by
      rw [hcomb.1]; simp [layeredProj, Graph.m, layeredIntraEdges, List.range_succ]; omega
    have hT := hb.2.2.1; rw [hcomb.2.2.2.2.1] at hT
    exact ⟨by omega, by omega, by omega⟩
  set usedPrep := 12 + 6 * Bout.card + 5 * Bin.card
  set s2Rec := r.tankPtr0 + usedPrep
  set s2BufPtr := s2Rec + 4
  have hrem_s2 : 4 + Bout.card ≤ r.tankRem0 - usedPrep := by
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
      r.edges0 s2Rec =
    Assn.list r.c.piArr (r.pis0 ++ List.replicate (r.nCap - r.pis0.length) 0) *
    Assn.list r.c.nextArr r.nexts0 * Assn.list r.c.headArr r.heads0 *
    Assn.list r.c.tailArr r.tails0 * Assn.list r.c.repArr r.reps0 *
    Assn.list r.c.edgeU (r.edges0.map (·.1) ++ List.replicate (r.mCap - r.edges0.length) 0) *
    Assn.list r.c.edgeV (r.edges0.map (·.2.1) ++ List.replicate (r.mCap - r.edges0.length) 0) *
    Assn.list r.c.edgeW (r.edges0.map (·.2.2) ++ List.replicate (r.mCap - r.edges0.length) 0) *
    Assn.list r.state [r.pis0.length, r.edges0.length, s2Rec] from rfl)
  sep_apply list_replicate_zero_carve s2Rec (4 + Bout.card) (r.tankRem0 - usedPrep) hrem_s2
  sep_apply list_replicate_split s2Rec 4 Bout.card
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  have hbOut_v : bOut = r.tankPtr0 + 8 := by simpa using hbOut
  have hnOut_v : nOut = Bout.card := by simpa using hnOut
  have hbInPrev_v : bInPrev = r.tankPtr0 + 8 + Bout.card + Bout.card + Bout.card + Bin.card := by simpa using hbInPrev
  have hlenInPrev_v : lenInPrev = BinPrev.card := by simpa using hlenInPrev
  have htmpMark_v : tmpMark = r.c.tmpMark := by simpa [PcCtx.toList] using htmpMark
  have hs2Rec_v : s2Rec_1 = s2Rec := by simpa using hs2Rec_1
  subst hbOut_v; subst hnOut_v; subst hbInPrev_v; subst hlenInPrev_v; subst htmpMark_v; subst hs2Rec_v
  have hs2Rec_fit : s2Rec + 4 < 2 ^ w := by dsimp only [s2Rec, usedPrep]; omega
  have hs2Buf_fit : s2BufPtr + Bout.card < 2 ^ w := by dsimp only [s2BufPtr, s2Rec, usedPrep]; omega
  sep_step
  sep_step
  -- Call 1: `setDiff` on `(Bout, BinPrev)` → `S2 = Bout \ BinPrev`
  sep_apply list_le_vset (a := r.tankPtr0 + 8) (⟨hbO_nd, hbO_set⟩ : IsVertList Bout prep.bOutL)
  sep_apply list_le_vset (a := r.tankPtr0 + 8 + Bout.card + Bout.card + Bout.card + Bin.card)
    (⟨hpI_nd, hpI_set⟩ : IsVertList BinPrev prep.prevInL)
  have hBout_n : Bout ⊆ Finset.range r.G.n := Finset.Subset.trans hBout_sub hAsub
  have hBinPrev_n : BinPrev ⊆ Finset.range r.G.n :=
    Finset.Subset.trans (Finset.Subset.trans hBinPrev_sub hBin_sub) hAsub
  sep_step from (r.G.n, Bout, BinPrev)
  have hs2Len_v : s2Len = S2.card := by rw [hs2Len, hS2_eq]
  subst hs2Len_v
  sep_apply (show vset (r.tankPtr0 + 8) Bout =
    ⨆ l : List ℕ, ⌜IsVertList Bout l⌝ * Assn.list (r.tankPtr0 + 8) l from rfl)
  rename List ℕ => bOutL'
  have hbOut'_iv : IsVertList Bout bOutL' := by assumption
  sep_apply (show vset s2BufPtr (Bout \ BinPrev) =
    ⨆ l : List ℕ, ⌜IsVertList S2 l⌝ * Assn.list s2BufPtr l by rw [hS2_eq]; rfl)
  rename List ℕ => s2List
  have hs2_iv : IsVertList S2 s2List := by assumption
  -- Repack `pcReadOnly`, `pcScratch`, `pcArena` for `smallP`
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
  sep_apply (show Assn.list r.state ([r.pis0.length, r.edges0.length, s2Rec].set 2 (s2BufPtr + Bout.card)) =
    Assn.list r.state [r.pis0.length, r.edges0.length, r.tankPtr0 + usedPrep + 4 + Bout.card] by
      simp only [List.set, s2BufPtr, s2Rec, Nat.add_assoc])
  sep_apply (show Assn.list (s2Rec + (4 + Bout.card)) (List.replicate (r.tankRem0 - usedPrep - (4 + Bout.card)) 0) =
    Assn.list (r.tankPtr0 + usedPrep + 4 + Bout.card) (List.replicate (r.tankRem0 - (usedPrep + 4 + Bout.card)) 0) by
      rw [show s2Rec + (4 + Bout.card) = r.tankPtr0 + usedPrep + 4 + Bout.card by dsimp only [s2Rec]; omega,
        show r.tankRem0 - usedPrep - (4 + Bout.card) = r.tankRem0 - (usedPrep + 4 + Bout.card) by omega])
  sep_apply (show Assn.list r.c.piArr (r.pis0 ++ List.replicate (r.nCap - r.pis0.length) 0) *
    Assn.list r.c.nextArr r.nexts0 * Assn.list r.c.headArr r.heads0 *
    Assn.list r.c.tailArr r.tails0 * Assn.list r.c.repArr r.reps0 *
    Assn.list r.c.edgeU (r.edges0.map (·.1) ++ List.replicate (r.mCap - r.edges0.length) 0) *
    Assn.list r.c.edgeV (r.edges0.map (·.2.1) ++ List.replicate (r.mCap - r.edges0.length) 0) *
    Assn.list r.c.edgeW (r.edges0.map (·.2.2) ++ List.replicate (r.mCap - r.edges0.length) 0) *
    Assn.list r.state [r.pis0.length, r.edges0.length, r.tankPtr0 + usedPrep + 4 + Bout.card] =
    pcArena r.c r.nCap r.mCap r.state r.pis0 r.nexts0 r.heads0 r.tails0 r.reps0 r.edges0
      (r.tankPtr0 + usedPrep + 4 + Bout.card) from rfl)
  -- Split frame for `smallP` on `S2` (`S2.card + 1 ≤ r.A.card`)
  have hfp_split : r.A.card * (3 * r.G.n) =
      (S2.card + 1) * (3 * r.G.n) + (r.A.card - (S2.card + 1)) * (3 * r.G.n) := by
    calc r.A.card * (3 * r.G.n) = ((S2.card + 1) + (r.A.card - (S2.card + 1))) * (3 * r.G.n) := by
            rw [Nat.add_sub_of_le (by omega)]
      _ = (S2.card + 1) * (3 * r.G.n) + (r.A.card - (S2.card + 1)) * (3 * r.G.n) := Nat.add_mul ..
  sep_apply (congrArg (fun k => Assn.list r.framePtr (List.replicate k 0)) hfp_split)
  sep_apply list_replicate_split r.framePtr ((S2.card + 1) * (3 * r.G.n))
    ((r.A.card - (S2.card + 1)) * (3 * r.G.n))
  -- Call 2: `pcRunSmallChild` on `S2`
  let r1 : PcRecIn := {
    G := r.G, Grev := r.Grev, dEff := r.dEff, lam := r.lam,
    nCap := r.nCap, mCap := r.mCap, c := r.c, state := r.state,
    ssBase := r.framePtr, framePtr := r.framePtr + 3 * r.G.n,
    A := S2, pis0 := r.pis0, nexts0 := r.nexts0, heads0 := r.heads0,
    tails0 := r.tails0, reps0 := r.reps0, buckets0 := r.buckets0,
    edges0 := r.edges0, tankPtr0 := r.tankPtr0 + usedPrep + 4 + Bout.card,
    tankRem0 := r.tankRem0 - (usedPrep + 4 + Bout.card), budget := b1 }
  have hr1_pre : PcRecPrePure w K r1 [r.c.ctx, r.state, r.framePtr, S2.card, r.G.degSum S2, r.framePtr + 3 * r.G.n] := by
    refine ⟨rfl, hctxV, Finset.Subset.trans hS2_sub hAsub, hnext_len, hrep_len,
      hvb0, hbuck_lt0, fun v hv => hbuck_nil0 v (hS2_sub hv), ?_, ?_, ?_, ?_⟩
    · dsimp only [r1]
      have : 1 * (3 * r.G.n) ≤ r.A.card * (3 * r.G.n) := Nat.mul_le_mul_right _ (by omega)
      omega
    · dsimp only [r1]
      have : (S2.card + 1) * (3 * r.G.n) ≤ r.A.card * (3 * r.G.n) := Nat.mul_le_mul_right _ (by omega)
      have hmul : (S2.card + 1) * (3 * r.G.n) = 3 * r.G.n + S2.card * (3 * r.G.n) := by ring
      omega
    · dsimp only [r1, usedPrep]; omega
    · intro chs1
      obtain ⟨h1, h2, h3⟩ := hbound1 chs1
      dsimp only [r1, usedPrep]
      exact ⟨by omega, by omega, by omega, hb1_all chs1⟩
  let smIn : SmallChildIn := ⟨r1, r.framePtr, s2List⟩
  have hsm_nd : smIn.sList.Nodup := hs2_iv.1
  have hsm_set : smIn.sList.toFinset = smIn.recIn.A := hs2_iv.2
  have hsm_len : S2.card = smIn.sList.length := hs2_iv.length_eq.symm
  sep_step from smIn
  rename PcRecOut _ _ _ => out1
  have hout1_post : PcRecPostPure K r1 [r.c.ctx, r.state, r.framePtr, S2.card, r.G.degSum S2, r.framePtr + 3 * r.G.n] 0 out1 := by assumption
  -- Reassemble frame
  sep_apply (list_replicate_split r.framePtr ((S2.card + 1) * (3 * r.G.n))
    ((r.A.card - (S2.card + 1)) * (3 * r.G.n))).symm
  sep_apply (congrArg (fun k => Assn.list r.framePtr (List.replicate k 0)) hfp_split.symm)
  set used1 := usedPrep + 4 + Bout.card + out1.tankUsed
  have hused1_fit : used1 + 4 + 3 * Bout.card + 3 * Bin.card ≤ r.tankRem0 := by
    have ht1 : out1.tankUsed ≤ pcTankCharge r.G r.dEff r.lam out1.chs S2 := hout1_post.2.2.2.2.2.2.2
    have hb1 := (hbound1 out1.chs).2.2
    dsimp only [used1, usedPrep]; omega
  sep_apply (show Assn.list (r.tankPtr0 + usedPrep + 4 + Bout.card + out1.tankUsed)
      (List.replicate (r.tankRem0 - (usedPrep + 4 + Bout.card) - out1.tankUsed) 0) =
    Assn.list (r.tankPtr0 + used1) (List.replicate (r.tankRem0 - used1) 0) by
      rw [show r.tankPtr0 + usedPrep + 4 + Bout.card + out1.tankUsed = r.tankPtr0 + used1 by dsimp only [used1]; omega,
        show r.tankRem0 - (usedPrep + 4 + Bout.card) - out1.tankUsed = r.tankRem0 - used1 by dsimp only [used1]; omega])
  sep_apply (show pcArena r.c r.nCap r.mCap r.state (r.pis0 ++ out1.newPis) out1.nexts1
      out1.heads1 out1.tails1 out1.reps1 (r.edges0 ++ out1.newEdges)
      (r.tankPtr0 + usedPrep + 4 + Bout.card + out1.tankUsed) =
    pcArena r.c r.nCap r.mCap r.state (r.pis0 ++ out1.newPis) out1.nexts1
      out1.heads1 out1.tails1 out1.reps1 (r.edges0 ++ out1.newEdges) (r.tankPtr0 + used1) by
      rw [show r.tankPtr0 + usedPrep + 4 + Bout.card + out1.tankUsed = r.tankPtr0 + used1 by dsimp only [used1]; omega])
  let dsOut : Case2BwdDSOut r.G r.dEff r.lam := ⟨bOutL', s2List, out1⟩
  have hds_f1 : dsOut.bOutL'.Nodup := hbOut'_iv.1
  have hds_f2 : dsOut.bOutL'.toFinset = Bout := hbOut'_iv.2
  have hds_f3 : dsOut.bOutL'.length = Bout.card := hbOut'_iv.length_eq
  have hds_f4 : dsOut.s2List.Nodup := hs2_iv.1
  have hds_f5 : dsOut.s2List.toFinset = S2 := hs2_iv.2
  have hds_f6 : dsOut.s2List.length = S2.card := hs2_iv.length_eq
  have hds_f7 : PcRecPostPure K r1 [r.c.ctx, r.state, r.framePtr, S2.card, r.G.degSum S2, r.framePtr + 3 * r.G.n] 0 dsOut.out1 := hout1_post
  have hds_f8 : usedPrep + 4 + Bout.card + dsOut.out1.tankUsed + 4 + 3 * Bout.card + 3 * Bin.card ≤ r.tankRem0 := hused1_fit
  refine SE.ret (EvalsTo.reg _) rfl rfl ?_
  refine le_trans ?_ (Assn.mul_le_mul_of_le (Assn.le_iSup_of dsOut le_rfl) le_rfl)
  dsimp only [argRegs, List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.getD_some, Expr.size, dsOut, s2BufPtr, s2Rec, usedPrep, used1]
  sep_entail
  · have hchg1 : pcRecCharge K r.G r.dEff r.lam out1.chs S2 ≤ b1 := hb1_all out1.chs
    have htot := pcCase2BwdDS_credit_nat (Kdf := Kdf) (Ksm := Ksm) hBout_c hBin_c hBinPrev_c hS2_c
    dsimp only [smIn, r1]
    rw [hs2_iv.length_eq]
    dsimp only [Bout, Bin, S2, BinPrev, io, ii] at htot hchg1 ⊢
    omega

private theorem pcCase2BwdStage1_credit_nat
    {Kds Kbm degO degI cardO cardI cardVmid cardM degMid : ℕ}
    (hcardO : cardO ≤ degO + 1) (hcardI : cardI ≤ degI + 1)
    (hcardVmid : cardVmid ≤ cardO + cardI) (hcardM : cardM ≤ cardO)
    (hdegMid : degMid ≤ degO + degI) :
    Kds * (degO + degI + 1) + (Kbm * (cardVmid + degMid + cardM + 1) + 150) + 100 ≤
    (Kds + 4 * Kbm + 250) * (degO + degI + 1) := by
  set S := degO + degI + 1
  have hc3 : Kbm * (cardVmid + degMid + cardM + 1) ≤ 4 * Kbm * S := by
    calc _ ≤ Kbm * (4 * S) := Nat.mul_le_mul_left _ (by omega)
      _ = 4 * Kbm * S := by ring
  have hexp : (Kds + 4 * Kbm + 250) * S = Kds * S + 4 * Kbm * S + 250 * S := by ring
  omega

attribute [local irreducible] wadjNat offsets targets wTargetsNat outAdj scatterPrefix midVertices dijState sparseSet pcReadOnly pcScratch in
theorem pcCase2BwdStage1_meets {w K N : ℕ} {p : Program}
    {f diffSmallP buildMidWrapP Kds Kbm : ℕ}
    (hp : p.procs[f]? = some (pcCase2BwdStage1 diffSmallP buildMidWrapP))
    (hds : Meets w p diffSmallP ((pcCase2BwdDiffSmallSpec w K N).withCost fun x _ =>
      let r := x.recIn
      let io := iOut r.G r.A x.u (r.dEff : ℝ) (r.lam : ℝ)
      let ii := iIn r.G r.A x.u (r.dEff : ℝ) (r.lam : ℝ)
      let Bout := outBall r.G r.A x.u (r.dEff : ℝ) io
      let Bin := inBall r.G r.A x.u (r.dEff : ℝ) ii
      Kds * (r.G.degSum Bout + r.G.degSum Bin + 1)))
    (hbm : Meets w p buildMidWrapP ((pcCase2BuildMidWrapSpec w).withCost fun x _ =>
      Kbm * (x.midList.length + midDegPrefix x.G x.midList x.midList.length + x.mList.length + 1) + 150)) :
    Meets w p f ((pcCase2BwdStage1Spec w K N).withCost fun x _ =>
      let r := x.recIn
      let io := iOut r.G r.A x.u (r.dEff : ℝ) (r.lam : ℝ)
      let ii := iIn r.G r.A x.u (r.dEff : ℝ) (r.lam : ℝ)
      let Bout := outBall r.G r.A x.u (r.dEff : ℝ) io
      let Bin := inBall r.G r.A x.u (r.dEff : ℝ) ii
      (Kds + 4 * Kbm + 250) * (r.G.degSum Bout + r.G.degSum Bin + 1)) := by
  sep_enter ⟨r, u, prep, b1⟩
    with hpre hcardN hcard2 huA hbwd hcase2 hbO_nd hbO_set hbO_len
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
  set BoutBar := r.A \ BoutPrev
  set S2 := Bout ∩ (r.A \ BinPrev)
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
  have hBin_eq : inBall r.G r.A u (r.dEff : ℝ) (iIn r.G r.A u (r.dEff : ℝ) (r.lam : ℝ)) = Bin := rfl
  have hBinPrev_eq : inBall r.G r.A u (r.dEff : ℝ) (iIn r.G r.A u (r.dEff : ℝ) (r.lam : ℝ) - 1) = BinPrev := rfl
  have hBoutBar_eq : r.A \ outBall r.G r.A u (r.dEff : ℝ) (iOut r.G r.A u (r.dEff : ℝ) (r.lam : ℝ) - 1) = BoutBar := rfl
  have hS2_eq' : Bout ∩ (r.A \ BinPrev) = S2 := rfl
  set Pmid := compactInduce r.G Vmid M
  set usedPrep := 12 + 6 * Bout.card + 5 * Bin.card
  set usedRB := 8 + 3 * Bout.card + 3 * Bin.card
  set rec4 := r.tankPtr0 + usedRB
  set s2Rec := r.tankPtr0 + usedPrep
  set s2BufPtr := s2Rec + 4
  -- Read `s2Rec := mem[state + 2]`
  sep_apply (show pcArena r.c r.nCap r.mCap r.state r.pis0 r.nexts0 r.heads0 r.tails0 r.reps0
      r.edges0 s2Rec =
    Assn.list r.c.piArr (r.pis0 ++ List.replicate (r.nCap - r.pis0.length) 0) *
    Assn.list r.c.nextArr r.nexts0 * Assn.list r.c.headArr r.heads0 *
    Assn.list r.c.tailArr r.tails0 * Assn.list r.c.repArr r.reps0 *
    Assn.list r.c.edgeU (r.edges0.map (·.1) ++ List.replicate (r.mCap - r.edges0.length) 0) *
    Assn.list r.c.edgeV (r.edges0.map (·.2.1) ++ List.replicate (r.mCap - r.edges0.length) 0) *
    Assn.list r.c.edgeW (r.edges0.map (·.2.2) ++ List.replicate (r.mCap - r.edges0.length) 0) *
    Assn.list r.state [r.pis0.length, r.edges0.length, s2Rec] from rfl)
  sep_step
  have hs2Rec_v : s2Rec_1 = s2Rec := by simpa using hs2Rec_1
  subst hs2Rec_v
  sep_apply (show Assn.list r.c.piArr (r.pis0 ++ List.replicate (r.nCap - r.pis0.length) 0) *
    Assn.list r.c.nextArr r.nexts0 * Assn.list r.c.headArr r.heads0 *
    Assn.list r.c.tailArr r.tails0 * Assn.list r.c.repArr r.reps0 *
    Assn.list r.c.edgeU (r.edges0.map (·.1) ++ List.replicate (r.mCap - r.edges0.length) 0) *
    Assn.list r.c.edgeV (r.edges0.map (·.2.1) ++ List.replicate (r.mCap - r.edges0.length) 0) *
    Assn.list r.c.edgeW (r.edges0.map (·.2.2) ++ List.replicate (r.mCap - r.edges0.length) 0) *
    Assn.list r.state [r.pis0.length, r.edges0.length, s2Rec] =
    pcArena r.c r.nCap r.mCap r.state r.pis0 r.nexts0 r.heads0 r.tails0 r.reps0
      r.edges0 s2Rec from rfl)
  -- Call 1: `pcCase2BwdDiffSmall`
  let dsIn : Case2BwdS1In := ⟨r, u, prep, b1⟩
  sep_step from dsIn
  rename Case2BwdDSOut _ _ _ => ds
  set out1 := ds.out1
  set used1 := usedPrep + 4 + Bout.card + out1.tankUsed
  let r1 : PcRecIn := {
    G := r.G, Grev := r.Grev, dEff := r.dEff, lam := r.lam,
    nCap := r.nCap, mCap := r.mCap, c := r.c, state := r.state,
    ssBase := r.framePtr, framePtr := r.framePtr + 3 * r.G.n,
    A := S2, pis0 := r.pis0, nexts0 := r.nexts0, heads0 := r.heads0,
    tails0 := r.tails0, reps0 := r.reps0, buckets0 := r.buckets0,
    edges0 := r.edges0, tankPtr0 := r.tankPtr0 + usedPrep + 4 + Bout.card,
    tankRem0 := r.tankRem0 - (usedPrep + 4 + Bout.card), budget := b1 }
  have hds_p : ds.bOutL'.Nodup ∧ ds.bOutL'.toFinset = Bout ∧ ds.bOutL'.length = Bout.card ∧
      ds.s2List.Nodup ∧ ds.s2List.toFinset = S2 ∧ ds.s2List.length = S2.card ∧
      PcRecPostPure K r1 [r.c.ctx, r.state, r.framePtr, S2.card, r.G.degSum S2, r.framePtr + 3 * r.G.n] 0 out1 ∧
      used1 + 4 + 3 * Bout.card + 3 * Bin.card ≤ r.tankRem0 :=
    ⟨by assumption, by assumption, by assumption, by assumption, by assumption, by assumption,
      by assumption, by assumption⟩
  have hs2Len_v : s2Len = S2.card := by simpa [dsIn] using hs2Len
  subst hs2Len_v
  have hout1_post := hds_p.2.2.2.2.2.2.1
  have hused1_fit := hds_p.2.2.2.2.2.2.2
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
  have hcomb1 := case2Bwd_combine_eqs (K := K) hd_nn hAsub hcard2 chRoot hpiv hpO_ch hpI_ch
    chsDummy out1.chs hbwd hcase2
  simp only [hBout_eq, hBin_eq, hBinPrev_eq, hBoutBar_eq, hS2_eq'] at hcomb1
  have hb1_act := hboundAll (combineChoices chRoot chsDummy out1.chs)
  have hncap_mid : (r.pis0 ++ out1.newPis).length + prep.midList.length ≤ r.nCap := by
    have hN : Pmid.graph.n + (pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) out1.chs [] S2).graph.n ≤
        (pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) (combineChoices chRoot chsDummy out1.chs) [] r.A).graph.n := by
      rw [hcomb1.1]; simp [layeredProj, layeredN, midGraph, Pmid, Vmid, M]
    have h1 := hout1_slice.1; dsimp only [r1] at h1
    have h2 : prep.midList.length = Pmid.graph.n := hmidSpec.1
    rw [List.length_append, h1, h2]; omega
  have hmcap_mid : (r.edges0 ++ out1.newEdges).length +
      (midAllEdges r.G (r.pis0 ++ out1.newPis).length prep.midList prep.midList.length).length ≤ r.mCap := by
    have hM : Pmid.graph.m + (pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) out1.chs [] S2).graph.m ≤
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
  have hs2Rec_fit : s2Rec + 4 < 2 ^ w := by dsimp only [s2Rec, usedPrep]; dsimp only [used1, usedPrep] at hused1_fit; omega
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_apply (show Assn.list s2Rec
      (((((List.replicate 4 0).set 0 s2BufPtr).set 1 S2.card).set 2 (r.pis0 ++ out1.newPis).length).set 3
        (r.pis0 ++ out1.newPis ++ prep.midList).length) =
    Assn.list s2Rec [s2BufPtr, S2.card, (r.pis0 ++ out1.newPis).length,
      (r.pis0 ++ out1.newPis ++ prep.midList).length] from rfl)
  let s1Out : Case2BwdS1Out r.G r.dEff r.lam := ⟨ds.bOutL', ds.s2List, out1, midRes⟩
  have hs1_f1 : s1Out.bOutL'.Nodup := hds_p.1
  have hs1_f2 : s1Out.bOutL'.toFinset = Bout := hds_p.2.1
  have hs1_f3 : s1Out.bOutL'.length = Bout.card := hds_p.2.2.1
  have hs1_f4 : s1Out.s2List.Nodup := hds_p.2.2.2.1
  have hs1_f5 : s1Out.s2List.toFinset = S2 := hds_p.2.2.2.2.1
  have hs1_f6 : s1Out.s2List.length = S2.card := hds_p.2.2.2.2.2.1
  have hs1_f7 : PcRecPostPure K r1
      [r.c.ctx, r.state, r.framePtr, S2.card, r.G.degSum S2, r.framePtr + 3 * r.G.n] 0 s1Out.out1 := hout1_post
  have hs1_f8 : s1Out.midRes.nexts.length = r.nCap := hmid_f1
  have hs1_f9 : ValidBuckets r.G.n s1Out.midRes.nexts s1Out.midRes.heads s1Out.midRes.tails
      (midBuckets (r.pis0 ++ s1Out.out1.newPis).length prep.midList s1Out.out1.buckets1 prep.midList.length) := hmid_f2
  have hs1_f10 : ∀ u' < r.G.n,
      ∀ z ∈ midBuckets (r.pis0 ++ s1Out.out1.newPis).length prep.midList s1Out.out1.buckets1 prep.midList.length u',
        z < (r.pis0 ++ s1Out.out1.newPis ++ prep.midList).length := hmid_f3
  have hs1_f11 : ∀ z < (r.pis0 ++ s1Out.out1.newPis).length,
      (∀ v ∈ prep.midList, z ∉ s1Out.out1.buckets1 v) →
        s1Out.midRes.nexts.getD z 0 = s1Out.out1.nexts1.getD z 0 := hmid_f4
  have hs1_f12 : usedPrep + 4 + Bout.card + s1Out.out1.tankUsed + 4 + 3 * Bout.card + 3 * Bin.card ≤ r.tankRem0 := hused1_fit
  refine SE.ret (EvalsTo.reg _) rfl rfl ?_
  refine le_trans ?_ (Assn.mul_le_mul_of_le (Assn.le_iSup_of s1Out le_rfl) le_rfl)
  dsimp only [argRegs, List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.getD_some, Expr.size, s1Out, dsIn, bmIn, s2BufPtr, s2Rec, rec4, usedRB, usedPrep, used1, out1]
  sep_entail
  · have hdegMid : midDegPrefix r.G prep.midList prep.midList.length ≤ r.G.degSum Bout + r.G.degSum Bin := by
      calc midDegPrefix r.G prep.midList prep.midList.length
          ≤ r.G.degSum (Bout ∪ Bin) := midDegPrefix_le_degSum hmid_nd (hmid_set ▸ hVmid_sub)
        _ ≤ r.G.degSum Bout + r.G.degSum Bin := by
            have h := Finset.sum_union_inter (s₁ := Bout) (s₂ := Bin) (f := r.G.deg)
            unfold Graph.degSum; omega
    have htot := pcCase2BwdStage1_credit_nat (Kds := Kds) (Kbm := Kbm)
      hBout_c hBin_c hVmid_c hM_c hdegMid
    have hm_eq : prep.midList.length + midDegPrefix r.G prep.midList prep.midList.length + prep.mList.length + 1 =
        Vmid.card + midDegPrefix r.G prep.midList prep.midList.length + M.card + 1 := by
      rw [hmid_len, hm_len]
    rw [hm_eq]
    dsimp only [Bout, Bin, io, ii] at htot ⊢
    omega

/-! ## Stage 2: `pcCase2BwdInterInner` + `pcCase2BwdUnionDetach` + `pcCase2BwdStage2` -/

/-- Emit inner inter-layer edges from `Hmid` (`[nMidLo, nMidHi)`) to `HinTilde` with
`allow = Bout, forbid = Bin` via `pcAddInterMarked2`. -/
wram_def pcCase2BwdInterInner (interMark2P : ℕ) (ctx, state, rec8, s2Rec) {
  bOut := mem[rec8 + 0]
  nOut := mem[rec8 + 1]
  bIn := mem[rec8 + 4]
  nIn := mem[rec8 + 5]
  nMidLo := mem[s2Rec + 2]
  nMidHi := mem[s2Rec + 3]
  oG := mem[ctx + 0]
  bG := mem[ctx + 1]
  wtG := mem[ctx + 2]
  tmpMark := mem[ctx + 15]
  tmpMark2 := mem[ctx + 16]
  piArr := mem[ctx + 19]
  repArr := mem[ctx + 23]
  edgeU := mem[ctx + 24]
  edgeV := mem[ctx + 25]
  edgeW := mem[ctx + 26]
  x := interMark2P(oG, bG, wtG, piArr, repArr, edgeU, edgeV, edgeW, state, tmpMark, tmpMark2,
    bOut, nOut, bIn, nIn, nMidLo, nMidHi)
  return 0
}

structure BwdInterInnerIn where
  G : Graph
  Grev : Graph
  dEff : ℕ
  lam : ℕ
  nCap : ℕ
  mCap : ℕ
  c : PcCtx
  state : ℕ
  rec8 : ℕ
  s2Rec : ℕ
  pis : List ℕ
  nexts : List ℕ
  heads : List ℕ
  tails : List ℕ
  reps : List ℕ
  edges : List (ℕ × ℕ × ℕ)
  tankPtr : ℕ
  bOut : ℕ
  bOutPrev : ℕ
  lenOutPrev : ℕ
  bIn : ℕ
  bInPrev : ℕ
  lenInPrev : ℕ
  s2Buf : ℕ
  s2Len : ℕ
  nMidLo : ℕ
  nMidHi : ℕ
  bOutL : List ℕ
  bInL : List ℕ

def pcCase2BwdInterInnerSpec (w : ℕ) : Spec BwdInterInnerIn where
  pre := fun x args =>
    let eInner := interRangeEdges x.G x.pis x.reps x.bOutL.toFinset x.bInL.toFinset x.nMidLo (x.nMidHi - x.nMidLo)
    ⌜args = [x.c.ctx, x.state, x.rec8, x.s2Rec] ∧
      PcCtxValid w x.G x.Grev x.dEff x.lam x.nCap x.mCap x.c ∧
      x.pis.length ≤ x.nCap ∧ x.reps.length = x.G.n ∧
      (∀ v ∈ x.bOutL, v < x.G.n) ∧ (∀ v ∈ x.bInL, v < x.G.n) ∧
      x.nMidLo ≤ x.nMidHi ∧ x.nMidHi ≤ x.pis.length ∧
      (∀ u', x.nMidLo ≤ u' → u' < x.nMidHi → x.pis.getD u' 0 < x.G.n) ∧
      x.edges.length + eInner.length ≤ x.mCap⌝ *
      pcReadOnly x.c x.G x.Grev x.dEff x.lam *
      pcScratch x.c x.G.n *
      pcArena x.c x.nCap x.mCap x.state x.pis x.nexts x.heads x.tails x.reps x.edges x.tankPtr *
      Assn.list x.rec8 [x.bOut, x.bOutL.length, x.bOutPrev, x.lenOutPrev, x.bIn, x.bInL.length, x.bInPrev, x.lenInPrev] *
      Assn.list x.s2Rec [x.s2Buf, x.s2Len, x.nMidLo, x.nMidHi] *
      Assn.list x.bOut x.bOutL *
      Assn.list x.bIn x.bInL
  post := fun x args ret =>
    let eInner := interRangeEdges x.G x.pis x.reps x.bOutL.toFinset x.bInL.toFinset x.nMidLo (x.nMidHi - x.nMidLo)
    ⌜args = [x.c.ctx, x.state, x.rec8, x.s2Rec] ∧ ret = 0⌝ *
      pcReadOnly x.c x.G x.Grev x.dEff x.lam *
      pcScratch x.c x.G.n *
      pcArena x.c x.nCap x.mCap x.state x.pis x.nexts x.heads x.tails x.reps (x.edges ++ eInner) x.tankPtr *
      Assn.list x.rec8 [x.bOut, x.bOutL.length, x.bOutPrev, x.lenOutPrev, x.bIn, x.bInL.length, x.bInPrev, x.lenInPrev] *
      Assn.list x.s2Rec [x.s2Buf, x.s2Len, x.nMidLo, x.nMidHi] *
      Assn.list x.bOut x.bOutL *
      Assn.list x.bIn x.bInL

attribute [local irreducible] wadjNat offsets targets wTargetsNat outAdj in
theorem pcCase2BwdInterInner_meets {w : ℕ} {p : Program} {f interMark2P Kmrk2 : ℕ}
    (hp : p.procs[f]? = some (pcCase2BwdInterInner interMark2P))
    (hm2 : Meets w p interMark2P ((pcAddInterMarked2Spec w).withCost fun x _ =>
      let G := x.1
      let pis := x.2.2.2.1
      let allows := x.2.2.2.2.2.1
      let forbs := x.2.2.2.2.2.2.1
      let nLo := x.2.2.2.2.2.2.2.2.2.1
      let nHi := x.2.2.2.2.2.2.2.2.2.2
      Kmrk2 * (allows.length + forbs.length + (nHi - nLo) + rangeOutDegSum G pis nLo (nHi - nLo) + 1) + 60)) :
    Meets w p f ((pcCase2BwdInterInnerSpec w).withCost fun x _ =>
      Kmrk2 * (x.bOutL.length + x.bInL.length + (x.nMidHi - x.nMidLo) +
        rangeOutDegSum x.G x.pis x.nMidLo (x.nMidHi - x.nMidLo) + 1) + 180) := by
  sep_enter x with hctxV hncap_le hrl hbO_lt hbI_lt hlo_le hhi_le hpis_lt hmcap_le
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
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  have hbOut_v : bOut = x.bOut := by simpa using hbOut
  have hnOut_v : nOut = x.bOutL.length := by simpa using hnOut
  have hbIn_v : bIn = x.bIn := by simpa using hbIn
  have hnIn_v : nIn = x.bInL.length := by simpa using hnIn
  have hnMidLo_v : nMidLo = x.nMidLo := by simpa using hnMidLo
  have hnMidHi_v : nMidHi = x.nMidHi := by simpa using hnMidHi
  have hoG_v : oG = x.c.oG := by simpa [PcCtx.toList] using hoG
  have hbG_v : bG = x.c.bG := by simpa [PcCtx.toList] using hbG
  have hwtG_v : wtG = x.c.wtG := by simpa [PcCtx.toList] using hwtG
  have htmpMark_v : tmpMark = x.c.tmpMark := by simpa [PcCtx.toList] using htmpMark
  have htmpMark2_v : tmpMark2 = x.c.tmpMark2 := by simpa [PcCtx.toList] using htmpMark2
  have hpiArr_v : piArr = x.c.piArr := by simpa [PcCtx.toList] using hpiArr
  have hrepArr_v : repArr = x.c.repArr := by simpa [PcCtx.toList] using hrepArr
  have hedgeU_v : edgeU = x.c.edgeU := by simpa [PcCtx.toList] using hedgeU
  have hedgeV_v : edgeV = x.c.edgeV := by simpa [PcCtx.toList] using hedgeV
  have hedgeW_v : edgeW = x.c.edgeW := by simpa [PcCtx.toList] using hedgeW
  subst hbOut_v; subst hnOut_v; subst hbIn_v; subst hnIn_v; subst hnMidLo_v; subst hnMidHi_v
  subst hoG_v; subst hbG_v; subst hwtG_v; subst htmpMark_v; subst htmpMark2_v
  subst hpiArr_v; subst hrepArr_v; subst hedgeU_v; subst hedgeV_v; subst hedgeW_v
  sep_step from (x.G, x.nCap, x.mCap, x.pis, x.reps, x.bOutL, x.bInL, x.edges, x.tankPtr, x.nMidLo, x.nMidHi)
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
  set eInner := interRangeEdges x.G x.pis x.reps x.bOutL.toFinset x.bInL.toFinset x.nMidLo (x.nMidHi - x.nMidLo)
  sep_apply (show Assn.list x.c.piArr (x.pis ++ List.replicate (x.nCap - x.pis.length) 0) *
    Assn.list x.c.nextArr x.nexts * Assn.list x.c.headArr x.heads *
    Assn.list x.c.tailArr x.tails * Assn.list x.c.repArr x.reps *
    Assn.list x.c.edgeU ((x.edges ++ eInner).map (·.1) ++ List.replicate (x.mCap - (x.edges ++ eInner).length) 0) *
    Assn.list x.c.edgeV ((x.edges ++ eInner).map (·.2.1) ++ List.replicate (x.mCap - (x.edges ++ eInner).length) 0) *
    Assn.list x.c.edgeW ((x.edges ++ eInner).map (·.2.2) ++ List.replicate (x.mCap - (x.edges ++ eInner).length) 0) *
    Assn.list x.state [x.pis.length, (x.edges ++ eInner).length, x.tankPtr] =
    pcArena x.c x.nCap x.mCap x.state x.pis x.nexts x.heads x.tails x.reps (x.edges ++ eInner) x.tankPtr from rfl)
  sep_step

/-- Compute `U = Bout ∪ Bin` into `uBuf` and detach `U`'s buckets into `savedH, savedT`,
recording `[uBuf, uLen, savedH, savedT]` at `uRec` and returning `uRec`. -/
wram_def pcCase2BwdUnionDetach (unionP detachP : ℕ) (ctx, state, rec8) {
  bOut := mem[rec8 + 0]
  nOut := mem[rec8 + 1]
  bIn := mem[rec8 + 4]
  nIn := mem[rec8 + 5]
  tmpMark := mem[ctx + 15]
  headArr := mem[ctx + 21]
  tailArr := mem[ctx + 22]
  uRec := mem[state + 2]
  uBuf := uRec + 4
  savedH := uBuf + nOut + nIn
  uLen := unionP(bOut, nOut, bIn, nIn, tmpMark, uBuf)
  savedT := savedH + uLen
  mem[state + 2] := savedT + uLen
  x := detachP(headArr, tailArr, uBuf, uLen, savedH, savedT)
  mem[uRec + 0] := uBuf
  mem[uRec + 1] := uLen
  mem[uRec + 2] := savedH
  mem[uRec + 3] := savedT
  return uRec
}

structure BwdUnionDetachIn where
  G : Graph
  Grev : Graph
  dEff : ℕ
  lam : ℕ
  nCap : ℕ
  mCap : ℕ
  c : PcCtx
  state : ℕ
  rec8 : ℕ
  pis : List ℕ
  nexts : List ℕ
  heads : List ℕ
  tails : List ℕ
  reps : List ℕ
  edges : List (ℕ × ℕ × ℕ)
  tankPtr : ℕ
  tankRem : ℕ
  bOut : ℕ
  bOutPrev : ℕ
  lenOutPrev : ℕ
  bIn : ℕ
  bInPrev : ℕ
  lenInPrev : ℕ
  Bout : Finset ℕ
  Bin : Finset ℕ
  bOutL : List ℕ
  bInL : List ℕ

def pcCase2BwdUnionDetachSpec (w : ℕ) : Spec BwdUnionDetachIn where
  pre := fun x args =>
    let U := x.Bout ∪ x.Bin
    let usedUD := 4 + x.Bout.card + x.Bin.card + 2 * U.card
    ⌜args = [x.c.ctx, x.state, x.rec8] ∧
      PcCtxValid w x.G x.Grev x.dEff x.lam x.nCap x.mCap x.c ∧
      x.Bout ⊆ Finset.range x.G.n ∧ x.Bin ⊆ Finset.range x.G.n ∧
      x.bOutL.Nodup ∧ x.bOutL.toFinset = x.Bout ∧ x.bOutL.length = x.Bout.card ∧
      x.bInL.Nodup ∧ x.bInL.toFinset = x.Bin ∧ x.bInL.length = x.Bin.card ∧
      x.heads.length = x.G.n ∧ x.tails.length = x.G.n ∧
      usedUD ≤ x.tankRem ∧ x.tankPtr + x.tankRem < 2 ^ w⌝ *
      pcReadOnly x.c x.G x.Grev x.dEff x.lam *
      pcScratch x.c x.G.n *
      pcArena x.c x.nCap x.mCap x.state x.pis x.nexts x.heads x.tails x.reps x.edges x.tankPtr *
      Assn.list x.rec8 [x.bOut, x.Bout.card, x.bOutPrev, x.lenOutPrev, x.bIn, x.Bin.card, x.bInPrev, x.lenInPrev] *
      Assn.list x.bOut x.bOutL *
      Assn.list x.bIn x.bInL *
      Assn.list x.tankPtr (List.replicate x.tankRem 0)
  post := fun x args ret => ⨆ (uList : List ℕ),
    let U := x.Bout ∪ x.Bin
    let uBuf := x.tankPtr + 4
    let savedH := uBuf + x.Bout.card + x.Bin.card
    let savedT := savedH + U.card
    let usedUD := 4 + x.Bout.card + x.Bin.card + 2 * U.card
    let headsDet := (List.range x.G.n).map fun v => if v ∈ uList then 0 else x.heads.getD v 0
    let tailsDet := (List.range x.G.n).map fun v => if v ∈ uList then 0 else x.tails.getD v 0
    let sHList := uList.map fun v => x.heads.getD v 0
    let sTList := uList.map fun v => x.tails.getD v 0
    ⌜args = [x.c.ctx, x.state, x.rec8] ∧ ret = x.tankPtr ∧
      uList.Nodup ∧ uList.toFinset = U ∧ uList.length = U.card⌝ *
      pcReadOnly x.c x.G x.Grev x.dEff x.lam *
      pcScratch x.c x.G.n *
      pcArena x.c x.nCap x.mCap x.state x.pis x.nexts headsDet tailsDet x.reps x.edges
        (x.tankPtr + usedUD) *
      Assn.list x.rec8 [x.bOut, x.Bout.card, x.bOutPrev, x.lenOutPrev, x.bIn, x.Bin.card, x.bInPrev, x.lenInPrev] *
      Assn.list x.tankPtr [uBuf, U.card, savedH, savedT] *
      Assn.list uBuf uList *
      Assn.list savedH sHList *
      Assn.list savedT sTList *
      Assn.list (x.tankPtr + usedUD) (List.replicate (x.tankRem - usedUD) 0) *
      Assn.gc

attribute [local irreducible] wadjNat offsets targets wTargetsNat outAdj in
theorem pcCase2BwdUnionDetach_meets {w : ℕ} {p : Program} {f unionP detachP Kun Kdet : ℕ}
    (hp : p.procs[f]? = some (pcCase2BwdUnionDetach unionP detachP))
    (hun : Meets w p unionP ((setUnionSpec w).withCost fun x _ => Kun * (x.2.1.card + x.2.2.card + 1)))
    (hdet : Meets w p detachP ((arenaDetachSpec w).withCost fun x _ => Kdet * (x.2.2.2.length + 1))) :
    Meets w p f ((pcCase2BwdUnionDetachSpec w).withCost fun x _ =>
      Kun * (x.Bout.card + x.Bin.card + 1) + Kdet * ((x.Bout ∪ x.Bin).card + 1) + 160) := by
  sep_enter x with hctxV hBout_n hBin_n hbO_nd hbO_set hbO_len hbI_nd hbI_set hbI_len hhlen htlen hrem hfitT
  have hw1 : 1 < 2 ^ w := hctxV.2.2.2.2.2.2.2.2.1
  set U := x.Bout ∪ x.Bin
  set uBufPtr := x.tankPtr + 4
  set savedHPtr := uBufPtr + x.Bout.card + x.Bin.card
  set savedTPtr := savedHPtr + U.card
  set usedUD := 4 + x.Bout.card + x.Bin.card + 2 * U.card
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
  -- Carve `4 + (Bout.card + Bin.card) + U.card + U.card`
  sep_apply list_replicate_zero_carve x.tankPtr usedUD x.tankRem hrem
  sep_apply (congrArg (fun k => Assn.list x.tankPtr (List.replicate k 0))
    (show usedUD = 4 + (x.Bout.card + x.Bin.card + (U.card + U.card)) by dsimp only [usedUD]; omega))
  sep_apply list_replicate_split x.tankPtr 4 (x.Bout.card + x.Bin.card + (U.card + U.card))
  sep_apply list_replicate_split uBufPtr (x.Bout.card + x.Bin.card) (U.card + U.card)
  sep_apply (show Assn.list (uBufPtr + (x.Bout.card + x.Bin.card)) (List.replicate (U.card + U.card) 0) =
    Assn.list savedHPtr (List.replicate U.card 0) * Assn.list savedTPtr (List.replicate U.card 0) by
      rw [show uBufPtr + (x.Bout.card + x.Bin.card) = savedHPtr by dsimp only [savedHPtr, uBufPtr]; omega,
        list_replicate_split savedHPtr U.card U.card])
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  have hbOut_v : bOut = x.bOut := by simpa using hbOut
  have hnOut_v : nOut = x.Bout.card := by simpa using hnOut
  have hbIn_v : bIn = x.bIn := by simpa using hbIn
  have hnIn_v : nIn = x.Bin.card := by simpa using hnIn
  have htmpMark_v : tmpMark = x.c.tmpMark := by simpa [PcCtx.toList] using htmpMark
  have hheadArr_v : headArr = x.c.headArr := by simpa [PcCtx.toList] using hheadArr
  have htailArr_v : tailArr = x.c.tailArr := by simpa [PcCtx.toList] using htailArr
  have huRec_v : uRec = x.tankPtr := by simpa using huRec
  subst hbOut_v; subst hnOut_v; subst hbIn_v; subst hnIn_v
  subst htmpMark_v; subst hheadArr_v; subst htailArr_v; subst huRec_v
  have huRec_fit : x.tankPtr + 4 < 2 ^ w := by dsimp only [usedUD] at hrem; omega
  have huBuf_fit1 : uBufPtr + x.Bout.card < 2 ^ w := by dsimp only [uBufPtr, usedUD] at hrem ⊢; omega
  have huBuf_fit2 : uBufPtr + x.Bout.card + x.Bin.card < 2 ^ w := by dsimp only [uBufPtr, usedUD] at hrem ⊢; omega
  sep_step; sep_step
  have huBuf_v : uBuf = uBufPtr := huBuf
  subst huBuf_v
  have hsavedH_v : savedH = savedHPtr := hsavedH
  subst hsavedH_v
  -- Call 1: `setUnion`
  sep_apply list_le_vset (a := x.bOut) (⟨hbO_nd, hbO_set⟩ : IsVertList x.Bout x.bOutL)
  sep_apply list_le_vset (a := x.bIn) (⟨hbI_nd, hbI_set⟩ : IsVertList x.Bin x.bInL)
  sep_step from (x.G.n, x.Bout, x.Bin)
  have huLen_v : uLen = U.card := by simpa [U] using huLen
  subst huLen_v
  sep_apply (show vset uBufPtr U = ⨆ l : List ℕ, ⌜IsVertList U l⌝ * Assn.list uBufPtr l from rfl)
  rename List ℕ => uList
  have hu_iv : IsVertList U uList := by assumption
  have hu_nd : uList.Nodup := hu_iv.1
  have hu_lt : ∀ v ∈ uList, v < x.G.n := fun v hv => by
    have hvU : v ∈ x.Bout ∪ x.Bin := by change v ∈ U; rw [← hu_iv.2]; exact List.mem_toFinset.2 hv
    exact Finset.mem_range.1 (Finset.union_subset hBout_n hBin_n hvU)
  have hsH_fit : savedHPtr + U.card < 2 ^ w := by dsimp only [savedHPtr, uBufPtr, usedUD] at hrem ⊢; omega
  have hsT_fit : savedTPtr + U.card < 2 ^ w := by dsimp only [savedTPtr, savedHPtr, uBufPtr, usedUD] at hrem ⊢; omega
  sep_step; sep_step
  have hsavedT_v : savedT = savedTPtr := hsavedT
  subst hsavedT_v
  -- Call 2: `arenaDetach`
  have hu_len' : U.card = uList.length := hu_iv.length_eq.symm
  sep_step from (x.G.n, x.heads, x.tails, uList)
  sep_step; sep_step; sep_step; sep_step
  -- Repack everything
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
  sep_apply (show Assn.list x.state ([x.pis.length, x.edges.length, x.tankPtr].set 2 (savedTPtr + U.card)) =
    Assn.list x.state [x.pis.length, x.edges.length, x.tankPtr + usedUD] by
      simp only [List.set, savedTPtr, savedHPtr, uBufPtr, usedUD,
        show x.tankPtr + 4 + x.Bout.card + x.Bin.card + U.card + U.card =
          x.tankPtr + (4 + x.Bout.card + x.Bin.card + 2 * U.card) by omega])
  set headsDet := (List.range x.G.n).map fun v => if v ∈ uList then 0 else x.heads.getD v 0
  set tailsDet := (List.range x.G.n).map fun v => if v ∈ uList then 0 else x.tails.getD v 0
  sep_apply (show Assn.list x.c.piArr (x.pis ++ List.replicate (x.nCap - x.pis.length) 0) *
    Assn.list x.c.nextArr x.nexts * Assn.list x.c.headArr headsDet *
    Assn.list x.c.tailArr tailsDet * Assn.list x.c.repArr x.reps *
    Assn.list x.c.edgeU (x.edges.map (·.1) ++ List.replicate (x.mCap - x.edges.length) 0) *
    Assn.list x.c.edgeV (x.edges.map (·.2.1) ++ List.replicate (x.mCap - x.edges.length) 0) *
    Assn.list x.c.edgeW (x.edges.map (·.2.2) ++ List.replicate (x.mCap - x.edges.length) 0) *
    Assn.list x.state [x.pis.length, x.edges.length, x.tankPtr + usedUD] =
    pcArena x.c x.nCap x.mCap x.state x.pis x.nexts headsDet tailsDet x.reps x.edges (x.tankPtr + usedUD) from rfl)
  sep_apply (show Assn.list x.tankPtr
      (((((List.replicate 4 0).set 0 uBufPtr).set 1 U.card).set 2 savedHPtr).set 3 savedTPtr) =
    Assn.list x.tankPtr [uBufPtr, U.card, savedHPtr, savedTPtr] from rfl)
  have hu_s : uList.toFinset = U := hu_iv.2
  have hu_l : uList.length = U.card := hu_iv.length_eq
  refine SE.ret (EvalsTo.reg _) rfl rfl ?_
  refine le_trans ?_ (Assn.mul_le_mul_of_le (Assn.le_iSup_of uList le_rfl) le_rfl)
  dsimp only [argRegs, List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.getD_some, Expr.size, uBufPtr, savedHPtr, savedTPtr, usedUD, headsDet, tailsDet]
  sep_entail
  · rw [hu_iv.length_eq]; omega

/-- Stage 2 of Case 2 (backward): emits inner inter-layer edges (`Hmid -> HinTilde`) via
`interInnerP`, then computes `U = Bout ∪ Bin` and detaches `U`'s buckets via `unionDetachP`,
returning `uRec`. -/
wram_def pcCase2BwdStage2 (interInnerP unionDetachP : ℕ) (ctx, state, rec8, s2Rec) {
  x := interInnerP(ctx, state, rec8, s2Rec)
  uRec := unionDetachP(ctx, state, rec8)
  return uRec
}

structure Case2BwdS2In where
  recIn : PcRecIn
  u : ℕ
  prep : Case2PrepOut
  s1 : Case2BwdS1Out recIn.G recIn.dEff recIn.lam

def pcCase2BwdStage2Spec (w K N : ℕ) : Spec Case2BwdS2In where
  pre := fun x args =>
    let r := x.recIn
    let io := iOut r.G r.A x.u (r.dEff : ℝ) (r.lam : ℝ)
    let ii := iIn r.G r.A x.u (r.dEff : ℝ) (r.lam : ℝ)
    let Bout := outBall r.G r.A x.u (r.dEff : ℝ) io
    let BoutPrev := outBall r.G r.A x.u (r.dEff : ℝ) (io - 1)
    let Bin := inBall r.G r.A x.u (r.dEff : ℝ) ii
    let BinPrev := inBall r.G r.A x.u (r.dEff : ℝ) (ii - 1)
    let S2 := Bout ∩ (r.A \ BinPrev)
    let M := Bout ∩ Bin
    let Vmid := midVertices x.prep.parOutFn x.prep.parInFn x.u Bout Bin
    let bOut := r.tankPtr0 + 8
    let bOutPrev := bOut + Bout.card
    let bIn := bOutPrev + Bout.card + Bout.card
    let bInPrev := bIn + Bin.card
    let usedPrep := 12 + 6 * Bout.card + 5 * Bin.card
    let s2Rec := r.tankPtr0 + usedPrep
    let s2Buf := s2Rec + 4
    let out1 := x.s1.out1
    let used1 := usedPrep + 4 + Bout.card + out1.tankUsed
    let nMidLo := (r.pis0 ++ out1.newPis).length
    let nMidHi := (r.pis0 ++ out1.newPis ++ x.prep.midList).length
    let eMid := midAllEdges r.G nMidLo x.prep.midList x.prep.midList.length
    let reps2 := midRepsArr out1.reps1 nMidLo x.prep.midList x.prep.mList x.prep.mList.length
    let buckets2 := midBuckets nMidLo x.prep.midList out1.buckets1 x.prep.midList.length
    let r1 : PcRecIn := {
      G := r.G, Grev := r.Grev, dEff := r.dEff, lam := r.lam,
      nCap := r.nCap, mCap := r.mCap, c := r.c, state := r.state,
      ssBase := r.framePtr, framePtr := r.framePtr + 3 * r.G.n,
      A := S2, pis0 := r.pis0, nexts0 := r.nexts0, heads0 := r.heads0,
      tails0 := r.tails0, reps0 := r.reps0, buckets0 := r.buckets0,
      edges0 := r.edges0, tankPtr0 := r.tankPtr0 + usedPrep + 4 + Bout.card,
      tankRem0 := r.tankRem0 - (usedPrep + 4 + Bout.card), budget := 0 }
    ⌜args = [r.c.ctx, r.state, r.tankPtr0, s2Rec] ∧
      PcRecPrePure w K r [r.c.ctx, r.state, r.ssBase, r.A.card, r.G.degSum r.A, r.framePtr] ∧
      r.A.card = N ∧ 2 ≤ r.A.card ∧ x.u ∈ r.A ∧
      ¬ (r.G.degSum Bout ≤ r.G.degSum Bin) ∧
      ¬ ((r.G.degSum Bin : ℝ) < (1 - eps (r.lam : ℝ)) * (r.G.degSum r.A : ℝ)) ∧
      x.s1.bOutL'.Nodup ∧ x.s1.bOutL'.toFinset = Bout ∧ x.s1.bOutL'.length = Bout.card ∧
      x.prep.bInL.Nodup ∧ x.prep.bInL.toFinset = Bin ∧ x.prep.bInL.length = Bin.card ∧
      x.prep.mList.Nodup ∧ x.prep.mList.toFinset = M ∧ x.prep.mList.length = M.card ∧
      x.prep.midList.Nodup ∧ x.prep.midList.toFinset = Vmid ∧ x.prep.midList.length = Vmid.card ∧
      (r.G.induce Bout).IsSPT x.u x.prep.parOutFn ∧ IsParentTree x.prep.parOutFn x.u Bout ∧
      ((r.G.induce Bin).reverse).IsSPT x.u x.prep.parInFn ∧ IsParentTree x.prep.parInFn x.u Bin ∧
      PcRecPostPure K r1 [r.c.ctx, r.state, r.framePtr, S2.card, r.G.degSum S2, r.framePtr + 3 * r.G.n] 0 out1 ∧
      x.s1.midRes.nexts.length = r.nCap ∧
      ValidBuckets r.G.n x.s1.midRes.nexts x.s1.midRes.heads x.s1.midRes.tails buckets2 ∧
      (∀ u' < r.G.n, ∀ z ∈ buckets2 u', z < nMidHi) ∧
      used1 + 4 + 3 * Bout.card + 3 * Bin.card ≤ r.tankRem0⌝ *
      pcReadOnly r.c r.G r.Grev r.dEff r.lam *
      pcScratch r.c r.G.n *
      pcArena r.c r.nCap r.mCap r.state (r.pis0 ++ out1.newPis ++ x.prep.midList)
        x.s1.midRes.nexts x.s1.midRes.heads x.s1.midRes.tails reps2
        (r.edges0 ++ out1.newEdges ++ eMid) (r.tankPtr0 + used1) *
      Assn.list r.tankPtr0 [bOut, Bout.card, bOutPrev, BoutPrev.card, bIn, Bin.card, bInPrev, BinPrev.card] *
      Assn.list s2Rec [s2Buf, S2.card, nMidLo, nMidHi] *
      Assn.list bOut x.s1.bOutL' *
      Assn.list bIn x.prep.bInL *
      Assn.list (r.tankPtr0 + used1) (List.replicate (r.tankRem0 - used1) 0)
  post := fun x args ret => ⨆ (uList : List ℕ),
    let r := x.recIn
    let io := iOut r.G r.A x.u (r.dEff : ℝ) (r.lam : ℝ)
    let ii := iIn r.G r.A x.u (r.dEff : ℝ) (r.lam : ℝ)
    let Bout := outBall r.G r.A x.u (r.dEff : ℝ) io
    let BoutPrev := outBall r.G r.A x.u (r.dEff : ℝ) (io - 1)
    let Bin := inBall r.G r.A x.u (r.dEff : ℝ) ii
    let BinPrev := inBall r.G r.A x.u (r.dEff : ℝ) (ii - 1)
    let U := Bout ∪ Bin
    let bOut := r.tankPtr0 + 8
    let bOutPrev := bOut + Bout.card
    let bIn := bOutPrev + Bout.card + Bout.card
    let bInPrev := bIn + Bin.card
    let usedPrep := 12 + 6 * Bout.card + 5 * Bin.card
    let s2Rec := r.tankPtr0 + usedPrep
    let out1 := x.s1.out1
    let used1 := usedPrep + 4 + Bout.card + out1.tankUsed
    let uRec := r.tankPtr0 + used1
    let uBuf := uRec + 4
    let savedH := uBuf + Bout.card + Bin.card
    let savedT := savedH + U.card
    let usedUD := 4 + Bout.card + Bin.card + 2 * U.card
    let used2 := used1 + usedUD
    let nMidLo := (r.pis0 ++ out1.newPis).length
    let nMidHi := (r.pis0 ++ out1.newPis ++ x.prep.midList).length
    let eMid := midAllEdges r.G nMidLo x.prep.midList x.prep.midList.length
    let reps2 := midRepsArr out1.reps1 nMidLo x.prep.midList x.prep.mList x.prep.mList.length
    let eInner := interRangeEdges r.G (r.pis0 ++ out1.newPis ++ x.prep.midList) reps2 Bout Bin nMidLo (nMidHi - nMidLo)
    let headsDet := (List.range r.G.n).map fun v => if v ∈ uList then 0 else x.s1.midRes.heads.getD v 0
    let tailsDet := (List.range r.G.n).map fun v => if v ∈ uList then 0 else x.s1.midRes.tails.getD v 0
    let sHList := uList.map fun v => x.s1.midRes.heads.getD v 0
    let sTList := uList.map fun v => x.s1.midRes.tails.getD v 0
    ⌜args = [r.c.ctx, r.state, r.tankPtr0, s2Rec] ∧ ret = uRec ∧
      uList.Nodup ∧ uList.toFinset = U ∧ uList.length = U.card ∧
      used2 ≤ r.tankRem0⌝ *
      pcReadOnly r.c r.G r.Grev r.dEff r.lam *
      pcScratch r.c r.G.n *
      pcArena r.c r.nCap r.mCap r.state (r.pis0 ++ out1.newPis ++ x.prep.midList)
        x.s1.midRes.nexts headsDet tailsDet reps2
        (r.edges0 ++ out1.newEdges ++ eMid ++ eInner) (r.tankPtr0 + used2) *
      Assn.list r.tankPtr0 [bOut, Bout.card, bOutPrev, BoutPrev.card, bIn, Bin.card, bInPrev, BinPrev.card] *
      Assn.list uRec [uBuf, U.card, savedH, savedT] *
      Assn.list uBuf uList *
      Assn.list savedH sHList *
      Assn.list savedT sTList *
      Assn.list (r.tankPtr0 + used2) (List.replicate (r.tankRem0 - used2) 0) *
      Assn.gc

private theorem pcCase2BwdStage2_credit_nat
    {Kmrk2 Kun Kdet degO degI cardO cardI cardVmid cardU rDeg : ℕ}
    (hcardO : cardO ≤ degO + 1) (hcardI : cardI ≤ degI + 1)
    (hcardVmid : cardVmid ≤ cardO + cardI) (hcardU : cardU ≤ cardO + cardI)
    (hrDeg : rDeg ≤ degO + degI) :
    (Kmrk2 * (cardO + cardI + cardVmid + rDeg + 1) + 180) +
      (Kun * (cardO + cardI + 1) + Kdet * (cardU + 1) + 160) + 60 ≤
    (6 * Kmrk2 + 3 * Kun + 3 * Kdet + 400) * (degO + degI + 1) := by
  set S := degO + degI + 1
  have h1 : Kmrk2 * (cardO + cardI + cardVmid + rDeg + 1) ≤ 6 * Kmrk2 * S := by
    calc _ ≤ Kmrk2 * (6 * S) := Nat.mul_le_mul_left _ (by omega)
      _ = 6 * Kmrk2 * S := by ring
  have h2 : Kun * (cardO + cardI + 1) ≤ 3 * Kun * S := by
    calc _ ≤ Kun * (3 * S) := Nat.mul_le_mul_left _ (by omega)
      _ = 3 * Kun * S := by ring
  have h3 : Kdet * (cardU + 1) ≤ 3 * Kdet * S := by
    calc _ ≤ Kdet * (3 * S) := Nat.mul_le_mul_left _ (by omega)
      _ = 3 * Kdet * S := by ring
  have hexp : (6 * Kmrk2 + 3 * Kun + 3 * Kdet + 400) * S =
      6 * Kmrk2 * S + 3 * Kun * S + 3 * Kdet * S + 400 * S := by ring
  omega

attribute [local irreducible] wadjNat offsets targets wTargetsNat outAdj scatterPrefix midVertices dijState sparseSet pcReadOnly pcScratch pcArena in
theorem pcCase2BwdStage2_meets {w K N : ℕ} {p : Program}
    {f interInnerP unionDetachP Kmrk2 Kun Kdet : ℕ}
    (hp : p.procs[f]? = some (pcCase2BwdStage2 interInnerP unionDetachP))
    (hii : Meets w p interInnerP ((pcCase2BwdInterInnerSpec w).withCost fun x _ =>
      Kmrk2 * (x.bOutL.length + x.bInL.length + (x.nMidHi - x.nMidLo) +
        rangeOutDegSum x.G x.pis x.nMidLo (x.nMidHi - x.nMidLo) + 1) + 180))
    (hud : Meets w p unionDetachP ((pcCase2BwdUnionDetachSpec w).withCost fun x _ =>
      Kun * (x.Bout.card + x.Bin.card + 1) + Kdet * ((x.Bout ∪ x.Bin).card + 1) + 160)) :
    Meets w p f ((pcCase2BwdStage2Spec w K N).withCost fun x _ =>
      let r := x.recIn
      let io := iOut r.G r.A x.u (r.dEff : ℝ) (r.lam : ℝ)
      let ii := iIn r.G r.A x.u (r.dEff : ℝ) (r.lam : ℝ)
      let Bout := outBall r.G r.A x.u (r.dEff : ℝ) io
      let Bin := inBall r.G r.A x.u (r.dEff : ℝ) ii
      (6 * Kmrk2 + 3 * Kun + 3 * Kdet + 400) * (r.G.degSum Bout + r.G.degSum Bin + 1)) := by
  sep_enter ⟨r, u, prep, s1⟩
    with hpre hcardN hcard2 huA hbwd hcase2 hbO_nd hbO_set hbO_len hbI_nd hbI_set hbI_len
      hm_nd hm_set hm_len hmid_nd hmid_set hmid_len hsptO hptO hsptI hptI hout1_post
      hmid_nlen hmid_vb hmid_blt hused1_fit
  have hctxV := hpre.2.1
  have hAsub := hpre.2.2.1
  have hbuck_nil0 := hpre.2.2.2.2.2.2.2.1
  have htank_lt := hpre.2.2.2.2.2.2.2.2.2.2.1
  have hboundAll := hpre.2.2.2.2.2.2.2.2.2.2.2
  have hGval : r.G.IsValid := hctxV.1
  have hGnn : r.G.IsNonneg := hctxV.2.1
  have hlam_pos : (0 : ℝ) < (r.lam : ℝ) := hctxV.lam_pos_real
  have hd_nn : (0 : ℝ) ≤ (r.dEff : ℝ) := Nat.cast_nonneg r.dEff
  set io := iOut r.G r.A u (r.dEff : ℝ) (r.lam : ℝ)
  set ii := iIn r.G r.A u (r.dEff : ℝ) (r.lam : ℝ)
  set Bout := outBall r.G r.A u (r.dEff : ℝ) io
  set BoutPrev := outBall r.G r.A u (r.dEff : ℝ) (io - 1)
  set Bin := inBall r.G r.A u (r.dEff : ℝ) ii
  set BinPrev := inBall r.G r.A u (r.dEff : ℝ) (ii - 1)
  set BoutBar := r.A \ BoutPrev
  set S2 := Bout ∩ (r.A \ BinPrev)
  set M := Bout ∩ Bin
  set Vmid := midVertices prep.parOutFn prep.parInFn u Bout Bin
  set U := Bout ∪ Bin
  set out1 := s1.out1
  have hBout_sub : Bout ⊆ r.A := outBall_subset_of_mem huA
  have hBin_sub : Bin ⊆ r.A := inBall_subset_of_mem huA
  have hBinPrev_sub : BinPrev ⊆ Bin := inBall_mono hd_nn (Nat.sub_le ii 1)
  have hS2_sub : S2 ⊆ r.A := Finset.Subset.trans Finset.inter_subset_left hBout_sub
  have hBout_n : Bout ⊆ Finset.range r.G.n := Finset.Subset.trans hBout_sub hAsub
  have hBin_n : Bin ⊆ Finset.range r.G.n := Finset.Subset.trans hBin_sub hAsub
  have hVmid_sub : Vmid ⊆ U := midVertices_subset_union hptO hptI
  have hVmid_n : Vmid ⊆ Finset.range r.G.n :=
    Finset.Subset.trans hVmid_sub (Finset.union_subset hBout_n hBin_n)
  have hM_sub_Vmid : M ⊆ Vmid := inter_subset_midVertices _ _ _ _ _
  have hBout_c : Bout.card ≤ r.G.degSum Bout + 1 := card_outBall_le_degSum_add_one hGval
  have hBin_c : Bin.card ≤ r.G.degSum Bin + 1 := card_inBall_le_degSum_add_one hGval
  have hVmid_c : Vmid.card ≤ Bout.card + Bin.card := midVertices_card_le hptO hptI
  have hU_c : U.card ≤ Bout.card + Bin.card := Finset.card_union_le Bout Bin
  set usedPrep := 12 + 6 * Bout.card + 5 * Bin.card
  set used1 := usedPrep + 4 + Bout.card + out1.tankUsed
  set nMidLo := (r.pis0 ++ out1.newPis).length
  set nMidHi := (r.pis0 ++ out1.newPis ++ prep.midList).length
  set pisMid := r.pis0 ++ out1.newPis ++ prep.midList
  set eMid := midAllEdges r.G nMidLo prep.midList prep.midList.length
  set reps2 := midRepsArr out1.reps1 nMidLo prep.midList prep.mList prep.mList.length
  set eInner := interRangeEdges r.G pisMid reps2 Bout Bin nMidLo (nMidHi - nMidLo)
  set P1 := compactInduce r.G Vmid M
  set P2 := pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) out1.chs [] S2
  have hout1_slice : ArenaSlice r.G S2 r.pis0.length out1.newPis out1.newEdges r.buckets0
      out1.buckets1 r.reps0 out1.reps1 P2 out1.σ := hout1_post.2.2.1
  have hP2_inv := pathCoverAt_invariants hGval hGnn hd_nn hlam_pos out1.chs [] S2
    (Finset.Subset.trans hS2_sub hAsub)
  have hmidSpec := midGraph_arena_spec hGval hGnn hmid_nd hmid_set hm_nd hm_set hM_sub_Vmid hVmid_n
    (r.pis0.length + P2.graph.n) out1.buckets1 hout1_slice.2.2.2.2.2.2.1
  have hP1_len : prep.midList.length = P1.graph.n := hmidSpec.1
  have hnMidLo_eq : nMidLo = r.pis0.length + P2.graph.n := by
    dsimp only [nMidLo]; rw [List.length_append, hout1_slice.1]
  have hsub_mid : nMidHi - nMidLo = P1.graph.n := by
    have h1 : nMidHi = nMidLo + prep.midList.length := List.length_append ..
    rw [h1, hP1_len]; omega
  have hinner := layer2_bwd_inner_and_slice hGval hGnn hAsub hBout_sub hBin_sub hBinPrev_sub
    hM_sub_Vmid hVmid_sub hP2_inv rfl hbuck_nil0 hmid_nd hmid_set hm_nd hm_set hout1_slice
  obtain ⟨chRoot, hpiv, hpO_ch, hpI_ch⟩ :
      ∃ ch : PathCoverChoices r.G (r.dEff : ℝ) (r.lam : ℝ),
        ch.pivot r.A = u ∧ ch.parOut r.A = prep.parOutFn ∧ ch.parIn r.A = prep.parInFn :=
    ⟨mkRootChoiceSpt hGnn (r.dEff : ℝ) (r.lam : ℝ) r.A u huA prep.parOutFn prep.parInFn hsptO hsptI,
     mkRootChoiceSpt_eqs hGnn (r.dEff : ℝ) (r.lam : ℝ) r.A u huA prep.parOutFn prep.parInFn hsptO hsptI⟩
  let chsDummy : List ℕ → PathCoverChoices r.G (r.dEff : ℝ) (r.lam : ℝ) := fun _ => chRoot
  have hBout_eq : outBall r.G r.A u (r.dEff : ℝ) (iOut r.G r.A u (r.dEff : ℝ) (r.lam : ℝ)) = Bout := rfl
  have hBin_eq : inBall r.G r.A u (r.dEff : ℝ) (iIn r.G r.A u (r.dEff : ℝ) (r.lam : ℝ)) = Bin := rfl
  have hBinPrev_eq : inBall r.G r.A u (r.dEff : ℝ) (iIn r.G r.A u (r.dEff : ℝ) (r.lam : ℝ) - 1) = BinPrev := rfl
  have hBoutBar_eq : r.A \ outBall r.G r.A u (r.dEff : ℝ) (iOut r.G r.A u (r.dEff : ℝ) (r.lam : ℝ) - 1) = BoutBar := rfl
  have hS2_eq' : Bout ∩ (r.A \ BinPrev) = S2 := rfl
  have hcomb1 := case2Bwd_combine_eqs (K := K) hd_nn hAsub hcard2 chRoot hpiv hpO_ch hpI_ch
    chsDummy out1.chs hbwd hcase2
  have hP1_eq : midGraph r.G prep.parOutFn prep.parInFn u Bout Bin = P1 := rfl
  simp only [hBout_eq, hBin_eq, hBinPrev_eq, hBoutBar_eq, hS2_eq', hP1_eq] at hcomb1
  have hb1_act := hboundAll (combineChoices chRoot chsDummy out1.chs)
  have hpisMid_le : pisMid.length ≤ r.nCap := by
    have hn := hb1_act.1; rw [hcomb1.1] at hn
    have hN : P1.graph.n + P2.graph.n ≤
        (layeredProj (r.G.induce r.A)
          [pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) chsDummy [] BoutBar,
           layeredProj (r.G.induce r.A) [P1, P2]]).graph.n := by
      simp [layeredProj, layeredN]
    have hlen : pisMid.length = r.pis0.length + out1.newPis.length + prep.midList.length := by
      simp only [pisMid, List.length_append]
    rw [hout1_slice.1, hP1_len] at hlen
    dsimp only [P2] at hN hlen ⊢; omega
  have hreps2_len : reps2.length = r.G.n := by
    dsimp only [reps2]; rw [hnMidLo_eq]; exact hmidSpec.2.2.2.2.2.2.1
  have hbO_lt : ∀ v ∈ s1.bOutL', v < r.G.n := fun v hv =>
    Finset.mem_range.1 (hBout_n (hbO_set ▸ List.mem_toFinset.2 hv))
  have hbI_lt : ∀ v ∈ prep.bInL, v < r.G.n := fun v hv =>
    Finset.mem_range.1 (hBin_n (hbI_set ▸ List.mem_toFinset.2 hv))
  have hlo_le : nMidLo ≤ nMidHi := by simp only [nMidLo, nMidHi, List.length_append]; omega
  have hpis_mid_lt : ∀ u', nMidLo ≤ u' → u' < nMidHi → pisMid.getD u' 0 < r.G.n := by
    intro u' hlo hhi
    have hk : u' - nMidLo < prep.midList.length := by
      dsimp only [nMidLo, nMidHi] at hhi ⊢; rw [List.length_append] at hhi; omega
    rw [List.getD_eq_getElem _ _ hhi]
    change ((r.pis0 ++ out1.newPis) ++ prep.midList)[u']'(by exact hhi) < r.G.n
    rw [List.getElem_append_right (by dsimp only [nMidLo] at hlo; exact hlo)]
    exact Finset.mem_range.1 (hVmid_n (hmid_set ▸ List.mem_toFinset.2 (List.getElem_mem hk)))
  have hmcap_inner : (r.edges0 ++ out1.newEdges ++ eMid).length +
      (interRangeEdges r.G pisMid reps2 s1.bOutL'.toFinset prep.bInL.toFinset nMidLo (nMidHi - nMidLo)).length ≤ r.mCap := by
    rw [hbO_set, hbI_set, hsub_mid]
    have hm := hb1_act.2.1; rw [hcomb1.1] at hm
    have hM_le : P1.graph.m + P2.graph.m + (layeredInterEdges (r.G.induce r.A) [P1, P2]).length ≤
        (layeredProj (r.G.induce r.A)
          [pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) chsDummy [] BoutBar,
           layeredProj (r.G.induce r.A) [P1, P2]]).graph.m := by
      simp [layeredProj, Graph.m, layeredIntraEdges, List.range_succ]; omega
    have heMid_m : eMid.length = P1.graph.m := by dsimp only [eMid]; rw [hnMidLo_eq]; exact hinner.2.1
    have heIn_m : (interRangeEdges r.G pisMid reps2 Bout Bin nMidLo P1.graph.n).length =
        (layeredInterEdges (r.G.induce r.A) [P1, P2]).length := by
      dsimp only [reps2]; rw [hnMidLo_eq]; exact hinner.2.2.2.1
    simp only [List.length_append, hout1_slice.edges_length, heMid_m, heIn_m]
    dsimp only [P2] at hm hM_le ⊢
    omega
  -- Call 1: `pcCase2BwdInterInner`
  let iiIn : BwdInterInnerIn := {
    G := r.G, Grev := r.Grev, dEff := r.dEff, lam := r.lam, nCap := r.nCap, mCap := r.mCap,
    c := r.c, state := r.state, rec8 := r.tankPtr0, s2Rec := r.tankPtr0 + usedPrep,
    pis := pisMid, nexts := s1.midRes.nexts, heads := s1.midRes.heads, tails := s1.midRes.tails,
    reps := reps2, edges := r.edges0 ++ out1.newEdges ++ eMid, tankPtr := r.tankPtr0 + used1,
    bOut := r.tankPtr0 + 8, bOutPrev := r.tankPtr0 + 8 + Bout.card, lenOutPrev := BoutPrev.card,
    bIn := r.tankPtr0 + 8 + Bout.card + Bout.card + Bout.card,
    bInPrev := r.tankPtr0 + 8 + Bout.card + Bout.card + Bout.card + Bin.card,
    lenInPrev := BinPrev.card, s2Buf := r.tankPtr0 + usedPrep + 4, s2Len := S2.card,
    nMidLo := nMidLo, nMidHi := nMidHi, bOutL := s1.bOutL', bInL := prep.bInL }
  sep_apply (show Assn.list r.tankPtr0
      [iiIn.bOut, Bout.card, iiIn.bOutPrev, iiIn.lenOutPrev, iiIn.bIn, Bin.card, iiIn.bInPrev, iiIn.lenInPrev] =
    Assn.list iiIn.rec8
      [iiIn.bOut, iiIn.bOutL.length, iiIn.bOutPrev, iiIn.lenOutPrev, iiIn.bIn, iiIn.bInL.length, iiIn.bInPrev, iiIn.lenInPrev] by
      rw [hbO_len, hbI_len])
  sep_step from iiIn
  sep_apply (show pcArena r.c r.nCap r.mCap r.state pisMid s1.midRes.nexts s1.midRes.heads s1.midRes.tails reps2
      (r.edges0 ++ out1.newEdges ++ eMid ++
        interRangeEdges r.G pisMid reps2 s1.bOutL'.toFinset prep.bInL.toFinset nMidLo (nMidHi - nMidLo))
      (r.tankPtr0 + used1) =
    pcArena r.c r.nCap r.mCap r.state pisMid s1.midRes.nexts s1.midRes.heads s1.midRes.tails reps2
      (r.edges0 ++ out1.newEdges ++ eMid ++ eInner) (r.tankPtr0 + used1) by
      rw [hbO_set, hbI_set])
  sep_apply (show Assn.list iiIn.rec8
      [iiIn.bOut, iiIn.bOutL.length, iiIn.bOutPrev, iiIn.lenOutPrev, iiIn.bIn, iiIn.bInL.length, iiIn.bInPrev, iiIn.lenInPrev] =
    Assn.list r.tankPtr0
      [iiIn.bOut, Bout.card, iiIn.bOutPrev, iiIn.lenOutPrev, iiIn.bIn, Bin.card, iiIn.bInPrev, iiIn.lenInPrev] by
      rw [hbO_len, hbI_len])
  -- Call 2: `pcCase2BwdUnionDetach`
  have hhlen : s1.midRes.heads.length = r.G.n := hmid_vb.1
  have htlen : s1.midRes.tails.length = r.G.n := hmid_vb.2.1
  have hrem_ud : 4 + Bout.card + Bin.card + 2 * U.card ≤ r.tankRem0 - used1 := by omega
  have hfit_ud : r.tankPtr0 + used1 + (r.tankRem0 - used1) < 2 ^ w := by omega
  let udIn : BwdUnionDetachIn := {
    G := r.G, Grev := r.Grev, dEff := r.dEff, lam := r.lam, nCap := r.nCap, mCap := r.mCap,
    c := r.c, state := r.state, rec8 := r.tankPtr0,
    pis := pisMid, nexts := s1.midRes.nexts, heads := s1.midRes.heads, tails := s1.midRes.tails,
    reps := reps2, edges := r.edges0 ++ out1.newEdges ++ eMid ++ eInner,
    tankPtr := r.tankPtr0 + used1, tankRem := r.tankRem0 - used1,
    bOut := r.tankPtr0 + 8, bOutPrev := r.tankPtr0 + 8 + Bout.card, lenOutPrev := BoutPrev.card,
    bIn := r.tankPtr0 + 8 + Bout.card + Bout.card + Bout.card,
    bInPrev := r.tankPtr0 + 8 + Bout.card + Bout.card + Bout.card + Bin.card,
    lenInPrev := BinPrev.card, Bout := Bout, Bin := Bin, bOutL := s1.bOutL', bInL := prep.bInL }
  sep_step from udIn
  rename List ℕ => uList
  have hu_nd : uList.Nodup := by assumption
  have hu_set : uList.toFinset = U := by assumption
  have hu_len : uList.length = U.card := by assumption
  set usedUD := 4 + Bout.card + Bin.card + 2 * U.card
  set used2 := used1 + usedUD
  have hused2_le : used2 ≤ r.tankRem0 := by dsimp only [used2, usedUD]; omega
  sep_apply (show pcArena r.c r.nCap r.mCap r.state pisMid s1.midRes.nexts
      ((List.range r.G.n).map fun v => if v ∈ uList then 0 else s1.midRes.heads.getD v 0)
      ((List.range r.G.n).map fun v => if v ∈ uList then 0 else s1.midRes.tails.getD v 0)
      reps2 (r.edges0 ++ out1.newEdges ++ eMid ++ eInner) (r.tankPtr0 + used1 + usedUD) =
    pcArena r.c r.nCap r.mCap r.state pisMid s1.midRes.nexts
      ((List.range r.G.n).map fun v => if v ∈ uList then 0 else s1.midRes.heads.getD v 0)
      ((List.range r.G.n).map fun v => if v ∈ uList then 0 else s1.midRes.tails.getD v 0)
      reps2 (r.edges0 ++ out1.newEdges ++ eMid ++ eInner) (r.tankPtr0 + used2) by
      rw [show r.tankPtr0 + used1 + usedUD = r.tankPtr0 + used2 by dsimp only [used2]; omega])
  sep_apply (show Assn.list (r.tankPtr0 + used1 + usedUD) (List.replicate (r.tankRem0 - used1 - usedUD) 0) =
    Assn.list (r.tankPtr0 + used2) (List.replicate (r.tankRem0 - used2) 0) by
      rw [show r.tankPtr0 + used1 + usedUD = r.tankPtr0 + used2 by dsimp only [used2]; omega,
        show r.tankRem0 - used1 - usedUD = r.tankRem0 - used2 by dsimp only [used2]; omega])
  refine SE.ret (EvalsTo.reg _) rfl rfl ?_
  refine le_trans ?_ (Assn.mul_le_mul_of_le (Assn.le_iSup_of uList le_rfl) le_rfl)
  dsimp only [argRegs, List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.getD_some, Expr.size, iiIn, udIn, pisMid, eMid, reps2, eInner, nMidLo, nMidHi,
    usedPrep, used1, usedUD, used2, out1]
  sep_entail
  · -- Credit arithmetic via `pcCase2BwdStage2_credit_nat`
    let σ1 := fun x => prep.midList.idxOf ((Vmid.sort (· ≤ ·)).getD x 0)
    have hpis_g1 : ∀ x < P1.graph.n, pisMid.getD (nMidLo + σ1 x) 0 = P1.proj x := by
      intro x hx
      have hσ1_lt : σ1 x < P1.graph.n := hmidSpec.2.1.1 x hx
      have hidx : nMidLo + σ1 x < pisMid.length := by
        simp only [pisMid, nMidLo, List.length_append, hP1_len]; omega
      rw [List.getD_eq_getElem _ _ hidx]; simp only [pisMid]
      rw [List.getElem_append_right (by dsimp only [nMidLo]; omega)]
      have hidx_eq : nMidLo + σ1 x - (r.pis0 ++ out1.newPis).length = σ1 x := by
        dsimp only [nMidLo]; omega
      simp only [hidx_eq]
      have hσ1_len : σ1 x < prep.midList.length := hP1_len.symm ▸ hσ1_lt
      rw [← List.getD_eq_getElem _ 0 hσ1_len]
      exact hmidSpec.2.2.1 x hx
    have hrDeg : rangeOutDegSum r.G pisMid nMidLo P1.graph.n ≤ r.G.degSum Bout + r.G.degSum Bin := by
      calc rangeOutDegSum r.G pisMid nMidLo P1.graph.n
          ≤ ∑ x ∈ Finset.range P1.graph.n, r.G.deg (P1.proj x) :=
            rangeOutDegSum_le_sum_deg hmidSpec.2.1 hpis_g1
        _ = r.G.degSum Vmid := compactInduce_sum_proj r.G Vmid M r.G.deg
        _ ≤ r.G.degSum U := Finset.sum_le_sum_of_subset hVmid_sub
        _ ≤ r.G.degSum Bout + r.G.degSum Bin := by
            have h := Finset.sum_union_inter (s₁ := Bout) (s₂ := Bin) (f := r.G.deg)
            dsimp only [U]; unfold Graph.degSum; omega
    have hP1_card : P1.graph.n = Vmid.card := Finset.length_sort _
    have hsub_mid' : (r.pis0 ++ s1.out1.newPis ++ prep.midList).length - (r.pis0 ++ s1.out1.newPis).length = P1.graph.n :=
      hsub_mid
    have htot := pcCase2BwdStage2_credit_nat (Kmrk2 := Kmrk2) (Kun := Kun) (Kdet := Kdet)
      hBout_c hBin_c hVmid_c hU_c hrDeg
    dsimp only [pisMid, nMidLo, out1] at htot ⊢
    rw [hbO_len, hbI_len, hsub_mid']
    dsimp only [Bout, Bin, U, io, ii] at htot hP1_card ⊢
    rw [hP1_card] at htot ⊢
    omega

/-! ## Stage 3: `pcCase2BwdAddInterFwd` + `pcCase2BwdStage3` (`largeP + addInterFwd + merge`) -/

/-- Wrapper around `addInterFwd` on `bOutPrev, lenOutPrev` with `markA = ssBase`. -/
wram_def pcCase2BwdAddInterFwd (interFwdP : ℕ) (ctx, state, ssBase, rec8) {
  bOutPrev := mem[rec8 + 2]
  lenOutPrev := mem[rec8 + 3]
  oRev := mem[ctx + 3]
  bRev := mem[ctx + 4]
  wtRev := mem[ctx + 5]
  nextArr := mem[ctx + 20]
  headArr := mem[ctx + 21]
  repArr := mem[ctx + 23]
  edgeU := mem[ctx + 24]
  edgeV := mem[ctx + 25]
  edgeW := mem[ctx + 26]
  x := interFwdP(oRev, bRev, wtRev, nextArr, headArr, ssBase, repArr, edgeU, edgeV, edgeW,
    state, bOutPrev, lenOutPrev)
  return 0
}

structure BwdAddInterFwdIn where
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
  A : Finset ℕ
  pis : List ℕ
  nexts : List ℕ
  heads : List ℕ
  tails : List ℕ
  reps : List ℕ
  buckets : ℕ → List ℕ
  edges : List (ℕ × ℕ × ℕ)
  tankPtr : ℕ
  bOut : ℕ
  nOut : ℕ
  bOutPrev : ℕ
  bIn : ℕ
  nIn : ℕ
  bInPrev : ℕ
  lenInPrev : ℕ
  prevOutL : List ℕ

def pcCase2BwdAddInterFwdSpec (w : ℕ) : Spec BwdAddInterFwdIn where
  pre := fun x args =>
    let eOuter := interFwdEdges x.Grev x.buckets x.A x.reps x.prevOutL x.prevOutL.length
    ⌜args = [x.c.ctx, x.state, x.ssBase, x.rec8] ∧
      PcCtxValid w x.G x.Grev x.dEff x.lam x.nCap x.mCap x.c ∧
      x.A ⊆ Finset.range x.G.n ∧
      x.nexts.length = x.nCap ∧ x.reps.length = x.G.n ∧
      ValidBuckets x.G.n x.nexts x.heads x.tails x.buckets ∧
      (∀ v ∈ x.prevOutL, v < x.G.n) ∧
      x.edges.length + eOuter.length ≤ x.mCap⌝ *
      pcReadOnly x.c x.G x.Grev x.dEff x.lam *
      pcArena x.c x.nCap x.mCap x.state x.pis x.nexts x.heads x.tails x.reps x.edges x.tankPtr *
      sparseSet x.ssBase x.G.n x.A *
      Assn.list x.rec8 [x.bOut, x.nOut, x.bOutPrev, x.prevOutL.length, x.bIn, x.nIn, x.bInPrev, x.lenInPrev] *
      Assn.list x.bOutPrev x.prevOutL
  post := fun x args ret =>
    let eOuter := interFwdEdges x.Grev x.buckets x.A x.reps x.prevOutL x.prevOutL.length
    ⌜args = [x.c.ctx, x.state, x.ssBase, x.rec8] ∧ ret = 0⌝ *
      pcReadOnly x.c x.G x.Grev x.dEff x.lam *
      pcArena x.c x.nCap x.mCap x.state x.pis x.nexts x.heads x.tails x.reps (x.edges ++ eOuter) x.tankPtr *
      sparseSet x.ssBase x.G.n x.A *
      Assn.list x.rec8 [x.bOut, x.nOut, x.bOutPrev, x.prevOutL.length, x.bIn, x.nIn, x.bInPrev, x.lenInPrev] *
      Assn.list x.bOutPrev x.prevOutL

attribute [local irreducible] wadjNat offsets targets wTargetsNat outAdj in
theorem pcCase2BwdAddInterFwd_meets {w : ℕ} {p : Program} {f interFwdP Kif : ℕ}
    (hp : p.procs[f]? = some (pcCase2BwdAddInterFwd interFwdP))
    (hif : Meets w p interFwdP ((addInterFwdSpec w).withCost fun x _ =>
      let Grev := x.1
      let reps := x.2.2.2.2.2.2.1
      let buckets := x.2.2.2.2.2.2.2.1
      let A := x.2.2.2.2.2.2.2.2.1
      let xs := x.2.2.2.2.2.2.2.2.2.2.2.2
      Kif * (xs.length + revDegPrefix Grev xs xs.length +
        (interFwdEdges Grev buckets A reps xs xs.length).length) + 30)) :
    Meets w p f ((pcCase2BwdAddInterFwdSpec w).withCost fun x _ =>
      Kif * (x.prevOutL.length + revDegPrefix x.Grev x.prevOutL x.prevOutL.length +
        (interFwdEdges x.Grev x.buckets x.A x.reps x.prevOutL x.prevOutL.length).length) + 160) := by
  sep_enter x with hctxV hAsub hnlen hrlen hvb hprev_lt hmcap_le
  have hGval : x.G.IsValid := hctxV.1
  have hGrev : SameGraph x.Grev x.G.reverse := hctxV.2.2.1
  have hGrev_val : x.Grev.IsValid := hGrev.isValid.mpr hGval.reverse
  have hGrev_n : x.Grev.n = x.G.n := hGrev.1
  have hmcap_lt : x.mCap < 2 ^ w := hctxV.2.2.2.2.2.2.2.1
  have hw1 : 1 < 2 ^ w := hctxV.2.2.2.2.2.2.2.2.1
  sep_apply (show pcReadOnly x.c x.G x.Grev x.dEff x.lam =
    Assn.list x.c.ctx (x.c.toList x.G x.dEff x.lam) *
    wadjNat x.c.oG x.c.bG x.c.wtG x.G * wadjNat x.c.oRev x.c.bRev x.c.wtRev x.Grev from rfl)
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
  have hmarkA : ValidMarks x.G.n x.A ssRaw.mark := hss_inv.2.1
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step
  have hbOutPrev_v : bOutPrev = x.bOutPrev := by simpa using hbOutPrev
  have hlenOutPrev_v : lenOutPrev = x.prevOutL.length := by simpa using hlenOutPrev
  have hoRev_v : oRev = x.c.oRev := by simpa [PcCtx.toList] using hoRev
  have hbRev_v : bRev = x.c.bRev := by simpa [PcCtx.toList] using hbRev
  have hwtRev_v : wtRev = x.c.wtRev := by simpa [PcCtx.toList] using hwtRev
  have hnextArr_v : nextArr = x.c.nextArr := by simpa [PcCtx.toList] using hnextArr
  have hheadArr_v : headArr = x.c.headArr := by simpa [PcCtx.toList] using hheadArr
  have hrepArr_v : repArr = x.c.repArr := by simpa [PcCtx.toList] using hrepArr
  have hedgeU_v : edgeU = x.c.edgeU := by simpa [PcCtx.toList] using hedgeU
  have hedgeV_v : edgeV = x.c.edgeV := by simpa [PcCtx.toList] using hedgeV
  have hedgeW_v : edgeW = x.c.edgeW := by simpa [PcCtx.toList] using hedgeW
  subst hbOutPrev_v; subst hlenOutPrev_v; subst hoRev_v; subst hbRev_v; subst hwtRev_v
  subst hnextArr_v; subst hheadArr_v; subst hrepArr_v; subst hedgeU_v; subst hedgeV_v; subst hedgeW_v
  have hprev_lt' : ∀ v ∈ x.prevOutL, v < x.Grev.n := fun v hv => hGrev_n ▸ hprev_lt v hv
  have hvb' : ValidBuckets x.Grev.n x.nexts x.heads x.tails x.buckets := hGrev_n ▸ hvb
  have hrlen' : x.reps.length = x.Grev.n := hGrev_n ▸ hrlen
  have hmarkA' : ValidMarks x.Grev.n x.A ssRaw.mark := hGrev_n ▸ hmarkA
  sep_step from (x.Grev, x.mCap, x.pis.length, x.nexts, x.heads, x.tails, x.reps, x.buckets,
    x.A, ssRaw.mark, x.edges, x.tankPtr, x.prevOutL)
  sep_apply lists_le_sparseSet hss_inv
  sep_apply (show Assn.list x.c.ctx (x.c.toList x.G x.dEff x.lam) *
    wadjNat x.c.oG x.c.bG x.c.wtG x.G * wadjNat x.c.oRev x.c.bRev x.c.wtRev x.Grev =
    pcReadOnly x.c x.G x.Grev x.dEff x.lam from rfl)
  set eOuter := interFwdEdges x.Grev x.buckets x.A x.reps x.prevOutL x.prevOutL.length
  sep_apply (show Assn.list x.c.piArr (x.pis ++ List.replicate (x.nCap - x.pis.length) 0) *
    Assn.list x.c.nextArr x.nexts * Assn.list x.c.headArr x.heads *
    Assn.list x.c.tailArr x.tails * Assn.list x.c.repArr x.reps *
    Assn.list x.c.edgeU ((x.edges ++ eOuter).map (·.1) ++ List.replicate (x.mCap - (x.edges ++ eOuter).length) 0) *
    Assn.list x.c.edgeV ((x.edges ++ eOuter).map (·.2.1) ++ List.replicate (x.mCap - (x.edges ++ eOuter).length) 0) *
    Assn.list x.c.edgeW ((x.edges ++ eOuter).map (·.2.2) ++ List.replicate (x.mCap - (x.edges ++ eOuter).length) 0) *
    Assn.list x.state [x.pis.length, (x.edges ++ eOuter).length, x.tankPtr] =
    pcArena x.c x.nCap x.mCap x.state x.pis x.nexts x.heads x.tails x.reps (x.edges ++ eOuter) x.tankPtr from rfl)
  sep_step

/-- Wrapper around `arenaMerge` reading `nextArr, headArr, tailArr` from `ctx` and
`uBuf, uLen, savedH, savedT` from `uRec`. -/
wram_def pcCase2BwdMerge (mergeP : ℕ) (ctx, uRec) {
  nextArr := mem[ctx + 20]
  headArr := mem[ctx + 21]
  tailArr := mem[ctx + 22]
  uBuf := mem[uRec + 0]
  uLen := mem[uRec + 1]
  savedH := mem[uRec + 2]
  savedT := mem[uRec + 3]
  x := mergeP(nextArr, headArr, tailArr, uBuf, uLen, savedH, savedT)
  return 0
}

structure BwdMergeIn where
  G : Graph
  Grev : Graph
  dEff : ℕ
  lam : ℕ
  nCap : ℕ
  mCap : ℕ
  c : PcCtx
  state : ℕ
  uRec : ℕ
  uBuf : ℕ
  savedH : ℕ
  savedT : ℕ
  pis : List ℕ
  nexts : List ℕ
  heads : List ℕ
  tails : List ℕ
  reps : List ℕ
  edges : List (ℕ × ℕ × ℕ)
  tankPtr : ℕ
  uList : List ℕ
  sHList : List ℕ
  sTList : List ℕ
  buckets1 : ℕ → List ℕ
  buckets2 : ℕ → List ℕ

def pcCase2BwdMergeSpec (w : ℕ) : Spec BwdMergeIn where
  pre := fun x args =>
    ⌜args = [x.c.ctx, x.uRec] ∧
      PcCtxValid w x.G x.Grev x.dEff x.lam x.nCap x.mCap x.c ∧
      x.nexts.length = x.nCap ∧
      ValidBuckets x.G.n x.nexts x.heads x.tails x.buckets1 ∧
      x.uList.Nodup ∧ (∀ v ∈ x.uList, v < x.G.n) ∧
      x.sHList.length = x.uList.length ∧ x.sTList.length = x.uList.length ∧
      (∀ j < x.uList.length,
        Chain x.nexts (x.sHList.getD j 0) (x.sTList.getD j 0) (x.buckets2 (x.uList.getD j 0)) ∧
        (x.buckets2 (x.uList.getD j 0)).Nodup) ∧
      (∀ u' < x.G.n, ∀ v ∈ x.uList, ∀ z ∈ x.buckets1 u', z ∉ x.buckets2 v) ∧
      (∀ v₁ ∈ x.uList, ∀ v₂ ∈ x.uList, v₁ ≠ v₂ → ∀ z ∈ x.buckets2 v₁, z ∉ x.buckets2 v₂)⌝ *
      pcReadOnly x.c x.G x.Grev x.dEff x.lam *
      pcArena x.c x.nCap x.mCap x.state x.pis x.nexts x.heads x.tails x.reps x.edges x.tankPtr *
      Assn.list x.uRec [x.uBuf, x.uList.length, x.savedH, x.savedT] *
      Assn.list x.uBuf x.uList *
      Assn.list x.savedH x.sHList *
      Assn.list x.savedT x.sTList
  post := fun x args ret => ⨆ (mres : MergeRes),
    ⌜args = [x.c.ctx, x.uRec] ∧ ret = 0 ∧
      mres.nexts.length = x.nCap ∧
      ValidBuckets x.G.n mres.nexts mres.heads mres.tails
        (fun v => if v ∈ x.uList then x.buckets1 v ++ x.buckets2 v else x.buckets1 v) ∧
      (∀ z < x.nCap, (∀ v ∈ x.uList, z ∉ x.buckets1 v) →
        mres.nexts.getD z 0 = x.nexts.getD z 0)⌝ *
      pcReadOnly x.c x.G x.Grev x.dEff x.lam *
      pcArena x.c x.nCap x.mCap x.state x.pis mres.nexts mres.heads mres.tails x.reps x.edges x.tankPtr *
      Assn.list x.uRec [x.uBuf, x.uList.length, x.savedH, x.savedT] *
      Assn.list x.uBuf x.uList *
      Assn.list x.savedH x.sHList *
      Assn.list x.savedT x.sTList

attribute [local irreducible] wadjNat offsets targets wTargetsNat outAdj in
theorem pcCase2BwdMerge_meets {w : ℕ} {p : Program} {f mergeP Kmrg : ℕ}
    (hp : p.procs[f]? = some (pcCase2BwdMerge mergeP))
    (hmrg : Meets w p mergeP ((arenaMergeSpec w).withCost fun x _ => Kmrg * (x.2.2.2.2.2.1.length + 1))) :
    Meets w p f ((pcCase2BwdMergeSpec w).withCost fun x _ => Kmrg * (x.uList.length + 1) + 90) := by
  sep_enter x with hctxV hnlen hvb hu_nd hu_lt hsH_len hsT_len hchains hdisj12 hdisj22
  have hncap_lt : x.nCap < 2 ^ w := hctxV.2.2.2.2.2.2.1
  have hw1 : 1 < 2 ^ w := hctxV.2.2.2.2.2.2.2.2.1
  sep_apply (show pcReadOnly x.c x.G x.Grev x.dEff x.lam =
    Assn.list x.c.ctx (x.c.toList x.G x.dEff x.lam) *
    wadjNat x.c.oG x.c.bG x.c.wtG x.G * wadjNat x.c.oRev x.c.bRev x.c.wtRev x.Grev from rfl)
  sep_apply (show pcArena x.c x.nCap x.mCap x.state x.pis x.nexts x.heads x.tails x.reps x.edges x.tankPtr =
    Assn.list x.c.piArr (x.pis ++ List.replicate (x.nCap - x.pis.length) 0) *
    Assn.list x.c.nextArr x.nexts * Assn.list x.c.headArr x.heads *
    Assn.list x.c.tailArr x.tails * Assn.list x.c.repArr x.reps *
    Assn.list x.c.edgeU (x.edges.map (·.1) ++ List.replicate (x.mCap - x.edges.length) 0) *
    Assn.list x.c.edgeV (x.edges.map (·.2.1) ++ List.replicate (x.mCap - x.edges.length) 0) *
    Assn.list x.c.edgeW (x.edges.map (·.2.2) ++ List.replicate (x.mCap - x.edges.length) 0) *
    Assn.list x.state [x.pis.length, x.edges.length, x.tankPtr] from rfl)
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  have hnextArr_v : nextArr = x.c.nextArr := by simpa [PcCtx.toList] using hnextArr
  have hheadArr_v : headArr = x.c.headArr := by simpa [PcCtx.toList] using hheadArr
  have htailArr_v : tailArr = x.c.tailArr := by simpa [PcCtx.toList] using htailArr
  have huBuf_v : uBuf = x.uBuf := by simpa using huBuf
  have huLen_v : uLen = x.uList.length := by simpa using huLen
  have hsavedH_v : savedH = x.savedH := by simpa using hsavedH
  have hsavedT_v : savedT = x.savedT := by simpa using hsavedT
  subst hnextArr_v; subst hheadArr_v; subst htailArr_v
  subst huBuf_v; subst huLen_v; subst hsavedH_v; subst hsavedT_v
  sep_step from (x.G.n, x.nCap, x.nexts, x.heads, x.tails, x.uList, x.sHList, x.sTList, x.buckets1, x.buckets2)
  rename MergeRes => mres
  have hm1 : mres.nexts.length = x.nCap := by assumption
  have hm2 : ValidBuckets x.G.n mres.nexts mres.heads mres.tails
      (fun v => if v ∈ x.uList then x.buckets1 v ++ x.buckets2 v else x.buckets1 v) := by assumption
  have hm3 : ∀ z < x.nCap, (∀ v ∈ x.uList, z ∉ x.buckets1 v) →
      mres.nexts.getD z 0 = x.nexts.getD z 0 := by assumption
  sep_apply (show Assn.list x.c.ctx (x.c.toList x.G x.dEff x.lam) *
    wadjNat x.c.oG x.c.bG x.c.wtG x.G * wadjNat x.c.oRev x.c.bRev x.c.wtRev x.Grev =
    pcReadOnly x.c x.G x.Grev x.dEff x.lam from rfl)
  sep_apply (show Assn.list x.c.piArr (x.pis ++ List.replicate (x.nCap - x.pis.length) 0) *
    Assn.list x.c.nextArr mres.nexts * Assn.list x.c.headArr mres.heads *
    Assn.list x.c.tailArr mres.tails * Assn.list x.c.repArr x.reps *
    Assn.list x.c.edgeU (x.edges.map (·.1) ++ List.replicate (x.mCap - x.edges.length) 0) *
    Assn.list x.c.edgeV (x.edges.map (·.2.1) ++ List.replicate (x.mCap - x.edges.length) 0) *
    Assn.list x.c.edgeW (x.edges.map (·.2.2) ++ List.replicate (x.mCap - x.edges.length) 0) *
    Assn.list x.state [x.pis.length, x.edges.length, x.tankPtr] =
    pcArena x.c x.nCap x.mCap x.state x.pis mres.nexts mres.heads mres.tails x.reps x.edges x.tankPtr from rfl)
  refine SE.ret (EvalsTo.const (by omega)) rfl rfl ?_
  refine le_trans ?_ (Assn.mul_le_mul_of_le (Assn.le_iSup_of mres le_rfl) le_rfl)
  dsimp only [argRegs, List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.getD_some, Expr.size]
  sep_entail

/-- Stage 3 of Case 2 (backward): runs `largeP` on `BoutBar = A \ BoutPrev` (child 0: `HoutBar`),
emits outer inter-layer edges via `interFwdWrapP`, and merges `U = Bout ∪ Bin`'s buckets back via
`mergeWrapP`. -/
wram_def pcCase2BwdStage3 (largeP interFwdWrapP mergeWrapP : ℕ)
    (ctx, state, ssBase, lenA, degA, framePtr, rec8, uRec) {
  bOutPrev := mem[rec8 + 2]
  lenOutPrev := mem[rec8 + 3]
  x := largeP(ctx, state, ssBase, lenA, degA, framePtr, bOutPrev, lenOutPrev)
  x := interFwdWrapP(ctx, state, ssBase, rec8)
  x := mergeWrapP(ctx, uRec)
  return 0
}

structure Case2BwdS3In where
  recIn : PcRecIn
  u : ℕ
  prep : Case2PrepOut
  s1 : Case2BwdS1Out recIn.G recIn.dEff recIn.lam
  uList : List ℕ
  preCost2 : ℕ

def pcCase2BwdStage3Spec (w K Kpre2 N : ℕ) : Spec Case2BwdS3In where
  pre := fun x args =>
    let r := x.recIn
    let io := iOut r.G r.A x.u (r.dEff : ℝ) (r.lam : ℝ)
    let ii := iIn r.G r.A x.u (r.dEff : ℝ) (r.lam : ℝ)
    let Bout := outBall r.G r.A x.u (r.dEff : ℝ) io
    let BoutPrev := outBall r.G r.A x.u (r.dEff : ℝ) (io - 1)
    let Bin := inBall r.G r.A x.u (r.dEff : ℝ) ii
    let BinPrev := inBall r.G r.A x.u (r.dEff : ℝ) (ii - 1)
    let S2 := Bout ∩ (r.A \ BinPrev)
    let M := Bout ∩ Bin
    let Vmid := midVertices x.prep.parOutFn x.prep.parInFn x.u Bout Bin
    let U := Bout ∪ Bin
    let bOut := r.tankPtr0 + 8
    let bOutPrev := bOut + Bout.card
    let bIn := bOutPrev + Bout.card + Bout.card
    let bInPrev := bIn + Bin.card
    let usedPrep := 12 + 6 * Bout.card + 5 * Bin.card
    let out1 := x.s1.out1
    let used1 := usedPrep + 4 + Bout.card + out1.tankUsed
    let uRec := r.tankPtr0 + used1
    let uBuf := uRec + 4
    let savedH := uBuf + Bout.card + Bin.card
    let savedT := savedH + U.card
    let usedUD := 4 + Bout.card + Bin.card + 2 * U.card
    let used2 := used1 + usedUD
    let nMidLo := (r.pis0 ++ out1.newPis).length
    let nMidHi := (r.pis0 ++ out1.newPis ++ x.prep.midList).length
    let eMid := midAllEdges r.G nMidLo x.prep.midList x.prep.midList.length
    let reps2 := midRepsArr out1.reps1 nMidLo x.prep.midList x.prep.mList x.prep.mList.length
    let buckets2 := midBuckets nMidLo x.prep.midList out1.buckets1 x.prep.midList.length
    let eInner := interRangeEdges r.G (r.pis0 ++ out1.newPis ++ x.prep.midList) reps2 Bout Bin nMidLo (nMidHi - nMidLo)
    let headsDet := (List.range r.G.n).map fun v => if v ∈ x.uList then 0 else x.s1.midRes.heads.getD v 0
    let tailsDet := (List.range r.G.n).map fun v => if v ∈ x.uList then 0 else x.s1.midRes.tails.getD v 0
    let sHList := x.uList.map fun v => x.s1.midRes.heads.getD v 0
    let sTList := x.uList.map fun v => x.s1.midRes.tails.getD v 0
    let r1 : PcRecIn := {
      G := r.G, Grev := r.Grev, dEff := r.dEff, lam := r.lam,
      nCap := r.nCap, mCap := r.mCap, c := r.c, state := r.state,
      ssBase := r.framePtr, framePtr := r.framePtr + 3 * r.G.n,
      A := S2, pis0 := r.pis0, nexts0 := r.nexts0, heads0 := r.heads0,
      tails0 := r.tails0, reps0 := r.reps0, buckets0 := r.buckets0,
      edges0 := r.edges0, tankPtr0 := r.tankPtr0 + usedPrep + 4 + Bout.card,
      tankRem0 := r.tankRem0 - (usedPrep + 4 + Bout.card), budget := 0 }
    ⌜args = [r.c.ctx, r.state, r.ssBase, r.A.card, r.G.degSum r.A, r.framePtr, r.tankPtr0, uRec] ∧
      PcRecPrePure w K r [r.c.ctx, r.state, r.ssBase, r.A.card, r.G.degSum r.A, r.framePtr] ∧
      r.A.card = N ∧ 2 ≤ r.A.card ∧ x.u ∈ r.A ∧
      ¬ (r.G.degSum Bout ≤ r.G.degSum Bin) ∧
      ¬ ((r.G.degSum Bin : ℝ) < (1 - eps (r.lam : ℝ)) * (r.G.degSum r.A : ℝ)) ∧
      x.prep.prevOutL.Nodup ∧ x.prep.prevOutL.toFinset = BoutPrev ∧ x.prep.prevOutL.length = BoutPrev.card ∧
      x.prep.mList.Nodup ∧ x.prep.mList.toFinset = M ∧ x.prep.mList.length = M.card ∧
      x.prep.midList.Nodup ∧ x.prep.midList.toFinset = Vmid ∧ x.prep.midList.length = Vmid.card ∧
      (r.G.induce Bout).IsSPT x.u x.prep.parOutFn ∧ IsParentTree x.prep.parOutFn x.u Bout ∧
      ((r.G.induce Bin).reverse).IsSPT x.u x.prep.parInFn ∧ IsParentTree x.prep.parInFn x.u Bin ∧
      x.uList.Nodup ∧ x.uList.toFinset = U ∧ x.uList.length = U.card ∧
      PcRecPostPure K r1 [r.c.ctx, r.state, r.framePtr, S2.card, r.G.degSum S2, r.framePtr + 3 * r.G.n] 0 out1 ∧
      x.s1.midRes.nexts.length = r.nCap ∧
      ValidBuckets r.G.n x.s1.midRes.nexts x.s1.midRes.heads x.s1.midRes.tails buckets2 ∧
      (∀ u' < r.G.n, ∀ z ∈ buckets2 u', z < nMidHi) ∧
      (∀ z < nMidLo, (∀ v ∈ x.prep.midList, z ∉ out1.buckets1 v) →
        x.s1.midRes.nexts.getD z 0 = out1.nexts1.getD z 0) ∧
      used2 ≤ r.tankRem0 ∧
      x.preCost2 ≤ Kpre2 * (Nat.log 2 r.G.n + 1) * (r.G.degSum Bout + r.G.degSum Bin + 1)⌝ *
      pcReadOnly r.c r.G r.Grev r.dEff r.lam *
      pcScratch r.c r.G.n *
      pcArena r.c r.nCap r.mCap r.state (r.pis0 ++ out1.newPis ++ x.prep.midList)
        x.s1.midRes.nexts headsDet tailsDet reps2
        (r.edges0 ++ out1.newEdges ++ eMid ++ eInner) (r.tankPtr0 + used2) *
      sparseSet r.ssBase r.G.n r.A *
      Assn.list r.framePtr (List.replicate (r.A.card * (3 * r.G.n)) 0) *
      Assn.list r.tankPtr0 [bOut, Bout.card, bOutPrev, BoutPrev.card, bIn, Bin.card, bInPrev, BinPrev.card] *
      Assn.list bOutPrev x.prep.prevOutL *
      Assn.list uRec [uBuf, U.card, savedH, savedT] *
      Assn.list uBuf x.uList *
      Assn.list savedH sHList *
      Assn.list savedT sTList *
      Assn.list (r.tankPtr0 + used2) (List.replicate (r.tankRem0 - used2) 0) *
      Assn.credits ((r.budget - x.preCost2 - pcRecCharge K r.G r.dEff r.lam out1.chs S2 : ℕ) : ℤ)
  post := fun x args ret => ⨆ (out : PcRecOut x.recIn.G x.recIn.dEff x.recIn.lam),
    let r := x.recIn
    let io := iOut r.G r.A x.u (r.dEff : ℝ) (r.lam : ℝ)
    let ii := iIn r.G r.A x.u (r.dEff : ℝ) (r.lam : ℝ)
    let Bout := outBall r.G r.A x.u (r.dEff : ℝ) io
    let Bin := inBall r.G r.A x.u (r.dEff : ℝ) ii
    let usedPrep := 12 + 6 * Bout.card + 5 * Bin.card
    let used1 := usedPrep + 4 + Bout.card + x.s1.out1.tankUsed
    let uRec := r.tankPtr0 + used1
    ⌜args = [r.c.ctx, r.state, r.ssBase, r.A.card, r.G.degSum r.A, r.framePtr, r.tankPtr0, uRec] ∧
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

private theorem pcCase2BwdStage3_credit_nat
    {K Kpre2 Klg Kif Kmrg logN degO degI degA cardO cardI cardOP cardU revD nI_out nI_in preCost2 : ℕ}
    (hK : Kpre2 + 2 * Klg + 3 * Kif + 4 * Kmrg + 360 ≤ K)
    (hlogN : 1 ≤ logN)
    (hcardO : cardO ≤ degO + 1) (hcardI : cardI ≤ degI + 1)
    (hcardOP : cardOP ≤ cardO) (hcardU : cardU ≤ cardO + cardI)
    (hrevD : revD ≤ degO)
    (hpre2 : preCost2 ≤ Kpre2 * logN * (degO + degI + 1)) :
    preCost2 + Klg * (cardOP + 1) + (Kif * (cardOP + revD + nI_out) + 160) +
      (Kmrg * (cardU + 1) + 90) + 110 ≤
    K * logN * (degO + degI + degA + nI_out + nI_in + 1) := by
  set S := degO + degI + degA + nI_out + nI_in + 1
  have hS : 1 ≤ S := by omega
  have hpre : preCost2 ≤ Kpre2 * logN * S :=
    le_trans hpre2 (Nat.mul_le_mul_left _ (by omega))
  have h1 : Klg * (cardOP + 1) ≤ 2 * Klg * logN * S := by
    have : Klg * (cardOP + 1) ≤ 2 * Klg * S := by
      calc _ ≤ Klg * (2 * S) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * Klg * S := by ring
    exact le_trans this (mul_le_mul_log hlogN)
  have h2 : Kif * (cardOP + revD + nI_out) ≤ 3 * Kif * logN * S := by
    have : Kif * (cardOP + revD + nI_out) ≤ 3 * Kif * S := by
      calc _ ≤ Kif * (3 * S) := Nat.mul_le_mul_left _ (by omega)
        _ = 3 * Kif * S := by ring
    exact le_trans this (mul_le_mul_log hlogN)
  have h3 : Kmrg * (cardU + 1) ≤ 4 * Kmrg * logN * S := by
    have : Kmrg * (cardU + 1) ≤ 4 * Kmrg * S := by
      calc _ ≤ Kmrg * (4 * S) := Nat.mul_le_mul_left _ (by omega)
        _ = 4 * Kmrg * S := by ring
    exact le_trans this (mul_le_mul_log hlogN)
  have h360 : 360 ≤ 360 * logN * S := le_mul_log_S hlogN hS
  have hmulK : (Kpre2 + 2 * Klg + 3 * Kif + 4 * Kmrg + 360) * logN * S ≤ K * logN * S :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hK)
  have hexp : (Kpre2 + 2 * Klg + 3 * Kif + 4 * Kmrg + 360) * logN * S =
      Kpre2 * logN * S + 2 * Klg * logN * S + 3 * Kif * logN * S +
      4 * Kmrg * logN * S + 360 * logN * S := by ring
  omega

attribute [local irreducible] wadjNat offsets targets wTargetsNat outAdj scatterPrefix midVertices dijState sparseSet pcReadOnly pcScratch pcArena in
theorem pcCase2BwdStage3_meets {w K Kpre2 N : ℕ} {p : Program}
    {f largeP interFwdWrapP mergeWrapP Klg Kif Kmrg : ℕ}
    (hp : p.procs[f]? = some (pcCase2BwdStage3 largeP interFwdWrapP mergeWrapP))
    (hlg : Meets w p largeP ((pcRunLargeChildSpec w K N).withCost fun x _ => Klg * (x.prevList.length + 1)))
    (hif : Meets w p interFwdWrapP ((pcCase2BwdAddInterFwdSpec w).withCost fun x _ =>
      Kif * (x.prevOutL.length + revDegPrefix x.Grev x.prevOutL x.prevOutL.length +
        (interFwdEdges x.Grev x.buckets x.A x.reps x.prevOutL x.prevOutL.length).length) + 160))
    (hmrg : Meets w p mergeWrapP ((pcCase2BwdMergeSpec w).withCost fun x _ => Kmrg * (x.uList.length + 1) + 90))
    (hK : Kpre2 + 2 * Klg + 3 * Kif + 4 * Kmrg + 360 ≤ K) :
    Meets w p f (pcCase2BwdStage3Spec w K Kpre2 N) := by
  sep_enter ⟨r, u, prep, s1, uList, preCost2⟩
    with hpre hcardN hcard2 huA hbwd hcase2 hpO_nd hpO_set hpO_len hm_nd hm_set hm_len
      hmid_nd hmid_set hmid_len hsptO hptO hsptI hptI hu_nd hu_set hu_len
      hout1_post hmid_nlen hmid_vb hmid_blt hmid_pres hused2_le hpre2
  have hctxV := hpre.2.1
  have hAsub := hpre.2.2.1
  have hbuck_lt0 := hpre.2.2.2.2.2.2.1
  have hbuck_nil0 := hpre.2.2.2.2.2.2.2.1
  have hss_lt := hpre.2.2.2.2.2.2.2.2.1
  have hfp_lt := hpre.2.2.2.2.2.2.2.2.2.1
  have htank_lt := hpre.2.2.2.2.2.2.2.2.2.2.1
  have hboundAll := hpre.2.2.2.2.2.2.2.2.2.2.2
  have hGval : r.G.IsValid := hctxV.1
  have hGnn : r.G.IsNonneg := hctxV.2.1
  have hGrev : SameGraph r.Grev r.G.reverse := hctxV.2.2.1
  have hlam_pos : (0 : ℝ) < (r.lam : ℝ) := hctxV.lam_pos_real
  have hd_nn : (0 : ℝ) ≤ (r.dEff : ℝ) := Nat.cast_nonneg r.dEff
  have hu_lt : u < r.G.n := Finset.mem_range.1 (hAsub huA)
  have hncap_lt : r.nCap < 2 ^ w := hctxV.2.2.2.2.2.2.1
  have hw1 : 1 < 2 ^ w := hctxV.2.2.2.2.2.2.2.2.1
  set io := iOut r.G r.A u (r.dEff : ℝ) (r.lam : ℝ)
  set ii := iIn r.G r.A u (r.dEff : ℝ) (r.lam : ℝ)
  set Bout := outBall r.G r.A u (r.dEff : ℝ) io
  set BoutPrev := outBall r.G r.A u (r.dEff : ℝ) (io - 1)
  set Bin := inBall r.G r.A u (r.dEff : ℝ) ii
  set BinPrev := inBall r.G r.A u (r.dEff : ℝ) (ii - 1)
  set BoutBar := r.A \ BoutPrev
  set S2 := Bout ∩ (r.A \ BinPrev)
  set M := Bout ∩ Bin
  set Vmid := midVertices prep.parOutFn prep.parInFn u Bout Bin
  set U := Bout ∪ Bin
  set out1 := s1.out1
  have hBout_sub : Bout ⊆ r.A := outBall_subset_of_mem huA
  have hBoutPrev_sub : BoutPrev ⊆ Bout := outBall_mono hd_nn (Nat.sub_le io 1)
  have hBoutPrev_sub_A : BoutPrev ⊆ r.A := Finset.Subset.trans hBoutPrev_sub hBout_sub
  have hBin_sub : Bin ⊆ r.A := inBall_subset_of_mem huA
  have hBinPrev_sub : BinPrev ⊆ Bin := inBall_mono hd_nn (Nat.sub_le ii 1)
  have hBoutBar_sub_A : BoutBar ⊆ r.A := Finset.sdiff_subset
  have hBoutBar_sub : BoutBar ⊆ Finset.range r.G.n := Finset.Subset.trans hBoutBar_sub_A hAsub
  have hS2_sub : S2 ⊆ r.A := Finset.Subset.trans Finset.inter_subset_left hBout_sub
  have hVmid_sub : Vmid ⊆ U := midVertices_subset_union hptO hptI
  have hM_sub_Vmid : M ⊆ Vmid := inter_subset_midVertices _ _ _ _ _
  have hU_sub_A : U ⊆ r.A := Finset.union_subset hBout_sub hBin_sub
  have hBout_c : Bout.card ≤ r.G.degSum Bout + 1 := card_outBall_le_degSum_add_one hGval
  have hBin_c : Bin.card ≤ r.G.degSum Bin + 1 := card_inBall_le_degSum_add_one hGval
  have hBoutPrev_c : BoutPrev.card ≤ Bout.card := Finset.card_le_card hBoutPrev_sub
  have hU_c : U.card ≤ Bout.card + Bin.card := Finset.card_union_le Bout Bin
  have hBoutBar_lt : BoutBar.card < N := by rw [← hcardN]; exact card_sdiff_outBall_lt huA hu_lt hd_nn
  set usedPrep := 12 + 6 * Bout.card + 5 * Bin.card
  set used1 := usedPrep + 4 + Bout.card + out1.tankUsed
  set uRecPtr := r.tankPtr0 + used1
  set uBufPtr := uRecPtr + 4
  set savedHPtr := uBufPtr + Bout.card + Bin.card
  set savedTPtr := savedHPtr + U.card
  set usedUD := 4 + Bout.card + Bin.card + 2 * U.card
  set used2 := used1 + usedUD
  set nMidLo := (r.pis0 ++ out1.newPis).length
  set nMidHi := (r.pis0 ++ out1.newPis ++ prep.midList).length
  set pisMid := r.pis0 ++ out1.newPis ++ prep.midList
  set eMid := midAllEdges r.G nMidLo prep.midList prep.midList.length
  set reps2 := midRepsArr out1.reps1 nMidLo prep.midList prep.mList prep.mList.length
  set buckets2 := midBuckets nMidLo prep.midList out1.buckets1 prep.midList.length
  set eInner := interRangeEdges r.G pisMid reps2 Bout Bin nMidLo (nMidHi - nMidLo)
  set headsDet := (List.range r.G.n).map fun v => if v ∈ uList then 0 else s1.midRes.heads.getD v 0
  set tailsDet := (List.range r.G.n).map fun v => if v ∈ uList then 0 else s1.midRes.tails.getD v 0
  set sHList := uList.map fun v => s1.midRes.heads.getD v 0
  set sTList := uList.map fun v => s1.midRes.tails.getD v 0
  set bucketsDet : ℕ → List ℕ := fun v => if v ∈ uList then [] else buckets2 v
  set Pmid := compactInduce r.G Vmid M
  set HinTilde := pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) out1.chs [] S2
  set Hout := layeredProj (r.G.induce r.A) [Pmid, HinTilde]
  have hout1_slice : ArenaSlice r.G S2 r.pis0.length out1.newPis out1.newEdges r.buckets0
      out1.buckets1 r.reps0 out1.reps1 HinTilde out1.σ := hout1_post.2.2.1
  have hHin_inv := pathCoverAt_invariants hGval hGnn hd_nn hlam_pos out1.chs [] S2
    (Finset.Subset.trans hS2_sub hAsub)
  have hmidSpec := midGraph_arena_spec hGval hGnn hmid_nd hmid_set hm_nd hm_set hM_sub_Vmid
    (Finset.Subset.trans hVmid_sub (Finset.Subset.trans hU_sub_A hAsub))
    (r.pis0.length + HinTilde.graph.n) out1.buckets1 hout1_slice.2.2.2.2.2.2.1
  have hPmid_len : prep.midList.length = Pmid.graph.n := hmidSpec.1
  have hnMidLo_eq : nMidLo = r.pis0.length + HinTilde.graph.n := by
    dsimp only [nMidLo]; rw [List.length_append, hout1_slice.1]
  have hsub_mid : nMidHi - nMidLo = Pmid.graph.n := by
    have h1 : nMidHi = nMidLo + prep.midList.length := List.length_append ..
    rw [h1, hPmid_len]; omega
  have hinner := layer2_bwd_inner_and_slice hGval hGnn hAsub hBout_sub hBin_sub hBinPrev_sub
    hM_sub_Vmid hVmid_sub hHin_inv rfl hbuck_nil0 hmid_nd hmid_set hm_nd hm_set hout1_slice
  have hHout_inv := hinner.1
  have heMid_m : eMid.length = Pmid.graph.m := by dsimp only [eMid]; rw [hnMidLo_eq]; exact hinner.2.1
  have heInner_m : eInner.length = (layeredInterEdges (r.G.induce r.A) [Pmid, HinTilde]).length := by
    dsimp only [eInner, reps2]; rw [hsub_mid, hnMidLo_eq]; exact hinner.2.2.2.1
  have hsliceOut : ArenaSlice r.G U r.pis0.length (out1.newPis ++ prep.midList)
      (out1.newEdges ++ eMid ++ eInner) r.buckets0 buckets2 r.reps0 reps2 Hout
      (swapBij Pmid.graph.n HinTilde.graph.n (fun x => prep.midList.idxOf ((Vmid.sort (· ≤ ·)).getD x 0)) out1.σ) := by
    dsimp only [eMid, eInner, reps2, buckets2]
    rw [hsub_mid, hnMidLo_eq]
    exact hinner.2.2.2.2
  have hHout_n : (out1.newPis ++ prep.midList).length = Hout.graph.n := hsliceOut.1
  have hHout_m : (out1.newEdges ++ eMid ++ eInner).length = Hout.graph.m := hsliceOut.edges_length
  have hu_lt : ∀ v ∈ uList, v < r.G.n := fun v hv =>
    Finset.mem_range.1 (hAsub (hU_sub_A (hu_set ▸ List.mem_toFinset.2 hv)))
  have hdet_vb_ch := validBuckets_detach hmid_vb (xs := uList)
  obtain ⟨chRoot, hpiv, hpO_ch, hpI_ch⟩ :
      ∃ ch : PathCoverChoices r.G (r.dEff : ℝ) (r.lam : ℝ),
        ch.pivot r.A = u ∧ ch.parOut r.A = prep.parOutFn ∧ ch.parIn r.A = prep.parInFn :=
    ⟨mkRootChoiceSpt hGnn (r.dEff : ℝ) (r.lam : ℝ) r.A u huA prep.parOutFn prep.parInFn hsptO hsptI,
     mkRootChoiceSpt_eqs hGnn (r.dEff : ℝ) (r.lam : ℝ) r.A u huA prep.parOutFn prep.parInFn hsptO hsptI⟩
  have hBout_eq : outBall r.G r.A u (r.dEff : ℝ) (iOut r.G r.A u (r.dEff : ℝ) (r.lam : ℝ)) = Bout := rfl
  have hBin_eq : inBall r.G r.A u (r.dEff : ℝ) (iIn r.G r.A u (r.dEff : ℝ) (r.lam : ℝ)) = Bin := rfl
  have hBinPrev_eq : inBall r.G r.A u (r.dEff : ℝ) (iIn r.G r.A u (r.dEff : ℝ) (r.lam : ℝ) - 1) = BinPrev := rfl
  have hBoutBar_eq : r.A \ outBall r.G r.A u (r.dEff : ℝ) (iOut r.G r.A u (r.dEff : ℝ) (r.lam : ℝ) - 1) = BoutBar := rfl
  have hS2_eq' : Bout ∩ (r.A \ BinPrev) = S2 := rfl
  have hPmid_eq : midGraph r.G prep.parOutFn prep.parInFn u Bout Bin = Pmid := rfl
  -- Read `bOutPrev, lenOutPrev` from `rec8`
  sep_step; sep_step
  have hbOutPrev_v : bOutPrev = r.tankPtr0 + 8 + Bout.card := by simpa using hbOutPrev
  have hlenOutPrev_v : lenOutPrev = BoutPrev.card := by simpa using hlenOutPrev
  subst hbOutPrev_v; subst hlenOutPrev_v
  -- 1. Call `largeP` on `BoutBar` (child 0: `HoutBar`)
  have hfp_carve : BoutBar.card * (3 * r.G.n) ≤ r.A.card * (3 * r.G.n) :=
    Nat.mul_le_mul_right _ (Finset.card_le_card hBoutBar_sub_A)
  sep_apply list_replicate_zero_carve r.framePtr (BoutBar.card * (3 * r.G.n))
    (r.A.card * (3 * r.G.n)) hfp_carve
  set logN := Nat.log 2 r.G.n + 1
  have hlogN : 1 ≤ logN := show 1 ≤ Nat.log 2 r.G.n + 1 by omega
  set cLG := Klg * (BoutPrev.card + 1)
  set b0 := r.budget - (preCost2 + cLG + 60 + pcRecCharge K r.G r.dEff r.lam out1.chs S2)
  let r0 : PcRecIn := {
    G := r.G, Grev := r.Grev, dEff := r.dEff, lam := r.lam,
    nCap := r.nCap, mCap := r.mCap, c := r.c, state := r.state,
    ssBase := r.ssBase, framePtr := r.framePtr,
    A := BoutBar, pis0 := pisMid, nexts0 := s1.midRes.nexts,
    heads0 := headsDet, tails0 := tailsDet, reps0 := reps2,
    buckets0 := bucketsDet, edges0 := r.edges0 ++ out1.newEdges ++ eMid ++ eInner,
    tankPtr0 := r.tankPtr0 + used2, tankRem0 := r.tankRem0 - used2, budget := b0 }
  have hr0_pre : PcRecPrePure w K r0
      [r.c.ctx, r.state, r0.ssBase, r0.A.card, r.G.degSum r0.A, r0.framePtr] := by
    refine ⟨rfl, hctxV, hBoutBar_sub, hmid_nlen, ?_, hdet_vb_ch.1, ?_, ?_,
      hss_lt, by dsimp only [r0]; omega, by dsimp only [r0]; omega, ?_⟩
    · dsimp only [r0, reps2]; rw [hnMidLo_eq]; exact hmidSpec.2.2.2.2.2.2.1
    · intro u' hu' z hz
      dsimp only [r0, bucketsDet] at hz
      split_ifs at hz
      · simp at hz
      · exact hmid_blt u' hu' z hz
    · intro v hv
      dsimp only [r0, bucketsDet]
      split_ifs with hmem
      · rfl
      · have hv_notU : v ∉ U := by rwa [← hu_set, List.mem_toFinset]
        rw [hsliceOut.2.2.2.2.2.1 v hv_notU]
        exact hbuck_nil0 v (hBoutBar_sub_A hv)
    · intro chs0
      have hcomb0 := case2Bwd_combine_eqs (K := K) hd_nn hAsub hcard2 chRoot hpiv hpO_ch hpI_ch
        chs0 out1.chs hbwd hcase2
      simp only [hBout_eq, hBin_eq, hBinPrev_eq, hBoutBar_eq, hS2_eq', hPmid_eq] at hcomb0
      have hb := hboundAll (combineChoices chRoot chs0 out1.chs)
      refine ⟨?_, ?_, ?_, ?_⟩
      · have h1 := hb.1; rw [hcomb0.1] at h1
        have hN : (layeredProj (r.G.induce r.A)
            [pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) chs0 [] BoutBar, Hout]).graph.n =
            (pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) chs0 [] BoutBar).graph.n + Hout.graph.n := by
          simp [layeredProj, layeredN]
        dsimp only [r0, pisMid]
        have hlen : (r.pis0 ++ out1.newPis ++ prep.midList).length = r.pis0.length + (out1.newPis ++ prep.midList).length := by
          simp [List.length_append]
        rw [hlen, hHout_n]; dsimp only [Hout, HinTilde] at hN ⊢; omega
      · have h1 := hb.2.1; rw [hcomb0.1] at h1
        have hM : (pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) chs0 [] BoutBar).graph.m + Hout.graph.m ≤
            (layeredProj (r.G.induce r.A)
              [pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) chs0 [] BoutBar, Hout]).graph.m := by
          simp [layeredProj, Graph.m, layeredIntraEdges, List.range_succ]
        dsimp only [r0]
        have hlen : (r.edges0 ++ out1.newEdges ++ eMid ++ eInner).length =
            r.edges0.length + (out1.newEdges ++ eMid ++ eInner).length := by
          simp [List.length_append]
        rw [hlen, hHout_m]; dsimp only [Hout, HinTilde] at hM ⊢; omega
      · have h1 := hb.2.2.1; rw [hcomb0.2.2.2.2.1] at h1
        have ht1 : out1.tankUsed ≤ pcTankCharge r.G r.dEff r.lam out1.chs S2 := hout1_post.2.2.2.2.2.2.2
        dsimp only [r0, used2, used1, usedUD, usedPrep]; omega
      · have h1 := hb.2.2.2; rw [hcomb0.2.2.2.2.2] at h1
        have htot := pcCase2BwdStage3_credit_nat (Kif := Kif) (Kmrg := Kmrg) (revD := 0)
          (degA := r.G.degSum r.A)
          (nI_out := (layeredInterEdges (r.G.induce r.A)
            [pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) chs0 [] BoutBar, Hout]).length)
          (nI_in := (layeredInterEdges (r.G.induce r.A) [Pmid, HinTilde]).length)
          hK hlogN hBout_c hBin_c hBoutPrev_c hU_c (by omega) hpre2
        dsimp only [r0, b0, cLG, logN, Hout, HinTilde] at htot h1 ⊢
        omega
  have hlg_len : BoutPrev.card = prep.prevOutL.length := hpO_len.symm
  have hlg_sub : prep.prevOutL.toFinset ⊆ r.A := by rw [hpO_set]; exact hBoutPrev_sub_A
  have hlg_eq : r0.A = r.A \ prep.prevOutL.toFinset := by dsimp only [r0]; rw [hpO_set]
  let lgIn : LargeChildIn := ⟨r0, r.A, prep.prevOutL⟩
  sep_step from lgIn
  rename PcRecOut _ _ _ => out0
  have hout0_post : PcRecPostPure K r0
      [r.c.ctx, r.state, r0.ssBase, BoutBar.card, r.G.degSum BoutBar, r0.framePtr] 0 out0 := by assumption
  sep_apply (list_replicate_zero_carve r.framePtr (BoutBar.card * (3 * r.G.n))
    (r.A.card * (3 * r.G.n)) hfp_carve).symm
  -- 2. Outer 2-layer bridge + Call `interFwdWrapP`
  have hout0_slice : ArenaSlice r.G BoutBar pisMid.length out0.newPis out0.newEdges
      bucketsDet out0.buckets1 reps2 out0.reps1
      (pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) out0.chs [] BoutBar) out0.σ := hout0_post.2.2.1
  set chsAll := combineChoices chRoot out0.chs out1.chs
  have hcombAll := case2Bwd_combine_eqs (K := K) hd_nn hAsub hcard2 chRoot hpiv hpO_ch hpI_ch
    out0.chs out1.chs hbwd hcase2
  simp only [hBout_eq, hBin_eq, hBinPrev_eq, hBoutBar_eq, hS2_eq', hPmid_eq] at hcombAll
  have hboundAct := hboundAll chsAll
  set HoutBar := pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) out0.chs [] BoutBar
  have hHoutBar_inv := pathCoverAt_invariants hGval hGnn hd_nn hlam_pos out0.chs [] BoutBar hBoutBar_sub
  have hmerge_disj12 : ∀ u' < r.G.n, ∀ v ∈ uList, ∀ z ∈ out0.buckets1 u', z ∉ buckets2 v := by
    intro u' hu' v hv z hz1 hz2
    have hz2_lt : z < nMidHi := hmid_blt v (hu_lt v hv) z hz2
    by_cases hu'B : u' ∈ BoutBar
    · obtain ⟨x, _, _, hz_ge⟩ := (hout0_slice.2.2.2.2.1 u' hu'B).2 z |>.1 hz1
      dsimp only [pisMid, nMidHi] at hz_ge hz2_lt; omega
    · rw [hout0_slice.2.2.2.2.2.1 u' hu'B] at hz1
      dsimp only [bucketsDet] at hz1
      split_ifs at hz1 with hu'm
      · simp at hz1
      · exact hmid_vb.2.2.2 u' hu' v (hu_lt v hv) (fun heq => hu'm (heq ▸ hv)) z hz1 hz2
  have houter := layer2_bwd_outer_and_slice hGval hGnn hGrev hAsub hBout_sub hBoutPrev_sub hBin_sub
    hu_set hpO_nd hpO_set hHoutBar_inv hHout_inv hsliceOut
    (by simpa only [pisMid, List.length_append, Nat.add_assoc] using hout0_slice) hmerge_disj12
  have hinter_perm := houter.2.1
  set eOuter := interFwdEdges r.Grev out0.buckets1 r.A out0.reps1 prep.prevOutL prep.prevOutL.length
  have heOuter_len : eOuter.length = (layeredInterEdges (r.G.induce r.A) [HoutBar, Hout]).length := by
    have hpe := hinter_perm.length_eq; simpa [castEdges, mapEdgeEnds] using hpe
  have hout0_m : out0.newEdges.length = HoutBar.graph.m := hout0_slice.edges_length
  have hmcap_if : (r.edges0 ++ out1.newEdges ++ eMid ++ eInner ++ out0.newEdges).length + eOuter.length ≤ r.mCap := by
    have hb := hboundAct.2.1; rw [hcombAll.1] at hb
    have hM_all : (layeredProj (r.G.induce r.A) [HoutBar, Hout]).graph.m =
        HoutBar.graph.m + Hout.graph.m + (layeredInterEdges (r.G.induce r.A) [HoutBar, Hout]).length := by
      simp [layeredProj, Graph.m, layeredIntraEdges, List.range_succ]; omega
    have hlen : (r.edges0 ++ out1.newEdges ++ eMid ++ eInner ++ out0.newEdges).length =
        r.edges0.length + (out1.newEdges ++ eMid ++ eInner).length + out0.newEdges.length := by
      simp [List.length_append, Nat.add_assoc]
    rw [hlen, hHout_m, hout0_m, heOuter_len]
    dsimp only [HoutBar, Hout, HinTilde] at hb hM_all ⊢
    omega
  have hpO_lt : ∀ v ∈ prep.prevOutL, v < r.G.n := fun v hv =>
    Finset.mem_range.1 (hAsub (hBoutPrev_sub_A (hpO_set ▸ List.mem_toFinset.2 hv)))
  let ifIn : BwdAddInterFwdIn := {
    G := r.G, Grev := r.Grev, dEff := r.dEff, lam := r.lam, nCap := r.nCap, mCap := r.mCap,
    c := r.c, state := r.state, ssBase := r.ssBase, rec8 := r.tankPtr0, A := r.A,
    pis := pisMid ++ out0.newPis, nexts := out0.nexts1, heads := out0.heads1, tails := out0.tails1,
    reps := out0.reps1, buckets := out0.buckets1,
    edges := r.edges0 ++ out1.newEdges ++ eMid ++ eInner ++ out0.newEdges,
    tankPtr := r.tankPtr0 + used2 + out0.tankUsed,
    bOut := r.tankPtr0 + 8, nOut := Bout.card, bOutPrev := r.tankPtr0 + 8 + Bout.card,
    bIn := r.tankPtr0 + 8 + Bout.card + Bout.card + Bout.card, nIn := Bin.card,
    bInPrev := r.tankPtr0 + 8 + Bout.card + Bout.card + Bout.card + Bin.card,
    lenInPrev := BinPrev.card, prevOutL := prep.prevOutL }
  sep_apply (show Assn.list r.tankPtr0
      [ifIn.bOut, ifIn.nOut, ifIn.bOutPrev, BoutPrev.card, ifIn.bIn, ifIn.nIn, ifIn.bInPrev, ifIn.lenInPrev] =
    Assn.list ifIn.rec8
      [ifIn.bOut, ifIn.nOut, ifIn.bOutPrev, ifIn.prevOutL.length, ifIn.bIn, ifIn.nIn, ifIn.bInPrev, ifIn.lenInPrev] by
      rw [hpO_len])
  have hout0_nlen : out0.nexts1.length = r.nCap := hout0_post.2.2.2.1
  have hout0_rlen : out0.reps1.length = r.G.n := hout0_slice.2.2.2.2.2.2.1
  have hout0_vb : ValidBuckets r.G.n out0.nexts1 out0.heads1 out0.tails1 out0.buckets1 := hout0_post.2.2.2.2.1
  sep_step from ifIn
  -- 3. Call `mergeWrapP`
  have hmerge_chains : ∀ j < uList.length,
      Chain out0.nexts1 (sHList.getD j 0) (sTList.getD j 0) (buckets2 (uList.getD j 0)) ∧
      (buckets2 (uList.getD j 0)).Nodup := by
    intro j hj
    have hvj_lt : uList.getD j 0 < r.G.n := hu_lt _ (by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj)
    refine ⟨(hdet_vb_ch.2 j hj hvj_lt).mono (by rw [hout0_nlen, hmid_nlen]) ?_,
      (hmid_vb.2.2.1 _ hvj_lt).2⟩
    intro z hz
    exact hout0_post.2.2.2.2.2.2.1 z (hmid_blt _ hvj_lt z hz) fun v hv => by
      dsimp only [r0, bucketsDet]; split_ifs
      · simp
      · have hv_notU : v ∉ U := by rwa [← hu_set, List.mem_toFinset]
        rw [hsliceOut.2.2.2.2.2.1 v hv_notU, hbuck_nil0 v (hBoutBar_sub_A hv)]; simp
  have hmerge_disj22 : ∀ v₁ ∈ uList, ∀ v₂ ∈ uList, v₁ ≠ v₂ →
      ∀ z ∈ buckets2 v₁, z ∉ buckets2 v₂ := fun v₁ hv₁ v₂ hv₂ hne =>
    hmid_vb.2.2.2 v₁ (hu_lt v₁ hv₁) v₂ (hu_lt v₂ hv₂) hne
  have hsH_len : sHList.length = uList.length := List.length_map ..
  have hsT_len : sTList.length = uList.length := List.length_map ..
  let mgIn : BwdMergeIn := {
    G := r.G, Grev := r.Grev, dEff := r.dEff, lam := r.lam, nCap := r.nCap, mCap := r.mCap,
    c := r.c, state := r.state, uRec := uRecPtr, uBuf := uBufPtr, savedH := savedHPtr, savedT := savedTPtr,
    pis := pisMid ++ out0.newPis, nexts := out0.nexts1, heads := out0.heads1, tails := out0.tails1,
    reps := out0.reps1,
    edges := r.edges0 ++ out1.newEdges ++ eMid ++ eInner ++ out0.newEdges ++ eOuter,
    tankPtr := r.tankPtr0 + used2 + out0.tankUsed,
    uList := uList, sHList := sHList, sTList := sTList,
    buckets1 := out0.buckets1, buckets2 := buckets2 }
  sep_apply (show Assn.list uRecPtr [uBufPtr, U.card, savedHPtr, savedTPtr] =
    Assn.list mgIn.uRec [mgIn.uBuf, mgIn.uList.length, mgIn.savedH, mgIn.savedT] by rw [hu_len])
  sep_step from mgIn
  rename MergeRes => mres
  have hmres_nlen : mres.nexts.length = r.nCap := by assumption
  have hmres_vb : ValidBuckets r.G.n mres.nexts mres.heads mres.tails
      (fun v => if v ∈ uList then out0.buckets1 v ++ buckets2 v else out0.buckets1 v) := by assumption
  have hmres_pres : ∀ z < r.nCap, (∀ v ∈ uList, z ∉ out0.buckets1 v) →
      mres.nexts.getD z 0 = out0.nexts1.getD z 0 := by assumption
  -- Repack and assemble `PcRecOut`
  set newPisAll := (out1.newPis ++ prep.midList) ++ out0.newPis
  set newEdgesAll := (out1.newEdges ++ eMid ++ eInner) ++ out0.newEdges ++ eOuter
  set usedAll := used2 + out0.tankUsed
  have hpis_assoc : pisMid ++ out0.newPis = r.pis0 ++ newPisAll := by
    simp [pisMid, newPisAll, List.append_assoc]
  have hedges_assoc : r.edges0 ++ out1.newEdges ++ eMid ++ eInner ++ out0.newEdges ++ eOuter =
      r.edges0 ++ newEdgesAll := by
    simp [newEdgesAll, List.append_assoc]
  sep_apply (show pcArena r.c r.nCap r.mCap r.state (pisMid ++ out0.newPis) mres.nexts mres.heads mres.tails out0.reps1
      (r.edges0 ++ out1.newEdges ++ eMid ++ eInner ++ out0.newEdges ++ eOuter)
      (r.tankPtr0 + used2 + out0.tankUsed) =
    pcArena r.c r.nCap r.mCap r.state (r.pis0 ++ newPisAll) mres.nexts mres.heads mres.tails out0.reps1
      (r.edges0 ++ newEdgesAll) (r.tankPtr0 + usedAll) by
      rw [hpis_assoc, hedges_assoc, show r.tankPtr0 + used2 + out0.tankUsed = r.tankPtr0 + usedAll by omega])
  sep_apply (show Assn.list (r.tankPtr0 + used2 + out0.tankUsed)
      (List.replicate (r.tankRem0 - used2 - out0.tankUsed) 0) =
    Assn.list (r.tankPtr0 + usedAll) (List.replicate (r.tankRem0 - usedAll) 0) by
      rw [show r.tankPtr0 + used2 + out0.tankUsed = r.tankPtr0 + usedAll by omega,
        show r.tankRem0 - used2 - out0.tankUsed = r.tankRem0 - usedAll by omega])
  let σMid := fun x => prep.midList.idxOf ((Vmid.sort (· ≤ ·)).getD x 0)
  let σOut := swapBij Pmid.graph.n HinTilde.graph.n σMid out1.σ
  let σAll := swapBij HoutBar.graph.n Hout.graph.n out0.σ σOut
  let outAll : PcRecOut r.G r.dEff r.lam := {
    chs := chsAll, σ := σAll, newPis := newPisAll,
    nexts1 := mres.nexts, heads1 := mres.heads, tails1 := mres.tails,
    reps1 := out0.reps1,
    buckets1 := fun v => if v ∈ uList then out0.buckets1 v ++ buckets2 v else out0.buckets1 v,
    newEdges := newEdgesAll, tankUsed := usedAll }
  have hbuck_lt_all : ∀ u' < r.G.n, ∀ z ∈ outAll.buckets1 u', z < (r.pis0 ++ newPisAll).length := by
    intro u' hu' z hz; dsimp only [outAll] at hz; split_ifs at hz with hu'm
    · rcases List.mem_append.1 hz with h0 | h2
      · rw [← hpis_assoc]; exact hout0_post.2.2.2.2.2.1 u' hu' z h0
      · have hlt := hmid_blt u' hu' z h2
        rw [← hpis_assoc]; dsimp only [nMidHi, pisMid] at hlt ⊢; rw [List.length_append]; omega
    · rw [← hpis_assoc]; exact hout0_post.2.2.2.2.2.1 u' hu' z hz
  have hnexts_pres : ∀ z < r.pis0.length, (∀ v ∈ r.A, z ∉ r.buckets0 v) →
      mres.nexts.getD z 0 = r.nexts0.getD z 0 := by
    intro z hz hnot
    have hz_cap : z < r.nCap := by have := hboundAct.1; omega
    have h1 := hout1_post.2.2.2.2.2.2.1 z hz fun v hv => hnot v (hS2_sub hv)
    have h2 := hmid_pres z (by simp only [nMidLo, List.length_append]; omega) fun v hv hmem => by
      have hvV : v ∈ Vmid := hmid_set ▸ List.mem_toFinset.2 hv
      have hvA : v ∈ r.A := hU_sub_A (hVmid_sub hvV)
      by_cases hv2 : v ∈ S2
      · obtain ⟨x, _, _, hzeq⟩ := (hout1_slice.2.2.2.2.1 v hv2).2 z |>.1 hmem
        omega
      · rw [hout1_slice.2.2.2.2.2.1 v hv2] at hmem; exact hnot v hvA hmem
    have h3 := hout0_post.2.2.2.2.2.2.1 z (by rw [show pisMid.length = r.pis0.length + out1.newPis.length + prep.midList.length by simp only [pisMid, List.length_append]]; omega) fun v hv => by
      dsimp only [r0, bucketsDet]; split_ifs
      · simp
      · rename_i hv_nu
        have hv_notU : v ∉ U := by rwa [← hu_set, List.mem_toFinset]
        rw [hsliceOut.2.2.2.2.2.1 v hv_notU]
        exact hnot v (hBoutBar_sub_A hv)
    have h4 := hmres_pres z hz_cap fun v hv hmem => by
      by_cases hvB : v ∈ BoutBar
      · obtain ⟨x, _, _, hzeq⟩ := (hout0_slice.2.2.2.2.1 v hvB).2 z |>.1 hmem
        simp only [pisMid, List.length_append] at hzeq; omega
      · rw [hout0_slice.2.2.2.2.2.1 v hvB] at hmem
        dsimp only [bucketsDet] at hmem; simp [hv] at hmem
    rw [h4, h3, h2, h1]
  have htank_all : usedAll ≤ pcTankCharge r.G r.dEff r.lam chsAll r.A := by
    have ht1 : out1.tankUsed ≤ pcTankCharge r.G r.dEff r.lam out1.chs S2 := hout1_post.2.2.2.2.2.2.2
    have ht0 : out0.tankUsed ≤ pcTankCharge r.G r.dEff r.lam out0.chs BoutBar := hout0_post.2.2.2.2.2.2.2
    have hcombT := hcombAll.2.2.2.2.1
    have hfixed : 12 + 6 * Bout.card + 5 * Bin.card + 4 + Bout.card + (4 + Bout.card + Bin.card + 2 * U.card) ≤
        64 * (r.G.degSum Bout + r.G.degSum Bin + r.G.degSum r.A + 1) := by
      have h1 := hBout_c; have h2 := hBin_c; have h3 := hU_c; omega
    calc usedAll
        = (12 + 6 * Bout.card + 5 * Bin.card + 4 + Bout.card + (4 + Bout.card + Bin.card + 2 * U.card)) +
            out0.tankUsed + out1.tankUsed := by
          dsimp only [usedAll, used2, used1, usedUD, usedPrep]; ring
      _ ≤ 64 * (r.G.degSum Bout + r.G.degSum Bin + r.G.degSum r.A + 1) +
            pcTankCharge r.G r.dEff r.lam out0.chs BoutBar +
            pcTankCharge r.G r.dEff r.lam out1.chs S2 := by
          exact Nat.add_le_add (Nat.add_le_add hfixed ht0) ht1
      _ = pcTankCharge r.G r.dEff r.lam chsAll r.A := hcombT.symm
  have hpostAll : PcRecPostPure K r
      [r.c.ctx, r.state, r.ssBase, r.A.card, r.G.degSum r.A, r.framePtr] 0 outAll :=
    ⟨rfl, rfl, by rw [hcombAll.1]; exact houter.2.2, hmres_nlen, hmres_vb, hbuck_lt_all, hnexts_pres, htank_all⟩
  refine SE.ret (EvalsTo.const (by omega)) rfl rfl ?_
  refine le_trans ?_ (Assn.mul_le_mul_of_le (Assn.le_iSup_of outAll le_rfl) le_rfl)
  dsimp only [argRegs, List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.getD_some, Expr.size, outAll, lgIn, ifIn, mgIn, r0, uRecPtr, used1, usedPrep, out1]
  sep_entail
  · -- Credit arithmetic via `pcCase2BwdStage3_credit_nat`
    have hrevD_le : revDegPrefix r.Grev prep.prevOutL prep.prevOutL.length ≤ r.G.degSum Bout := by
      have h1 : revDegPrefix r.Grev prep.prevOutL prep.prevOutL.length =
          revDegPrefix r.G.reverse prep.prevOutL prep.prevOutL.length :=
        sameGraph_revDegPrefix_eq hGrev prep.prevOutL prep.prevOutL.length
      rw [h1]
      unfold revDegPrefix
      rw [List.take_length, ← List.sum_toFinset _ hpO_nd, hpO_set]
      calc ∑ v ∈ BoutPrev, r.G.reverse.outDeg v
          = ∑ v ∈ BoutPrev, r.G.inDeg v := by
            refine Finset.sum_congr rfl fun v _ => outDeg_reverse r.G v
        _ ≤ ∑ v ∈ BoutPrev, r.G.deg v := Finset.sum_le_sum fun v _ => by unfold Graph.deg; omega
        _ ≤ r.G.degSum Bout := Finset.sum_le_sum_of_subset hBoutPrev_sub
    have htot := pcCase2BwdStage3_credit_nat (K := K) (Kpre2 := Kpre2) (Klg := Klg) (Kif := Kif) (Kmrg := Kmrg)
      (degA := r.G.degSum r.A)
      (nI_out := (layeredInterEdges (r.G.induce r.A) [HoutBar, Hout]).length)
      (nI_in := (layeredInterEdges (r.G.induce r.A) [Pmid, HinTilde]).length)
      hK hlogN hBout_c hBin_c hBoutPrev_c hU_c hrevD_le hpre2
    have hchg0 : pcRecCharge K r.G r.dEff r.lam out0.chs BoutBar ≤ b0 := by
      have hcomb0 := hcombAll.2.2.2.2.2
      have hbud0 := hboundAct.2.2.2
      dsimp only [b0, cLG, logN, HoutBar, Hout, HinTilde, chsAll, out1] at htot hcomb0 hbud0 ⊢
      omega
    have hbud_all := hboundAct.2.2.2
    have hcomb_chg := hcombAll.2.2.2.2.2
    have heO_eq : (interFwdEdges r.Grev out0.buckets1 r.A out0.reps1 prep.prevOutL prep.prevOutL.length).length =
        (layeredInterEdges (r.G.induce r.A) [HoutBar, Hout]).length := heOuter_len
    rw [heO_eq]
    rw [hpO_len] at htot ⊢
    rw [hu_len]
    dsimp only [b0, cLG, logN, HoutBar, Hout, HinTilde, chsAll, out1] at htot hcomb_chg hbud_all hchg0 ⊢
    omega

/-! ## Top-level Case 2 (backward): `pcCase2Bwd` -/

/-- Full Case 2 (backward) handler: runs `prepP`, `stage1P`, `stage2P`, `stage3P`, returning `0`. -/
wram_def pcCase2Bwd (prepP stage1P stage2P stage3P : ℕ)
    (ctx, state, ssBase, lenA, degA, framePtr, u) {
  rec8 := mem[state + 2]
  rec4 := prepP(ctx, state, ssBase, u)
  s2Rec := stage1P(ctx, state, framePtr, rec8, rec4)
  uRec := stage2P(ctx, state, rec8, s2Rec)
  x := stage3P(ctx, state, ssBase, lenA, degA, framePtr, rec8, uRec)
  return 0
}

def pcCase2BwdSpec (w K Kpre N : ℕ) : Spec Case2FwdIn where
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
      x.gs2.done = true ∧
      ¬ (r.G.degSum Bout ≤ r.G.degSum Bin) ∧
      ¬ ((r.G.degSum Bin : ℝ) < (1 - eps (r.lam : ℝ)) * (r.G.degSum r.A : ℝ)) ∧
      x.preCost ≤ Kpre * (Nat.log 2 r.G.n + 1) * (r.G.degSum Bin + 1)⌝ *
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

attribute [local irreducible] wadjNat offsets targets wTargetsNat outAdj scatterPrefix midVertices dijState sparseSet pcReadOnly pcScratch in
theorem pcCase2Bwd_meets {w K Kpre N : ℕ} {p : Program}
    {f prepP stage1P stage2P stage3P Kp Ks1 Ks2 : ℕ}
    (hp : p.procs[f]? = some (pcCase2Bwd prepP stage1P stage2P stage3P))
    (hprep : Meets w p prepP ((pcCase2BwdPrepSpec w).withCost fun x _ =>
      let bStop := x.lam + 9 * Nat.clog 2 x.G.n
      let Bout := outBall x.G x.A x.u (x.dEff : ℝ) (stopOut x.G x.A x.u x.dEff x.lam bStop)
      let Bin := inBall x.G x.A x.u (x.dEff : ℝ) (stopIn x.G x.A x.u x.dEff x.lam bStop)
      Kp * (Nat.log 2 x.G.n + 1) * (x.G.degSum Bout + x.G.degSum Bin + 1)))
    (hs1 : Meets w p stage1P ((pcCase2BwdStage1Spec w K N).withCost fun x _ =>
      let r := x.recIn
      let io := iOut r.G r.A x.u (r.dEff : ℝ) (r.lam : ℝ)
      let ii := iIn r.G r.A x.u (r.dEff : ℝ) (r.lam : ℝ)
      let Bout := outBall r.G r.A x.u (r.dEff : ℝ) io
      let Bin := inBall r.G r.A x.u (r.dEff : ℝ) ii
      Ks1 * (r.G.degSum Bout + r.G.degSum Bin + 1)))
    (hs2 : Meets w p stage2P ((pcCase2BwdStage2Spec w K N).withCost fun x _ =>
      let r := x.recIn
      let io := iOut r.G r.A x.u (r.dEff : ℝ) (r.lam : ℝ)
      let ii := iIn r.G r.A x.u (r.dEff : ℝ) (r.lam : ℝ)
      let Bout := outBall r.G r.A x.u (r.dEff : ℝ) io
      let Bin := inBall r.G r.A x.u (r.dEff : ℝ) ii
      Ks2 * (r.G.degSum Bout + r.G.degSum Bin + 1)))
    (hs3 : Meets w p stage3P (pcCase2BwdStage3Spec w K (Kpre + Kp + Ks1 + Ks2 + 120) N))
    (hK : Kpre + Kp + Ks1 + Ks2 + 120 ≤ K) :
    Meets w p f (pcCase2BwdSpec w K Kpre N) := by
  sep_enter ⟨r, u, gs1, gs2, preCost⟩
    with hpre hcardN hcard2 huA hgs1 hgs2 hdone2 hbwd hcase2 hpreCost
  have hctxV := hpre.2.1
  have hAsub := hpre.2.2.1
  have htank_lt := hpre.2.2.2.2.2.2.2.2.2.2.1
  have hboundAll := hpre.2.2.2.2.2.2.2.2.2.2.2
  have hGval : r.G.IsValid := hctxV.1
  have hGnn : r.G.IsNonneg := hctxV.2.1
  have hlam1 : 1 ≤ r.lam := by have := hctxV.lam_ge_10000; omega
  have hd_nn : (0 : ℝ) ≤ (r.dEff : ℝ) := Nat.cast_nonneg r.dEff
  set bStop := r.lam + 9 * Nat.clog 2 r.G.n
  set io := iOut r.G r.A u (r.dEff : ℝ) (r.lam : ℝ)
  set ii := iIn r.G r.A u (r.dEff : ℝ) (r.lam : ℝ)
  have hstopO : stopOut r.G r.A u r.dEff r.lam bStop = io := stopOut_eq_iOut hlam1
  have hstopI : stopIn r.G r.A u r.dEff r.lam bStop = ii := stopIn_eq_iIn hlam1
  set Bout := outBall r.G r.A u (r.dEff : ℝ) io
  set Bin := inBall r.G r.A u (r.dEff : ℝ) ii
  set BinPrev := inBall r.G r.A u (r.dEff : ℝ) (ii - 1)
  set BoutBar := r.A \ outBall r.G r.A u (r.dEff : ℝ) (io - 1)
  set S2 := Bout ∩ (r.A \ BinPrev)
  have hbwd_io : ¬ (r.G.degSum Bout ≤ r.G.degSum Bin) := by simpa [hstopO, hstopI] using hbwd
  have hcase2_io : ¬ ((r.G.degSum Bin : ℝ) < (1 - eps (r.lam : ℝ)) * (r.G.degSum r.A : ℝ)) := by
    simpa [hstopI] using hcase2
  have hpreCost_io : preCost ≤ Kpre * (Nat.log 2 r.G.n + 1) * (r.G.degSum Bin + 1) := by
    simpa [hstopI] using hpreCost
  have hBout_c : Bout.card ≤ r.G.degSum Bout + 1 := card_outBall_le_degSum_add_one hGval
  have hBin_c : Bin.card ≤ r.G.degSum Bin + 1 := card_inBall_le_degSum_add_one hGval
  set logN := Nat.log 2 r.G.n + 1
  have hlogN : 1 ≤ logN := show 1 ≤ Nat.log 2 r.G.n + 1 by omega
  -- Tank check for `prep`
  have hrem_prep : 12 + 6 * Bout.card + 5 * Bin.card ≤ r.tankRem0 := by
    obtain ⟨chD, hpivD⟩ : ∃ ch : PathCoverChoices r.G (r.dEff : ℝ) (r.lam : ℝ), ch.pivot r.A = u :=
      ⟨mkRootChoice hGnn (r.dEff : ℝ) (r.lam : ℝ) r.A u huA,
       mkRootChoice_pivot hGnn (r.dEff : ℝ) (r.lam : ℝ) r.A u huA⟩
    have hcombD := case2Bwd_combine_eqs (K := K) hd_nn hAsub hcard2 chD hpivD rfl rfl
      (fun _ => chD) (fun _ => chD) hbwd_io hcase2_io
    have hT := (hboundAll (combineChoices chD (fun _ => chD) (fun _ => chD))).2.2.1
    rw [hcombD.2.2.2.2.1] at hT; dsimp only [Bout, Bin, io, ii] at hBout_c hBin_c ⊢; omega
  -- Read `rec8 := mem[state + 2]`
  sep_apply (show pcArena r.c r.nCap r.mCap r.state r.pis0 r.nexts0 r.heads0 r.tails0 r.reps0
      r.edges0 r.tankPtr0 =
    Assn.list r.c.piArr (r.pis0 ++ List.replicate (r.nCap - r.pis0.length) 0) *
    Assn.list r.c.nextArr r.nexts0 * Assn.list r.c.headArr r.heads0 *
    Assn.list r.c.tailArr r.tails0 * Assn.list r.c.repArr r.reps0 *
    Assn.list r.c.edgeU (r.edges0.map (·.1) ++ List.replicate (r.mCap - r.edges0.length) 0) *
    Assn.list r.c.edgeV (r.edges0.map (·.2.1) ++ List.replicate (r.mCap - r.edges0.length) 0) *
    Assn.list r.c.edgeW (r.edges0.map (·.2.2) ++ List.replicate (r.mCap - r.edges0.length) 0) *
    Assn.list r.state [r.pis0.length, r.edges0.length, r.tankPtr0] from rfl)
  sep_step
  have hrec8_v : rec8 = r.tankPtr0 := by simpa using hrec8
  subst hrec8_v
  -- Call 1: `pcCase2BwdPrep`
  let prepIn : Case2PrepIn := ⟨r.G, r.Grev, r.dEff, r.lam, r.nCap, r.mCap, r.c, r.state, r.ssBase,
    r.A, u, gs1, gs2, r.pis0.length, r.edges0.length, r.tankPtr0, r.tankRem0⟩
  have hrem_prep' : 12 + 6 * (outBall r.G r.A u (r.dEff : ℝ) (stopOut r.G r.A u r.dEff r.lam bStop)).card +
      5 * (inBall r.G r.A u (r.dEff : ℝ) (stopIn r.G r.A u r.dEff r.lam bStop)).card ≤ r.tankRem0 := by
    rw [hstopO, hstopI]; exact hrem_prep
  sep_step from prepIn
  rename Case2PrepOut => prep
  have hprep_p : prep.bOutL.Nodup ∧ prep.bOutL.toFinset = Bout ∧ prep.bOutL.length = Bout.card ∧
      prep.prevOutL.Nodup ∧ prep.prevOutL.toFinset = outBall r.G r.A u (r.dEff : ℝ) (io - 1) ∧
      prep.prevOutL.length = (outBall r.G r.A u (r.dEff : ℝ) (io - 1)).card ∧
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
  have hrec4_v : rec4 = r.tankPtr0 + (8 + 3 * Bout.card + 3 * Bin.card) := by simpa [prepIn] using hrec4
  subst hrec4_v
  set usedPrep := 12 + 6 * Bout.card + 5 * Bin.card
  sep_apply (show Assn.list r.c.piArr (r.pis0 ++ List.replicate (r.nCap - r.pis0.length) 0) *
    Assn.list r.c.nextArr r.nexts0 * Assn.list r.c.headArr r.heads0 *
    Assn.list r.c.tailArr r.tails0 * Assn.list r.c.repArr r.reps0 *
    Assn.list r.c.edgeU (r.edges0.map (·.1) ++ List.replicate (r.mCap - r.edges0.length) 0) *
    Assn.list r.c.edgeV (r.edges0.map (·.2.1) ++ List.replicate (r.mCap - r.edges0.length) 0) *
    Assn.list r.c.edgeW (r.edges0.map (·.2.2) ++ List.replicate (r.mCap - r.edges0.length) 0) *
    Assn.list r.state [r.pis0.length, r.edges0.length, r.tankPtr0 + usedPrep] =
    pcArena r.c r.nCap r.mCap r.state r.pis0 r.nexts0 r.heads0 r.tails0 r.reps0 r.edges0
      (r.tankPtr0 + usedPrep) from rfl)
  -- Pre-Stage3 total cost `preCost2` and budget `b1` for Stage 1
  set cP := Kp * logN * (r.G.degSum Bout + r.G.degSum Bin + 1)
  set cS1 := Ks1 * (r.G.degSum Bout + r.G.degSum Bin + 1)
  set cS2 := Ks2 * (r.G.degSum Bout + r.G.degSum Bin + 1)
  set preCost2 := preCost + cP + cS1 + cS2 + 120
  have hpreCost2_le : preCost2 ≤ (Kpre + Kp + Ks1 + Ks2 + 120) * logN * (r.G.degSum Bout + r.G.degSum Bin + 1) := by
    set S0 := r.G.degSum Bout + r.G.degSum Bin + 1
    have hS0 : 1 ≤ S0 := by omega
    have h1 : preCost ≤ Kpre * logN * S0 := le_trans hpreCost_io (Nat.mul_le_mul_left _ (by omega))
    have h2 : cS1 ≤ Ks1 * logN * S0 := mul_le_mul_log hlogN
    have h3 : cS2 ≤ Ks2 * logN * S0 := mul_le_mul_log hlogN
    have h120 : 120 ≤ 120 * logN * S0 := le_mul_log_S hlogN hS0
    have hexp : (Kpre + Kp + Ks1 + Ks2 + 120) * logN * S0 =
        Kpre * logN * S0 + Kp * logN * S0 + Ks1 * logN * S0 + Ks2 * logN * S0 + 120 * logN * S0 := by ring
    dsimp only [preCost2, cP, S0] at *; omega
  set b1 := r.budget - preCost2
  obtain ⟨chRoot, hpiv, hpO_ch, hpI_ch⟩ :
      ∃ ch : PathCoverChoices r.G (r.dEff : ℝ) (r.lam : ℝ),
        ch.pivot r.A = u ∧ ch.parOut r.A = prep.parOutFn ∧ ch.parIn r.A = prep.parInFn :=
    ⟨mkRootChoiceSpt hGnn (r.dEff : ℝ) (r.lam : ℝ) r.A u huA prep.parOutFn prep.parInFn
      hprep_p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hprep_p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     mkRootChoiceSpt_eqs hGnn (r.dEff : ℝ) (r.lam : ℝ) r.A u huA prep.parOutFn prep.parInFn
      hprep_p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hprep_p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  let chsDummy : List ℕ → PathCoverChoices r.G (r.dEff : ℝ) (r.lam : ℝ) := fun _ => chRoot
  have hBout_eq : outBall r.G r.A u (r.dEff : ℝ) (iOut r.G r.A u (r.dEff : ℝ) (r.lam : ℝ)) = Bout := rfl
  have hBin_eq : inBall r.G r.A u (r.dEff : ℝ) (iIn r.G r.A u (r.dEff : ℝ) (r.lam : ℝ)) = Bin := rfl
  have hBinPrev_eq : inBall r.G r.A u (r.dEff : ℝ) (iIn r.G r.A u (r.dEff : ℝ) (r.lam : ℝ) - 1) = BinPrev := rfl
  have hBoutBar_eq : r.A \ outBall r.G r.A u (r.dEff : ℝ) (iOut r.G r.A u (r.dEff : ℝ) (r.lam : ℝ) - 1) = BoutBar := rfl
  have hS2_eq' : Bout ∩ (r.A \ BinPrev) = S2 := rfl
  have hb1_all : ∀ chs1, pcRecCharge K r.G r.dEff r.lam chs1 S2 ≤ b1 := by
    intro chs1
    have hcomb := case2Bwd_combine_eqs (K := K) hd_nn hAsub hcard2 chRoot hpiv hpO_ch hpI_ch
      chsDummy chs1 hbwd_io hcase2_io
    simp only [hBout_eq, hBin_eq, hBinPrev_eq, hBoutBar_eq, hS2_eq'] at hcomb
    have hb := (hboundAll (combineChoices chRoot chsDummy chs1)).2.2.2
    rw [hcomb.2.2.2.2.2] at hb
    have hmulK : (Kpre + Kp + Ks1 + Ks2 + 120) * logN * (r.G.degSum Bout + r.G.degSum Bin + 1) ≤
        K * logN * (r.G.degSum Bout + r.G.degSum Bin + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hK)
    have hS_le : K * logN * (r.G.degSum Bout + r.G.degSum Bin + 1) ≤
        K * logN * (r.G.degSum Bout + r.G.degSum Bin + r.G.degSum r.A +
          (layeredInterEdges (r.G.induce r.A)
            [pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) chsDummy [] BoutBar,
             layeredProj (r.G.induce r.A)
               [midGraph r.G prep.parOutFn prep.parInFn u Bout Bin,
                pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) chs1 [] S2]]).length +
          (layeredInterEdges (r.G.induce r.A)
            [midGraph r.G prep.parOutFn prep.parInFn u Bout Bin,
             pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) chs1 [] S2]).length + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    dsimp only [b1, logN] at hmulK hS_le hpreCost2_le hb ⊢; omega
  have hpreCost2_le_bud : preCost2 ≤ r.budget := by
    have := hb1_all chsDummy; dsimp only [b1] at this
    have hcomb := case2Bwd_combine_eqs (K := K) hd_nn hAsub hcard2 chRoot hpiv hpO_ch hpI_ch
      chsDummy chsDummy hbwd_io hcase2_io
    simp only [hBout_eq, hBin_eq, hBinPrev_eq, hBoutBar_eq, hS2_eq'] at hcomb
    have hb := (hboundAll (combineChoices chRoot chsDummy chsDummy)).2.2.2
    rw [hcomb.2.2.2.2.2] at hb
    have hmulK : (Kpre + Kp + Ks1 + Ks2 + 120) * logN * (r.G.degSum Bout + r.G.degSum Bin + 1) ≤
        K * logN * (r.G.degSum Bout + r.G.degSum Bin + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hK)
    have hS_le : K * logN * (r.G.degSum Bout + r.G.degSum Bin + 1) ≤
        K * logN * (r.G.degSum Bout + r.G.degSum Bin + r.G.degSum r.A +
          (layeredInterEdges (r.G.induce r.A)
            [pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) chsDummy [] BoutBar,
             layeredProj (r.G.induce r.A)
               [midGraph r.G prep.parOutFn prep.parInFn u Bout Bin,
                pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) chsDummy [] S2]]).length +
          (layeredInterEdges (r.G.induce r.A)
            [midGraph r.G prep.parOutFn prep.parInFn u Bout Bin,
             pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) chsDummy [] S2]).length + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    dsimp only [logN] at hmulK hS_le hpreCost2_le hb ⊢; omega
  -- Call 2: `pcCase2BwdStage1`
  let s1In : Case2BwdS1In := ⟨r, u, prep, b1⟩
  sep_step from s1In
  rename Case2BwdS1Out _ _ _ => s1
  have hs2Rec_v : s2Rec = r.tankPtr0 + usedPrep := by simpa [s1In, usedPrep] using hs2Rec
  subst hs2Rec_v
  -- Call 3: `pcCase2BwdStage2`
  let s2In : Case2BwdS2In := ⟨r, u, prep, s1⟩
  sep_step from s2In
  rename List ℕ => uList
  have huRec_v : uRec = r.tankPtr0 + (usedPrep + 4 + Bout.card + s1.out1.tankUsed) := by
    simpa [s2In, usedPrep] using huRec
  subst huRec_v
  -- Call 4: `pcCase2BwdStage3`
  let s3In : Case2BwdS3In := ⟨r, u, prep, s1, uList, preCost2⟩
  sep_step from s3In
  rename PcRecOut _ _ _ => outAll
  have houtAll_post : PcRecPostPure K r
      [r.c.ctx, r.state, r.ssBase, r.A.card, r.G.degSum r.A, r.framePtr] x outAll := by assumption
  have hx0 : x = 0 := houtAll_post.2.1
  have houtAll_post0 : PcRecPostPure K r
      [r.c.ctx, r.state, r.ssBase, r.A.card, r.G.degSum r.A, r.framePtr] 0 outAll := hx0 ▸ houtAll_post
  refine SE.ret (EvalsTo.const (by have := hctxV.2.2.2.2.2.2.2.2.1; omega)) rfl rfl ?_
  refine le_trans ?_ (Assn.mul_le_mul_of_le (Assn.le_iSup_of outAll le_rfl) le_rfl)
  dsimp only [argRegs, List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.getD_some, Expr.size, prepIn, s1In, s2In, s3In]
  sep_entail
  · have hchg1 : pcRecCharge K r.G r.dEff r.lam s1.out1.chs S2 ≤ b1 := hb1_all s1.out1.chs
    rw [hstopO, hstopI]
    have hBout_io : outBall r.G r.A u (r.dEff : ℝ) io = Bout := rfl
    have hBin_ii : inBall r.G r.A u (r.dEff : ℝ) ii = Bin := rfl
    have hlogN_eq : Nat.log 2 r.G.n + 1 = logN := rfl
    have hcP_eq : Kp * logN * (r.G.degSum Bout + r.G.degSum Bin + 1) = cP := rfl
    have hcS1_eq : Ks1 * (r.G.degSum Bout + r.G.degSum Bin + 1) = cS1 := rfl
    have hcS2_eq : Ks2 * (r.G.degSum Bout + r.G.degSum Bin + 1) = cS2 := rfl
    simp only [hBout_eq, hBin_eq, hBinPrev_eq, hS2_eq', hBout_io, hBin_ii,
      hlogN_eq, hcP_eq, hcS1_eq, hcS2_eq]
    dsimp only [b1, preCost2] at hchg1 hpreCost2_le_bud ⊢
    omega

/-! ## Module -/

def case2BwdMod : Module String := ⟨[
  ("pcCase2BwdPrep1", fun idx =>
    pcCase2BwdPrep1 (idx "pcCase2FinishOut") (idx "pcCase2ReadBoth")),
  ("pcCase2BwdPrep", fun idx =>
    pcCase2BwdPrep (idx "pcCase2BwdPrep1") (idx "pcCase2Prep2")),
  ("pcCase2BwdDiffSmall", fun idx =>
    pcCase2BwdDiffSmall (idx "setDiff") (idx "pcRunSmallChild")),
  ("pcCase2BwdStage1", fun idx =>
    pcCase2BwdStage1 (idx "pcCase2BwdDiffSmall") (idx "pcCase2BuildMidWrap")),
  ("pcCase2BwdInterInner", fun idx =>
    pcCase2BwdInterInner (idx "pcAddInterMarked2")),
  ("pcCase2BwdUnionDetach", fun idx =>
    pcCase2BwdUnionDetach (idx "setUnion") (idx "arenaDetach")),
  ("pcCase2BwdStage2", fun idx =>
    pcCase2BwdStage2 (idx "pcCase2BwdInterInner") (idx "pcCase2BwdUnionDetach")),
  ("pcCase2BwdAddInterFwd", fun idx =>
    pcCase2BwdAddInterFwd (idx "addInterFwd")),
  ("pcCase2BwdMerge", fun idx =>
    pcCase2BwdMerge (idx "arenaMerge")),
  ("pcCase2BwdStage3", fun idx =>
    pcCase2BwdStage3 (idx "pcRunLargeChild") (idx "pcCase2BwdAddInterFwd") (idx "pcCase2BwdMerge")),
  ("pcCase2Bwd", fun idx =>
    pcCase2Bwd (idx "pcCase2BwdPrep") (idx "pcCase2BwdStage1")
      (idx "pcCase2BwdStage2") (idx "pcCase2BwdStage3"))
]⟩

theorem case2BwdMod_noRand : case2BwdMod.NoRand := by
  unfold case2BwdMod
  wram_no_rand

end NegSSSP.PathCover
