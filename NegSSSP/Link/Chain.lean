module

public import NegSSSP.Link.Modules

/-!
# Callee chain in the linked program for Theorem 1.1

This file instantiates every callee specification inside the linked program `link (allMods lamC pc)`
with **explicit, word-size-independent** cost constants (so that `ssspStatement_of_callees` receives
a single `C_dij` and `C_rs` valid for every word size `w` with `1 < 2 ^ w`):

1. **Dijkstra (`dijNonnegSSSP_meets_uniform`, `dij_linked_meets`)**: proves `nonnegSSSPSpec w` at
   `linkIndex ms "dijNonnegSSSP"` with explicit constant `dijConst = 1585`, directly from `dijMod`.
2. **Lemma 5.4 (`lemma54_linked_meets`)**: proves `lemma54Spec w` at `linkIndex ms "lemma54"` with
   explicit constant `lemma54Const`, from `lemma54Mod` and Dijkstra.
3. **Lemma 5.5 (`lemma55_linked_meets`)**: proves `lemma55Spec w` at `linkIndex ms "lemma55"` with
   explicit constant `lemma55Const`, from `lemma55Mod`, `lemma54Mod`, and Dijkstra.
4. **Path cover (`pathCover_linked_meets`)**: instantiates `pc.meets` at `linkIndex ms pc.pcName`
   for `pathCoverSpec w 100 pc.spacePC` with constant `pc.K_PC`.
5. **KSSSP parameters and space bound (`kssspParams_100`, `restrictedSSSPSpace_polySpaceBounded`)**:
   fixes `kssspLamC = 2 ^ 200` satisfying `KSSSPParams 100 kssspLamC pc.S_pc pc.E_pc pc.spacePC`,
   and proves `PolySpaceBounded (restrictedSSSPSpace pc.S_pc pc.E_pc) (pc.S_pc + 1000) (kssspSpaceExp pc.E_pc + 1)`.
6. **Lemma 5.3 (`restrictedSSSP_linked_meets`)**: wires `kssspMod` with the linked path cover,
   Lemma 5.4, and Lemma 5.5 procedures to prove `restrictedSSSPSpec w (restrictedSSSPSpace pc.S_pc pc.E_pc)`
   with explicit word-size-independent constant `restrictedSSSPConst pc`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std
open NegSSSP.Wram NegSSSP.Spec NegSSSP.Reduction NegSSSP.Dijkstra NegSSSP.FewNeg NegSSSP.KSSSP

namespace NegSSSP.Link

/-! ## Step 1: Uniform-in-`w` Dijkstra (`nonnegSSSPSpec`) -/

/-- Explicit word-size-independent cost constant for `dijNonnegSSSP`. -/
def dijConst : ℕ := 1585

/-- In every program placing `dijMod`, `"dijNonnegSSSP"` meets `nonnegSSSPSpec w` with explicit
word-size-independent cost `dijConst * nonnegSSSPCost G`. -/
theorem dijNonnegSSSP_meets_uniform {w : ℕ} {p : Program} {idx : String → ℕ}
    (hp : dijMod.Placed p idx) :
    Meets w p (idx "dijNonnegSSSP")
      ((nonnegSSSPSpec w).withCost fun x _ => dijConst * nonnegSSSPCost x.1) := by
  have hsu := hp.get (n := "heapSiftUp") (b := fun _ => heapSiftUp) (by simp [dijMod])
  have hbest := hp.get (n := "heapBestChild") (b := fun _ => heapBestChild) (by simp [dijMod])
  have hsd := hp.get (n := "heapSiftDown")
    (b := fun idx => heapSiftDown (idx "heapBestChild")) (by simp [dijMod])
  have hpush := hp.get (n := "heapPush")
    (b := fun idx => heapPush (idx "heapSiftUp")) (by simp [dijMod])
  have hpop := hp.get (n := "heapPop")
    (b := fun idx => heapPop (idx "heapSiftDown")) (by simp [dijMod])
  have hstart := hp.get (n := "dijStart") (b := fun _ => dijStart) (by simp [dijMod])
  have hpopS := hp.get (n := "dijPopSettle")
    (b := fun idx => dijPopSettle (idx "heapPop")) (by simp [dijMod])
  have hunseen := hp.get (n := "dijRelaxUnseen")
    (b := fun idx => dijRelaxUnseen (idx "heapPush")) (by simp [dijMod])
  have hdec := hp.get (n := "dijRelaxDecKey")
    (b := fun idx => dijRelaxDecKey (idx "heapSiftUp")) (by simp [dijMod])
  have hrel := hp.get (n := "dijRelaxEdge")
    (b := fun idx => dijRelaxEdge (idx "dijRelaxUnseen") (idx "dijRelaxDecKey")) (by simp [dijMod])
  have hfin := hp.get (n := "dijCheckFinish") (b := fun _ => dijCheckFinish) (by simp [dijMod])
  have hwork := hp.get (n := "dijStepWork")
    (b := fun idx => dijStepWork (idx "dijRelaxEdge") (idx "dijCheckFinish")) (by simp [dijMod])
  have hstep := hp.get (n := "dijStep")
    (b := fun idx => dijStep (idx "dijPopSettle") (idx "dijStepWork")) (by simp [dijMod])
  have hrun := hp.get (n := "dijRun")
    (b := fun idx => dijRun (idx "dijStart") (idx "dijStep")) (by simp [dijMod])
  have henc := hp.get (n := "dijEncodeDists") (b := fun _ => dijEncodeDists) (by simp [dijMod])
  have hnsssp := hp.get (n := "dijNonnegSSSP")
    (b := fun idx => dijNonnegSSSP (idx "dijRun") (idx "dijEncodeDists")) (by simp [dijMod])
  have h1 := dijPopSettle_meets (w := w) hpopS
    (heapPop_meets hpop (heapSiftDown_meets hsd (heapBestChild_meets hbest)))
  have h2 := dijStepWork_meets (w := w) hwork
    (dijRelaxEdge_meets hrel
      (dijRelaxUnseen_meets hunseen (heapPush_meets hpush (heapSiftUp_meets hsu)))
      (dijRelaxDecKey_meets hdec (heapSiftUp_meets hsu)))
    (dijCheckFinish_meets hfin)
  have hstepM : Meets w p (idx "dijStep")
      ((dijStepSpec w).withCost fun x _ => 1200 * (Nat.log 2 x.1.n + 1)) :=
    (dijStep_meets hstep h1 h2).withCost_mono fun x _ => by
      simp only [dijStepCost, dijPopSettleCost, heapPopCost, heapSiftDownCost, heapBestChildCost,
        dijStepWorkCost, dijRelaxEdgeCost, dijRelaxUnseenCost, dijRelaxDecKeyCost, heapPushCost,
        heapSiftUpCost, dijCheckFinishCost]
      wr_omega
  have hrunM : Meets w p (idx "dijRun")
      ((dijRunSpec w).withCost fun x _ => 1465 * ((x.1.n + x.1.m + 1) * (Nat.log 2 x.1.n + 1))) :=
    (dijRun_meets (Tstep := fun n => 1200 * (Nat.log 2 n + 1)) hrun (dijStart_meets hstart)
      hstepM).withCost_mono fun ⟨G, W, s, r⟩ _ => by
      simp only [dijRunCost, dijStartCost]
      have hpos : 1 ≤ Nat.log 2 G.n + 1 := Nat.succ_pos _
      have h1' : (1200 * (Nat.log 2 G.n + 1) + 40) * (G.n + G.m + 1) ≤
          1240 * ((G.n + G.m + 1) * (Nat.log 2 G.n + 1)) := by
        have : 1200 * (Nat.log 2 G.n + 1) + 40 ≤ 1240 * (Nat.log 2 G.n + 1) := by nlinarith
        calc (1200 * (Nat.log 2 G.n + 1) + 40) * (G.n + G.m + 1)
            ≤ (1240 * (Nat.log 2 G.n + 1)) * (G.n + G.m + 1) := Nat.mul_le_mul_right _ this
          _ = 1240 * ((G.n + G.m + 1) * (Nat.log 2 G.n + 1)) := by ring
      have h2' : 25 * G.n + 100 + 100 ≤ 225 * ((G.n + G.m + 1) * (Nat.log 2 G.n + 1)) := by
        have : G.n + 1 ≤ (G.n + G.m + 1) * (Nat.log 2 G.n + 1) := by nlinarith
        omega
      omega
  refine (dijNonnegSSSP_meets
    (Trun := fun n m => 1465 * ((n + m + 1) * (Nat.log 2 n + 1))) hnsssp hrunM
    (dijEncodeDists_meets henc)).withCost_mono fun ⟨G, s, r⟩ _ => ?_
  simp only [dijNonnegSSSPCost, dijEncodeDistsCost, dijRunScratch, nonnegSSSPCost, dijConst]
  have hlog : Nat.log 2 G.n + 1 ≤ lg G.n := log2_add_one_le_lg G.n
  have hlg_pos : 1 ≤ lg G.n := by omega
  have h1' : 1465 * ((G.n + G.m + 1) * (Nat.log 2 G.n + 1)) ≤ 1465 * ((G.n + G.m + 1) * lg G.n) :=
    Nat.mul_le_mul_left 1465 (Nat.mul_le_mul_left _ hlog)
  have h2' : 50 * G.n + 40 + (9 * G.n + 11) + 60 ≤ 120 * ((G.n + G.m + 1) * lg G.n) := by
    have : G.n + 1 ≤ (G.n + G.m + 1) * lg G.n := by nlinarith
    omega
  omega

/-- Dijkstra in the linked program `link (allMods lamC pc)`. -/
theorem dij_linked_meets (lamC : ℕ) (pc : PathCoverInput) (w : ℕ) :
    Meets w (link (allMods lamC pc)) (linkIndex (allMods lamC pc) "dijNonnegSSSP")
      ((nonnegSSSPSpec w).withCost fun x _ => dijConst * nonnegSSSPCost x.1) :=
  dijNonnegSSSP_meets_uniform (allMods_placed lamC pc).dij

/-! ## Step 2: Uniform-in-`w` Lemma 5.4 and Lemma 5.5 -/

/-- Explicit word-size-independent cost constant for `"lemma54"` in the linked program. -/
noncomputable def lemma54Const : ℕ :=
  lemma54PrepConst + dijConst + 25 * sccWordConst + 300

/-- Explicit word-size-independent cost constant for `"lemma55"` in the linked program. -/
noncomputable def lemma55Const : ℕ :=
  2 * lemma54Const + 25 * sccWordConst + 700

/-- Lemma 5.4 in the linked program `link (allMods lamC pc)`. -/
theorem lemma54_linked_meets (lamC : ℕ) (pc : PathCoverInput) (w : ℕ) :
    Meets w (link (allMods lamC pc)) (linkIndex (allMods lamC pc) "lemma54")
      ((lemma54Spec w).withCost fun x _ => lemma54Const * nonnegSSSPCost x.1) := by
  have hpl := allMods_placed lamC pc
  dsimp only [lemma54Const]
  exact lemma54Mod_meets_const hpl.lemma54 hpl.red.scc hpl.red.sccRunner hpl.red.array
    hpl.red.weightOps hpl.red.signedInt (dij_linked_meets lamC pc w)

/-- Lemma 5.5 in the linked program `link (allMods lamC pc)`. -/
theorem lemma55_linked_meets (lamC : ℕ) (pc : PathCoverInput) (w : ℕ) :
    Meets w (link (allMods lamC pc)) (linkIndex (allMods lamC pc) "lemma55")
      ((lemma55Spec w).withCost fun x _ => lemma55Const * lemma55Cost x.1 x.2.2.1) := by
  have hpl := allMods_placed lamC pc
  dsimp only [lemma55Const, lemma54Const]
  exact lemma55Mod_meets_const hpl.lemma55 hpl.lemma54 hpl.red.scc hpl.red.sccRunner hpl.red.array
    hpl.red.weightOps hpl.red.signedInt (dij_linked_meets lamC pc w)

/-! ## Step 3: Uniform-in-`w` PathCover -/

/-- Path cover in the linked program `link (allMods lamC pc)`. -/
theorem pathCover_linked_meets (lamC : ℕ) (pc : PathCoverInput) {w : ℕ} (hw : 1 < 2 ^ w) :
    Meets w (link (allMods lamC pc)) (linkIndex (allMods lamC pc) pc.pcName)
      ((pathCoverSpec w 100 pc.spacePC).withCost fun x _ => pc.K_PC * pathCoverCost x.1 x.2.2.1) := by
  have hpl := allMods_placed lamC pc
  exact pc.meets w _ _ hw hpl.pcPlaced hpl.shared

/-! ## Step 4: `KSSSPParams` for `c = 100` and `PolySpaceBounded` for `restrictedSSSPSpace` -/

/-- The fixed slack multiplier `lamC = 2 ^ 200` for `c = 100` (from `kssspParams_of_const`). -/
def kssspLamC : ℕ := 2 ^ 200

/-- `kssspLamC` satisfies `KSSSPParams 100 kssspLamC pc.S_pc pc.E_pc pc.spacePC`. -/
theorem kssspParams_100 (pc : PathCoverInput) :
    KSSSPParams 100 kssspLamC pc.S_pc pc.E_pc pc.spacePC := by
  refine ⟨by norm_num, ?_, ?_, le_rfl, pc.space_bound⟩
  · have h1 : 10000 * 10 ^ 4 ≤ 2 ^ 27 := by norm_num
    exact le_trans h1 (Nat.pow_le_pow_right (by omega) (by omega))
  · have h100 : (100 : ℝ) * 100 ≤ (2 : ℝ) ^ 14 := by norm_num
    have hsq : ((100 : ℝ) * 100) ^ 2 ≤ (2 : ℝ) ^ 28 := by
      calc ((100 : ℝ) * 100) ^ 2 ≤ ((2 : ℝ) ^ 14) ^ 2 := pow_le_pow_left₀ (by norm_num) h100 2
        _ = (2 : ℝ) ^ 28 := by rw [← pow_mul]
    have hle : (2 : ℝ) ^ 28 ≤ (2 : ℝ) ^ 200 := pow_le_pow_right₀ (by norm_num) (by omega)
    have hcast : ((kssspLamC : ℕ) : ℝ) = (2 : ℝ) ^ 200 := by
      unfold kssspLamC; rw [Nat.cast_pow, Nat.cast_ofNat]
    rw [hcast]
    exact le_trans hsq hle

/-- `restrictedSSSPSpace S_pc E_pc` is polynomially bounded (`PolySpaceBounded`), as required by
`ssspStatement_of_callees`. -/
theorem restrictedSSSPSpace_polySpaceBounded (S_pc E_pc : ℕ) :
    PolySpaceBounded (restrictedSSSPSpace S_pc E_pc) (S_pc + 1000) (kssspSpaceExp E_pc + 1) := by
  intro n m
  unfold restrictedSSSPSpace
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

/-! ## Step 5: Uniform-in-`w` Lemma 5.3 (`restrictedSSSPSpec`) -/

/-- Explicit word-size-independent cost constant for `"clog2"` in `bitsMod`. -/
def clog2Const : ℕ := 19

private theorem clog2_meets_uniform {w : ℕ} {p : Program} {idx : String → ℕ}
    (hbits : bitsMod.Placed p idx) :
    Meets w p (idx "clog2") ((clog2Spec w).withCost fun x _ => clog2Const * (Nat.size x + 1)) := by
  have hbl := bitLength_meets (w := w)
    (hbits.get (n := "bitLength") (b := fun _ => bitLength) (by simp [bitsMod]))
  have hcl := clog2_meets
    (hbits.get (n := "clog2") (b := fun idx => clog2 (idx "bitLength")) (by simp [bitsMod])) hbl
  refine hcl.withCost_mono fun x _ => ?_
  have hsz := Nat.size_le_size (Nat.sub_le x 1)
  unfold clog2Const; omega

/-- Explicit word-size-independent cost constant for `"restrictedSSSP"` in the linked program. -/
noncomputable def restrictedSSSPConst (pc : PathCoverInput) : ℕ :=
  recLevelCostConst pc.K_PC lemma54Const lemma55Const kssspLamC +
    3 * clog2Const + 35 * kssspSpaceExp pc.E_pc + 475

/-- Uniform-in-`w` Lemma 5.3 (`restrictedSSSPSpec`) in the linked program
`link (allMods kssspLamC pc)`, wired to the linked Dijkstra, Lemma 5.4, Lemma 5.5, and
path-cover procedures. -/
theorem restrictedSSSP_linked_meets (pc : PathCoverInput) {w : ℕ} (hw : 1 < 2 ^ w) :
    let ms := allMods kssspLamC pc
    Meets w (link ms) (linkIndex ms "restrictedSSSP")
      ((restrictedSSSPSpec w (restrictedSSSPSpace pc.S_pc pc.E_pc)).withCost fun x _ =>
        restrictedSSSPConst pc * restrictedSSSPCost x.1) := by
  intro ms
  set p := link ms
  set idx := linkIndex ms
  have hpl := allMods_placed kssspLamC pc
  have hP := kssspParams_100 pc
  have hksssp := hpl.ksssp
  have htop : (kssspTopMod kssspLamC pc.S_pc pc.E_pc).Placed p idx :=
    fun n b h => hksssp n b (by simp [kssspMod, h])
  have hrestMod : restoreWeightsMod.Placed p idx :=
    fun n b h => hksssp n b (by simp [kssspMod, h])
  have hgcMod : buildGCMod.Placed p idx :=
    fun n b h => hksssp n b (by simp [kssspMod, h])
  have hlayMod : buildLayeredMod.Placed p idx :=
    fun n b h => hksssp n b (by simp [kssspMod, h])
  have hpotMod : potCombineMod.Placed p idx :=
    fun n b h => hksssp n b (by simp [kssspMod, h])
  have hsptMod : buildSPTMod.Placed p idx :=
    fun n b h => hksssp n b (by simp [kssspMod, h])
  have honeMod : (oneLevelMod (idx pc.pcName) (idx "lemma54")).Placed p idx :=
    fun n b h => hksssp n b (by simp only [kssspMod, List.mem_append]; exact Or.inl (Or.inl (Or.inr h)))
  have hrecMod : (kssspRecMod (idx "lemma55")).Placed p idx :=
    fun n b h => hksssp n b (by simp only [kssspMod, List.mem_append]; exact Or.inl (Or.inr h))
  have hPC_m := pathCover_linked_meets kssspLamC pc hw
  have h54_m := lemma54_linked_meets kssspLamC pc w
  have h55_m := lemma55_linked_meets kssspLamC pc w
  have hclog_m := clog2_meets_uniform (w := w) hpl.red.bits
  have hcopy_m := copy_meets (w := w)
    (arrayMod_get hpl.red.array (n := "copy") (s := copy) (by simp [arrayMod]))
  have hpre_m := prefixSums_meets (w := w)
    (arrayMod_get hpl.red.array (n := "prefixSums") (s := prefixSums) (by simp [arrayMod]))
  have hadj_m := adjBuild_meets (w := w)
    (hpl.red.adj.get (n := "adjBuild")
      (b := fun idx => adjBuild (idx "adjCount") (idx "prefixSums") (idx "adjFill"))
      (by simp [adjMod]))
    (adjCount_meets (w := w) hw
      (hpl.red.adj.get (n := "adjCount") (b := fun _ => adjCount) (by simp [adjMod])))
    hpre_m
    (adjFill_meets (w := w) hw
      (hpl.red.adj.get (n := "adjFill") (b := fun _ => adjFill) (by simp [adjMod])))
  have hzAdd_m := zAdd_meets (w := w)
    (hpl.red.signedInt.get (n := "zAdd") (b := fun _ => zAdd) (by simp [signedIntMod]))
  have hzSub_m := zSub_meets (w := w)
    (hpl.red.signedInt.get (n := "zSub") (b := fun _ => zSub) (by simp [signedIntMod]))
  have hzLt_m := zLt_meets (w := w)
    (hpl.red.signedInt.get (n := "zLt") (b := fun _ => zLt) (by simp [signedIntMod]))
  have hposPart_m := graphPosPartNat_meets (w := w)
    (hpl.red.weightOps.get (n := "graphPosPartNat") (b := fun _ => graphPosPartNat)
      (by simp [weightOpsMod]))
  have hgraphAdj_m := graphAdjust_meets (w := w)
    (hpl.red.weightOps.get (n := "graphAdjust")
      (b := fun idx => graphAdjust (idx "graphAdjustVertex")) (by simp [weightOpsMod]))
    (graphAdjustVertex_meets (w := w)
      (hpl.red.weightOps.get (n := "graphAdjustVertex")
        (b := fun idx => graphAdjustVertex (idx "zAdd") (idx "zSub")) (by simp [weightOpsMod]))
      hzAdd_m hzSub_m)
  have hdelInter_m := graphDelInterSCC_meets (w := w)
    (hpl.red.filter.get (n := "graphFilterVP")
      (b := fun idx => graphFilterVP (idx "fillMaskVertexPair") (idx "wadjCompact"))
      (by simp [filterMod]))
    (fillMaskVertexPair_meets (w := w) hw
      (hpl.red.filter.get (n := "fillMaskVertexPair")
        (b := fun idx => fillMaskVertexPair (idx "fillMaskVertexPairInner")) (by simp [filterMod]))
      (fillMaskVertexPairInner_meets (w := w) hw
        (hpl.red.filter.get (n := "fillMaskVertexPairInner")
          (b := fun _ => fillMaskVertexPairInner) (by simp [filterMod]))))
    (wadjCompact_meets (w := w) hw
      (hpl.red.filter.get (n := "wadjCompact")
        (b := fun idx => wadjCompact (idx "wadjCompactVertex")) (by simp [filterMod]))
      (wadjCompactVertex_meets (w := w) hw
        (hpl.red.filter.get (n := "wadjCompactVertex") (b := fun _ => wadjCompactVertex)
          (by simp [filterMod]))))
  have hscc_m := computeSCC_meets_free (w := w)
    (hpl.red.scc.get (n := "computeSCC")
      (b := fun idx => computeSCC (idx "copy") (idx "sccRunner")) (by simp [sccMod]))
    hcopy_m hpl.red.sccRunner
  have hrestore_m := buildRestoreWeights_meets (w := w)
    (hrestMod.get (n := "buildRestoreWeights")
      (b := fun idx => buildRestoreWeights (idx "makeProjPairs") (idx "adjBuild")
        (idx "restoreWeightsLoop"))
      (by simp [restoreWeightsMod]))
    (makeProjPairs_meets (w := w) hw
      (hrestMod.get (n := "makeProjPairs")
        (b := fun idx => makeProjPairs (idx "makeProjPairsVertex")) (by simp [restoreWeightsMod]))
      (makeProjPairsVertex_meets (w := w) hw
        (hrestMod.get (n := "makeProjPairsVertex") (b := fun _ => makeProjPairsVertex)
          (by simp [restoreWeightsMod]))))
    hadj_m
    (restoreWeightsLoop_meets (w := w) hw
      (hrestMod.get (n := "restoreWeightsLoop")
        (b := fun idx => restoreWeightsLoop (idx "restoreMarkOut") (idx "restoreFillBucket"))
        (by simp [restoreWeightsMod]))
      (restoreMarkOut_meets (w := w) hw
        (hrestMod.get (n := "restoreMarkOut") (b := fun _ => restoreMarkOut)
          (by simp [restoreWeightsMod])))
      (restoreFillBucket_meets (w := w) hw
        (hrestMod.get (n := "restoreFillBucket") (b := fun _ => restoreFillBucket)
          (by simp [restoreWeightsMod]))))
  have hbuildGC_m := buildGC_meets (w := w)
    (hgcMod.get (n := "buildGC")
      (b := fun idx => buildGC (idx "computeSCC") (idx "graphFilterVP") (idx "graphAddSource"))
      (by simp [buildGCMod]))
    hscc_m hdelInter_m
    (NegSSSP.KSSSP.graphAddSource_meets (w := w)
      (hgcMod.get (n := "graphAddSource") (b := fun idx => NegSSSP.KSSSP.graphAddSource (idx "copy"))
        (by simp [buildGCMod]))
      hcopy_m)
  have hbuildLay_m := NegSSSP.KSSSP.buildLayeredGraph_meets (w := w)
    (hlayMod.get (n := "buildLayeredGraph")
      (b := fun idx => NegSSSP.KSSSP.buildLayeredGraph
        (idx "countLayeredMeta") (idx "isNotLast") (idx "fillLayeredLayer") (idx "fillLayeredSrc"))
      (by simp [buildLayeredMod]))
    (countLayeredMeta_meets (w := w)
      (hlayMod.get (n := "countLayeredMeta") (b := fun _ => countLayeredMeta)
        (by simp [buildLayeredMod])))
    (isNotLast_meets (w := w)
      (hlayMod.get (n := "isNotLast") (b := fun _ => isNotLast)
        (by simp [buildLayeredMod])))
    (fillLayeredLayer_meets (w := w)
      (hlayMod.get (n := "fillLayeredLayer")
        (b := fun idx => fillLayeredLayer (idx "copyIntraVertex") (idx "copyInterVertex"))
        (by simp [buildLayeredMod]))
      (copyIntraVertex_meets (w := w)
        (hlayMod.get (n := "copyIntraVertex")
          (b := fun idx => copyIntraVertex (idx "copyIntraEdges")) (by simp [buildLayeredMod]))
        (copyIntraEdges_meets (w := w)
          (hlayMod.get (n := "copyIntraEdges") (b := fun _ => copyIntraEdges)
            (by simp [buildLayeredMod]))))
      (copyInterVertex_meets (w := w)
        (hlayMod.get (n := "copyInterVertex")
          (b := fun idx => copyInterVertex (idx "copyInterEdges")) (by simp [buildLayeredMod]))
        (copyInterEdges_meets (w := w)
          (hlayMod.get (n := "copyInterEdges") (b := fun _ => copyInterEdges)
            (by simp [buildLayeredMod])))))
    (fillLayeredSrc_meets (w := w)
      (hlayMod.get (n := "fillLayeredSrc")
        (b := fun idx => fillLayeredSrc (idx "fillLayeredSrcLayer")) (by simp [buildLayeredMod]))
      (fillLayeredSrcLayer_meets (w := w)
        (hlayMod.get (n := "fillLayeredSrcLayer") (b := fun _ => fillLayeredSrcLayer)
          (by simp [buildLayeredMod]))))
  have hphi_m := buildLayeredPhi_meets (w := w)
    (hpotMod.get (n := "buildLayeredPhi")
      (b := fun idx => buildLayeredPhi (idx "copyPhiLayer")) (by simp [potCombineMod]))
    (copyPhiLayer_meets (w := w)
      (hpotMod.get (n := "copyPhiLayer") (b := fun _ => copyPhiLayer) (by simp [potCombineMod])))
  have hcomb_m := combineLayeredDists_meets (w := w)
    (hpotMod.get (n := "combineLayeredDists")
      (b := fun idx => combineLayeredDists (idx "combineLayeredLayer")) (by simp [potCombineMod]))
    (combineLayeredLayer_meets (w := w)
      (hpotMod.get (n := "combineLayeredLayer")
        (b := fun idx => combineLayeredLayer (idx "zAdd") (idx "zLt")) (by simp [potCombineMod]))
      hzAdd_m hzLt_m)
  have hspt_m := buildSPT_meets (w := w)
    (hsptMod.get (n := "buildSPT") (b := fun idx => buildSPT (idx "buildSPTVertex"))
      (by simp [buildSPTMod]))
    (buildSPTVertex_meets (w := w)
      (hsptMod.get (n := "buildSPTVertex") (b := fun idx => buildSPTVertex (idx "zAdd"))
        (by simp [buildSPTMod]))
      hzAdd_m)
  have hst1_m := kSSSPStage1_meets hP
    (honeMod.get (n := "kSSSPStage1")
      (b := fun idx' => kSSSPStage1
        (idx' "graphPosPartNat") (idx pc.pcName) (idx' "buildRestoreWeights") (idx' "buildGC"))
      (by simp [oneLevelMod]))
    hposPart_m hPC_m hrestore_m hbuildGC_m
  have hst2a_m := kSSSPStage2a_meets hP
    (honeMod.get (n := "kSSSPStage2a")
      (b := fun idx' => kSSSPStage2a
        (idx' "buildLayeredGraph") (idx' "buildLayeredPhi") (idx' "graphAdjust"))
      (by simp [oneLevelMod]))
    hbuildLay_m hphi_m hgraphAdj_m
  have hst2_m := kSSSPStage2_meets hP
    (honeMod.get (n := "kSSSPStage2")
      (b := fun idx' => kSSSPStage2
        (idx' "kSSSPStage2a") (idx "lemma54") (idx' "combineLayeredDists"))
      (by simp [oneLevelMod]))
    hst2a_m h54_m hcomb_m
  have hrec_m := kSSSPRec_meets hP
    (hrecMod.get (n := "kSSSPRec")
      (b := fun idx' => kSSSPRec (idx' "kSSSPRec") (idx "lemma55")
        (idx' "kSSSPStage1") (idx' "kSSSPStage2"))
      (by simp [kssspRecMod]))
    h55_m hst1_m hst2_m
  have hlam_m := computeLam_meets
    (htop.get (n := "kSSSPComputeLam") (b := fun idx => computeLam kssspLamC (idx "clog2"))
      (by simp [kssspTopMod]))
    hclog_m
  have hsp_m := computeSpace_meets (w := w)
    (htop.get (n := "kSSSPComputeSpace")
      (b := fun _ => computeSpace (pc.S_pc + 1000) (kssspSpaceExp pc.E_pc + 1))
      (by simp [kssspTopMod]))
  have hmain_proc := htop.get (n := "restrictedSSSP")
    (b := fun idx => restrictedSSSPProg
      (idx "kSSSPComputeLam") (idx "kSSSPRec") (idx "buildSPT") (idx "kSSSPComputeSpace"))
    (by simp [kssspTopMod])
  dsimp only [restrictedSSSPConst]
  exact restrictedSSSPProg_meets hP hmain_proc hlam_m hrec_m hspt_m hsp_m

end NegSSSP.Link
