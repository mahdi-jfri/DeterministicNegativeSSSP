module

public import WordRAM.Module
public import NegSSSP.Spec.Programs
public import NegSSSP.Reduction.Prog.Main
public import NegSSSP.Dijkstra.Module
public import NegSSSP.FewNeg.Prog.Lemma54
public import NegSSSP.FewNeg.Prog.Lemma55
public import NegSSSP.KSSSP.Prog.Main

/-!
# Modules of the final linked program for Theorem 1.1

This file collects every module required by the deterministic negative-weight SSSP program of
Theorem 1.1, proves that their procedure names are pairwise distinct and disjoint from
`sccRunnerMod`, proves that none uses randomness (`NoRand` / `IsDeterministic`), and proves that
linking them places every module at its assigned indices with `"ssspEntry"` at procedure `0`.

## Module inventory

The linked program has the shape required by `ssspStatement_of_callees`
(`NegSSSP/Reduction/Prog/Main.lean`):
`ssspReductionCoreMods "restrictedSSSP" "dijNonnegSSSP" ++ allExtraMods lamC pc ++ [sccRunnerMod]`,
consisting of:
1. **Lemma 5.2 reduction and shared library (`ssspReductionCoreMods`)**: `ssspEntryMod`,
   `isolatedMod`, `inputBuildMod`, `weightHelpersMod`, `checkPotMod`, `treeDistMod`,
   `checkedScaleMod "restrictedSSSP"`, `scalingMod "dijNonnegSSSP"`, `cycleFinderMod`,
   `thresholdMod`, `findNegCycleMod`, `sccMod` (shared `"computeSCC"`), `filterMod`,
   `weightOpsMod`, `signedIntMod`, `adjMod`, `arrayMod`, `bitsMod`.
2. **Dijkstra's algorithm (`dijMod`)**: binary heap, stepwise Dijkstra, full Dijkstra, and
   `"dijNonnegSSSP"` (`NegSSSP/Dijkstra/Module.lean`).
3. **Lemmas 5.4 and 5.5 (`lemma54Mod`, `lemma55Mod`)**: `NegSSSP/FewNeg/Prog/`. Both reuse the
   single `"computeSCC"` of `sccMod` and `"sccRunner"` of `sccRunnerMod` (no duplicate SCC
   procedures are needed).
4. **Lemma 5.3 (`kssspMod`)**: `NegSSSP/KSSSP/Prog/Main.lean`, also reusing `"computeSCC"` and
   `"sccRunner"`, and calling `"lemma54"`, `"lemma55"`, and the path-cover entry point `pc.pcName`.
5. **Path cover (`pc.pcMods`)**: parameterized via `PathCoverInput` (the module list, space bound,
   and uniform-in-`w` placement theorem for Theorem 4.5).
6. **SCC runner (`sccRunnerMod`)**: placed last, providing `runner sccWramProg sccWordConst` at
   `"sccRunner"`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std
open NegSSSP.Wram NegSSSP.Spec NegSSSP.Reduction NegSSSP.Dijkstra NegSSSP.FewNeg NegSSSP.KSSSP

namespace NegSSSP.Link

/-! ## Core module list (everything except path cover and `sccRunnerMod`) -/

/-- The extra modules beyond `ssspReductionCoreMods` and `sccRunnerMod` other than path cover:
Dijkstra (`dijMod`), Lemmas 5.4 and 5.5 (`lemma54Mod`, `lemma55Mod`), and Lemma 5.3 (`kssspMod`). -/
noncomputable def coreExtraMods (lamC S_pc E_pc fPC f54 f55 : ℕ) : List (Module String) :=
  [dijMod, lemma54Mod, lemma55Mod, kssspMod lamC S_pc E_pc fPC f54 f55]

/-- All modules before `pcMods` and `sccRunnerMod`. -/
noncomputable def coreNonPCMods (lamC S_pc E_pc fPC f54 f55 : ℕ) : List (Module String) :=
  ssspReductionCoreMods "restrictedSSSP" "dijNonnegSSSP" ++
    coreExtraMods lamC S_pc E_pc fPC f54 f55

/-- Computable literal list of procedure names in `ssspReductionCoreMods`. -/
def reductionCoreNames : List String :=
  ["ssspEntry", "ssspSolveCompact",
   "markActive", "copyCompactVertex", "buildCompactGraph", "writeDistOutput", "writeCycleOutput",
   "makeIndexedPairs", "scatterPairs", "buildWAdj", "unpackEncode", "buildGraphFromEncode",
   "zMulNat", "zCeilDivPlusOne", "graphMinNegWeight", "arrMulNatZ", "arrAddConstZ",
   "arrCeilDivPlusOne", "vecAddZ", "bcfGraphAddSource",
   "checkPotVertex", "checkPot",
   "extractParEdgesVertex", "extractParEdges", "collectTreeEdges", "treeBfsScan", "treeBfs",
   "computeTreeDist",
   "buildScaleTrim", "runRestrictedAndDist", "checkedScale",
   "scalingStep", "scalingLoop", "scalingPotential", "buildScalingPosGraph", "scalingSSSP",
   "findIntraEdgeVertex", "findIntraEdge", "walkCycle", "findCycle",
   "baseThreshold", "thresholdStep", "slowThresholdLoop", "slowThreshold",
   "findNegCyclePhase1", "findNegCyclePhase2", "findNegCycle",
   "computeSCC",
   "wadjCompactVertex", "wadjCompact", "fillMaskVertexPairInner", "fillMaskVertexPair",
   "fillMaskSign", "fillMaskWeightLe", "graphFilterVP", "graphFilterSign", "graphFilterWeightLe",
   "graphPosPart", "graphPosPartNat", "wadjToNat", "wadjOfNat", "graphAdjustVertex", "graphAdjust",
   "graphAdjustNatBuf",
   "zNeg", "zAdd", "zSub", "zLt", "zLe", "zMaxZero", "zMaxZeroNat", "zOfSignMag", "zSign", "zAbs",
   "zOfNat", "zNegNat",
   "adjCount", "adjFill", "adjBuild",
   "copy", "copyDown", "fill", "equal", "reverse", "sum", "argmax", "prefixSums", "copySlice",
   "bitLength", "log2", "clog2"]

/-- Computable literal list of procedure names in `dijMod`. -/
def dijModNames : List String :=
  ["heapSiftUp", "heapBestChild", "heapSiftDown", "heapPush", "heapPop",
   "dijStart", "dijHeapSize", "dijMinKey", "dijIsScanning", "dijSettledCount", "dijAccesses",
   "dijSettledAt", "dijDistAt", "dijParAt", "dijZeroPrefix", "dijCleanup",
   "dijPopSettle", "dijRelaxUnseen", "dijRelaxDecKey", "dijRelaxEdge", "dijCheckFinish",
   "dijStepWork", "dijStep", "dijRun", "dijEncodeDists", "dijNonnegSSSP"]

/-- Computable literal list of procedure names in `lemma54Mod`. -/
def lemma54ModNames : List String :=
  ["powSccConst", "addLemma54Space", "checkSccNonnegVertex", "checkSccNonneg",
   "maxAbsWeight", "buildSccPotential", "unadjustDists", "lemma54Prep", "lemma54"]

/-- Computable literal list of procedure names in `lemma55Mod`. -/
def lemma55ModNames : List String :=
  ["addLemma55Space", "buildLayerVertex", "buildLayer", "fewNegBuildLayeredGraph",
   "minDistWord", "minLayerPass", "minLayerDists", "lemma55"]

/-- Computable literal list of procedure names in `kssspMod`. -/
def kssspModNames : List String :=
  ["makeProjPairsVertex", "makeProjPairs", "restoreMarkOut", "restoreFillBucket",
   "restoreWeightsLoop", "buildRestoreWeights",
   "graphAddSource", "buildGC",
   "countLayeredMeta", "isNotLast", "copyIntraEdges", "copyInterEdges", "copyIntraVertex",
   "copyInterVertex", "fillLayeredSrcLayer", "fillLayeredSrc", "fillLayeredLayer",
   "buildLayeredGraph",
   "copyPhiLayer", "buildLayeredPhi", "combineLayeredLayer", "combineLayeredDists",
   "buildSPTVertex", "buildSPT",
   "kSSSPStage1", "kSSSPStage2a", "kSSSPStage2",
   "kSSSPRec",
   "kSSSPComputeSpace", "kSSSPComputeLam", "restrictedSSSP"]

/-- Computable literal list of all procedure names in `coreExtraMods`. -/
def coreExtraNames : List String :=
  dijModNames ++ lemma54ModNames ++ lemma55ModNames ++ kssspModNames

/-- Computable literal list of all procedure names in `coreNonPCMods`. -/
def coreNonPCNames : List String :=
  reductionCoreNames ++ coreExtraNames

private theorem linkNames_reductionCoreMods :
    linkNames (ssspReductionCoreMods "restrictedSSSP" "dijNonnegSSSP") = reductionCoreNames := by
  simp [ssspReductionCoreMods, ssspEntryMod, isolatedMod, inputBuildMod, weightHelpersMod,
    checkPotMod, treeDistMod, checkedScaleMod, scalingMod, cycleFinderMod, thresholdMod,
    findNegCycleMod, sccMod, filterMod, weightOpsMod, signedIntMod, adjMod, arrayMod, bitsMod,
    linkNames, linkProcs, reductionCoreNames]

private theorem dijMod_map_fst : dijMod.procs.map Prod.fst = dijModNames := by
  simp [dijMod, dijModNames]

private theorem lemma54Mod_map_fst : lemma54Mod.procs.map Prod.fst = lemma54ModNames := by
  simp [lemma54Mod, lemma54ModNames]

private theorem lemma55Mod_map_fst : lemma55Mod.procs.map Prod.fst = lemma55ModNames := by
  simp [lemma55Mod, lemma55ModNames]

private theorem kssspMod_map_fst (lamC S_pc E_pc fPC f54 f55 : ℕ) :
    (kssspMod lamC S_pc E_pc fPC f54 f55).procs.map Prod.fst = kssspModNames := by
  simp [kssspMod, restoreWeightsMod, buildGCMod, buildLayeredMod, potCombineMod, buildSPTMod,
    oneLevelMod, kssspRecMod, kssspTopMod, kssspModNames]

theorem linkNames_append (ms₁ ms₂ : List (Module String)) :
    linkNames (ms₁ ++ ms₂) = linkNames ms₁ ++ linkNames ms₂ := by
  simp [linkNames, linkProcs_append, List.map_append]

theorem linkNames_singleton (m : Module String) : linkNames [m] = m.names := by
  simp [linkNames, linkProcs, Module.names]

theorem linkNames_coreExtraMods (lamC S_pc E_pc fPC f54 f55 : ℕ) :
    linkNames (coreExtraMods lamC S_pc E_pc fPC f54 f55) = coreExtraNames := by
  simp only [coreExtraMods, linkNames, linkProcs_cons, linkProcs_nil, List.append_nil,
    List.map_append, dijMod_map_fst, lemma54Mod_map_fst, lemma55Mod_map_fst, kssspMod_map_fst,
    coreExtraNames, List.append_assoc]

theorem linkNames_coreNonPCMods (lamC S_pc E_pc fPC f54 f55 : ℕ) :
    linkNames (coreNonPCMods lamC S_pc E_pc fPC f54 f55) = coreNonPCNames := by
  rw [coreNonPCMods, linkNames_append, linkNames_reductionCoreMods, linkNames_coreExtraMods,
    coreNonPCNames]

private theorem disjoint_of_all_not_mem {l₁ l₂ : List String}
    (h : l₁.all (fun s => !l₂.elem s) = true) :
    ∀ a ∈ l₁, ∀ b ∈ l₂, a ≠ b := by
  intro a ha b hb hab
  subst hab
  have h1 := List.all_eq_true.mp h a ha
  simp [hb] at h1

private theorem reductionCoreNames_nodup : reductionCoreNames.Nodup := by
  rw [← linkNames_reductionCoreMods]
  exact ssspReductionCoreMods_nodup

private theorem reductionCoreNames_disj_sccRunner :
    ∀ s ∈ reductionCoreNames, s ≠ "sccRunner" ∧ s.toList.take 12 ≠ "__sccRunner_".toList := by
  rw [← linkNames_reductionCoreMods]
  exact ssspReductionCoreMods_disj_sccRunner

private theorem coreExtraNames_nodup : coreExtraNames.Nodup :=
  nodup_of_check (by decide)

private theorem coreExtraNames_disj_sccRunner :
    ∀ s ∈ coreExtraNames, s ≠ "sccRunner" ∧ s.toList.take 12 ≠ "__sccRunner_".toList := by
  decide

private theorem dijModNames_disj_red :
    ∀ a ∈ dijModNames, ∀ b ∈ reductionCoreNames, a ≠ b :=
  disjoint_of_all_not_mem (by decide)

private theorem lemma54ModNames_disj_red :
    ∀ a ∈ lemma54ModNames, ∀ b ∈ reductionCoreNames, a ≠ b :=
  disjoint_of_all_not_mem (by decide)

private theorem lemma55ModNames_disj_red :
    ∀ a ∈ lemma55ModNames, ∀ b ∈ reductionCoreNames, a ≠ b :=
  disjoint_of_all_not_mem (by decide)

private theorem kssspModNames_disj_red :
    ∀ a ∈ kssspModNames, ∀ b ∈ reductionCoreNames, a ≠ b :=
  disjoint_of_all_not_mem (by decide)

/-- Every procedure name in `coreNonPCNames` is distinct. -/
theorem coreNonPCNames_nodup : coreNonPCNames.Nodup := by
  rw [coreNonPCNames, List.nodup_append]
  refine ⟨reductionCoreNames_nodup, coreExtraNames_nodup, fun a ha b hb => ?_⟩
  simp only [coreExtraNames, List.mem_append] at hb
  rcases hb with ((hb | hb) | hb) | hb
  · exact (dijModNames_disj_red b hb a ha).symm
  · exact (lemma54ModNames_disj_red b hb a ha).symm
  · exact (lemma55ModNames_disj_red b hb a ha).symm
  · exact (kssspModNames_disj_red b hb a ha).symm

/-- Every procedure name in `coreNonPCNames` avoids `"sccRunner"` and the `"__sccRunner_"`
prefix reserved by `sccRunnerMod`. -/
theorem coreNonPCNames_disj_sccRunner :
    ∀ s ∈ coreNonPCNames, s ≠ "sccRunner" ∧ s.toList.take 12 ≠ "__sccRunner_".toList := by
  intro s hs
  rw [coreNonPCNames, List.mem_append] at hs
  rcases hs with h1 | h2
  · exact reductionCoreNames_disj_sccRunner s h1
  · exact coreExtraNames_disj_sccRunner s h2

theorem coreExtraMods_noRand (lamC S_pc E_pc fPC f54 f55 : ℕ) :
    ∀ m ∈ coreExtraMods lamC S_pc E_pc fPC f54 f55, m.NoRand := by
  intro m hm
  simp only [coreExtraMods, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact dijMod_noRand
  · exact lemma54Mod_noRand
  · exact lemma55Mod_noRand
  · exact kssspMod_noRand lamC S_pc E_pc fPC f54 f55

/-! ## Shared library placement and path-cover interface -/

/-- Placement of the shared library modules already present in `coreNonPCMods ++ [sccRunnerMod]`,
available to the path-cover modules when linked into the final program. -/
structure SharedPlaced (p : Program) (idx : String → ℕ) : Prop where
  dij : dijMod.Placed p idx
  array : arrayMod.Placed p idx
  adj : adjMod.Placed p idx
  bits : bitsMod.Placed p idx
  signedInt : signedIntMod.Placed p idx
  weightOps : weightOpsMod.Placed p idx
  filter : filterMod.Placed p idx
  scc : sccMod.Placed p idx
  sccRunner : p.HasAt (idx "sccRunner") (runner sccWramProg sccWordConst (idx "sccRunner"))
  inputBuild : inputBuildMod.Placed p idx

/-- Interface for the path-cover program (`NegSSSP/PathCover/Prog/`):
a list of deterministic modules with distinct names (disjoint from `coreNonPCNames` and
`sccRunnerMod`), a polynomial space bound `spacePC n m lam ≤ S_pc * (n + m + lam + 2) ^ E_pc`,
and a uniform-in-`w` placement theorem showing that `idx pcName` meets `pathCoverSpec w 100 spacePC`
with cost `K_PC * pathCoverCost`. -/
structure PathCoverInput where
  pcName : String
  pcMods : List (Module String)
  spacePC : ℕ → ℕ → ℕ → ℕ
  S_pc : ℕ
  E_pc : ℕ
  K_PC : ℕ
  noRand : ∀ m ∈ pcMods, m.NoRand
  nodup_pc : (linkNames pcMods).Nodup
  disj_core : ∀ s ∈ linkNames pcMods, s ∉ coreNonPCNames
  disj_scc : ∀ s ∈ linkNames pcMods,
    s ≠ "sccRunner" ∧ s.toList.take 12 ≠ "__sccRunner_".toList
  space_bound : ∀ n m lam, spacePC n m lam ≤ S_pc * (n + m + lam + 2) ^ E_pc
  meets : ∀ (w : ℕ) (p : Program) (idx : String → ℕ),
    1 < 2 ^ w →
    (∀ m ∈ pcMods, m.Placed p idx) →
    SharedPlaced p idx →
    Meets w p (idx pcName)
      ((pathCoverSpec w 100 spacePC).withCost fun x _ => K_PC * pathCoverCost x.1 x.2.2.1)

/-! ## Complete linked module list -/

/-- Template module list with dummy `kssspMod` parameters, used solely to compute the exact
procedure indices `linkIndex` (which depend only on procedure names, not bodies). -/
noncomputable def allModsTemplate (pc : PathCoverInput) : List (Module String) :=
  coreNonPCMods 0 0 0 0 0 0 ++ pc.pcMods ++ [sccRunnerMod]

/-- Procedure index of `name` in the final linked program for `pc`. -/
noncomputable def pcLinkIndex (pc : PathCoverInput) (name : String) : ℕ :=
  linkIndex (allModsTemplate pc) name

/-- All extra modules passed to `ssspStatement_of_callees`: `coreExtraMods` (with `kssspMod` wired
to the exact linked indices of `pc.pcName`, `"lemma54"`, and `"lemma55"`) followed by `pc.pcMods`. -/
noncomputable def allExtraMods (lamC : ℕ) (pc : PathCoverInput) : List (Module String) :=
  coreExtraMods lamC pc.S_pc pc.E_pc
    (pcLinkIndex pc pc.pcName) (pcLinkIndex pc "lemma54") (pcLinkIndex pc "lemma55") ++
    pc.pcMods

/-- The complete module list of the final Theorem 1.1 program. -/
noncomputable def allMods (lamC : ℕ) (pc : PathCoverInput) : List (Module String) :=
  ssspReductionCoreMods "restrictedSSSP" "dijNonnegSSSP" ++ allExtraMods lamC pc ++ [sccRunnerMod]

theorem allMods_eq_core_append (lamC : ℕ) (pc : PathCoverInput) :
    allMods lamC pc =
      coreNonPCMods lamC pc.S_pc pc.E_pc
        (pcLinkIndex pc pc.pcName) (pcLinkIndex pc "lemma54") (pcLinkIndex pc "lemma55") ++
      pc.pcMods ++ [sccRunnerMod] := by
  simp [allMods, allExtraMods, coreNonPCMods, List.append_assoc]

theorem linkNames_allMods_eq_template (lamC : ℕ) (pc : PathCoverInput) :
    linkNames (allMods lamC pc) = linkNames (allModsTemplate pc) := by
  rw [allMods_eq_core_append, allModsTemplate]
  simp only [linkNames_append, linkNames_coreNonPCMods]

theorem linkIndex_allMods_eq (lamC : ℕ) (pc : PathCoverInput) (name : String) :
    linkIndex (allMods lamC pc) name = pcLinkIndex pc name := by
  unfold pcLinkIndex linkIndex
  rw [linkNames_allMods_eq_template]

/-- All procedure names in `allMods lamC pc` are pairwise distinct. -/
theorem allMods_nodup (lamC : ℕ) (pc : PathCoverInput) :
    (linkNames (allMods lamC pc)).Nodup := by
  rw [allMods_eq_core_append]
  have hnd_pre :
      (linkNames (coreNonPCMods lamC pc.S_pc pc.E_pc
        (pcLinkIndex pc pc.pcName) (pcLinkIndex pc "lemma54") (pcLinkIndex pc "lemma55") ++
        pc.pcMods)).Nodup := by
    rw [linkNames_append, linkNames_coreNonPCMods, List.nodup_append]
    refine ⟨coreNonPCNames_nodup, pc.nodup_pc, fun a ha b hb hab => ?_⟩
    subst hab
    exact pc.disj_core a hb ha
  refine nodup_append_sccRunnerMod hnd_pre fun s hs => ?_
  rw [linkNames_append, linkNames_coreNonPCMods, List.mem_append] at hs
  rcases hs with h1 | h2
  · exact coreNonPCNames_disj_sccRunner s h1
  · exact pc.disj_scc s h2

/-- Every module in `allExtraMods lamC pc` is deterministic (`NoRand`). -/
theorem allExtraMods_noRand (lamC : ℕ) (pc : PathCoverInput) :
    ∀ m ∈ allExtraMods lamC pc, m.NoRand := by
  intro m hm
  rw [allExtraMods, List.mem_append] at hm
  rcases hm with h1 | h2
  · exact coreExtraMods_noRand _ _ _ _ _ _ m h1
  · exact pc.noRand m h2

/-- The linked program `link (allMods lamC pc)` is deterministic. -/
theorem allMods_isDeterministic (lamC : ℕ) (pc : PathCoverInput) :
    (link (allMods lamC pc)).IsDeterministic :=
  ssspProgram_isDeterministic (allExtraMods lamC pc) (allExtraMods_noRand lamC pc)

/-! ## Placement of every module in `link (allMods lamC pc)` -/

/-- Bundled placement of every module in `link (allMods lamC pc)`. -/
structure AllModsPlaced (lamC : ℕ) (pc : PathCoverInput) : Prop where
  red : SSSPReductionPlaced (link (allMods lamC pc)) (linkIndex (allMods lamC pc))
    "restrictedSSSP" "dijNonnegSSSP"
  entry0 : linkIndex (allMods lamC pc) "ssspEntry" = 0
  shared : SharedPlaced (link (allMods lamC pc)) (linkIndex (allMods lamC pc))
  dij : dijMod.Placed (link (allMods lamC pc)) (linkIndex (allMods lamC pc))
  lemma54 : lemma54Mod.Placed (link (allMods lamC pc)) (linkIndex (allMods lamC pc))
  lemma55 : lemma55Mod.Placed (link (allMods lamC pc)) (linkIndex (allMods lamC pc))
  ksssp : (kssspMod lamC pc.S_pc pc.E_pc
    (linkIndex (allMods lamC pc) pc.pcName)
    (linkIndex (allMods lamC pc) "lemma54")
    (linkIndex (allMods lamC pc) "lemma55")).Placed
      (link (allMods lamC pc)) (linkIndex (allMods lamC pc))
  pcPlaced : ∀ m ∈ pc.pcMods, m.Placed (link (allMods lamC pc)) (linkIndex (allMods lamC pc))

/-- Linking `allMods lamC pc` places every reduction, Dijkstra, FewNeg, KSSSP, path-cover, and
SCC-runner module at its assigned indices, with `"ssspEntry"` at procedure `0`. -/
theorem allMods_placed (lamC : ℕ) (pc : PathCoverInput) : AllModsPlaced lamC pc := by
  have hnd := allMods_nodup lamC pc
  obtain ⟨hred, h0⟩ := ssspReductionPlaced_of_link (allExtraMods lamC pc) hnd
  have hmem_extra : ∀ m ∈ allExtraMods lamC pc, m ∈ allMods lamC pc := fun m hm => by
    simp [allMods, hm]
  have hpl_extra : ∀ m ∈ allExtraMods lamC pc,
      m.Placed (link (allMods lamC pc)) (linkIndex (allMods lamC pc)) :=
    fun m hm => link_placed hnd (hmem_extra m hm)
  have hdij : dijMod.Placed (link (allMods lamC pc)) (linkIndex (allMods lamC pc)) :=
    hpl_extra dijMod (by simp [allExtraMods, coreExtraMods])
  have h54 : lemma54Mod.Placed (link (allMods lamC pc)) (linkIndex (allMods lamC pc)) :=
    hpl_extra lemma54Mod (by simp [allExtraMods, coreExtraMods])
  have h55 : lemma55Mod.Placed (link (allMods lamC pc)) (linkIndex (allMods lamC pc)) :=
    hpl_extra lemma55Mod (by simp [allExtraMods, coreExtraMods])
  have hksssp_raw : (kssspMod lamC pc.S_pc pc.E_pc
      (pcLinkIndex pc pc.pcName) (pcLinkIndex pc "lemma54") (pcLinkIndex pc "lemma55")).Placed
      (link (allMods lamC pc)) (linkIndex (allMods lamC pc)) :=
    hpl_extra _ (by simp [allExtraMods, coreExtraMods])
  have hksssp : (kssspMod lamC pc.S_pc pc.E_pc
      (linkIndex (allMods lamC pc) pc.pcName)
      (linkIndex (allMods lamC pc) "lemma54")
      (linkIndex (allMods lamC pc) "lemma55")).Placed
      (link (allMods lamC pc)) (linkIndex (allMods lamC pc)) := by
    rwa [linkIndex_allMods_eq, linkIndex_allMods_eq, linkIndex_allMods_eq]
  have hpc : ∀ m ∈ pc.pcMods,
      m.Placed (link (allMods lamC pc)) (linkIndex (allMods lamC pc)) :=
    fun m hm => hpl_extra m (by simp [allExtraMods, hm])
  have hshared : SharedPlaced (link (allMods lamC pc)) (linkIndex (allMods lamC pc)) :=
    ⟨hdij, hred.array, hred.adj, hred.bits, hred.signedInt, hred.weightOps, hred.filter,
      hred.scc, hred.sccRunner, hred.inputBuild⟩
  exact ⟨hred, h0, hshared, hdij, h54, h55, hksssp, hpc⟩

/-! ## Non-vacuity witness for the core linked program -/

/-- Non-vacuity witness: all core modules (`ssspReductionCoreMods`, `dijMod`, `lemma54Mod`,
`lemma55Mod`, `kssspMod`, `sccRunnerMod`) link cleanly with distinct names and no randomness,
placing every module simultaneously. -/
theorem coreMods_nonvacuous :
    let ms := coreNonPCMods 0 0 0 0 0 0 ++ [sccRunnerMod]
    (linkNames ms).Nodup ∧
    (link ms).IsDeterministic ∧
    SSSPReductionPlaced (link ms) (linkIndex ms) "restrictedSSSP" "dijNonnegSSSP" ∧
    linkIndex ms "ssspEntry" = 0 ∧
    SharedPlaced (link ms) (linkIndex ms) ∧
    lemma54Mod.Placed (link ms) (linkIndex ms) ∧
    lemma55Mod.Placed (link ms) (linkIndex ms) ∧
    (kssspMod 0 0 0 0 0 0).Placed (link ms) (linkIndex ms) := by
  intro ms
  have hnd : (linkNames ms).Nodup := by
    refine nodup_append_sccRunnerMod ?_ ?_
    · rw [linkNames_coreNonPCMods]; exact coreNonPCNames_nodup
    · intro s hs; rw [linkNames_coreNonPCMods] at hs; exact coreNonPCNames_disj_sccRunner s hs
  have hms_eq : ms = ssspReductionCoreMods "restrictedSSSP" "dijNonnegSSSP" ++
      coreExtraMods 0 0 0 0 0 0 ++ [sccRunnerMod] := rfl
  have hdet : (link ms).IsDeterministic :=
    ssspProgram_isDeterministic (coreExtraMods 0 0 0 0 0 0) (coreExtraMods_noRand 0 0 0 0 0 0)
  obtain ⟨hred, h0⟩ := ssspReductionPlaced_of_link (coreExtraMods 0 0 0 0 0 0) hnd
  have hdij : dijMod.Placed (link ms) (linkIndex ms) :=
    link_placed hnd (by simp [ms, coreNonPCMods, coreExtraMods])
  have h54 : lemma54Mod.Placed (link ms) (linkIndex ms) :=
    link_placed hnd (by simp [ms, coreNonPCMods, coreExtraMods])
  have h55 : lemma55Mod.Placed (link ms) (linkIndex ms) :=
    link_placed hnd (by simp [ms, coreNonPCMods, coreExtraMods])
  have hksssp : (kssspMod 0 0 0 0 0 0).Placed (link ms) (linkIndex ms) :=
    link_placed hnd (by simp [ms, coreNonPCMods, coreExtraMods])
  exact ⟨hnd, hdet, hred, h0,
    ⟨hdij, hred.array, hred.adj, hred.bits, hred.signedInt, hred.weightOps, hred.filter,
      hred.scc, hred.sccRunner, hred.inputBuild⟩,
    h54, h55, hksssp⟩

end NegSSSP.Link
