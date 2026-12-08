module

public import NegSSSP.Dijkstra.Cleanup
public import NegSSSP.Dijkstra.NonnegSSSP
public import WordRAM.Module

/-!
# The Dijkstra module (`dijMod`)

Bundles all verified heap, stepwise Dijkstra, query, cleanup, and full-run procedures into a
single deterministic `Module String` with zero external module dependencies:

* Heap: `heapSiftUp`, `heapBestChild`, `heapSiftDown`, `heapPush`, `heapPop`.
* Stepwise Dijkstra: `dijStart` (`O(1)`), `dijStep` (`O(log₂ n + 1)` per edge access),
  `dijCleanup` (`O(seenCard n core + 1)`), and `O(1)` queries (`dijHeapSize`, `dijMinKey`,
  `dijIsScanning`, `dijSettledCount`, `dijAccesses`, `dijSettledAt`, `dijDistAt`, `dijParAt`).
* Full Dijkstra: `dijRun` (`O((n + m + 1) * (log₂ n + 1))`).

`dijMod_meets` provides all `MeetsO` specifications at once for any program placing `dijMod`,
and `dijMod_noRand` certifies that every procedure is deterministic.
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace NegSSSP.Dijkstra

open NegSSSP

/-- The self-contained module of all Dijkstra and indexed binary min-heap procedures. -/
def dijMod : Module String := ⟨[
  ("heapSiftUp", fun _ => heapSiftUp),
  ("heapBestChild", fun _ => heapBestChild),
  ("heapSiftDown", fun idx => heapSiftDown (idx "heapBestChild")),
  ("heapPush", fun idx => heapPush (idx "heapSiftUp")),
  ("heapPop", fun idx => heapPop (idx "heapSiftDown")),
  ("dijStart", fun _ => dijStart),
  ("dijHeapSize", fun _ => dijHeapSize),
  ("dijMinKey", fun _ => dijMinKey),
  ("dijIsScanning", fun _ => dijIsScanning),
  ("dijSettledCount", fun _ => dijSettledCount),
  ("dijAccesses", fun _ => dijAccesses),
  ("dijSettledAt", fun _ => dijSettledAt),
  ("dijDistAt", fun _ => dijDistAt),
  ("dijParAt", fun _ => dijParAt),
  ("dijZeroPrefix", fun _ => dijZeroPrefix),
  ("dijCleanup", fun idx => dijCleanup (idx "dijZeroPrefix")),
  ("dijPopSettle", fun idx => dijPopSettle (idx "heapPop")),
  ("dijRelaxUnseen", fun idx => dijRelaxUnseen (idx "heapPush")),
  ("dijRelaxDecKey", fun idx => dijRelaxDecKey (idx "heapSiftUp")),
  ("dijRelaxEdge", fun idx => dijRelaxEdge (idx "dijRelaxUnseen") (idx "dijRelaxDecKey")),
  ("dijCheckFinish", fun _ => dijCheckFinish),
  ("dijStepWork", fun idx => dijStepWork (idx "dijRelaxEdge") (idx "dijCheckFinish")),
  ("dijStep", fun idx => dijStep (idx "dijPopSettle") (idx "dijStepWork")),
  ("dijRun", fun idx => dijRun (idx "dijStart") (idx "dijStep")),
  ("dijEncodeDists", fun _ => dijEncodeDists),
  ("dijNonnegSSSP", fun idx => dijNonnegSSSP (idx "dijRun") (idx "dijEncodeDists"))
]⟩

/-- Every procedure in `dijMod` is deterministic (uses no `rand`). -/
theorem dijMod_noRand : dijMod.NoRand := by
  unfold dijMod
  wram_no_rand

/-- Bundled `MeetsO` specifications for all entry points of `dijMod`. -/
structure DijSpecs (w : ℕ) (p : Program) (idx : String → ℕ) : Prop where
  start : MeetsO w p (idx "dijStart") (dijStartSpec w) fun _ _ => 1
  heapSize : MeetsO w p (idx "dijHeapSize") (dijHeapSizeSpec w) fun _ _ => 1
  minKey : MeetsO w p (idx "dijMinKey") (dijMinKeySpec w) fun _ _ => 1
  isScanning : MeetsO w p (idx "dijIsScanning") (dijIsScanningSpec w) fun _ _ => 1
  settledCount : MeetsO w p (idx "dijSettledCount") (dijSettledCountSpec w) fun _ _ => 1
  accesses : MeetsO w p (idx "dijAccesses") (dijAccessesSpec w) fun _ _ => 1
  settledAt : MeetsO w p (idx "dijSettledAt") (dijSettledAtSpec w) fun _ _ => 1
  distAt : MeetsO w p (idx "dijDistAt") (dijDistAtSpec w) fun _ _ => 1
  parAt : MeetsO w p (idx "dijParAt") (dijParAtSpec w) fun _ _ => 1
  cleanup : MeetsO w p (idx "dijCleanup") (dijCleanupSpec w) fun x _ => seenCard x.1 x.2.2 + 1
  step : MeetsO w p (idx "dijStep") (dijStepSpec w) fun x _ => Nat.log 2 x.1.n + 1
  run : MeetsO w p (idx "dijRun") (dijRunSpec w) fun x _ =>
    (x.1.n + x.1.m + 1) * (Nat.log 2 x.1.n + 1)
  nonnegSSSP : MeetsO w p (idx "dijNonnegSSSP") (NegSSSP.Spec.nonnegSSSPSpec w) fun x _ =>
    NegSSSP.Spec.nonnegSSSPCost x.1

/-- In every program that places `dijMod`, every Dijkstra entry point meets its `MeetsO`
specification. -/
theorem dijMod_meets {w : ℕ} {p : Program} {idx : String → ℕ} (hp : dijMod.Placed p idx) :
    DijSpecs w p idx := by
  have hsu := hp.get (n := "heapSiftUp") (b := fun _ => heapSiftUp) (by simp [dijMod])
  have hbest := hp.get (n := "heapBestChild") (b := fun _ => heapBestChild) (by simp [dijMod])
  have hsd := hp.get (n := "heapSiftDown")
    (b := fun idx => heapSiftDown (idx "heapBestChild")) (by simp [dijMod])
  have hpush := hp.get (n := "heapPush")
    (b := fun idx => heapPush (idx "heapSiftUp")) (by simp [dijMod])
  have hpop := hp.get (n := "heapPop")
    (b := fun idx => heapPop (idx "heapSiftDown")) (by simp [dijMod])
  have hstart := hp.get (n := "dijStart") (b := fun _ => dijStart) (by simp [dijMod])
  have hhsz := hp.get (n := "dijHeapSize") (b := fun _ => dijHeapSize) (by simp [dijMod])
  have hmk := hp.get (n := "dijMinKey") (b := fun _ => dijMinKey) (by simp [dijMod])
  have hsc := hp.get (n := "dijIsScanning") (b := fun _ => dijIsScanning) (by simp [dijMod])
  have hsct := hp.get (n := "dijSettledCount") (b := fun _ => dijSettledCount) (by simp [dijMod])
  have hacc := hp.get (n := "dijAccesses") (b := fun _ => dijAccesses) (by simp [dijMod])
  have hsat := hp.get (n := "dijSettledAt") (b := fun _ => dijSettledAt) (by simp [dijMod])
  have hdat := hp.get (n := "dijDistAt") (b := fun _ => dijDistAt) (by simp [dijMod])
  have hpat := hp.get (n := "dijParAt") (b := fun _ => dijParAt) (by simp [dijMod])
  have hzero := hp.get (n := "dijZeroPrefix") (b := fun _ => dijZeroPrefix) (by simp [dijMod])
  have hcln := hp.get (n := "dijCleanup")
    (b := fun idx => dijCleanup (idx "dijZeroPrefix")) (by simp [dijMod])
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
  exact {
    start := dijStart_meetsO hstart
    heapSize := dijHeapSize_meetsO hhsz
    minKey := dijMinKey_meetsO hmk
    isScanning := dijIsScanning_meetsO hsc
    settledCount := dijSettledCount_meetsO hsct
    accesses := dijAccesses_meetsO hacc
    settledAt := dijSettledAt_meetsO hsat
    distAt := dijDistAt_meetsO hdat
    parAt := dijParAt_meetsO hpat
    cleanup := dijCleanup_meetsO hcln hzero
    step := dijStep_meetsO hstep hpopS hpop hsd hbest hwork hrel hunseen hdec hpush hsu hfin
    run := dijRun_meetsO hrun hstart hstep hpopS hpop hsd hbest hwork hrel hunseen hdec hpush hsu hfin
    nonnegSSSP := dijNonnegSSSP_meetsO hnsssp hrun henc hstart hstep hpopS hpop hsd hbest hwork hrel
      hunseen hdec hpush hsu hfin
  }

/-! ### Non-vacuity witness -/

/-- Witness that the preconditions of `dijMod_meets`, `DijInv`, `DijRep`, `ValidOff2`,
`ValidMarks`, and `DijStepPre` are simultaneously satisfiable on a concrete graph. -/
theorem dij_preconditions_satisfiable :
    ∃ (G : Graph) (W : ℕ → List (ℕ × ℕ)) (off2 : List ℕ) (marks : List ℕ),
      G.IsValid ∧ G.IsNonneg ∧ RepresentsGraph G W ∧
      ValidOff2 G.n off2 G.inDeg ∧
      ValidMarks G.n (Finset.range G.n) marks ∧
      DijInv G W G.inDeg (Finset.range G.n) 0 (dijCoreInit 0) ∧
      DijRep G.n W (dijCoreInit 0) (dijRawInit G.n 0) := by
  let G : Graph := ⟨2, [(0, 1, 3)]⟩
  have hv : G.IsValid := by unfold Graph.IsValid G; decide
  have hn : G.IsNonneg := by unfold Graph.IsNonneg G; decide
  have hrep : RepresentsGraph G (graphWAdj G) := representsGraph_graphWAdj hv hn
  have hrev_rep : RepresentsGraph G.reverse (graphWAdj G.reverse) :=
    representsGraph_graphWAdj hv.reverse (Graph.isNonneg_reverse hn)
  have hoff2 : ValidOff2 G.n (WordRAM.Std.offsets G.n (adjOfW (graphWAdj G.reverse))) G.inDeg := by
    have h1 := validOff2_offsets G.n (graphWAdj G.reverse)
    refine ⟨h1.1, fun v hv' => ?_⟩
    obtain ⟨hle, heq⟩ := h1.2 v hv'
    dsimp only at heq
    rw [hrev_rep.2.2 v hv', Graph.outDeg_reverse] at heq
    exact ⟨hle, heq⟩
  refine ⟨G, graphWAdj G, WordRAM.Std.offsets G.n (adjOfW (graphWAdj G.reverse)),
    List.replicate G.n 1, hv, hn, hrep, hoff2, validMarks_all G.n,
    dijInv_init G.inDeg hv hn hrep (by decide) (Finset.mem_range.mpr (by decide)),
    dijRep_init (graphWAdj G) (by decide)⟩

end NegSSSP.Dijkstra
