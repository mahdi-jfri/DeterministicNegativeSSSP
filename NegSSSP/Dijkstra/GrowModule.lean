module

public import NegSSSP.Dijkstra.GrowInterleave
public import NegSSSP.Dijkstra.GrowRead
public import NegSSSP.Dijkstra.Module

/-!
# The interleaved ball-growing module (`dijGrowMod`)

Bundles all verified Section 4.2 interleaved ball-growing procedures into a deterministic
`Module String` that links against `dijMod`:

* `growShellDone` (`O(1)`): checks whether the current radius shell is finished.
* `growAdvanceShell` (`O(1)`): advances `idx` by one shell and tests `a * deg ≤ b * prevDeg`.
* `growCheckShell` (`O(1)`): updates growing metadata after a `dijStep` call.
* `growOneStep` (`O(log₂ n + 1)`): runs one `dijStep` followed by `growCheckShell`.
* `dijGrowInterleave` (`O((min(deg_G(B^out), deg_G(B^in)) + 1) * (log₂ n + 1))`): grows `B^out`
  and `B^in` in lockstep until the smaller side reaches its stopping index (ties go out).
* `dijGrowFinish` (`O((deg_G(ball) + 1) * (log₂ n + 1))`): continues an unfinished side to its
  stopping index (`stopOut` on `G`, or `stopIn` on `G.reverse`).
* `dijGrowRead` (`O(|ball| + 1)`): extracts `ball(i)`, `ball(i - 1)`, and SPT parents into caller
  buffers with `IsSPT` proofs (`GrowReadPost` for out-side, `growRead_post_in` for in-side).
* `dijGrowCleanup` (`O(seenCard n core1 + seenCard n core2 + 1)`): restores both `dijState` blocks
  and the 6-word metadata block to all zeros.

`dijGrowMod_meets` provides all `MeetsO` specifications at once for any program placing both
`dijGrowMod` and `dijMod` (for example via `dijMod.append dijGrowMod`), and `dijGrowMod_noRand`
certifies that every procedure is deterministic.
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace NegSSSP.Dijkstra

open NegSSSP NegSSSP.PathCover NegSSSP.Wram

/-- The module of interleaved ball-growing, ball-finishing, result-reading, and dual-cleanup
procedures (linking against `dijMod`). -/
def dijGrowMod : Module String := ⟨[
  ("growShellDone", fun idx => growShellDone (idx "dijHeapSize") (idx "dijMinKey")),
  ("growAdvanceShell", fun idx => growAdvanceShell (idx "growShellDone")),
  ("growCheckShell", fun idx =>
    growCheckShell (idx "dijIsScanning") (idx "dijAccesses")
      (idx "growShellDone") (idx "growAdvanceShell")),
  ("growOneStep", fun idx => growOneStep (idx "dijStep") (idx "growCheckShell")),
  ("dijGrowInterleave", fun idx => dijGrowInterleave (idx "dijStart") (idx "growOneStep")),
  ("dijGrowFinish", fun idx => dijGrowFinish (idx "growOneStep")),
  ("dijGrowRead", fun idx =>
    dijGrowRead (idx "dijSettledCount") (idx "dijSettledAt")
      (idx "dijDistAt") (idx "dijParAt")),
  ("dijGrowCleanup", fun idx => dijGrowCleanup (idx "dijCleanup"))
]⟩

/-- Every procedure in `dijGrowMod` is deterministic (uses no `rand`). -/
theorem dijGrowMod_noRand : dijGrowMod.NoRand := by
  unfold dijGrowMod
  wram_no_rand

/-- Target asymptotic cost bound for `dijGrowInterleave`:
`(min(deg_G(B^out), deg_G(B^in)) + 1) * (log₂ n + 1)`. -/
noncomputable def dijGrowInterleaveBound (G : Graph) (A : Finset ℕ) (u d a b : ℕ) : ℕ :=
  (min (G.degSum (outBall G A u (d : ℝ) (stopOut G A u d a b)))
    (G.degSum (inBall G A u (d : ℝ) (stopIn G A u d a b))) + 1) * (Nat.log 2 G.n + 1)

/-- Target asymptotic cost bound for `dijGrowFinish`:
`(deg_G(B^out) + 1) * (log₂ n + 1)` (on `G.reverse`, this equals `(deg_G(B^in) + 1) * (log₂ n + 1)`). -/
noncomputable def dijGrowFinishBound (G : Graph) (A : Finset ℕ) (u d a b : ℕ) : ℕ :=
  (G.degSum (outBall G A u (d : ℝ) (stopOut G A u d a b)) + 1) * (Nat.log 2 G.n + 1)

/-- Target asymptotic cost bound for `dijGrowRead`: `|B^out| + 1` (on `G.reverse`, `|B^in| + 1`). -/
noncomputable def dijGrowReadBound (G : Graph) (A : Finset ℕ) (u d a b : ℕ) : ℕ :=
  (outBall G A u (d : ℝ) (stopOut G A u d a b)).card + 1

/-- Bundled `MeetsO` specifications for all entry points of `dijGrowMod`. -/
structure DijGrowSpecs (w : ℕ) (p : Program) (idx : String → ℕ) : Prop where
  shellDone : MeetsO w p (idx "growShellDone") (growShellDoneSpec w) fun _ _ => 1
  checkShell : MeetsO w p (idx "growCheckShell") (growCheckShellSpec w) fun _ _ => 1
  oneStep : MeetsO w p (idx "growOneStep") (growOneStepSpec w) fun x _ => Nat.log 2 x.1.n + 1
  interleave : MeetsO w p (idx "dijGrowInterleave") (dijGrowInterleaveSpec w) fun x _ =>
    dijGrowInterleaveBound x.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1
  finish : MeetsO w p (idx "dijGrowFinish") (dijGrowFinishSpec w) fun x _ =>
    dijGrowFinishBound x.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1
  read : MeetsO w p (idx "dijGrowRead") (dijGrowReadSpec w) fun x _ =>
    dijGrowReadBound x.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1
  cleanup : MeetsO w p (idx "dijGrowCleanup") (dijGrowCleanupSpec w) fun x _ =>
    seenCard x.1 x.2.2.2.1 + seenCard x.1 x.2.2.2.2.1 + 1

private theorem mul_bound_interleave (T L K : ℕ) (hT : T ≤ 2000 * (L + 1)) :
    (2 * T + 100) * (K + 1) + 2 * dijStartCost + 200 ≤ 5000 * ((K + 1) * (L + 1)) := by
  have h1 : 2 * T + 100 ≤ 4100 * (L + 1) := by
    have : 1 ≤ L + 1 := Nat.succ_pos _
    omega
  have h2 : (2 * T + 100) * (K + 1) ≤ 4100 * (L + 1) * (K + 1) :=
    Nat.mul_le_mul_right (K + 1) h1
  have h3 : 2 * dijStartCost + 200 ≤ 900 * ((K + 1) * (L + 1)) := by
    have hpos : 1 ≤ (K + 1) * (L + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    simp only [dijStartCost]; omega
  calc
    (2 * T + 100) * (K + 1) + 2 * dijStartCost + 200
        ≤ 4100 * (L + 1) * (K + 1) + 900 * ((K + 1) * (L + 1)) := by omega
    _ = 5000 * ((K + 1) * (L + 1)) := by ring

private theorem mul_bound_finish (T L K : ℕ) (hT : T ≤ 2000 * (L + 1)) :
    (T + 40) * (K + 1) + 80 ≤ 2500 * ((K + 1) * (L + 1)) := by
  have h1 : T + 40 ≤ 2040 * (L + 1) := by
    have : 1 ≤ L + 1 := Nat.succ_pos _
    omega
  have h2 : (T + 40) * (K + 1) ≤ 2040 * (L + 1) * (K + 1) :=
    Nat.mul_le_mul_right (K + 1) h1
  have h3 : 80 ≤ 460 * ((K + 1) * (L + 1)) := by
    have hpos : 1 ≤ (K + 1) * (L + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    omega
  calc
    (T + 40) * (K + 1) + 80
        ≤ 2040 * (L + 1) * (K + 1) + 460 * ((K + 1) * (L + 1)) := by omega
    _ = 2500 * ((K + 1) * (L + 1)) := by ring

/-- In every program that places both `dijGrowMod` and `dijMod`, every ball-growing entry point
meets its `MeetsO` specification. -/
theorem dijGrowMod_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hp : dijGrowMod.Placed p idx) (hdij : dijMod.Placed p idx) :
    DijGrowSpecs w p idx := by
  -- Extract `dijMod` placements
  have hsu := hdij.get (n := "heapSiftUp") (b := fun _ => heapSiftUp) (by simp [dijMod])
  have hbest := hdij.get (n := "heapBestChild") (b := fun _ => heapBestChild) (by simp [dijMod])
  have hsd := hdij.get (n := "heapSiftDown")
    (b := fun idx => heapSiftDown (idx "heapBestChild")) (by simp [dijMod])
  have hpush := hdij.get (n := "heapPush")
    (b := fun idx => heapPush (idx "heapSiftUp")) (by simp [dijMod])
  have hpop := hdij.get (n := "heapPop")
    (b := fun idx => heapPop (idx "heapSiftDown")) (by simp [dijMod])
  have hstart := hdij.get (n := "dijStart") (b := fun _ => dijStart) (by simp [dijMod])
  have hhsz := hdij.get (n := "dijHeapSize") (b := fun _ => dijHeapSize) (by simp [dijMod])
  have hmk := hdij.get (n := "dijMinKey") (b := fun _ => dijMinKey) (by simp [dijMod])
  have hsc := hdij.get (n := "dijIsScanning") (b := fun _ => dijIsScanning) (by simp [dijMod])
  have hsct := hdij.get (n := "dijSettledCount") (b := fun _ => dijSettledCount) (by simp [dijMod])
  have hacc := hdij.get (n := "dijAccesses") (b := fun _ => dijAccesses) (by simp [dijMod])
  have hsat := hdij.get (n := "dijSettledAt") (b := fun _ => dijSettledAt) (by simp [dijMod])
  have hdat := hdij.get (n := "dijDistAt") (b := fun _ => dijDistAt) (by simp [dijMod])
  have hpat := hdij.get (n := "dijParAt") (b := fun _ => dijParAt) (by simp [dijMod])
  have hzero := hdij.get (n := "dijZeroPrefix") (b := fun _ => dijZeroPrefix) (by simp [dijMod])
  have hcln := hdij.get (n := "dijCleanup")
    (b := fun idx => dijCleanup (idx "dijZeroPrefix")) (by simp [dijMod])
  have hpopS := hdij.get (n := "dijPopSettle")
    (b := fun idx => dijPopSettle (idx "heapPop")) (by simp [dijMod])
  have hunseen := hdij.get (n := "dijRelaxUnseen")
    (b := fun idx => dijRelaxUnseen (idx "heapPush")) (by simp [dijMod])
  have hdec := hdij.get (n := "dijRelaxDecKey")
    (b := fun idx => dijRelaxDecKey (idx "heapSiftUp")) (by simp [dijMod])
  have hrel := hdij.get (n := "dijRelaxEdge")
    (b := fun idx => dijRelaxEdge (idx "dijRelaxUnseen") (idx "dijRelaxDecKey")) (by simp [dijMod])
  have hfin := hdij.get (n := "dijCheckFinish") (b := fun _ => dijCheckFinish) (by simp [dijMod])
  have hwork := hdij.get (n := "dijStepWork")
    (b := fun idx => dijStepWork (idx "dijRelaxEdge") (idx "dijCheckFinish")) (by simp [dijMod])
  have hstep := hdij.get (n := "dijStep")
    (b := fun idx => dijStep (idx "dijPopSettle") (idx "dijStepWork")) (by simp [dijMod])
  -- Extract `dijGrowMod` placements
  have hshd := hp.get (n := "growShellDone")
    (b := fun idx => growShellDone (idx "dijHeapSize") (idx "dijMinKey")) (by simp [dijGrowMod])
  have hadv := hp.get (n := "growAdvanceShell")
    (b := fun idx => growAdvanceShell (idx "growShellDone")) (by simp [dijGrowMod])
  have hchk := hp.get (n := "growCheckShell")
    (b := fun idx => growCheckShell (idx "dijIsScanning") (idx "dijAccesses")
      (idx "growShellDone") (idx "growAdvanceShell")) (by simp [dijGrowMod])
  have hone := hp.get (n := "growOneStep")
    (b := fun idx => growOneStep (idx "dijStep") (idx "growCheckShell")) (by simp [dijGrowMod])
  have hint := hp.get (n := "dijGrowInterleave")
    (b := fun idx => dijGrowInterleave (idx "dijStart") (idx "growOneStep")) (by simp [dijGrowMod])
  have hgfin := hp.get (n := "dijGrowFinish")
    (b := fun idx => dijGrowFinish (idx "growOneStep")) (by simp [dijGrowMod])
  have hread := hp.get (n := "dijGrowRead")
    (b := fun idx => dijGrowRead (idx "dijSettledCount") (idx "dijSettledAt")
      (idx "dijDistAt") (idx "dijParAt")) (by simp [dijGrowMod])
  have hgcln := hp.get (n := "dijGrowCleanup")
    (b := fun idx => dijGrowCleanup (idx "dijCleanup")) (by simp [dijGrowMod])
  -- Assemble concrete `Meets` witnesses
  have hm_start := dijStart_meets (w := w) hstart
  have hm_hsz := dijHeapSize_meets (w := w) hhsz
  have hm_mk := dijMinKey_meets (w := w) hmk
  have hm_sc := dijIsScanning_meets (w := w) hsc
  have hm_sct := dijSettledCount_meets (w := w) hsct
  have hm_acc := dijAccesses_meets (w := w) hacc
  have hm_sat := dijSettledAt_meets (w := w) hsat
  have hm_dat := dijDistAt_meets (w := w) hdat
  have hm_pat := dijParAt_meets (w := w) hpat
  have hm_step := dijStep_meets (w := w) hstep
    (dijPopSettle_meets hpopS
      (heapPop_meets hpop (heapSiftDown_meets hsd (heapBestChild_meets hbest))))
    (dijStepWork_meets hwork
      (dijRelaxEdge_meets hrel
        (dijRelaxUnseen_meets hunseen (heapPush_meets hpush (heapSiftUp_meets hsu)))
        (dijRelaxDecKey_meets hdec (heapSiftUp_meets hsu)))
      (dijCheckFinish_meets hfin))
  have hm_shd := growShellDone_meets (w := w) hshd hm_hsz hm_mk
  have hm_adv := growAdvanceShell_meets (w := w) hadv hm_shd
  have hm_chk := growCheckShell_meets (w := w) hchk hm_sc hm_acc hm_shd hm_adv
  have hm_one := growOneStep_meets (w := w) hone hm_step hm_chk
  have hone_le : ∀ n : ℕ,
      growOneStepCost (dijStepCost
        (dijPopSettleCost (heapPopCost (heapSiftDownCost heapBestChildCost)))
        (dijStepWorkCost (dijRelaxEdgeCost
          (dijRelaxUnseenCost (heapPushCost heapSiftUpCost))
          (dijRelaxDecKeyCost heapSiftUpCost)))) n ≤
      2000 * (Nat.log 2 n + 1) := fun n => by
    simp only [growOneStepCost, growCheckShellCost, growAdvanceShellCost, growShellDoneCost,
      dijStepCost, dijPopSettleCost, heapPopCost, heapSiftDownCost, heapBestChildCost,
      dijStepWorkCost, dijRelaxEdgeCost, dijRelaxUnseenCost, dijRelaxDecKeyCost, heapPushCost,
      heapSiftUpCost, dijCheckFinishCost, dijQueryCost]
    wr_omega
  exact {
    shellDone := growShellDone_meetsO hshd hm_hsz hm_mk
    checkShell := growCheckShell_meetsO hchk hm_sc hm_acc hm_shd hm_adv
    oneStep := MeetsO.of_meets hm_one ⟨2000, fun x => hone_le x.1.1.n⟩
    interleave := MeetsO.of_meets (dijGrowInterleave_meets hint hm_start hm_one)
      ⟨5000, fun x => by
        dsimp only [dijGrowInterleaveCost, dijGrowInterleaveBound]
        exact mul_bound_interleave _ _ _ (hone_le x.1.1.n)⟩
    finish := MeetsO.of_meets (dijGrowFinish_meets hgfin hm_one)
      ⟨2500, fun x => by
        dsimp only [dijGrowFinishCost, dijGrowFinishBound]
        exact mul_bound_finish _ _ _ (hone_le x.1.1.n)⟩
    read := dijGrowRead_meetsO hread hm_sct hm_sat hm_dat hm_pat
    cleanup := dijGrowCleanup_meetsO hgcln hcln hzero
  }

/-! ### Non-vacuity witness -/

/-- Witness that the preconditions of `dijGrowInterleave`, `dijGrowFinish`, `dijGrowRead`, and
`dijGrowCleanup` are simultaneously satisfiable on a concrete graph. -/
theorem dijGrow_preconditions_satisfiable :
    ∃ (w : ℕ) (G : Graph) (A : Finset ℕ) (u d a b : ℕ) (marks : List ℕ)
      (st1 st2 md : ℕ),
      GrowInterleavePre w G G.reverse A u d a b marks st1 st2 md ∧
      GrowSideInv G (graphWAdj G) A u d a b (growSideInit u) ∧
      GrowSideInv G.reverse (graphWAdj G.reverse) A u d a b (growSideInit u) ∧
      1 ≤ stopOut G A u d a b ∧
      1 ≤ stopIn G A u d a b := by
  let G : Graph := ⟨2, [(0, 1, 3)]⟩
  have hv : G.IsValid := by unfold Graph.IsValid G; decide
  have hn : G.IsNonneg := by unfold Graph.IsNonneg G; decide
  have hrep : RepresentsGraph G (graphWAdj G) := representsGraph_graphWAdj hv hn
  have hrev_rep : RepresentsGraph G.reverse (graphWAdj G.reverse) :=
    representsGraph_graphWAdj hv.reverse (Graph.isNonneg_reverse hn)
  have hm_eq : G.m = 1 := rfl
  have hmw : G.maxWeight ≤ 3 := by
    unfold Graph.maxWeight G
    decide
  refine ⟨16, G, Finset.range G.n, 0, 2, 1, 2, List.replicate G.n 1, 0, 100, 200, ?_, ?_, ?_,
    one_le_stopOut G _ 0 2 1 2, one_le_stopIn G _ 0 2 1 2⟩
  · refine ⟨hv, hn, SameGraph.refl G.reverse, by decide, Finset.mem_range.mpr (by decide),
      by omega, by omega, validMarks_all G.n, ?_, ?_, ?_, ?_, ?_⟩
    · unfold dijStateSize G; norm_num
    · unfold dijStateSize G; norm_num
    · norm_num
    · change 2 * G.maxWeight + 2 * 2 + 2 < 2 ^ 16; omega
    · rw [hm_eq]; norm_num
  · exact growSideInv_init hv hn hrep (by decide) (Finset.mem_range.mpr (by decide))
      (by omega) (by omega)
  · exact growSideInv_init hv.reverse (Graph.isNonneg_reverse hn) hrev_rep (by decide)
      (Finset.mem_range.mpr (by decide)) (by omega) (by omega)

end NegSSSP.Dijkstra
