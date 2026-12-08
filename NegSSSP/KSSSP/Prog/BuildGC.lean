module

public import WordRAM.Sep.Tactic
public import WordRAM.Sep.CostSpec
public import WordRAM.Std.Array
public import WordRAM.Syntax
public import WordRAM.Module
public import NegSSSP.KSSSP.Prog.MathHelpers
public import NegSSSP.Wram.SCCLocal
public import NegSSSP.Wram.Filter
import NegSSSP.Wram.AddSource

/-!
# Building `G^C = sccGraph G' comp` on the word RAM

This file implements Step 4 of one level of `kSSSP` (Section 5.1):

1. `graphAddSource`: given `wadj o b wt G` (`EdgesValid G`), builds `wadj` of `addSource G`
   (appending vertex `G.n` with `0`-weight edges `(G.n, v, 0)` for all `v < G.n`) directly in CSR
   format in `O(G.n + G.m + 1)` time and `addSourceSpace G.n G.m = G.n + 2 + 2 * (G.m + G.n)`
   tank cells.
2. `buildGC`: calls `computeSCC` (`computeSCCTankSpec`), `graphFilterVP` (`graphDelInterSCCSpec`),
   and `graphAddSource` to produce `wadj oC bC wtC (sccGraph G' compFn)` together with
   `IsTopoSCC G' comp`, writing `[GC.m, oC, bC, wtC]` into a 4-word header, in `O(G'.n + G'.m + 1)`
   time.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std
open NegSSSP.Wram

namespace NegSSSP.KSSSP

/-! ## Step 1: `graphAddSource` -/

/-- Space used by `graphAddSource` (outputs `oOut, bOut, wtOut` included). -/
def addSourceSpace (n m : ℕ) : ℕ := n + 2 + 2 * (m + n)

/-- Build `wadj` of `addSource G` at `(h, h + n + 2, h + n + 2 + m + n)`, returning the new heap
pointer `h + addSourceSpace n m`. -/
wram_def graphAddSource (copyP : ℕ) (o, b, wt, n, m, h) {
  oOut := h
  bOut := h + n + 2
  wtOut := bOut + m + n
  x := copyP(o, oOut, n + 1)
  mem[oOut + n + 1] := m + n
  x := copyP(b, bOut, m)
  for v in 0 .. n {
    mem[bOut + m + v] := v
  }
  x := copyP(wt, wtOut, m)
  return wtOut + m + n
}

def graphAddSourceSpec (w : ℕ) : Spec Graph where
  pre := fun G args => ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (h : ℕ),
    ⌜args = [o, b, wt, G.n, G.m, h] ∧ EdgesValid G ∧ 1 < 2 ^ w ∧
      h + addSourceSpace G.n G.m < 2 ^ w⌝ *
      wadj o b wt G * Assn.free h (addSourceSpace G.n G.m)
  post := fun G args v => ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (h : ℕ),
    ⌜args = [o, b, wt, G.n, G.m, h] ∧ v = h + addSourceSpace G.n G.m⌝ *
      wadj o b wt G *
      wadj h (h + G.n + 2) (h + G.n + 2 + G.m + G.n) (addSource G)

private theorem set_range_step {n v : ℕ} (hv : v < n) :
    (List.range v ++ List.replicate (n - v) 0).set v v =
      List.range (v + 1) ++ List.replicate (n - (v + 1)) 0 := by
  have h1 : List.range (v + 1) = List.range v ++ [v] := List.range_succ
  have hrem : n - v = 1 + (n - (v + 1)) := by omega
  rw [h1, hrem, List.replicate_add]
  rw [List.set_append_right _ _ (by simp), List.length_range, Nat.sub_self]
  simp [List.append_assoc]

theorem graphAddSource_meets {w : ℕ} {p : Program} {f copyP : ℕ}
    (hp : p.procs[f]? = some (graphAddSource copyP))
    (hcopy : Meets w p copyP ((copySpec w).withCost fun x _ => 17 * x.1.length + 10)) :
    Meets w p f ((graphAddSourceSpec w).withCost fun G _ => 150 * (G.n + G.m + 1)) := by
  sep_enter G with hG hw hfit
  have hsp : addSourceSpace G.n G.m = (G.n + 1 + 1) + ((G.m + G.n) + (G.m + G.n)) := by
    unfold addSourceSpace; omega
  sep_apply (congrArg (Assn.free h) hsp)
  have hfree_list : Assn.free h ((G.n + 1 + 1) + ((G.m + G.n) + (G.m + G.n))) =
      Assn.list h (List.replicate ((G.n + 1 + 1) + ((G.m + G.n) + (G.m + G.n))) 0) := rfl
  sep_apply hfree_list
  sep_apply list_replicate_split h (G.n + 1 + 1) ((G.m + G.n) + (G.m + G.n))
  sep_apply list_replicate_split h (G.n + 1) 1
  sep_apply list_replicate_split (h + (G.n + 1 + 1)) (G.m + G.n) (G.m + G.n)
  sep_apply list_replicate_split (h + (G.n + 1 + 1)) G.m G.n
  sep_apply list_replicate_split (h + (G.n + 1 + 1) + (G.m + G.n)) G.m G.n
  have hwadj : wadj o b wt G =
      Assn.list o (offsets G.n (outAdj G)) * Assn.list b (targets G.n (outAdj G)) *
        Assn.list wt (wTargets G) := rfl
  sep_apply hwadj
  have htlen : (targets G.n (outAdj G)).length = G.m := length_targets_outAdj hG
  have hwlen : (wTargets G).length = G.m := length_wTargets_eq hG
  have hrep1 : List.replicate 1 0 = [0] := rfl
  sep_apply (congrArg (Assn.list (h + (G.n + 1))) hrep1)
  sep_step
  sep_step
  subst hbOut
  sep_step
  subst hwtOut
  sep_step from (offsets G.n (outAdj G), List.replicate (G.n + 1) 0)
  sep_step
  sep_step from (targets G.n (outAdj G), List.replicate G.m 0)
  have h0r : List.replicate G.n 0 = List.range 0 ++ List.replicate (G.n - 0) 0 := by simp
  sep_apply (congrArg (Assn.list (h + (G.n + 1 + 1) + G.m)) h0r)
  sep_for fun v =>
      ⟨[o, b, wt, G.n, G.m, h, h, h + G.n + 2, h + G.n + 2 + G.m + G.n, 0, v],
       v ≤ G.n,
       20 * (G.n - v) + 20 * G.m + 40,
       [Assn.list o (offsets G.n (outAdj G)),
        Assn.list b (targets G.n (outAdj G)),
        Assn.list wt (wTargets G),
        Assn.list h (offsets G.n (outAdj G)),
        Assn.list (h + (G.n + 1)) ([0].set 0 (G.m + G.n)),
        Assn.list (h + (G.n + 1 + 1)) (targets G.n (outAdj G)),
        Assn.list (h + (G.n + 1 + 1) + G.m) (List.range v ++ List.replicate (G.n - v) 0),
        Assn.list (h + (G.n + 1 + 1) + (G.m + G.n)) (List.replicate G.m 0),
        Assn.list (h + (G.n + 1 + 1) + (G.m + G.n) + G.m) (List.replicate G.n 0)]⟩
  · have hlen_r : (List.range v ++ List.replicate (G.n - v) 0).length = G.n := by simp; omega
    have haddr_lt : h + G.n + 2 + G.m + v < 2 ^ w := by unfold addSourceSpace at hfit; omega
    sep_run
    exact set_range_step hhi
  · sep_step from (wTargets G, List.replicate G.m 0)
    have hjo : Assn.list h (offsets G.n (outAdj G)) *
        Assn.list (h + (G.n + 1)) ([0].set 0 (G.m + G.n)) =
        Assn.list h (offsets (G.n + 1) (outAdj (addSource G))) := by
      conv_rhs => rw [show G.n + 1 = (addSource G).n from rfl]
      rw [offsets_addSource hG, Assn.list_append, length_offsets_outAdj]; rfl
    have hjb : Assn.list (h + (G.n + 1 + 1)) (targets G.n (outAdj G)) *
        Assn.list (h + (G.n + 1 + 1) + G.m) (List.range G.n ++ List.replicate (G.n - G.n) 0) =
        Assn.list (h + G.n + 2) (targets (G.n + 1) (outAdj (addSource G))) := by
      conv_rhs => rw [show G.n + 1 = (addSource G).n from rfl]
      rw [Nat.sub_self, List.replicate_zero, List.append_nil, targets_addSource hG,
        Assn.list_append, htlen]
      have ha : h + (G.n + 1 + 1) = h + G.n + 2 := by omega
      rw [ha]
    have hjw : Assn.list (h + (G.n + 1 + 1) + (G.m + G.n)) (wTargets G) *
        Assn.list (h + (G.n + 1 + 1) + (G.m + G.n) + G.m) (List.replicate G.n 0) =
        Assn.list (h + G.n + 2 + G.m + G.n) (wTargets (addSource G)) := by
      rw [wTargets_addSource hG, Assn.list_append, hwlen]
      have ha : h + (G.n + 1 + 1) + (G.m + G.n) = h + G.n + 2 + G.m + G.n := by omega
      rw [ha]
    sep_apply hjo
    sep_apply hjb
    sep_apply hjw
    sep_run
    rw [hwadj, wadj_eq]
    sep_entail

/-! ## Step 2: `buildGC` -/

/-- Space budget for `buildGC` on `G'` with `n'` vertices and `m'` edges. -/
noncomputable def buildGCSpace (n' m' : ℕ) : ℕ :=
  n' + sccSpace n' m' + filterSpace n' m' + addSourceSpace n' m'

/-- Build `G^C = sccGraph G' compFn`: computes topological SCCs of `G'`, deletes inter-SCC edges,
adds super-source `s' = n'`, writes `[GC.m, oC, bC, wtC]` into `hdr[0..3]`, and returns the new
heap pointer. -/
wram_def buildGC (sccP filterP addSrcP : ℕ) (o', b', wt', n', m', hdr, h) {
  compAddr := h
  h1 := sccP(o', b', n', m', compAddr, h + n')
  mIntra := filterP(o', b', wt', compAddr, n', m', 1, h1)
  oI := h1 + m'
  bI := h1 + n' + 1 + m'
  wtI := h1 + n' + 1 + m' + m'
  h2 := h1 + n' + 1 + m' + m' + m'
  h3 := addSrcP(oI, bI, wtI, n', mIntra, h2)
  mem[hdr] := mIntra + n'
  mem[hdr + 1] := h2
  mem[hdr + 2] := h2 + n' + 2
  mem[hdr + 3] := h2 + n' + 2 + mIntra + n'
  return h3
}

private def graphDelInterSCCFreeSpec (w : ℕ) : Spec (Graph × List ℕ) where
  pre := fun (G, comp) args => ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (cAddr : ℕ) (h : ℕ),
    ⌜args = [o, b, wt, cAddr, G.n, G.m, 1, h] ∧ EdgesValid G ∧
      comp.length = G.n ∧ h + filterSpace G.n G.m < 2 ^ w⌝ *
      wadj o b wt G * Assn.list cAddr comp * Assn.free h (filterSpace G.n G.m)
  post := fun (G, comp) args v => ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (cAddr : ℕ) (h : ℕ),
    ⌜args = [o, b, wt, cAddr, G.n, G.m, 1, h] ∧ v = (delInterSCC G fun u => comp.getD u 0).m⌝ *
      wadj o b wt G * Assn.list cAddr comp *
      wadj (h + G.m) (h + G.n + 1 + G.m) (h + G.n + 1 + 2 * G.m)
        (delInterSCC G fun u => comp.getD u 0)

private theorem graphDelInterSCC_free_meets {w : ℕ} {p : Program} {f : ℕ}
    (hfilt : Meets w p f ((graphDelInterSCCSpec w).withCost fun x _ =>
      130 * x.1.m + 135 * x.1.n + 120)) :
    Meets w p f ((graphDelInterSCCFreeSpec w).withCost fun x _ =>
      130 * x.1.m + 135 * x.1.n + 120 + filterSpace x.1.n x.1.m) := by
  obtain ⟨body, hproc, ht⟩ := hfilt
  refine ⟨body, hproc, fun ⟨G, comp⟩ args =>
    ((ht (G, comp, 0) args).mono_pre fun ρ => ?_).mono_post fun o _ => ?_⟩
  · refine Assn.mul_le_mul_of_le le_rfl ?_
    simp only [Spec.withCost, graphDelInterSCCFreeSpec, graphDelInterSCCSpec]
    rw [Assn.iSup_mul]; refine iSup_le fun o => ?_
    rw [Assn.iSup_mul]; refine iSup_le fun b => ?_
    rw [Assn.iSup_mul]; refine iSup_le fun wt => ?_
    rw [Assn.iSup_mul]; refine iSup_le fun cAddr => ?_
    rw [Assn.iSup_mul]; refine iSup_le fun h => ?_
    refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup_of_le o (le_iSup_of_le b (le_iSup_of_le wt
      (le_iSup_of_le cAddr (le_iSup_of_le h le_rfl))))) le_rfl)
    have htk : Assn.free h (filterSpace G.n G.m) *
        $ ((130 * G.m + 135 * G.n + 120 + filterSpace G.n G.m : ℕ) : ℤ) =
        Assn.tank h (filterSpace G.n G.m + 0) * $ ((130 * G.m + 135 * G.n + 120 : ℕ) : ℤ) := by
      rw [Nat.add_zero, Assn.tank, Nat.cast_add, Assn.credits_add]; ac_rfl
    apply le_of_eq
    calc ⌜_⌝ * wadj o b wt G * Assn.list cAddr comp * Assn.free h (filterSpace G.n G.m) *
          $ ((130 * G.m + 135 * G.n + 120 + filterSpace G.n G.m : ℕ) : ℤ)
        = ⌜_⌝ * wadj o b wt G * Assn.list cAddr comp *
            (Assn.free h (filterSpace G.n G.m) *
              $ ((130 * G.m + 135 * G.n + 120 + filterSpace G.n G.m : ℕ) : ℤ)) := by ac_rfl
      _ = ⌜_⌝ * wadj o b wt G * Assn.list cAddr comp *
            (Assn.tank h (filterSpace G.n G.m + 0) *
              $ ((130 * G.m + 135 * G.n + 120 : ℕ) : ℤ)) := by rw [htk]
      _ = _ := by ac_rfl
  · simp only [Spec.withCost, graphDelInterSCCFreeSpec, graphDelInterSCCSpec]
    refine iSup_le fun o => iSup_le fun b => iSup_le fun wt => iSup_le fun cAddr =>
      iSup_le fun h => ?_
    refine le_trans ?_ (le_iSup_of_le o (le_iSup_of_le b (le_iSup_of_le wt
      (le_iSup_of_le cAddr (le_iSup_of_le h le_rfl)))))
    rw [tank_zero_eq_one, mul_one]

def buildGCSpec (w : ℕ) : Spec (Graph × List ℕ) where
  pre := fun (G', hdr0) args => ⨆ (o' : ℕ) (b' : ℕ) (wt' : ℕ) (hdr : ℕ) (h : ℕ),
    ⌜args = [o', b', wt', G'.n, G'.m, hdr, h] ∧ EdgesValid G' ∧ hdr0.length = 4 ∧
      1 < 2 ^ w ∧ h + buildGCSpace G'.n G'.m < 2 ^ w⌝ *
      wadj o' b' wt' G' * Assn.list hdr hdr0 * Assn.free h (buildGCSpace G'.n G'.m)
  post := fun (G', _) args v => ⨆ (o' : ℕ) (b' : ℕ) (wt' : ℕ) (hdr : ℕ) (h : ℕ)
      (comp : List ℕ) (oC : ℕ) (bC : ℕ) (wtC : ℕ),
    let GC := sccGraph G' fun u => comp.getD u 0
    ⌜args = [o', b', wt', G'.n, G'.m, hdr, h] ∧
      h ≤ v ∧ v ≤ h + buildGCSpace G'.n G'.m ∧ IsTopoSCC G' comp⌝ *
      wadj o' b' wt' G' * Assn.list hdr [GC.m, oC, bC, wtC] * wadj oC bC wtC GC *
      Assn.gc * Assn.free v (h + buildGCSpace G'.n G'.m - v)

/-- Cost constant for `buildGC`. -/
noncomputable def buildGCConst : ℕ := computeSCCConst + 400

theorem buildGC_meets {w : ℕ} {p : Program} {f sccP filterP addSrcP : ℕ}
    (hp : p.procs[f]? = some (buildGC sccP filterP addSrcP))
    (hscc : Meets w p sccP ((computeSCCFreeSpec w).withCost fun x _ =>
      computeSCCConst * (x.1.n + x.1.m + 1)))
    (hfilt : Meets w p filterP ((graphDelInterSCCSpec w).withCost fun x _ =>
      130 * x.1.m + 135 * x.1.n + 120))
    (hadd : Meets w p addSrcP ((graphAddSourceSpec w).withCost fun G _ =>
      150 * (G.n + G.m + 1))) :
    Meets w p f ((buildGCSpec w).withCost fun x _ => buildGCConst * (x.1.n + x.1.m + 1)) := by
  have hfiltF := graphDelInterSCC_free_meets hfilt
  clear hfilt
  sep_enter ⟨G', hdr0⟩ with hG' hhdrLen hw hfit
  have hsp1 : buildGCSpace G'.n G'.m =
      G'.n + (sccSpace G'.n G'.m + (filterSpace G'.n G'.m + addSourceSpace G'.n G'.m)) := by
    unfold buildGCSpace; omega
  sep_apply (congrArg (Assn.free h) hsp1)
  sep_apply Assn.free_add h G'.n
    (sccSpace G'.n G'.m + (filterSpace G'.n G'.m + addSourceSpace G'.n G'.m))
  sep_apply Assn.free_add' (h + G'.n) (sccSpace G'.n G'.m)
    (filterSpace G'.n G'.m + addSourceSpace G'.n G'.m)
  have hwadj : wadj o' b' wt' G' = Assn.adj o' b' G'.n (outAdj G') * Assn.list wt' (wTargets G') := rfl
  sep_apply hwadj
  sep_step
  have hscc_fit : h + G'.n + sccSpace G'.n G'.m ≤ 2 ^ w := by unfold buildGCSpace at hfit; omega
  sep_step from (G', List.replicate G'.n 0) with hh1_lo hh1_hi htopo
  sep_apply hwadj.symm
  have hcomp_len : comp.length = G'.n := htopo.1
  have hfilt_fit : h1 + filterSpace G'.n G'.m < 2 ^ w := by unfold buildGCSpace at hfit; omega
  have h1_lt : h1 + G'.n + 1 + 3 * G'.m < 2 ^ w := by unfold filterSpace at hfilt_fit; omega
  set sccRem := h + G'.n + sccSpace G'.n G'.m - h1
  have hjoin_free :
      Assn.free h1 sccRem *
        Assn.free (h + G'.n + sccSpace G'.n G'.m) (filterSpace G'.n G'.m + addSourceSpace G'.n G'.m) =
      Assn.free h1 (filterSpace G'.n G'.m + (addSourceSpace G'.n G'.m + sccRem)) := by
    have ha : h1 + sccRem = h + G'.n + sccSpace G'.n G'.m := by dsimp only [sccRem]; omega
    rw [← ha, ← Assn.free_add']
    congr 1; omega
  sep_apply hjoin_free
  sep_apply Assn.free_add' h1 (filterSpace G'.n G'.m) (addSourceSpace G'.n G'.m + sccRem)
  sep_step from (G', comp)
  set GIntra := delInterSCC G' fun u => comp.getD u 0
  subst hmIntra
  have hGI_val : EdgesValid GIntra := edgesValid_filterEdges hG' _
  have hGI_m : GIntra.m ≤ G'.m := filterEdges_m_le G' _
  have hGI_n : GIntra.n = G'.n := rfl
  have hadd_sp_le : addSourceSpace GIntra.n GIntra.m ≤ addSourceSpace G'.n G'.m := by
    unfold addSourceSpace; rw [hGI_n]; omega
  set spDiff := addSourceSpace G'.n G'.m - addSourceSpace GIntra.n GIntra.m
  have hsp_split : addSourceSpace G'.n G'.m + sccRem =
      addSourceSpace GIntra.n GIntra.m + (spDiff + sccRem) := by
    omega
  sep_apply (congrArg (Assn.free (h1 + filterSpace G'.n G'.m)) hsp_split)
  sep_apply Assn.free_add' (h1 + filterSpace G'.n G'.m) (addSourceSpace GIntra.n GIntra.m) (spDiff + sccRem)
  sep_step
  subst hoI
  sep_step
  subst hbI
  sep_step
  subst hwtI
  sep_step
  subst hh2
  have hh2_eq : h1 + G'.n + 1 + G'.m + G'.m + G'.m = h1 + filterSpace G'.n G'.m := by
    unfold filterSpace; omega
  have hadd_fit : h1 + filterSpace G'.n G'.m + addSourceSpace GIntra.n GIntra.m < 2 ^ w := by
    unfold buildGCSpace at hfit; omega
  sep_step from GIntra
  subst hh3
  have hGC_eq : addSource GIntra = sccGraph G' fun u => comp.getD u 0 :=
    (sccGraph_eq_addSource_delInterSCC G' fun u => comp.getD u 0).symm
  have hGC_m : (sccGraph G' fun u => comp.getD u 0).m = GIntra.m + G'.n := by
    rw [← hGC_eq, m_addSource]; rfl
  have hfree_eq :
      Assn.free (h1 + filterSpace G'.n G'.m + addSourceSpace GIntra.n GIntra.m)
        (spDiff + sccRem) =
      Assn.free (h1 + G'.n + 1 + G'.m + G'.m + G'.m + addSourceSpace GIntra.n GIntra.m)
        (h + buildGCSpace G'.n G'.m -
          (h1 + G'.n + 1 + G'.m + G'.m + G'.m + addSourceSpace GIntra.n GIntra.m)) := by
    rw [← hh2_eq]
    congr 1
    dsimp only [spDiff, sccRem]
    unfold buildGCSpace filterSpace at *
    rw [hGI_n] at *; omega
  sep_apply hfree_eq
  have hset4 : (((hdr0.set 0 (GIntra.m + G'.n)).set 1 (h1 + G'.n + 1 + G'.m + G'.m + G'.m)).set 2
      (h1 + G'.n + 1 + G'.m + G'.m + G'.m + G'.n + 2)).set 3
      (h1 + G'.n + 1 + G'.m + G'.m + G'.m + G'.n + 2 + GIntra.m + G'.n) =
      [(sccGraph G' fun u => comp.getD u 0).m,
       h1 + G'.n + 1 + G'.m + G'.m + G'.m,
       h1 + G'.n + 1 + G'.m + G'.m + G'.m + G'.n + 2,
       h1 + G'.n + 1 + G'.m + G'.m + G'.m + G'.n + 2 + GIntra.m + G'.n] := by
    rw [hGC_m]
    rcases hdr0 with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | _⟩⟩⟩⟩ <;> simp at hhdrLen
    rfl
  have hhdr_fit : h1 + G'.n + 1 + G'.m + G'.m + G'.m + G'.n + 2 + GIntra.m + G'.n < 2 ^ w := by
    unfold addSourceSpace filterSpace at hadd_fit; rw [hGI_n] at hadd_fit; omega
  sep_run
  rw [hGC_eq]
  simp only [hGI_n]
  sep_apply (congrArg (Assn.list hdr) hset4)
  sep_entail
  · unfold buildGCConst
    have htot : (computeSCCConst + 400) * (G'.n + G'.m + 1) =
        computeSCCConst * (G'.n + G'.m + 1) + 400 * (G'.n + G'.m + 1) := Nat.add_mul ..
    have hnat : computeSCCConst * (G'.n + G'.m + 1) +
        (130 * G'.m + 135 * G'.n + 120 + filterSpace G'.n G'.m) +
        150 * (G'.n + GIntra.m + 1) + 120 ≤ (computeSCCConst + 400) * (G'.n + G'.m + 1) := by
      unfold filterSpace; rw [htot]; omega
    have hz := Int.ofNat_le.mpr hnat
    push_cast at hz ⊢; omega
  · rw [hGI_n] at *
    unfold buildGCSpace filterSpace at *; omega

/-- Module for building `G^C`. Depends on `copy`, `computeSCC`, and `graphFilterVP`. -/
def buildGCMod : Module String := ⟨[
  ("graphAddSource", fun idx => graphAddSource (idx "copy")),
  ("buildGC", fun idx => buildGC (idx "computeSCC") (idx "graphFilterVP") (idx "graphAddSource"))
]⟩

theorem buildGCMod_noRand : buildGCMod.NoRand := by wram_no_rand

end NegSSSP.KSSSP
