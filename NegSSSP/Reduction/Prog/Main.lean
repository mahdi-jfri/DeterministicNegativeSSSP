module

public import WordRAM.Sep.Tactic
public import WordRAM.Sep.CostSpec
public import WordRAM.Sep.Entry
public import WordRAM.Std.Adjacency
public import WordRAM.Std.Array
public import WordRAM.Std.Bits
public import WordRAM.Syntax
public import WordRAM.Module
public import NegSSSP.Statement.Main
public import NegSSSP.Wram.InputBuild
public import NegSSSP.Wram.Filter
public import NegSSSP.Wram.WeightOps
public import NegSSSP.Wram.SignedInt
public import NegSSSP.Wram.SCC
public import NegSSSP.Reduction.Prog.Spec
public import NegSSSP.Reduction.Prog.IsolatedMath
public import NegSSSP.Reduction.Prog.IsolatedProg
public import NegSSSP.Reduction.Prog.WeightHelpers
public import NegSSSP.Reduction.Prog.CheckPotential
public import NegSSSP.Reduction.Prog.TreeDist
public import NegSSSP.Reduction.Prog.CheckedScale
public import NegSSSP.Reduction.Prog.Scaling
public import NegSSSP.Reduction.Prog.CycleFinder
public import NegSSSP.Reduction.Prog.Threshold
public import NegSSSP.Reduction.Prog.FindNegCycle

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import NegSSSP.Graph.NegCycle
import Mathlib.Tactic.Ring

/-!
# Top-level WordRAM program for the Lemma 5.2 reduction and Theorem 1.1

This file assembles the complete deterministic negative-weight SSSP reduction of Lemma 5.2
([BCF23, Sections 4–5]) together with:

1. **Isolated-vertex compaction** (`IsolatedMath.lean`, `IsolatedProg.lean`):
   removes isolated vertices before the reduction (so that no `n · polylog(n)` term arises on
   sparse graphs), reducing `G` to `G' = compactGraph G s` on `1 ≤ G'.n ≤ min G.n (2 * G.m + 1)`
   vertices with `G'.m = G.m` and `G'.maxWeight = G.maxWeight`.
2. **Input reading and output writing** (`buildGraphFromEncode`, `writeDistOutput`,
   `writeCycleOutput`): parses `s :: G.encode` at address `0` and writes a valid
   `IsSSSPAnswer G s` at address `0`.
3. **Top-level entry procedure** (`ssspEntry`, procedure `0` of `ssspReductionCoreMods`):
   calls `buildGraphFromEncode`, `markActive`, `buildCompactGraph`, and `ssspSolveCompact`
   (which calls `scalingSSSPProg` and, if a negative cycle exists, `findNegCycleProg`), given
   only the restricted SSSP solver (`restrictedSSSPSpec` with polynomial space bound
   `PolySpaceBounded`) and Dijkstra's algorithm (`nonnegSSSPSpec`) as hypotheses.

## Main definitions and theorems

* `ssspSolveCompact` / `ssspSolveCompact_meets`: solves SSSP on the compacted graph `G'` and
  writes `IsSSSPAnswer G s` to address `0`.
* `ssspEntry` / `ssspEntry_meets`: entry procedure `0` taking `input = s :: G.encode` at address
  `0` and writing `IsSSSPAnswer G s` at address `0`.
* `ssspEntryMod`, `ssspReductionCoreMods`, `SSSPReductionPlaced`,
  `ssspReductionPlaced_of_link`, `ssspProgram_isDeterministic`: clean module linking (with
  configurable callee names `rsName`, `dijName`) so final linking only supplies the modules for
  the restricted solver and Dijkstra's algorithm.
* `ssspWordConst` / `wordSize_covers_ssspInput`: proves that `wordSize (ssspWordConst S E)
  (s :: G.encode)` satisfies every `WordFits` and heap-capacity precondition of the reduction and
  its callees.
* `ssspTimeConst` / `ssspEntryCost_le_ssspTime`: proves that the total running time is at most
  `ssspTime K G = K * G.n + K * G.m * Real.logb 2 (G.n + 2) ^ 8 * Real.logb 2 (G.n * G.maxWeight + 2)`.
* `ssspEntry_meets_of_meetsO`: `Meets` theorem at fixed `w` taking `MeetsO` for both callees.
* `sssp_runsTo_of_callees` and `ssspStatement_of_callees`: full `RunsTo` / `SSSPStatement`
  assembly from uniform callee specifications.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std NegSSSP NegSSSP.Graph NegSSSP.Wram NegSSSP.Spec

namespace NegSSSP.Reduction

/-! ## Space and cost definitions -/

/-- Heap cells used by `ssspSolveCompact` on `(G'.n, G.m, minNegWeight G')`. -/
noncomputable def ssspSolveCompactSpace (S E n2 m Wneg : ℕ) : ℕ :=
  1 + scalingSSSPSpace S E n2 m Wneg + n2 + 1 + findNegCycleSpace S E n2 m Wneg

/-- Time bound of `ssspSolveCompact`. When `Wneg = 0`, `G'` has no negative edges (hence no
negative cycle), so `scalingSSSPProg` always succeeds with `ok = 1` and `findNegCycleProg` is
never called. -/
noncomputable def ssspSolveCompactCost (C_rs C_dij n n2 m Wneg : ℕ) : ℕ :=
  scalingSSSPCost C_rs C_dij n2 m Wneg +
    (if Wneg = 0 then 0 else findNegCycleCost C_rs C_dij n2 m Wneg) + 160 * n + 200

/-- Total heap address ceiling used by `ssspEntry` (including input/output buffer at `[0, h)`). -/
noncomputable def ssspEntrySpace (S E n n2 m Wneg : ℕ) : ℕ :=
  (4 * m + 3 + 2 * n + 1) + buildGraphSpace n m + (2 * n + n2 + 1 + 2 * m) +
    ssspSolveCompactSpace S E n2 m Wneg

/-- Time bound of `ssspEntry` (excluding the `2` steps of the machine's entry call). -/
noncomputable def ssspEntryCost (C_rs C_dij n n2 m Wneg : ℕ) : ℕ :=
  buildGraphSpace n m + 550 * m + 350 * n + 800 +
    ssspSolveCompactCost C_rs C_dij n n2 m Wneg

/-! ## Pure heap and math helpers -/

private theorem free_split_of_le_main (a k r : ℕ) (hk : k ≤ r) :
    Assn.free a r = Assn.free a k * Assn.free (a + k) (r - k) := by
  unfold Assn.free
  have heq : r = k + (r - k) := by omega
  conv_lhs => rw [heq]
  exact list_replicate_split a k (r - k)

private theorem free_to_tank_zero_main (a k : ℕ) :
    Assn.free a k = Assn.tank a (k + 0) * $ (-(k : ℤ)) := by
  unfold Assn.tank
  rw [Nat.add_zero, mul_assoc, ← Assn.credits_add]
  simp

private theorem graph_encode_length (G : Graph) : G.encode.length = 4 * G.m + 2 := by
  have hflat : ∀ es : List (ℕ × ℕ × ℤ),
      (es.flatMap fun e => e.1 :: e.2.1 :: encodeInt e.2.2).length = 4 * es.length := by
    intro es
    induction es with
    | nil => simp
    | cons e rest ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, ih]
      have hlen : (encodeInt e.2.2).length = 2 := (encodeInt_to_encInt e.2.2).1
      omega
  have hf := hflat G.edges
  simp only [Graph.encode, List.length_cons, Graph.m] at hf ⊢
  omega

private theorem distOutput_isSSSPAnswer_of_rep {G : Graph} (hG : G.IsValid) {s : ℕ} (hs : s < G.n)
    {reached dists : List ℕ}
    (hrep : RepresentsExactDist (compactGraph G s) (compactSource G s) reached dists) :
    IsSSSPAnswer G s (distOutputList (oldToNewList G s) reached dists G.n) := by
  refine distOutputList_isSSSPAnswer hG hs fun i hi => ?_
  rcases hrep.2.2 i hi with ⟨hr0, htop⟩ | ⟨hrne, d, hdist, hd⟩
  · simp only [hr0, ↓reduceIte, htop]
  · simp only [hrne, ↓reduceIte]
    rw [hd, decInt_encInt, hdist]

private theorem cycleOutput_isSSSPAnswer_of_negCycle {G : Graph} (hG : G.IsValid) (s : ℕ)
    {cyc : List ℕ} (hneg : (compactGraph G s).IsNegCycle cyc) :
    let lifted := cyc.map fun i => (activeVerts G s).getD i 0
    IsSSSPAnswer G s (1 :: cyc.length :: lifted) := by
  intro lifted
  refine Or.inr ⟨lifted, compactGraph_lift_isNegCycle hG s hneg, ?_⟩
  simp [lifted]

/-! ## Procedure 1: `ssspSolveCompact` -/

/-- Solves SSSP on the compacted graph `G' = compactGraph G s` via `scalingSSSPProg` and, if
a negative cycle exists, `findNegCycleProg`, writing an `IsSSSPAnswer G s` to address `0` and
returning its length. -/
wram_def ssspSolveCompact (ssspP wdP fncP wcP : ℕ) (o, b, wt, n2, m, s2, otn, nto, n, h) {
  okOut := h
  h1 := ssspP(o, b, wt, n2, m, s2, okOut, h + 1)
  ok := mem[okOut]
  if ok == 1 {
    rAddr := h1 - (9 * n2 + 1)
    outLen := wdP(otn, rAddr, rAddr + n2, 0, n)
    return outLen
  }
  cycOut := h1
  lenOut := h1 + n2
  h2 := fncP(o, b, wt, n2, m, cycOut, lenOut, h1 + n2 + 1)
  k := mem[lenOut]
  outLen := wcP(nto, cycOut, 0, k)
  return outLen
}

def ssspSolveCompactSpec (w S E : ℕ) : Spec (Graph × ℕ × List ℕ) where
  pre := fun (G, s, buf) args => ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (otn : ℕ) (nto : ℕ) (h : ℕ),
    let G' := compactGraph G s
    ⌜args = [o, b, wt, G'.n, G.m, compactSource G s, otn, nto, G.n, h] ∧
      G.IsValid ∧ s < G.n ∧
      2 * G.n + 1 ≤ buf.length ∧ buf.length < 2 ^ w ∧
      ScalingSSSPFits G' w ∧ FindNegCycleFits G' w ∧
      h + ssspSolveCompactSpace S E G'.n G.m (minNegWeight G') < 2 ^ w⌝ *
      wadj o b wt G' *
      Assn.list otn (oldToNewList G s) *
      Assn.list nto (activeVerts G s ++ List.replicate (G.n - G'.n) 0) *
      Assn.list 0 buf *
      Assn.free h (2 ^ w - h)
  post := fun (G, s, _) _ v => ⨆ out : List ℕ,
    ⌜v = out.length ∧ IsSSSPAnswer G s out⌝ * Assn.list 0 out * Assn.gc

theorem ssspSolveCompact_meets {w : ℕ} {p : Program} {f ssspP wdP fncP wcP : ℕ}
    {C_rs C_dij S E : ℕ}
    (hp : p.procs[f]? = some (ssspSolveCompact ssspP wdP fncP wcP))
    (hsssp : Meets w p ssspP ((scalingSSSPSpec w S E).withCost fun x _ =>
      scalingSSSPCost C_rs C_dij x.1.n x.1.m (minNegWeight x.1)))
    (hwd : Meets w p wdP ((writeDistOutputSpec w).withCost fun x _ => 120 * x.1.n + 35))
    (hfnc : Meets w p fncP ((findNegCycleSpec w S E).withCost fun G _ =>
      findNegCycleCost C_rs C_dij G.n G.m (minNegWeight G)))
    (hwc : Meets w p wcP ((writeCycleOutputSpec w).withCost fun x _ => 45 * x.2.2.1.length + 35)) :
    Meets w p f ((ssspSolveCompactSpec w S E).withCost fun x _ =>
      ssspSolveCompactCost C_rs C_dij x.1.n (compactGraph x.1 x.2.1).n x.1.m
        (minNegWeight (compactGraph x.1 x.2.1))) := by
  sep_enter ⟨G, s, buf⟩ with hG hs hblen hbfit hsFits hfFits hmem
  set G' := compactGraph G s with hG'_def
  have hG'_val : G'.IsValid := compactGraph_isValid hG s
  have hG'_m : G'.m = G.m := compactGraph_m hG s
  have hG'_n : G'.n = (activeVerts G s).length := rfl
  have hs'_lt : compactSource G s < G'.n := compactSource_lt hs
  have hn'_le : G'.n ≤ G.n := activeVerts_length_le_n G s
  have hw14 : 14 < 2 ^ w := by
    have := hsFits.1.1
    have : 1 ≤ (G'.n + 1) ^ 2 := by nlinarith
    omega
  have hw2 : 2 < 2 ^ w := by omega
  have hmem_raw :
      h + 1 + scalingSSSPSpace S E G'.n G.m (minNegWeight G') + G'.n + 1 +
        findNegCycleSpace S E G'.n G.m (minNegWeight G') < 2 ^ w := by
    unfold ssspSolveCompactSpace at hmem; omega
  sep_apply free_split_of_le_main h 1 (2 ^ w - h) (by omega)
  sep_apply (show Assn.free h 1 = (h ↦ 0) by unfold Assn.free; simp [Assn.list])
  have hfree1 : Assn.free (h + 1) (2 ^ w - h - 1) = Assn.free (h + 1) (2 ^ w - (h + 1)) := by
    rw [Nat.sub_add_eq]
  sep_apply hfree1
  sep_step
  have hsssp_sp : h + 1 + scalingSSSPSpace S E G'.n G'.m (minNegWeight G') < 2 ^ w := by
    rw [hG'_m]; omega
  sep_step from (G', compactSource G s)
  sep_step
  sep_step
  · -- ok == 1: write distances to address 0
    have hok1 : ok = 1 := hcond
    obtain ⟨htd_le, hrep⟩ := h_3 hok1
    have hh1_lt : h1 < 2 ^ w := by omega
    have h9n_lt : 9 * G'.n + 1 < 2 ^ w := by
      have h1 := hsFits.1.1
      have h2 : 9 * G'.n + 1 ≤ 2 * ((G'.n + 1) ^ 2 + 6) := by nlinarith
      omega
    have h9n_lt0 : 9 * G'.n < 2 ^ w := by omega
    have htd_eq : treeDistSpace G'.n = 9 * G'.n + 1 := rfl
    have htd_le' : 9 * G'.n + 1 ≤ h1 := by rw [← htd_eq]; exact htd_le
    sep_step; sep_step
    have hrlen : reached.length = (activeVerts G s).length := hrep.1
    have hdlen : dists.length = (activeVerts G s).length := hrep.2.1
    have hr_addr : rAddr = h1 - treeDistSpace G'.n := by rw [hrAddr, htd_eq]
    rw [hr_addr]
    sep_step
    sep_step from (G, s, reached, dists, buf)
    set out := distOutputList (oldToNewList G s) reached dists G.n
    have hout_len : out.length = 2 * G.n + 1 := length_distOutputList _ _ _ _
    have hout_ans : IsSSSPAnswer G s out := distOutput_isSSSPAnswer_of_rep hG hs hrep
    sep_apply (show Assn.list 0 (out ++ buf.drop (2 * G.n + 1)) =
        Assn.list 0 out * Assn.list (0 + out.length) (buf.drop (2 * G.n + 1)) from
      Assn.list_append 0 out (buf.drop (2 * G.n + 1)))
    sep_apply (show wadj o b wt G' =
        Assn.list o (offsets G'.n (outAdj G')) * Assn.list b (targets G'.n (outAdj G')) *
          Assn.list wt (wTargets G') from rfl)
    sep_run
    · unfold ssspSolveCompactCost; rw [hG'_m]; split_ifs <;> (push_cast; wr_omega)
  · -- ok == 0: run findNegCycleProg and write negative cycle to address 0
    have hok0 : ok = 0 := by rcases h_2 with h0 | h1; exact h0; exact absurd h1 hcond
    have hneg' : HasNegCycle G' := h_4 hok0
    have hWneg_ne : minNegWeight G' ≠ 0 := by
      intro h0
      have hnn : ∀ e ∈ G'.edges, (0 : ℤ) ≤ e.2.2 := fun e he => by
        have := neg_minNegWeight_le he; rw [h0] at this; omega
      have hno : ¬ HasNegCycle G' := by
        rintro ⟨c, hc, hcw⟩
        have hge : 0 ≤ G'.cycleWeight c := Graph.weight_nonneg_of_isNonneg hnn (c ++ c.take 1)
        omega
      exact hno hneg'
    have hh1_le : h1 ≤ h + 1 + scalingSSSPSpace S E G'.n G.m (minNegWeight G') := by
      rw [← hG'_m]; exact h_1
    have hsplit_ok : G'.n + 1 ≤ 2 ^ w - h1 := by omega
    sep_apply free_split_of_le_main h1 (G'.n + 1) (2 ^ w - h1) hsplit_ok
    have hbuf_fnc : Assn.free h1 (G'.n + 1) =
        Assn.list h1 (List.replicate G'.n 0) * ((h1 + G'.n) ↦ 0) := by
      unfold Assn.free
      rw [list_replicate_split h1 G'.n 1]
      simp [Assn.list]
    sep_apply hbuf_fnc
    have hfree2 : Assn.free (h1 + (G'.n + 1)) (2 ^ w - h1 - (G'.n + 1)) =
        Assn.free (h1 + G'.n + 1) (2 ^ w - (h1 + G'.n + 1)) := by
      congr 1; omega
    sep_apply hfree2
    have hfnc_sp : h1 + G'.n + 1 + findNegCycleSpace S E G'.n G'.m (minNegWeight G') < 2 ^ w := by
      rw [hG'_m]; omega
    have hh1_n2_lt : h1 + G'.n < 2 ^ w := by omega
    have hh1_n2_1_lt : h1 + G'.n + 1 < 2 ^ w := by omega
    sep_step; sep_step; sep_step
    sep_step from G'
    sep_step
    have hcyc_lt : ∀ u ∈ cyc, u < (activeVerts G s).length := by
      intro u hu
      obtain ⟨_, v₀, _, hp_c, _⟩ := h_7
      exact hp_c.2.1 u (List.mem_append_left [v₀] hu)
    have hcyc_blen : cyc.length + 2 ≤ buf.length := by omega
    sep_step from (G, s, cyc, buf)
    set lifted := cyc.map fun i => (activeVerts G s).getD i 0
    set out := 1 :: cyc.length :: lifted
    have hout_len : out.length = cyc.length + 2 := by simp [out, lifted]
    have hout_ans : IsSSSPAnswer G s out := cycleOutput_isSSSPAnswer_of_negCycle hG s h_7
    sep_apply (show Assn.list 0 (out ++ buf.drop (cyc.length + 2)) =
        Assn.list 0 out * Assn.list (0 + out.length) (buf.drop (cyc.length + 2)) from
      Assn.list_append 0 out (buf.drop (cyc.length + 2)))
    sep_apply (show wadj o b wt G' =
        Assn.list o (offsets G'.n (outAdj G')) * Assn.list b (targets G'.n (outAdj G')) *
          Assn.list wt (wTargets G') from rfl)
    sep_run
    · unfold ssspSolveCompactCost; rw [hG'_m]; simp only [hWneg_ne, ↓reduceIte]; push_cast; wr_omega

/-! ## Procedure 2: `ssspEntry` (procedure `0`) -/

/-- Top-level entry procedure (`procedure 0`): reads `s :: G.encode` from address `0`, builds CSR
out- and in-adjacency arrays, compacts away isolated vertices, calls `ssspSolveCompact` to write
`IsSSSPAnswer G s` at address `0`, and returns the output length. -/
wram_def ssspEntry (bgP markP bcompP solveP : ℕ) (inLen) {
  s := mem[0]
  n := mem[1]
  m := mem[2]
  h := inLen + 2 * n + 1
  h1 := bgP(1, h)
  o := h + 5 * m
  b := h + n + 1 + 6 * m
  wt := h + n + 1 + 7 * m
  n2 := markP(o, h + n + 1 + 10 * m, h1, h1 + n, n, s)
  o2 := h1 + 2 * n
  b2 := o2 + n2 + 1
  wt2 := b2 + m
  x := bcompP(o, b, wt, h1, h1 + n, o2, b2, wt2, n2)
  s2 := mem[h1 + s] - 1
  outLen := solveP(o2, b2, wt2, n2, m, s2, h1, h1 + n, n, wt2 + m)
  return outLen
}

/-- Specification of `ssspEntry` on a valid input `(G, s)`. -/
def ssspInputSpec (w S E C_rs C_dij : ℕ) : Spec (Graph × ℕ) where
  pre := fun (G, s) args =>
    let G' := compactGraph G s
    ⌜args = [(s :: G.encode).length] ∧
      G.IsValid ∧ s < G.n ∧
      (∀ e ∈ G.edges, encInt e.2.2 < 2 ^ w) ∧
      ScalingSSSPFits G' w ∧ FindNegCycleFits G' w ∧
      ssspEntrySpace S E G.n G'.n G.m (minNegWeight G') < 2 ^ w⌝ *
      $ (ssspEntryCost C_rs C_dij G.n G'.n G.m (minNegWeight G') : ℤ) *
      (Assn.list 0 (s :: G.encode) *
        Assn.free (s :: G.encode).length (2 ^ w - (s :: G.encode).length))
  post := fun (G, s) _ v => ⨆ out : List ℕ,
    ⌜v = out.length ∧ IsSSSPAnswer G s out⌝ * Assn.list 0 out

theorem ssspEntry_meets {w : ℕ} {p : Program} {f bgP markP bcompP solveP : ℕ}
    {C_rs C_dij S E : ℕ}
    (hp : p.procs[f]? = some (ssspEntry bgP markP bcompP solveP))
    (hbg : Meets w p bgP ((buildGraphFromEncodeSpec w).withCost fun x _ =>
      450 * x.1.m + 75 * x.1.n + 500))
    (hmark : Meets w p markP ((markActiveSpec w).withCost fun x _ => 90 * x.1.n + 30))
    (hbcomp : Meets w p bcompP (buildCompactGraphSpec.withCost fun x _ =>
      70 * x.1.m + 75 * (activeVerts x.1 x.2).length + 40))
    (hsolve : Meets w p solveP ((ssspSolveCompactSpec w S E).withCost fun x _ =>
      ssspSolveCompactCost C_rs C_dij x.1.n (compactGraph x.1 x.2.1).n x.1.m
        (minNegWeight (compactGraph x.1 x.2.1)))) :
    Meets w p f (ssspInputSpec w S E C_rs C_dij) := by
  sep_enter ⟨G, s⟩ with hG hs hwt hsFits hfFits hsp
  set G' := compactGraph G s with hG'_def
  have hG_ev : EdgesValid G := hG.1
  have helen : G.encode.length = 4 * G.m + 2 := graph_encode_length G
  have hinLen : (s :: G.encode).length = 4 * G.m + 3 := by simp [helen]
  have hn'_le : G'.n ≤ G.n := activeVerts_length_le_n G s
  have hw14 : 14 < 2 ^ w := by
    have := hsFits.1.1
    have : 1 ≤ (G'.n + 1) ^ 2 := by nlinarith
    omega
  have hw2 : 2 < 2 ^ w := by omega
  have hsp_raw :
      (4 * G.m + 3 + 2 * G.n + 1) + buildGraphSpace G.n G.m + (2 * G.n + G'.n + 1 + 2 * G.m) +
        ssspSolveCompactSpace S E G'.n G.m (minNegWeight G') < 2 ^ w := by
    unfold ssspEntrySpace at hsp; exact hsp
  have hG0 : G.encode[0]'(by rw [helen]; omega) = G.n := rfl
  have hG1 : G.encode[1]'(by rw [helen]; omega) = G.m := rfl
  have hcons : Assn.list 0 (s :: G.encode) = (0 ↦ s) * Assn.list 1 G.encode := by
    simp [Assn.list]
  sep_apply hcons
  sep_step; sep_step; sep_step
  have hn_eq : n = G.n := by rw [hn]; exact hG0
  have hm_eq : m = G.m := by rw [hm]; exact hG1
  subst hn_eq; subst hm_eq
  sep_step
  have hh_val : h = 4 * G.m + 3 + 2 * G.n + 1 := by rw [hh, helen]
  -- Split free space at `4 * m + 3` into: `2 * n + 1` (output tail), `buildGraphSpace`, and rest
  sep_apply free_split_of_le_main (4 * G.m + 3) (2 * G.n + 1) (2 ^ w - (4 * G.m + 3)) (by omega)
  have hfree_h : Assn.free (4 * G.m + 3 + (2 * G.n + 1)) (2 ^ w - (4 * G.m + 3) - (2 * G.n + 1)) =
      Assn.free h (2 ^ w - h) := by
    rw [hh_val]; congr 1; omega
  sep_apply hfree_h
  sep_apply free_split_of_le_main h (buildGraphSpace G.n G.m) (2 ^ w - h) (by omega)
  sep_apply free_to_tank_zero_main h (buildGraphSpace G.n G.m)
  have hbg_fit : h + buildGraphSpace G.n G.m < 2 ^ w := by rw [hh_val]; omega
  sep_step from (G, 0)
  -- Recombine `[0, 4 * m + 3)` and `[4 * m + 3, h)` into `Assn.list 0 buf`
  set buf := (s :: G.encode) ++ List.replicate (2 * G.n + 1) 0
  have hbuf_len : buf.length = h := by simp [buf, helen, hh_val]; omega
  have hbuf_list :
      (0 ↦ s) * Assn.list 1 G.encode * Assn.free (4 * G.m + 3) (2 * G.n + 1) =
        Assn.list 0 buf := by
    rw [← hcons, show Assn.free (4 * G.m + 3) (2 * G.n + 1) =
      Assn.list (0 + (s :: G.encode).length) (List.replicate (2 * G.n + 1) 0) by
        rw [zero_add, hinLen]; rfl]
    exact (Assn.list_append 0 (s :: G.encode) (List.replicate (2 * G.n + 1) 0)).symm
  sep_apply hbuf_list
  sep_apply (show Assn.tank (h + buildGraphSpace G.n G.m) 0 = 1 by unfold Assn.tank Assn.free; simp)
  -- Split `2 * n` from free at `h1` for `otn` and `nto`
  have hfree_h1 :
      Assn.free (h + buildGraphSpace G.n G.m) (2 ^ w - h - buildGraphSpace G.n G.m) =
        Assn.free h1 (2 ^ w - h1) := by
    rw [hh1]; congr 1; omega
  sep_apply hfree_h1
  sep_apply free_split_of_le_main h1 (2 * G.n) (2 ^ w - h1) (by rw [hh1, hh_val]; omega)
  have hotn_nto : Assn.free h1 (2 * G.n) =
      Assn.list h1 (List.replicate G.n 0) * Assn.list (h1 + G.n) (List.replicate G.n 0) := by
    unfold Assn.free
    rw [show 2 * G.n = G.n + G.n by omega]
    exact list_replicate_split h1 G.n G.n
  sep_apply hotn_nto
  -- Unfold `wadj` and `wadjIn` to pass `o` and `oIn` to `markActive`
  have hwadj_G :
      wadj (h + 5 * G.m) (h + G.n + 1 + 6 * G.m) (h + G.n + 1 + 7 * G.m) G =
      Assn.list (h + 5 * G.m) (offsets G.n (outAdj G)) *
      Assn.list (h + G.n + 1 + 6 * G.m) (targets G.n (outAdj G)) *
      Assn.list (h + G.n + 1 + 7 * G.m) (wTargets G) := rfl
  have hwadjIn_G :
      wadjIn (h + G.n + 1 + 10 * G.m) (h + 2 * G.n + 2 + 11 * G.m)
        (h + 2 * G.n + 2 + 12 * G.m) G =
      Assn.list (h + G.n + 1 + 10 * G.m) (offsets G.n (outAdj G.reverse)) *
      Assn.list (h + 2 * G.n + 2 + 11 * G.m) (targets G.n (outAdj G.reverse)) *
      Assn.list (h + 2 * G.n + 2 + 12 * G.m) (wTargets G.reverse) := rfl
  sep_apply hwadj_G
  sep_apply hwadjIn_G
  have hbg_raw : h + (2 * G.n + 2 + 13 * G.m) < 2 ^ w := by
    unfold buildGraphSpace at hbg_fit; exact hbg_fit
  have hGn3_lt : G.n + 3 < 2 ^ w := by omega
  sep_step; sep_step; sep_step
  sep_step from (G, s)
  -- Refold `wadj o b wt G` for `buildCompactGraph`
  sep_apply hwadj_G.symm
  -- Split `n2 + 1 + m + m` from free at `h1 + 2 * n` for `o2, b2, wt2`
  have hfree_o2 :
      Assn.free (h1 + 2 * G.n) (2 ^ w - h1 - 2 * G.n) =
        Assn.free (h1 + 2 * G.n) (2 ^ w - (h1 + 2 * G.n)) := by
    congr 1; omega
  sep_apply hfree_o2
  have hn2_eq : n2 = G'.n := hn2
  sep_apply free_split_of_le_main (h1 + 2 * G.n) (G'.n + 1 + 2 * G.m)
    (2 ^ w - (h1 + 2 * G.n)) (by rw [hh1, hh_val]; omega)
  have hcomp_buf : Assn.free (h1 + 2 * G.n) (G'.n + 1 + 2 * G.m) =
      Assn.list (h1 + 2 * G.n) (List.replicate (G'.n + 1) 0) *
      Assn.list (h1 + 2 * G.n + G'.n + 1) (List.replicate G.m 0) *
      Assn.list (h1 + 2 * G.n + G'.n + 1 + G.m) (List.replicate G.m 0) := by
    unfold Assn.free
    rw [show G'.n + 1 + 2 * G.m = (G'.n + 1) + (G.m + G.m) by omega,
      list_replicate_split (h1 + 2 * G.n) (G'.n + 1) (G.m + G.m),
      list_replicate_split (h1 + 2 * G.n + (G'.n + 1)) G.m G.m,
      show h1 + 2 * G.n + (G'.n + 1) = h1 + 2 * G.n + G'.n + 1 by omega, mul_assoc]
  sep_apply hcomp_buf
  sep_step; sep_step; sep_step
  sep_step from (G, s)
  -- Read `s2 := mem[h1 + s] - 1 = compactSource G s`
  have hs_act : isActiveVert G s s = true := by simp [isActiveVert]
  have hs_get : (oldToNewList G s)[s]'(by simp; exact hs) = compactSource G s + 1 := by
    simp [oldToNewList, hs_act, compactSource, oldToNew]
  sep_step
  have hs2_eq : s2 = compactSource G s := by rw [hs2, hs_get]; omega
  -- Prepare free space for `ssspSolveCompact`
  have hwt2_eq : wt2 + G.m = h1 + 2 * G.n + (G'.n + 1 + 2 * G.m) := by
    rw [hwt2, hb2, ho2, hn2_eq]; omega
  have hfree_solve :
      Assn.free (h1 + 2 * G.n + (G'.n + 1 + 2 * G.m))
        (2 ^ w - (h1 + 2 * G.n) - (G'.n + 1 + 2 * G.m)) =
      Assn.free (wt2 + G.m) (2 ^ w - (wt2 + G.m)) := by
    rw [hwt2_eq]; congr 1; omega
  sep_apply hfree_solve
  have hsolve_sp :
      wt2 + G.m + ssspSolveCompactSpace S E G'.n G.m (minNegWeight G') < 2 ^ w := by
    rw [hwt2_eq, hh1, hh_val]; omega
  have hbuf_ge : 2 * G.n + 1 ≤ buf.length := by rw [hbuf_len, hh_val]; omega
  have hbuf_lt : buf.length < 2 ^ w := by rw [hbuf_len, hh_val]; omega
  rw [hs2_eq]
  sep_step from (G, s, buf)
  -- Drop `wadj o b wt G` (unfolded to `Assn.list`) into garbage
  sep_apply hwadj_G
  dsimp only [G']
  sep_run
  · unfold ssspEntryCost; push_cast; wr_omega

/-! ## Module linking and determinism -/

/-- Entry module containing `ssspEntry` (at index `0`) and `ssspSolveCompact`. -/
def ssspEntryMod : Module String := ⟨[
  ("ssspEntry", fun idx =>
    ssspEntry (idx "buildGraphFromEncode") (idx "markActive")
      (idx "buildCompactGraph") (idx "ssspSolveCompact")),
  ("ssspSolveCompact", fun idx =>
    ssspSolveCompact (idx "scalingSSSP") (idx "writeDistOutput")
      (idx "findNegCycle") (idx "writeCycleOutput"))
]⟩

theorem ssspEntryMod_noRand : ssspEntryMod.NoRand := by wram_no_rand

/-- All concrete deterministic modules of the Lemma 5.2 reduction (excluding `sccRunnerMod` and
the two external callee modules providing `rsName` and `dijName`).
`"ssspEntry"` is the first procedure of the first module, so it receives procedure index `0`. -/
def ssspReductionCoreMods (rsName : String := "restrictedSSSP")
    (dijName : String := "nonnegSSSP") : List (Module String) := [
  ssspEntryMod,
  isolatedMod,
  inputBuildMod,
  weightHelpersMod,
  checkPotMod,
  treeDistMod,
  checkedScaleMod rsName,
  scalingMod dijName,
  cycleFinderMod,
  thresholdMod,
  findNegCycleMod,
  sccMod,
  filterMod,
  weightOpsMod,
  signedIntMod,
  adjMod,
  arrayMod,
  bitsMod
]

private theorem adjMod_noRand : adjMod.NoRand := by wram_no_rand
private theorem arrayMod_noRand : arrayMod.NoRand := by wram_no_rand
private theorem bitsMod_noRand : bitsMod.NoRand := by wram_no_rand

theorem ssspReductionCoreMods_noRand {rsName dijName : String} :
    ∀ m ∈ ssspReductionCoreMods rsName dijName, m.NoRand := by
  intro m hm
  simp only [ssspReductionCoreMods, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ssspEntryMod_noRand
  · exact isolatedMod_noRand
  · exact inputBuildMod_noRand
  · exact weightHelpersMod_noRand
  · exact checkPotMod_noRand
  · exact treeDistMod_noRand
  · exact checkedScaleMod_noRand rsName
  · exact scalingMod_noRand dijName
  · exact cycleFinderMod_noRand
  · exact thresholdMod_noRand
  · exact findNegCycleMod_noRand
  · exact sccMod_noRand
  · exact filterMod_noRand
  · exact weightOpsMod_noRand
  · exact signedIntMod_noRand
  · exact adjMod_noRand
  · exact arrayMod_noRand
  · exact bitsMod_noRand

private theorem linkNames_ssspReductionCoreMods (rsName dijName : String) :
    linkNames (ssspReductionCoreMods rsName dijName) = linkNames (ssspReductionCoreMods) := by
  simp [ssspReductionCoreMods, checkedScaleMod, scalingMod, linkNames]

/-- All procedure names in `ssspReductionCoreMods rsName dijName` are distinct. -/
theorem ssspReductionCoreMods_nodup {rsName dijName : String} :
    (linkNames (ssspReductionCoreMods rsName dijName)).Nodup := by
  rw [linkNames_ssspReductionCoreMods]
  exact nodup_of_check (by decide)

/-- Every module of the Lemma 5.2 reduction is placed in program `p` under index map `idx`. -/
structure SSSPReductionPlaced (p : Program) (idx : String → ℕ)
    (rsName : String := "restrictedSSSP") (dijName : String := "nonnegSSSP") : Prop where
  entry : ssspEntryMod.Placed p idx
  isolated : isolatedMod.Placed p idx
  inputBuild : inputBuildMod.Placed p idx
  weightHelpers : weightHelpersMod.Placed p idx
  checkPot : checkPotMod.Placed p idx
  treeDist : treeDistMod.Placed p idx
  checkedScale : (checkedScaleMod rsName).Placed p idx
  scaling : (scalingMod dijName).Placed p idx
  cycleFinder : cycleFinderMod.Placed p idx
  threshold : thresholdMod.Placed p idx
  findNegCycle : findNegCycleMod.Placed p idx
  scc : sccMod.Placed p idx
  filter : filterMod.Placed p idx
  weightOps : weightOpsMod.Placed p idx
  signedInt : signedIntMod.Placed p idx
  adj : adjMod.Placed p idx
  array : arrayMod.Placed p idx
  bits : bitsMod.Placed p idx
  sccRunner : p.HasAt (idx "sccRunner") (runner sccWramProg sccWordConst (idx "sccRunner"))

/-- Linking `ssspReductionCoreMods rsName dijName ++ extra ++ [sccRunnerMod]` with distinct
procedure names places every reduction module and puts `"ssspEntry"` at procedure `0`. -/
theorem ssspReductionPlaced_of_link {rsName dijName : String} (extra : List (Module String))
    (hnd : (linkNames (ssspReductionCoreMods rsName dijName ++ extra ++ [sccRunnerMod])).Nodup) :
    let ms := ssspReductionCoreMods rsName dijName ++ extra ++ [sccRunnerMod]
    SSSPReductionPlaced (link ms) (linkIndex ms) rsName dijName ∧
    linkIndex ms "ssspEntry" = 0 := by
  intro ms
  have hmem : ∀ m ∈ ssspReductionCoreMods rsName dijName, m ∈ ms := fun m hm => by
    simp [ms, hm]
  have hpl : ∀ m ∈ ssspReductionCoreMods rsName dijName, m.Placed (link ms) (linkIndex ms) :=
    fun m hm => link_placed hnd (hmem m hm)
  have hrun : (link ms).HasAt (linkIndex ms "sccRunner")
      (runner sccWramProg sccWordConst (linkIndex ms "sccRunner")) := by
    simpa [ms] using sccRunnerMod_hasAt (pre := ssspReductionCoreMods rsName dijName ++ extra)
      (post := []) (by simpa [ms] using hnd)
  have h0 : linkIndex ms "ssspEntry" = 0 := by
    have hidx := linkIndex_eq (pre := [])
      (post := ((ssspReductionCoreMods rsName dijName).tail ++ extra ++ [sccRunnerMod]))
      (m := ssspEntryMod) (by simpa [ms, ssspReductionCoreMods] using hnd) 0 (by simp [ssspEntryMod])
    simpa [ms, ssspReductionCoreMods, ssspEntryMod] using hidx
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hrun⟩, h0⟩ <;>
    exact hpl _ (by simp [ssspReductionCoreMods])

/-- The linked program `link (ssspReductionCoreMods rsName dijName ++ extra ++ [sccRunnerMod])`
is deterministic whenever every extra module is `NoRand`. -/
theorem ssspProgram_isDeterministic {rsName dijName : String} (extra : List (Module String))
    (hextra : ∀ m ∈ extra, m.NoRand) :
    (link (ssspReductionCoreMods rsName dijName ++ extra ++ [sccRunnerMod])).IsDeterministic := by
  refine link_isDeterministic fun m hm => ?_
  simp only [List.mem_append, List.mem_singleton] at hm
  rcases hm with (h1 | h2) | rfl
  · exact ssspReductionCoreMods_noRand m h1
  · exact hextra m h2
  · exact sccRunnerMod_noRand

/-! ## Wiring all 18 modules together -/

/-- Given any program placing the reduction modules (`SSSPReductionPlaced p idx rsName dijName`)
together with the two callee specifications (`restrictedSSSPSpec` with polynomial space bound
`PolySpaceBounded` and `nonnegSSSPSpec`), `idx "ssspEntry"` meets `ssspInputSpec`. -/
theorem ssspEntry_meets_of_placed {w : ℕ} {p : Program} {idx : String → ℕ}
    {rsName dijName : String}
    {space : ℕ → ℕ → ℕ} {S E C_rs C_dij : ℕ}
    (hw : 1 < 2 ^ w)
    (hpl : SSSPReductionPlaced p idx rsName dijName)
    (hsp : PolySpaceBounded space S E)
    (hRS : Meets w p (idx rsName)
      ((restrictedSSSPSpec w space).withCost fun x _ => C_rs * restrictedSSSPCost x.1))
    (hDij : Meets w p (idx dijName)
      ((nonnegSSSPSpec w).withCost fun x _ => C_dij * nonnegSSSPCost x.1)) :
    Meets w p (idx "ssspEntry") (ssspInputSpec w S E C_rs C_dij) := by
  -- Primitive modules: signedInt, array, adj, bits
  have hzAdd := zAdd_meets (w := w) (hpl.signedInt.get (n := "zAdd") (b := fun _ => zAdd)
    (by simp [signedIntMod]))
  have hzSub := zSub_meets (w := w) (hpl.signedInt.get (n := "zSub") (b := fun _ => zSub)
    (by simp [signedIntMod]))
  have hzLe := zLe_meets (w := w) (hpl.signedInt.get (n := "zLe") (b := fun _ => zLe)
    (by simp [signedIntMod]))
  have hzOfSM := zOfSignMag_meets (w := w) (hpl.signedInt.get (n := "zOfSignMag")
    (b := fun _ => zOfSignMag) (by simp [signedIntMod]))
  have hzSign := zSign_meets (w := w) (hpl.signedInt.get (n := "zSign") (b := fun _ => zSign)
    (by simp [signedIntMod]))
  have hzAbs := zAbs_meets (w := w) (hpl.signedInt.get (n := "zAbs") (b := fun _ => zAbs)
    (by simp [signedIntMod]))
  have hcopy := copy_meets (w := w) (arrayMod_get hpl.array (n := "copy") (s := copy)
    (by simp [arrayMod]))
  have hpre := prefixSums_meets (w := w) (arrayMod_get hpl.array (n := "prefixSums")
    (s := prefixSums) (by simp [arrayMod]))
  have hadjCount := adjCount_meets hw (hpl.adj.get (n := "adjCount") (b := fun _ => adjCount)
    (by simp [adjMod]))
  have hadjFill := adjFill_meets hw (hpl.adj.get (n := "adjFill") (b := fun _ => adjFill)
    (by simp [adjMod]))
  have hadjBuild := adjBuild_meets (hpl.adj.get (n := "adjBuild")
    (b := fun idx => adjBuild (idx "adjCount") (idx "prefixSums") (idx "adjFill"))
    (by simp [adjMod])) hadjCount hpre hadjFill
  have hbitLen := bitLength_meets (w := w) (hpl.bits.get (n := "bitLength")
    (b := fun _ => bitLength) (by simp [bitsMod]))
  have hlog2 : Meets w p (idx "log2") ((log2Spec w).withCost fun x _ => 12 * Nat.size x + 17) :=
    log2_meets (hpl.bits.get (n := "log2") (b := fun idx => log2 (idx "bitLength"))
      (by simp [bitsMod])) hbitLen
  -- Graph operations: weightOps, filter, scc, inputBuild
  have hposNat := graphPosPartNat_meets (w := w) (hpl.weightOps.get (n := "graphPosPartNat")
    (b := fun _ => graphPosPartNat) (by simp [weightOpsMod]))
  have hadjV := graphAdjustVertex_meets (hpl.weightOps.get (n := "graphAdjustVertex")
    (b := fun idx => graphAdjustVertex (idx "zAdd") (idx "zSub")) (by simp [weightOpsMod]))
    hzAdd hzSub
  have hgraphAdj := graphAdjust_meets (hpl.weightOps.get (n := "graphAdjust")
    (b := fun idx => graphAdjust (idx "graphAdjustVertex")) (by simp [weightOpsMod])) hadjV
  have hcompV := wadjCompactVertex_meets hw (hpl.filter.get (n := "wadjCompactVertex")
    (b := fun _ => wadjCompactVertex) (by simp [filterMod]))
  have hcomp := wadjCompact_meets hw (hpl.filter.get (n := "wadjCompact")
    (b := fun idx => wadjCompact (idx "wadjCompactVertex")) (by simp [filterMod])) hcompV
  have hfmWLe := fillMaskWeightLe_meets (hpl.filter.get (n := "fillMaskWeightLe")
    (b := fun idx => fillMaskWeightLe (idx "zLe")) (by simp [filterMod])) hzLe
  have hfiltWLe := graphFilterWeightLe_meets (hpl.filter.get (n := "graphFilterWeightLe")
    (b := fun idx => graphFilterWeightLe (idx "fillMaskWeightLe") (idx "wadjCompact"))
    (by simp [filterMod])) hfmWLe hcomp
  have hscc := computeSCC_meets (hpl.scc.get (n := "computeSCC")
    (b := fun idx => computeSCC (idx "copy") (idx "sccRunner")) (by simp [sccMod]))
    hcopy hpl.sccRunner
  have hpair := makeIndexedPairs_meets hw (hpl.inputBuild.get (n := "makeIndexedPairs")
    (b := fun _ => makeIndexedPairs) (by simp [inputBuildMod]))
  have hscat := scatterPairs_meets hw (hpl.inputBuild.get (n := "scatterPairs")
    (b := fun _ => scatterPairs) (by simp [inputBuildMod]))
  have hwadjB := buildWAdj_meets (hpl.inputBuild.get (n := "buildWAdj")
    (b := fun idx => buildWAdj (idx "makeIndexedPairs") (idx "adjBuild") (idx "scatterPairs"))
    (by simp [inputBuildMod])) hpair hadjBuild hscat
  have hunp := unpackEncode_meets (hpl.inputBuild.get (n := "unpackEncode")
    (b := fun idx => unpackEncode (idx "zOfSignMag")) (by simp [inputBuildMod])) hzOfSM
  have hbg := buildGraphFromEncode_meets (hpl.inputBuild.get (n := "buildGraphFromEncode")
    (b := fun idx => buildGraphFromEncode (idx "unpackEncode") (idx "buildWAdj"))
    (by simp [inputBuildMod])) hunp hwadjB
  -- Isolated-vertex compaction & output writers
  have hmark := markActive_meets (w := w) (hpl.isolated.get (n := "markActive")
    (b := fun _ => markActive) (by simp [isolatedMod]))
  have hccv := copyCompactVertex_meets hw (hpl.isolated.get (n := "copyCompactVertex")
    (b := fun _ => copyCompactVertex) (by simp [isolatedMod]))
  have hbcomp := buildCompactGraph_meets hw (hpl.isolated.get (n := "buildCompactGraph")
    (b := fun idx => buildCompactGraph (idx "copyCompactVertex")) (by simp [isolatedMod])) hccv
  have hwd := writeDistOutput_meets (hpl.isolated.get (n := "writeDistOutput")
    (b := fun idx => writeDistOutput (idx "zSign") (idx "zAbs")) (by simp [isolatedMod]))
    hzSign hzAbs
  have hwc := writeCycleOutput_meets (w := w) (hpl.isolated.get (n := "writeCycleOutput")
    (b := fun _ => writeCycleOutput) (by simp [isolatedMod]))
  -- Weight helpers, checkPot, treeDist
  have hzMul := zMulNat_meets (w := w) (hpl.weightHelpers.get (n := "zMulNat")
    (b := fun _ => zMulNat) (by simp [weightHelpersMod]))
  have hzCD := zCeilDivPlusOne_meets (w := w) (hpl.weightHelpers.get (n := "zCeilDivPlusOne")
    (b := fun _ => zCeilDivPlusOne) (by simp [weightHelpersMod]))
  have hminNeg := graphMinNegWeight_meets (w := w) (hpl.weightHelpers.get
    (n := "graphMinNegWeight") (b := fun _ => graphMinNegWeight) (by simp [weightHelpersMod]))
  have harrMul := arrMulNatZ_meets (hpl.weightHelpers.get (n := "arrMulNatZ")
    (b := fun idx => arrMulNatZ (idx "zMulNat")) (by simp [weightHelpersMod])) hzMul
  have harrMul110 : Meets w p (idx "arrMulNatZ")
      ((arrMulNatZSpec w).withCost fun x _ => 110 * x.1.length + 25) :=
    harrMul.withCost_mono fun x _ => by omega
  have harrAdd := arrAddConstZ_meets (hpl.weightHelpers.get (n := "arrAddConstZ")
    (b := fun idx => arrAddConstZ (idx "zAdd")) (by simp [weightHelpersMod])) hzAdd
  have harrCD := arrCeilDivPlusOne_meets (hpl.weightHelpers.get (n := "arrCeilDivPlusOne")
    (b := fun idx => arrCeilDivPlusOne (idx "zCeilDivPlusOne")) (by simp [weightHelpersMod])) hzCD
  have hvecAdd := vecAddZ_meets (hpl.weightHelpers.get (n := "vecAddZ")
    (b := fun idx => vecAddZ (idx "zAdd")) (by simp [weightHelpersMod])) hzAdd
  have haddSrc := graphAddSource_meets (hpl.weightHelpers.get (n := "bcfGraphAddSource")
    (b := fun idx => graphAddSource (idx "copy")) (by simp [weightHelpersMod])) hcopy
  have hcpv := checkPotVertex_meets (hpl.checkPot.get (n := "checkPotVertex")
    (b := fun idx => checkPotVertex (idx "zAdd") (idx "zLe")) (by simp [checkPotMod])) hzAdd hzLe
  have hcp := checkPot_meets (hpl.checkPot.get (n := "checkPot")
    (b := fun idx => checkPot (idx "checkPotVertex")) (by simp [checkPotMod])) hcpv
  have htd := treeDistMod_meets hw hpl.treeDist hpl.signedInt hpl.adj hpl.array
  -- CheckedScale, Scaling, CycleFinder, Threshold, FindNegCycle
  have hbst := buildScaleTrim_meets (hpl.checkedScale.get (n := "buildScaleTrim")
    (b := fun idx => buildScaleTrim (idx "arrCeilDivPlusOne") (idx "bcfGraphAddSource")
      (idx "graphFilterWeightLe")) (by simp [checkedScaleMod])) harrCD haddSrc hfiltWLe
  have hrd := runRestrictedAndDist_meets (hpl.checkedScale.get (n := "runRestrictedAndDist")
    (b := fun idx => runRestrictedAndDist (idx "buildScaleTrim") (idx rsName)
      (idx "computeTreeDist")) (by simp [checkedScaleMod])) hbst hRS htd
  have hcs := checkedScale_meets (hpl.checkedScale.get (n := "checkedScale")
    (b := fun idx => checkedScaleProg (idx "runRestrictedAndDist") (idx "checkPot")
      (idx "arrMulNatZ")) (by simp [checkedScaleMod])) hrd hcp harrMul
  have hsStep := scalingStep_meets hsp (hpl.scaling.get (n := "scalingStep")
    (b := fun idx => scalingStepProg (idx "checkedScale") (idx "graphAdjust") (idx "vecAddZ"))
    (by simp [scalingMod])) hcs hgraphAdj hvecAdd
  have hsLoop := scalingLoop_meets (hpl.scaling.get (n := "scalingLoop")
    (b := fun idx => scalingLoopProg (idx "copy") (idx "scalingStep")) (by simp [scalingMod]))
    hcopy hsStep
  have hsPot := scalingPotential_meets (hpl.scaling.get (n := "scalingPotential")
    (b := fun idx => scalingPotentialProg (idx "graphMinNegWeight") (idx "arrMulNatZ")
      (idx "log2") (idx "scalingLoop")) (by simp [scalingMod])) hminNeg harrMul hlog2 hsLoop
  have hbpg := buildScalingPosGraph_meets (hpl.scaling.get (n := "buildScalingPosGraph")
    (b := fun idx => buildScalingPosGraph (idx "arrMulNatZ") (idx "graphAdjust")
      (idx "graphPosPartNat")) (by simp [scalingMod])) harrMul hgraphAdj hposNat
  have hsssp := scalingSSSP_meets (hpl.scaling.get (n := "scalingSSSP")
    (b := fun idx => scalingSSSPProg (idx "scalingPotential") (idx "buildScalingPosGraph")
      (idx dijName) (idx "computeTreeDist")) (by simp [scalingMod])) hsPot hbpg hDij htd
  have hfvtx := findIntraEdgeVertex_meets (w := w) (hpl.cycleFinder.get
    (n := "findIntraEdgeVertex") (b := fun _ => findIntraEdgeVertex) (by simp [cycleFinderMod]))
  have hfindE := findIntraEdge_meets (hpl.cycleFinder.get (n := "findIntraEdge")
    (b := fun idx => findIntraEdge (idx "findIntraEdgeVertex")) (by simp [cycleFinderMod])) hfvtx
  have hwalk := walkCycle_meets (hpl.cycleFinder.get (n := "walkCycle")
    (b := fun idx => walkCycle (idx "copy")) (by simp [cycleFinderMod])) hcopy
  have hfindCyc := findCycle_meets (hpl.cycleFinder.get (n := "findCycle")
    (b := fun idx => findCycleProg (idx "computeSCC") (idx "findIntraEdge") (idx "walkCycle"))
    (by simp [cycleFinderMod])) hscc hfindE hwalk
  have hbaseTh := baseThreshold_meets (hpl.threshold.get (n := "baseThreshold")
    (b := fun idx => baseThresholdProg (idx "arrAddConstZ") (idx "scalingPotential"))
    (by simp [thresholdMod])) harrAdd hsPot
  have hthStep := thresholdStep_meets hsp (hpl.threshold.get (n := "thresholdStep")
    (b := fun idx => thresholdStepProg (idx "arrAddConstZ") (idx "checkedScale")
      (idx "graphAdjust")) (by simp [thresholdMod])) harrAdd hcs hgraphAdj
  have hthLoop := slowThresholdLoop_meets (hpl.threshold.get (n := "slowThresholdLoop")
    (b := fun idx => slowThresholdLoopProg (idx "copy") (idx "thresholdStep")
      (idx "baseThreshold")) (by simp [thresholdMod])) hcopy hthStep hbaseTh
  have hth := slowThreshold_meets (hpl.threshold.get (n := "slowThreshold")
    (b := fun idx => slowThresholdProg (idx "graphMinNegWeight") (idx "log2")
      (idx "slowThresholdLoop")) (by simp [thresholdMod])) hminNeg hlog2 hthLoop
  have hfnc1 := findNegCyclePhase1_meets (hpl.findNegCycle.get (n := "findNegCyclePhase1")
    (b := fun idx => findNegCyclePhase1 (idx "arrMulNatZ") (idx "slowThreshold")
      (idx "arrAddConstZ") (idx "bcfGraphAddSource")) (by simp [findNegCycleMod]))
    harrMul110 hth harrAdd haddSrc
  have hfnc2 := findNegCyclePhase2_meets (hpl.findNegCycle.get (n := "findNegCyclePhase2")
    (b := fun idx => findNegCyclePhase2 (idx "scalingSSSP") (idx "graphAdjust")
      (idx "graphFilterWeightLe") (idx "findCycle")) (by simp [findNegCycleMod]))
    hsssp hgraphAdj hfiltWLe hfindCyc
  have hfnc := findNegCycle_meets (hpl.findNegCycle.get (n := "findNegCycle")
    (b := fun idx => findNegCycleProg (idx "findNegCyclePhase1") (idx "findNegCyclePhase2"))
    (by simp [findNegCycleMod])) hfnc1 hfnc2
  -- Entry module
  have hsolve := ssspSolveCompact_meets (hpl.entry.get (n := "ssspSolveCompact")
    (b := fun idx => ssspSolveCompact (idx "scalingSSSP") (idx "writeDistOutput")
      (idx "findNegCycle") (idx "writeCycleOutput")) (by simp [ssspEntryMod]))
    hsssp hwd hfnc hwc
  exact ssspEntry_meets (hpl.entry.get (n := "ssspEntry")
    (b := fun idx => ssspEntry (idx "buildGraphFromEncode") (idx "markActive")
      (idx "buildCompactGraph") (idx "ssspSolveCompact")) (by simp [ssspEntryMod]))
    hbg hmark hbcomp hsolve

/-! ## Word-size bound (`wordSize (ssspWordConst S E) (s :: G.encode)`) -/

/-- Uniform word-size exponent constant covering all `WordFits` and heap bounds of `ssspEntry`
and its callees on every valid `(G, s)` when `space n m ≤ S * (n + m + 2) ^ E`. -/
noncomputable def ssspWordConst (S E : ℕ) : ℕ :=
  max (max (4 * restrictedSSSPFit + 2) (13 * nonnegSSSPFit + 2))
    (Nat.log 2 (S + 1) + 3 * E + 3 * sccWordConst + 35)

theorem one_le_ssspWordConst (S E : ℕ) : 1 ≤ ssspWordConst S E := by
  unfold ssspWordConst; omega

private theorem le_foldr_max_of_mem {l : List ℕ} {x : ℕ} (hx : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [List.mem_cons] at hx
    simp only [List.foldr_cons]
    rcases hx with rfl | hx
    · exact le_max_left _ _
    · exact le_trans (ih hx) (le_max_right _ _)

private theorem graph_params_le_input_base (G : Graph) (s : ℕ) :
    let B := (s :: G.encode).length + (s :: G.encode).foldr max 0 + 2
    5 ≤ B ∧ G.n ≤ B ∧ G.m ≤ B ∧ G.maxWeight ≤ B ∧ 4 * G.m + 3 ≤ B := by
  intro B
  have helen : G.encode.length = 4 * G.m + 2 := graph_encode_length G
  have hlen : (s :: G.encode).length = 4 * G.m + 3 := by simp [helen]
  have hn_mem : G.n ∈ s :: G.encode := by simp [Graph.encode]
  have hm_mem : G.m ∈ s :: G.encode := by simp [Graph.encode]
  have hn_le : G.n ≤ (s :: G.encode).foldr max 0 := le_foldr_max_of_mem hn_mem
  have hm_le : G.m ≤ (s :: G.encode).foldr max 0 := le_foldr_max_of_mem hm_mem
  have hmw_le : G.maxWeight ≤ (s :: G.encode).foldr max 0 := by
    refine Graph.maxWeight_le fun e he => ?_
    have hmem_enc : e.2.2.natAbs ∈ s :: G.encode := by
      simp only [Graph.encode, List.mem_cons, List.mem_flatMap]
      right; right; right
      refine ⟨e, he, ?_⟩
      right; right
      unfold encodeInt
      split_ifs with h0
      · simp [show e.2.2.toNat = e.2.2.natAbs by omega]
      · simp
    exact le_foldr_max_of_mem hmem_enc
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩

private theorem lg_le_add_two (k : ℕ) : lg k ≤ k + 2 := by
  unfold lg
  have h1 : k + 2 ≤ 2 ^ (k + 2) := Nat.le_of_lt Nat.lt_two_pow_self
  exact Nat.clog_le_iff_le_pow one_lt_two |>.mpr h1

private theorem nat_pow_ge_of_five {B : ℕ} (hB : 5 ≤ B) :
    25 ≤ B ^ 2 ∧ 125 ≤ B ^ 3 ∧ 625 ≤ B ^ 4 ∧ 3125 ≤ B ^ 5 ∧ 390625 ≤ B ^ 8 := by
  have h2 : 25 ≤ B ^ 2 := by
    calc 25 = 5 ^ 2 := by norm_num
      _ ≤ B ^ 2 := Nat.pow_le_pow_left hB 2
  have h3 : 125 ≤ B ^ 3 := by
    calc 125 = 5 ^ 3 := by norm_num
      _ ≤ B ^ 3 := Nat.pow_le_pow_left hB 3
  have h4 : 625 ≤ B ^ 4 := by
    calc 625 = 5 ^ 4 := by norm_num
      _ ≤ B ^ 4 := Nat.pow_le_pow_left hB 4
  have h5 : 3125 ≤ B ^ 5 := by
    calc 3125 = 5 ^ 5 := by norm_num
      _ ≤ B ^ 5 := Nat.pow_le_pow_left hB 5
  have h8 : 390625 ≤ B ^ 8 := by
    calc 390625 = 5 ^ 8 := by norm_num
      _ ≤ B ^ 8 := Nat.pow_le_pow_left hB 8
  exact ⟨h2, h3, h4, h5, h8⟩

private theorem lin_le_pow2 {B x : ℕ} (hB : 5 ≤ B) (hx : x ≤ 5 * B) : x ≤ B ^ 2 := by
  calc x ≤ 5 * B := hx
    _ ≤ B * B := Nat.mul_le_mul_right B hB
    _ = B ^ 2 := by ring

private theorem lin_le_pow3 {B x : ℕ} (hB : 5 ≤ B) (hx : x ≤ 25 * B) : x ≤ B ^ 3 := by
  have h25 : 25 ≤ B ^ 2 := (nat_pow_ge_of_five hB).1
  calc x ≤ 25 * B := hx
    _ ≤ B ^ 2 * B := Nat.mul_le_mul_right B h25
    _ = B ^ 3 := by ring

private theorem lin_le_pow4 {B x : ℕ} (hB : 5 ≤ B) (hx : x ≤ 125 * B) : x ≤ B ^ 4 := by
  have h125 : 125 ≤ B ^ 3 := (nat_pow_ge_of_five hB).2.1
  calc x ≤ 125 * B := hx
    _ ≤ B ^ 3 * B := Nat.mul_le_mul_right B h125
    _ = B ^ 4 := by ring

private theorem scalingIterCount_le_pow {B n W : ℕ} (hB : 5 ≤ B) (hn : n ≤ 2 * B)
    (hW : W ≤ 2 * B ^ 4) :
    scalingIterCount (4 * n * W) ≤ B ^ 8 := by
  unfold scalingIterCount
  have hlog : Nat.log 2 (4 * n * W) ≤ 4 * n * W := Nat.log_le_self 2 _
  have hprod : 4 * n * W ≤ 16 * B ^ 5 := by
    calc 4 * n * W ≤ 4 * (2 * B) * (2 * B ^ 4) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 4 hn) hW
      _ = 16 * B ^ 5 := by ring
  have hB3 : 34 ≤ B ^ 3 := le_trans (by norm_num) (nat_pow_ge_of_five hB).2.1
  have hB5 : 1 ≤ B ^ 5 := Nat.one_le_pow _ _ (by omega)
  calc 2 * (Nat.log 2 (4 * n * W) + 1)
      ≤ 2 * (16 * B ^ 5 + 1) := Nat.mul_le_mul_left 2 (Nat.add_le_add_right (le_trans hlog hprod) 1)
    _ = 32 * B ^ 5 + 2 := by ring
    _ ≤ 32 * B ^ 5 + 2 * B ^ 5 := Nat.add_le_add_left (by omega) _
    _ = 34 * B ^ 5 := by ring
    _ ≤ B ^ 3 * B ^ 5 := Nat.mul_le_mul_right _ hB3
    _ = B ^ 8 := by ring

private theorem scalingIterSpace_le_pow {S E B n m : ℕ} (hB : 5 ≤ B) (hn : n ≤ 2 * B)
    (hm : m ≤ 2 * B) :
    scalingIterSpace S E n m ≤ B ^ (Nat.log 2 (S + 1) + 1 + 3 * E + 6) := by
  set eS := Nat.log 2 (S + 1) + 1
  set e0 := eS + 3 * E + 4
  have hS : S ≤ B ^ eS := by
    have h1 : S + 1 < 2 ^ eS := Nat.lt_pow_succ_log_self one_lt_two (S + 1)
    have h2 : 2 ^ eS ≤ B ^ eS := Nat.pow_le_pow_left (by omega) eS
    exact le_trans (by omega : S ≤ S + 1) (le_trans (Nat.le_of_lt h1) h2)
  have hnm : 2 * n + m + 3 ≤ B ^ 3 := lin_le_pow3 hB (by omega)
  have hpowE : (2 * n + m + 3) ^ E ≤ B ^ (3 * E) := by
    calc (2 * n + m + 3) ^ E ≤ (B ^ 3) ^ E := Nat.pow_le_pow_left hnm E
      _ = B ^ (3 * E) := by rw [← pow_mul]
  have hSpoly : S * (2 * n + m + 3) ^ E ≤ B ^ e0 := by
    have h1 : S * (2 * n + m + 3) ^ E ≤ B ^ (eS + 3 * E) := by
      calc S * (2 * n + m + 3) ^ E
          ≤ B ^ eS * B ^ (3 * E) := Nat.mul_le_mul hS hpowE
        _ = B ^ (eS + 3 * E) := (pow_add B eS (3 * E)).symm
    exact le_trans h1 (Nat.pow_le_pow_right (by omega) (by dsimp [e0]; omega))
  have hlin : scaleTrimSpace n m + treeDistSpace (n + 1) + m + 2 * n ≤ B ^ 4 := by
    unfold scaleTrimSpace treeDistSpace
    exact lin_le_pow4 hB (by omega)
  have h4le : B ^ 4 ≤ B ^ e0 := Nat.pow_le_pow_right (by omega) (by dsimp [e0]; omega)
  have h2le : 2 ≤ B ^ 2 := le_trans (by norm_num) (nat_pow_ge_of_five hB).1
  unfold scalingIterSpace csStepSpace
  calc scaleTrimSpace n m + S * (2 * n + m + 3) ^ E + treeDistSpace (n + 1) + m + 2 * n
      = (scaleTrimSpace n m + treeDistSpace (n + 1) + m + 2 * n) + S * (2 * n + m + 3) ^ E := by
        ring
    _ ≤ B ^ e0 + B ^ e0 := Nat.add_le_add (le_trans hlin h4le) hSpoly
    _ = 2 * B ^ e0 := by ring
    _ ≤ B ^ 2 * B ^ e0 := Nat.mul_le_mul_right _ h2le
    _ = B ^ (eS + 3 * E + 6) := by rw [← pow_add, show 2 + e0 = eS + 3 * E + 6 by dsimp [e0]; omega]

private theorem ssspEntrySpace_le_pow {S E B n n2 m Wneg : ℕ} (hB : 5 ≤ B)
    (hn : n ≤ B) (hn2 : n2 ≤ n) (hm : m ≤ B) (hWneg : Wneg ≤ B) :
    ssspEntrySpace S E n n2 m Wneg ≤
      B ^ (Nat.log 2 (S + 1) + 1 + 3 * E + 3 * sccWordConst + 26) := by
  obtain ⟨hB2_25, hB3_125, hB4_625, _, _⟩ := nat_pow_ge_of_five hB
  set e := Nat.log 2 (S + 1) + 1 + 3 * E + 4
  set K := n2 ^ 3 + 1
  have hK_le : K ≤ 2 * B ^ 3 := by
    have h3 : n2 ^ 3 ≤ B ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have hB3 : 1 ≤ B ^ 3 := Nat.one_le_pow _ _ (by omega)
    omega
  have hKW_le : K * Wneg ≤ 2 * B ^ 4 := by
    calc K * Wneg ≤ (2 * B ^ 3) * B := Nat.mul_le_mul hK_le hWneg
      _ = 2 * B ^ 4 := by ring
  have hsssp_bnd : ∀ n₁ m₁ W₁, n₁ ≤ 2 * B → m₁ ≤ 2 * B → W₁ ≤ 2 * B ^ 4 →
      scalingSSSPSpace S E n₁ m₁ W₁ ≤ B ^ (e + 13) := by
    intro n₁ m₁ W₁ hn₁ hm₁ hW₁
    unfold scalingSSSPSpace scalingPotSpace scalingLoopSpace
    have hcnt : scalingIterCount (4 * n₁ * W₁) ≤ B ^ 8 :=
      scalingIterCount_le_pow hB hn₁ hW₁
    have hisp : scalingIterSpace S E n₁ m₁ ≤ B ^ (e + 2) :=
      scalingIterSpace_le_pow (S := S) (E := E) hB hn₁ hm₁
    have hmul : scalingIterCount (4 * n₁ * W₁) * scalingIterSpace S E n₁ m₁ ≤ B ^ (e + 10) := by
      calc scalingIterCount (4 * n₁ * W₁) * scalingIterSpace S E n₁ m₁
          ≤ B ^ 8 * B ^ (e + 2) := Nat.mul_le_mul hcnt hisp
        _ = B ^ (e + 10) := by rw [← pow_add, show 8 + (e + 2) = e + 10 by omega]
    have hlin : n₁ + (m₁ + (m₁ + n₁)) + 3 * m₁ + nonnegSSSPSpace n₁ + treeDistSpace n₁ ≤ B ^ 4 := by
      unfold nonnegSSSPSpace treeDistSpace
      exact lin_le_pow4 hB (by omega)
    have h4le : B ^ 4 ≤ B ^ (e + 10) := Nat.pow_le_pow_right (by omega) (by dsimp [e]; omega)
    have h2le : 2 ≤ B ^ 3 := le_trans (by norm_num) hB3_125
    calc n₁ + (m₁ + (m₁ + n₁ + scalingIterCount (4 * n₁ * W₁) * scalingIterSpace S E n₁ m₁)) +
          3 * m₁ + nonnegSSSPSpace n₁ + treeDistSpace n₁
        = (n₁ + (m₁ + (m₁ + n₁)) + 3 * m₁ + nonnegSSSPSpace n₁ + treeDistSpace n₁) +
            scalingIterCount (4 * n₁ * W₁) * scalingIterSpace S E n₁ m₁ := by ring
      _ ≤ B ^ (e + 10) + B ^ (e + 10) := Nat.add_le_add (le_trans hlin h4le) hmul
      _ = 2 * B ^ (e + 10) := by ring
      _ ≤ B ^ 3 * B ^ (e + 10) := Nat.mul_le_mul_right _ h2le
      _ = B ^ (e + 13) := by rw [← pow_add, show 3 + (e + 10) = e + 13 by omega]
  have hth_bnd : slowThresholdSpace S E n2 m (K * Wneg) ≤ B ^ (e + 19) := by
    unfold slowThresholdSpace thresholdLoopSpace thresholdIterCount thresholdIterSpace
      baseThresholdSpace baseIterSpace
    have hcnt : 9 * (Nat.log 2 (K * Wneg) + 1) ≤ B ^ 6 := by
      have h1 : Nat.log 2 (K * Wneg) ≤ K * Wneg := Nat.log_le_self 2 _
      calc 9 * (Nat.log 2 (K * Wneg) + 1)
          ≤ 9 * (2 * B ^ 4 + 1) :=
            Nat.mul_le_mul_left 9 (Nat.add_le_add_right (le_trans h1 hKW_le) 1)
        _ = 18 * B ^ 4 + 9 := by ring
        _ ≤ 18 * B ^ 4 + 7 * B ^ 4 := Nat.add_le_add_left (by omega) _
        _ = 25 * B ^ 4 := by ring
        _ ≤ B ^ 2 * B ^ 4 := Nat.mul_le_mul_right _ hB2_25
        _ = B ^ 6 := by ring
    have hcs_le : csStepSpace S E n2 m ≤ scalingIterSpace S E n2 m := by
      unfold scalingIterSpace; omega
    have hcs_pow : csStepSpace S E n2 m ≤ B ^ (e + 2) :=
      le_trans hcs_le (scalingIterSpace_le_pow (S := S) (E := E) hB (by omega) (by omega))
    have hstep : 2 * m + 1 + n2 + csStepSpace S E n2 m ≤ B ^ (e + 4) := by
      have hlin : 2 * m + 1 + n2 ≤ B ^ (e + 2) :=
        le_trans (lin_le_pow2 hB (by omega)) (Nat.pow_le_pow_right (by omega) (by dsimp [e]; omega))
      calc 2 * m + 1 + n2 + csStepSpace S E n2 m
          ≤ B ^ (e + 2) + B ^ (e + 2) := Nat.add_le_add hlin hcs_pow
        _ = 2 * B ^ (e + 2) := by ring
        _ ≤ B ^ 2 * B ^ (e + 2) := Nat.mul_le_mul_right _ (le_trans (by norm_num) hB2_25)
        _ = B ^ (e + 4) := by rw [← pow_add, show 2 + (e + 2) = e + 4 by omega]
    have hmul : 9 * (Nat.log 2 (K * Wneg) + 1) *
        (2 * m + 1 + n2 + csStepSpace S E n2 m) ≤ B ^ (e + 10) := by
      calc 9 * (Nat.log 2 (K * Wneg) + 1) * (2 * m + 1 + n2 + csStepSpace S E n2 m)
          ≤ B ^ 6 * B ^ (e + 4) := Nat.mul_le_mul hcnt hstep
        _ = B ^ (e + 10) := by rw [← pow_add, show 6 + (e + 4) = e + 10 by omega]
    have hpot48 : scalingPotSpace S E n2 m 48 ≤ B ^ (e + 13) := by
      have hle : scalingPotSpace S E n2 m 48 ≤ scalingSSSPSpace S E n2 m 48 := by
        unfold scalingSSSPSpace; omega
      exact le_trans hle (hsssp_bnd n2 m 48 (by omega) (by omega) (by omega))
    have hbase : 48 * (m + n2 + 1 + scalingPotSpace S E n2 m 48) ≤ B ^ (e + 17) := by
      have hlin : m + n2 + 1 ≤ B ^ (e + 13) :=
        le_trans (lin_le_pow2 hB (by omega)) (Nat.pow_le_pow_right (by omega) (by dsimp [e]; omega))
      calc 48 * (m + n2 + 1 + scalingPotSpace S E n2 m 48)
          ≤ 48 * (B ^ (e + 13) + B ^ (e + 13)) :=
            Nat.mul_le_mul_left 48 (Nat.add_le_add hlin hpot48)
        _ = 96 * B ^ (e + 13) := by ring
        _ ≤ B ^ 4 * B ^ (e + 13) := Nat.mul_le_mul_right _ (le_trans (by norm_num) hB4_625)
        _ = B ^ (e + 17) := by rw [← pow_add, show 4 + (e + 13) = e + 17 by omega]
    have hm_le : m ≤ B ^ (e + 17) :=
      le_trans (by simpa using hm : m ≤ B ^ 1) (Nat.pow_le_pow_right (by omega) (by dsimp [e]; omega))
    have hmul_le : 9 * (Nat.log 2 (K * Wneg) + 1) *
        (2 * m + 1 + n2 + csStepSpace S E n2 m) ≤ B ^ (e + 17) :=
      le_trans hmul (Nat.pow_le_pow_right (by omega) (by omega))
    calc m + 9 * (Nat.log 2 (K * Wneg) + 1) * (2 * m + 1 + n2 + csStepSpace S E n2 m) +
          48 * (m + n2 + 1 + scalingPotSpace S E n2 m 48)
        ≤ B ^ (e + 17) + B ^ (e + 17) + B ^ (e + 17) :=
          Nat.add_le_add (Nat.add_le_add hm_le hmul_le) hbase
      _ = 3 * B ^ (e + 17) := by ring
      _ ≤ B ^ 2 * B ^ (e + 17) := Nat.mul_le_mul_right _ (le_trans (by norm_num) hB2_25)
      _ = B ^ (e + 19) := by rw [← pow_add, show 2 + (e + 17) = e + 19 by omega]
  have hfc_bnd : findCycleSpace n2 m ≤ B ^ (3 * sccWordConst + 3) := by
    unfold findCycleSpace sccSpace
    have hbase : 4 * n2 + 4 * m + 12 ≤ B ^ 3 := lin_le_pow3 hB (by omega)
    have hpow_scc : (4 * n2 + 4 * m + 12) ^ sccWordConst ≤ B ^ (3 * sccWordConst) := by
      calc (4 * n2 + 4 * m + 12) ^ sccWordConst
          ≤ (B ^ 3) ^ sccWordConst := Nat.pow_le_pow_left hbase _
        _ = B ^ (3 * sccWordConst) := by rw [← pow_mul]
    have hlin : 4 * n2 + (n2 + m + 6) + 2 ≤ B ^ 3 := lin_le_pow3 hB (by omega)
    have h3le : B ^ 3 ≤ B ^ (3 * sccWordConst) :=
      Nat.pow_le_pow_right (by omega) (by have := one_le_sccWordConst; omega)
    calc 4 * n2 + (n2 + m + 6 + 2 * (4 * n2 + 4 * m + 12) ^ sccWordConst) + 2
        = (4 * n2 + (n2 + m + 6) + 2) + 2 * (4 * n2 + 4 * m + 12) ^ sccWordConst := by ring
      _ ≤ B ^ (3 * sccWordConst) + 2 * B ^ (3 * sccWordConst) :=
          Nat.add_le_add (le_trans hlin h3le) (Nat.mul_le_mul_left 2 hpow_scc)
      _ = 3 * B ^ (3 * sccWordConst) := by ring
      _ ≤ B ^ 3 * B ^ (3 * sccWordConst) := Nat.mul_le_mul_right _ (le_trans (by norm_num) hB3_125)
      _ = B ^ (3 * sccWordConst + 3) := by rw [← pow_add, Nat.add_comm]
  set Ep := e + 3 * sccWordConst + 20
  have hsssp1 : scalingSSSPSpace S E n2 m Wneg ≤ B ^ Ep :=
    le_trans (hsssp_bnd n2 m Wneg (by omega) (by omega)
      (le_trans hWneg (by
        have : B ^ 1 ≤ B ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
        simp only [pow_one] at this; omega)))
      (Nat.pow_le_pow_right (by omega) (by dsimp [Ep]; omega))
  have hsssp2 : scalingSSSPSpace S E (n2 + 1) (m + n2) (K * Wneg) ≤ B ^ Ep :=
    le_trans (hsssp_bnd (n2 + 1) (m + n2) (K * Wneg) (by omega) (by omega) hKW_le)
      (Nat.pow_le_pow_right (by omega) (by dsimp [Ep]; omega))
  have hthE : slowThresholdSpace S E n2 m (K * Wneg) ≤ B ^ Ep :=
    le_trans hth_bnd (Nat.pow_le_pow_right (by omega) (by dsimp [Ep]; omega))
  have hfcE : findCycleSpace n2 m ≤ B ^ Ep :=
    le_trans hfc_bnd (Nat.pow_le_pow_right (by omega) (by dsimp [Ep]; omega))
  have hlinE :
      (4 * m + 3 + 2 * n + 1) + buildGraphSpace n m + (2 * n + n2 + 1 + 2 * m) +
        (1 + n2 + 1 + (3 * m + 3 * n2 + 3) + m + (1 + m + filterSpace n2 m)) ≤ B ^ Ep := by
    unfold buildGraphSpace filterSpace
    exact le_trans (lin_le_pow4 hB (by omega)) (Nat.pow_le_pow_right (by omega) (by dsimp [Ep]; omega))
  unfold ssspEntrySpace ssspSolveCompactSpace findNegCycleSpace fncPhase1Space fncPhase2Space
  dsimp only [K] at hsssp2 hthE
  have hrearr :
      (4 * m + 3 + 2 * n + 1) + buildGraphSpace n m + (2 * n + n2 + 1 + 2 * m) +
        (1 + scalingSSSPSpace S E n2 m Wneg + n2 + 1 +
          (3 * m + 3 * n2 + 3 + (m + slowThresholdSpace S E n2 m ((n2 ^ 3 + 1) * Wneg)) +
            (1 + scalingSSSPSpace S E (n2 + 1) (m + n2) ((n2 ^ 3 + 1) * Wneg) +
              m + filterSpace n2 m + findCycleSpace n2 m))) =
      ((4 * m + 3 + 2 * n + 1) + buildGraphSpace n m + (2 * n + n2 + 1 + 2 * m) +
        (1 + n2 + 1 + (3 * m + 3 * n2 + 3) + m + (1 + m + filterSpace n2 m))) +
        scalingSSSPSpace S E n2 m Wneg +
        slowThresholdSpace S E n2 m ((n2 ^ 3 + 1) * Wneg) +
        scalingSSSPSpace S E (n2 + 1) (m + n2) ((n2 ^ 3 + 1) * Wneg) +
        findCycleSpace n2 m := by ring
  rw [hrearr]
  calc _ ≤ B ^ Ep + B ^ Ep + B ^ Ep + B ^ Ep + B ^ Ep :=
          Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hlinE hsssp1) hthE) hsssp2) hfcE
    _ = 5 * B ^ Ep := by ring
    _ ≤ B ^ 2 * B ^ Ep := Nat.mul_le_mul_right _ (le_trans (by norm_num) hB2_25)
    _ = B ^ (Nat.log 2 (S + 1) + 1 + 3 * E + 3 * sccWordConst + 26) := by
          rw [← pow_add, show 2 + Ep = Nat.log 2 (S + 1) + 1 + 3 * E + 3 * sccWordConst + 26 by
            dsimp [Ep, e]; omega]

/-- For every valid graph `G` and `s < G.n`, the word size `wordSize (ssspWordConst S E)
(s :: G.encode)` satisfies every word-fit and heap-capacity precondition of `ssspEntry`. -/
theorem wordSize_covers_ssspInput {G : Graph} (hG : G.IsValid) {s : ℕ} (_hs : s < G.n)
    (S E : ℕ) :
    let w := wordSize (ssspWordConst S E) (s :: G.encode)
    let G' := compactGraph G s
    1 < 2 ^ w ∧
    (∀ e ∈ G.edges, encInt e.2.2 < 2 ^ w) ∧
    ScalingSSSPFits G' w ∧
    FindNegCycleFits G' w ∧
    ssspEntrySpace S E G.n G'.n G.m (minNegWeight G') < 2 ^ w := by
  intro w G'
  set c := ssspWordConst S E
  set B := (s :: G.encode).length + (s :: G.encode).foldr max 0 + 2
  have hc1 : 1 ≤ c := one_le_ssspWordConst S E
  have hpow : B ^ c < 2 ^ w := pow_lt_two_pow_wordSize hc1 (s :: G.encode)
  obtain ⟨hB5, hnB, hmB, hWB, h4mB⟩ := graph_params_le_input_base G s
  obtain ⟨hB2_25, hB3_125, hB4_625, hB5_3125, hB8_390k⟩ := nat_pow_ge_of_five hB5
  have hG'_n : G'.n ≤ G.n := activeVerts_length_le_n G s
  have hG'_m : G'.m = G.m := compactGraph_m hG s
  have hG'_W : G'.maxWeight = G.maxWeight := compactGraph_maxWeight hG s
  have hWneg : minNegWeight G' ≤ B := by
    have := minNegWeight_le_maxWeight G'; omega
  have hpow_mono : ∀ k ≤ c, B ^ k < 2 ^ w := fun k hk =>
    lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) hk) hpow
  have hc_rs : 4 * restrictedSSSPFit + 2 ≤ c := by unfold c ssspWordConst; omega
  have hc_dij : 13 * nonnegSSSPFit + 2 ≤ c := by unfold c ssspWordConst; omega
  have hc_sp : Nat.log 2 (S + 1) + 3 * E + 3 * sccWordConst + 35 ≤ c := by
    unfold c ssspWordConst; omega
  -- 1. Basic word-width bounds
  have hw1 : 1 < 2 ^ w := by have := hpow_mono 1 hc1; simp at this; omega
  have hwt : ∀ e ∈ G.edges, encInt e.2.2 < 2 ^ w := by
    intro e he
    have habs : e.2.2.natAbs ≤ B := le_trans (Graph.natAbs_le_maxWeight he) hWB
    have henc : encInt e.2.2 ≤ 2 * B + 1 := by
      unfold encInt; split_ifs <;> omega
    exact lt_of_le_of_lt (lin_le_pow2 hB5 (by omega)) (hpow_mono 2 (by omega))
  -- 2. ScalingSSSPFits G' w
  have hsFits : ScalingSSSPFits G' w := by
    have hsq1 : (G'.n + 1) ^ 2 ≤ 4 * B ^ 2 := by
      calc (G'.n + 1) ^ 2 ≤ (2 * B) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ = 4 * B ^ 2 := by ring
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · have h4nW : 4 * G'.n * G'.maxWeight ≤ 4 * B ^ 2 := by
        calc 4 * G'.n * G'.maxWeight ≤ 4 * B * B :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 4 (by omega)) (by omega)
          _ = 4 * B ^ 2 := by ring
      have h24 : 24 * (G'.n + 1) ^ 2 * G'.maxWeight ≤ 96 * B ^ 3 := by
        calc 24 * (G'.n + 1) ^ 2 * G'.maxWeight
            ≤ 24 * (4 * B ^ 2) * B := Nat.mul_le_mul (Nat.mul_le_mul_left 24 hsq1) (by omega)
          _ = 96 * B ^ 3 := by ring
      have hB2_le_B3 : B ^ 2 ≤ B ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
      have hB3_1 : 1 ≤ B ^ 3 := Nat.one_le_pow 3 B (by omega)
      have htot : 2 * ((G'.n + 1) ^ 2 + 4 * G'.n * G'.maxWeight +
          24 * (G'.n + 1) ^ 2 * G'.maxWeight + 6) ≤ B ^ 8 := by
        have hsum : (G'.n + 1) ^ 2 + 4 * G'.n * G'.maxWeight +
            24 * (G'.n + 1) ^ 2 * G'.maxWeight + 6 ≤ 110 * B ^ 3 := by
          calc (G'.n + 1) ^ 2 + 4 * G'.n * G'.maxWeight +
                24 * (G'.n + 1) ^ 2 * G'.maxWeight + 6
              ≤ 4 * B ^ 3 + 4 * B ^ 3 + 96 * B ^ 3 + 6 * B ^ 3 := by
                have h1 : (G'.n + 1) ^ 2 ≤ 4 * B ^ 3 := le_trans hsq1 (Nat.mul_le_mul_left 4 hB2_le_B3)
                have h2 : 4 * G'.n * G'.maxWeight ≤ 4 * B ^ 3 :=
                  le_trans h4nW (Nat.mul_le_mul_left 4 hB2_le_B3)
                omega
            _ = 110 * B ^ 3 := by ring
        calc 2 * ((G'.n + 1) ^ 2 + 4 * G'.n * G'.maxWeight +
              24 * (G'.n + 1) ^ 2 * G'.maxWeight + 6)
            ≤ 2 * (110 * B ^ 3) := Nat.mul_le_mul_left 2 hsum
          _ = 220 * B ^ 3 := by ring
          _ ≤ B ^ 5 * B ^ 3 := Nat.mul_le_mul_right _ (le_trans (by norm_num) hB5_3125)
          _ = B ^ 8 := by ring
      exact lt_of_le_of_lt htot (hpow_mono 8 (by omega))
    · have h1 : G'.n + 3 ≤ B ^ 2 := lin_le_pow2 hB5 (by omega)
      have h2 : (G'.n + 3) ^ (2 * restrictedSSSPFit) ≤ B ^ (4 * restrictedSSSPFit) := by
        calc (G'.n + 3) ^ (2 * restrictedSSSPFit)
            ≤ (B ^ 2) ^ (2 * restrictedSSSPFit) := Nat.pow_le_pow_left h1 _
          _ = B ^ (4 * restrictedSSSPFit) := by
              rw [← pow_mul, show 2 * (2 * restrictedSSSPFit) = 4 * restrictedSSSPFit by ring]
      exact lt_of_le_of_lt h2 (hpow_mono _ (by omega))
    · exact lt_of_le_of_lt (lin_le_pow2 hB5 (by omega)) (hpow_mono 2 (by omega))
    · have h1 : G'.n + 2 ≤ B ^ 2 := lin_le_pow2 hB5 (by omega)
      have h2 : 16 * (G'.n + 1) ^ 2 * (G'.maxWeight + 1) + 2 ≤ B ^ 7 := by
        have hmw : G'.maxWeight + 1 ≤ 2 * B := by omega
        have hm1 : 16 * (G'.n + 1) ^ 2 * (G'.maxWeight + 1) ≤ 128 * B ^ 3 := by
          calc 16 * (G'.n + 1) ^ 2 * (G'.maxWeight + 1)
              ≤ 16 * (4 * B ^ 2) * (2 * B) := Nat.mul_le_mul (Nat.mul_le_mul_left 16 hsq1) hmw
            _ = 128 * B ^ 3 := by ring
        have hB3 : 1 ≤ B ^ 3 := Nat.one_le_pow _ _ (by omega)
        calc 16 * (G'.n + 1) ^ 2 * (G'.maxWeight + 1) + 2
            ≤ 128 * B ^ 3 + 2 * B ^ 3 := Nat.add_le_add hm1 (by omega)
          _ = 130 * B ^ 3 := by ring
          _ ≤ B ^ 4 * B ^ 3 := Nat.mul_le_mul_right _ (le_trans (by norm_num) hB4_625)
          _ = B ^ 7 := by ring
      have h3 : (G'.n + 2) ^ nonnegSSSPFit *
          (16 * (G'.n + 1) ^ 2 * (G'.maxWeight + 1) + 2) ^ nonnegSSSPFit ≤
          B ^ (9 * nonnegSSSPFit) := by
        calc (G'.n + 2) ^ nonnegSSSPFit *
              (16 * (G'.n + 1) ^ 2 * (G'.maxWeight + 1) + 2) ^ nonnegSSSPFit
            ≤ (B ^ 2) ^ nonnegSSSPFit * (B ^ 7) ^ nonnegSSSPFit :=
              Nat.mul_le_mul (Nat.pow_le_pow_left h1 _) (Nat.pow_le_pow_left h2 _)
          _ = B ^ (9 * nonnegSSSPFit) := by
              rw [← pow_mul, ← pow_mul, ← pow_add,
                show 2 * nonnegSSSPFit + 7 * nonnegSSSPFit = 9 * nonnegSSSPFit by ring]
      exact lt_of_le_of_lt h3 (hpow_mono _ (by omega))
  -- 3. FindNegCycleFits G' w
  have hfFits : FindNegCycleFits G' w := by
    unfold FindNegCycleFits
    dsimp only
    set K := G'.n ^ 3 + 1
    set U := (12 * G'.n + 2) * K * G'.maxWeight
    have hK_le : K ≤ 2 * B ^ 3 := by
      have h3 : G'.n ^ 3 ≤ B ^ 3 := Nat.pow_le_pow_left (by omega) 3
      have hB3 : 1 ≤ B ^ 3 := Nat.one_le_pow _ _ (by omega)
      omega
    have hU_le : U ≤ 28 * B ^ 5 := by
      have h1 : 12 * G'.n + 2 ≤ 14 * B := by omega
      calc U = (12 * G'.n + 2) * K * G'.maxWeight := rfl
        _ ≤ (14 * B) * (2 * B ^ 3) * B :=
          Nat.mul_le_mul (Nat.mul_le_mul h1 hK_le) (by omega)
        _ = 28 * B ^ 5 := by ring
    have hsq2 : (G'.n + 2) ^ 2 ≤ 9 * B ^ 2 := by
      calc (G'.n + 2) ^ 2 ≤ (3 * B) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ = 9 * B ^ 2 := by ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hB5 : 1 ≤ B ^ 5 := Nat.one_le_pow _ _ (by omega)
      have hU48 : U + 48 ≤ 76 * B ^ 5 := by
        calc U + 48 ≤ 28 * B ^ 5 + 48 * B ^ 5 := Nat.add_le_add hU_le (by omega)
          _ = 76 * B ^ 5 := by ring
      have hm1 : 28 * (G'.n + 2) ^ 2 * (U + 48) ≤ 19152 * B ^ 7 := by
        calc 28 * (G'.n + 2) ^ 2 * (U + 48)
            ≤ 28 * (9 * B ^ 2) * (76 * B ^ 5) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 28 hsq2) hU48
          _ = 19152 * B ^ 7 := by ring
      have hB7 : 1 ≤ B ^ 7 := Nat.one_le_pow _ _ (by omega)
      have hsq7 : (G'.n + 2) ^ 2 ≤ 9 * B ^ 7 :=
        le_trans hsq2 (Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by omega) (by norm_num)))
      have htot : 2 * ((G'.n + 2) ^ 2 + 28 * (G'.n + 2) ^ 2 * (U + 48) + 6) ≤ B ^ 15 := by
        have hsum : (G'.n + 2) ^ 2 + 28 * (G'.n + 2) ^ 2 * (U + 48) + 6 ≤ 19167 * B ^ 7 := by
          calc (G'.n + 2) ^ 2 + 28 * (G'.n + 2) ^ 2 * (U + 48) + 6
              ≤ 9 * B ^ 7 + 19152 * B ^ 7 + 6 * B ^ 7 :=
                Nat.add_le_add (Nat.add_le_add hsq7 hm1) (by omega)
            _ = 19167 * B ^ 7 := by ring
        calc 2 * ((G'.n + 2) ^ 2 + 28 * (G'.n + 2) ^ 2 * (U + 48) + 6)
            ≤ 2 * (19167 * B ^ 7) := Nat.mul_le_mul_left 2 hsum
          _ = 38334 * B ^ 7 := by ring
          _ ≤ B ^ 8 * B ^ 7 := Nat.mul_le_mul_right _ (le_trans (by norm_num) hB8_390k)
          _ = B ^ 15 := by ring
      exact lt_of_le_of_lt htot (hpow_mono 15 (by omega))
    · have h1 : G'.n + 4 ≤ B ^ 2 := lin_le_pow2 hB5 (by omega)
      have h2 : (G'.n + 4) ^ (2 * restrictedSSSPFit) ≤ B ^ (4 * restrictedSSSPFit) := by
        calc (G'.n + 4) ^ (2 * restrictedSSSPFit)
            ≤ (B ^ 2) ^ (2 * restrictedSSSPFit) := Nat.pow_le_pow_left h1 _
          _ = B ^ (4 * restrictedSSSPFit) := by
              rw [← pow_mul, show 2 * (2 * restrictedSSSPFit) = 4 * restrictedSSSPFit by ring]
      exact lt_of_le_of_lt h2 (hpow_mono _ (by omega))
    · have h1 : G'.n + 3 ≤ B ^ 2 := lin_le_pow2 hB5 (by omega)
      have h2KW : 2 * K * G'.maxWeight + 1 ≤ 5 * B ^ 4 := by
        have hm : 2 * K * G'.maxWeight ≤ 4 * B ^ 4 := by
          calc 2 * K * G'.maxWeight ≤ 2 * (2 * B ^ 3) * B :=
                Nat.mul_le_mul (Nat.mul_le_mul_left 2 hK_le) (by omega)
            _ = 4 * B ^ 4 := by ring
        have hB4 : 1 ≤ B ^ 4 := Nat.one_le_pow _ _ (by omega)
        calc 2 * K * G'.maxWeight + 1 ≤ 4 * B ^ 4 + 1 * B ^ 4 := Nat.add_le_add hm (by omega)
          _ = 5 * B ^ 4 := by ring
      have hB6 : 1 ≤ B ^ 6 := Nat.one_le_pow _ _ (by omega)
      have hterm : 16 * (G'.n + 2) ^ 2 * (2 * K * G'.maxWeight + 1) + 2 ≤ B ^ 11 := by
        have hm : 16 * (G'.n + 2) ^ 2 * (2 * K * G'.maxWeight + 1) ≤ 720 * B ^ 6 := by
          calc 16 * (G'.n + 2) ^ 2 * (2 * K * G'.maxWeight + 1)
              ≤ 16 * (9 * B ^ 2) * (5 * B ^ 4) :=
                Nat.mul_le_mul (Nat.mul_le_mul_left 16 hsq2) h2KW
            _ = 720 * B ^ 6 := by ring
        calc 16 * (G'.n + 2) ^ 2 * (2 * K * G'.maxWeight + 1) + 2
            ≤ 720 * B ^ 6 + 2 * B ^ 6 := Nat.add_le_add hm (by omega)
          _ = 722 * B ^ 6 := by ring
          _ ≤ B ^ 5 * B ^ 6 := Nat.mul_le_mul_right _ (le_trans (by norm_num) hB5_3125)
          _ = B ^ 11 := by ring
      have h3 : (G'.n + 3) ^ nonnegSSSPFit *
          (16 * (G'.n + 2) ^ 2 * (2 * K * G'.maxWeight + 1) + 2) ^ nonnegSSSPFit ≤
          B ^ (13 * nonnegSSSPFit) := by
        calc (G'.n + 3) ^ nonnegSSSPFit *
              (16 * (G'.n + 2) ^ 2 * (2 * K * G'.maxWeight + 1) + 2) ^ nonnegSSSPFit
            ≤ (B ^ 2) ^ nonnegSSSPFit * (B ^ 11) ^ nonnegSSSPFit :=
              Nat.mul_le_mul (Nat.pow_le_pow_left h1 _) (Nat.pow_le_pow_left hterm _)
          _ = B ^ (13 * nonnegSSSPFit) := by
              rw [← pow_mul, ← pow_mul, ← pow_add,
                show 2 * nonnegSSSPFit + 11 * nonnegSSSPFit = 13 * nonnegSSSPFit by ring]
      exact lt_of_le_of_lt h3 (hpow_mono _ (by omega))
    · exact lt_of_le_of_lt (lin_le_pow2 hB5 (by omega)) (hpow_mono 2 (by omega))
  -- 4. Total heap space `ssspEntrySpace < 2 ^ w`
  have hsp : ssspEntrySpace S E G.n G'.n G.m (minNegWeight G') < 2 ^ w :=
    lt_of_le_of_lt (ssspEntrySpace_le_pow hB5 hnB hG'_n hmB hWneg) (hpow_mono _ (by omega))
  exact ⟨hw1, hwt, hsFits, hfFits, hsp⟩

/-! ## Running-time bound (`(ssspEntryCost + 2 : ℝ) ≤ ssspTime K G`) -/

private theorem one_le_logb_two {x : ℝ} (hx : 2 ≤ x) : 1 ≤ Real.logb 2 x := by
  have h1 : Real.logb 2 2 ≤ Real.logb 2 x :=
    Real.logb_le_logb_of_le (by norm_num) (by norm_num) hx
  rwa [Real.logb_self_eq_one (by norm_num)] at h1

private theorem nat_log_two_le_logb {a : ℕ} (ha : 1 ≤ a) :
    (Nat.log 2 a : ℝ) ≤ Real.logb 2 (a : ℝ) := by
  have hpow : (2 : ℝ) ^ (Nat.log 2 a) ≤ (a : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : a ≠ 0)
  have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hpow
  rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h1

private theorem nat_clog_two_le_log_add_one (a : ℕ) : Nat.clog 2 a ≤ Nat.log 2 a + 1 := by
  by_cases ha : a = 0
  · subst ha; simp
  · exact Nat.clog_le_iff_le_pow one_lt_two |>.mpr
      (Nat.le_of_lt (Nat.lt_pow_succ_log_self one_lt_two a))

private theorem lg_le_three_logb {k n : ℕ} (hk : k ≤ n + 2) :
    (lg k : ℝ) ≤ 3 * Real.logb 2 ((n : ℝ) + 2) := by
  unfold lg
  have hclog : Nat.clog 2 (k + 2) ≤ Nat.log 2 (2 * (n + 2)) + 1 := by
    have h1 := nat_clog_two_le_log_add_one (k + 2)
    have h2 := Nat.log_mono_right (b := 2) (show k + 2 ≤ 2 * (n + 2) by omega)
    omega
  have hlog : (Nat.log 2 (2 * (n + 2)) : ℝ) ≤ Real.logb 2 ((2 * (n + 2) : ℕ) : ℝ) :=
    nat_log_two_le_logb (by omega)
  have hcast : ((2 * (n + 2) : ℕ) : ℝ) = 2 * ((n : ℝ) + 2) := by push_cast; ring
  rw [hcast, Real.logb_mul (by norm_num) (by positivity),
    Real.logb_self_eq_one (by norm_num)] at hlog
  have h1le : 1 ≤ Real.logb 2 ((n : ℝ) + 2) := one_le_logb_two (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hclog_r : (Nat.clog 2 (k + 2) : ℝ) ≤ (Nat.log 2 (2 * (n + 2)) : ℝ) + 1 := by
    exact_mod_cast hclog
  linarith

private theorem nat_log_arg_le_nine_logb {n W a : ℕ} (hn : 1 ≤ n)
    (ha : a ≤ 16 * n ^ 4 * W) :
    ((Nat.log 2 a + 1 : ℕ) : ℝ) ≤ 9 * Real.logb 2 ((n : ℝ) * (W : ℝ) + 2) := by
  have h1le : 1 ≤ Real.logb 2 ((n : ℝ) * (W : ℝ) + 2) :=
    one_le_logb_two (by nlinarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) W])
  by_cases hW0 : W = 0
  · subst hW0
    have ha0 : a = 0 := by omega
    subst ha0
    simp only [Nat.log_zero_right, zero_add, Nat.cast_one]
    linarith
  · have hW1 : 1 ≤ W := by omega
    set X := n * W + 2
    have hX2 : 2 ≤ X := by omega
    have hnX : n ≤ X := by
      have : n ≤ n * W := Nat.le_mul_of_pos_right n hW1
      omega
    have hWX : W ≤ X := by
      have : W ≤ n * W := Nat.le_mul_of_pos_left W hn
      omega
    have ha_le : a ≤ X ^ 8 := by
      have h16 : 16 ≤ X ^ 4 := by
        have : 2 ^ 4 ≤ X ^ 4 := Nat.pow_le_pow_left hX2 4
        omega
      have hprod : n ^ 4 * W ≤ X ^ 4 * X :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hnX 4) hWX
      have hX4 : n ^ 4 * W ≤ X ^ 4 * (n * W + 2) := hprod
      have hpow : 16 * (n ^ 4 * W) ≤ X ^ 4 * X ^ 4 := by
        have h5 : n ^ 4 * W ≤ X ^ 4 := by
          have hnW : n * W ≤ X := by omega
          have h1 : n ^ 3 ≤ X ^ 3 := Nat.pow_le_pow_left hnX 3
          calc n ^ 4 * W = n ^ 3 * (n * W) := by ring
            _ ≤ X ^ 3 * X := Nat.mul_le_mul h1 hnW
            _ = X ^ 4 := by ring
        exact Nat.mul_le_mul h16 h5
      calc a ≤ 16 * n ^ 4 * W := ha
        _ = 16 * (n ^ 4 * W) := by ring
        _ ≤ X ^ 4 * X ^ 4 := hpow
        _ = X ^ 8 := by ring
    have hlog_le : Nat.log 2 a ≤ Nat.log 2 (X ^ 8) := Nat.log_mono_right ha_le
    have hlogX : (Nat.log 2 (X ^ 8) : ℝ) ≤ Real.logb 2 ((X ^ 8 : ℕ) : ℝ) :=
      nat_log_two_le_logb (Nat.one_le_pow 8 X (by omega))
    have hcast : ((X ^ 8 : ℕ) : ℝ) = ((n : ℝ) * (W : ℝ) + 2) ^ 8 := by
      dsimp [X]; push_cast; ring
    rw [hcast, Real.logb_pow] at hlogX
    have hlog_r : (Nat.log 2 a : ℝ) ≤ (Nat.log 2 (X ^ 8) : ℝ) := by exact_mod_cast hlog_le
    push_cast at hlogX ⊢
    linarith

private theorem nat_size_le_log_add_one (a : ℕ) : Nat.size a ≤ Nat.log 2 a + 1 := by
  by_cases ha : a = 0
  · subst ha; simp
  · rw [Nat.size_le]
    exact Nat.lt_pow_succ_log_self one_lt_two a

private theorem csStepCost_le_nat (C_rs n m : ℕ) :
    csStepCost C_rs n m ≤
      (C_rs + 1500) * ((2 * n + m + 2) * lg (n + 1) ^ 8) := by
  unfold csStepCost rsCallCostBound
  have hlg1 : 1 ≤ lg (n + 1) ^ 8 := Nat.one_le_pow 8 _ (by
    unfold lg
    exact Nat.clog_pos one_lt_two (by omega))
  have hmul : 2 * n + m + 2 ≤ (2 * n + m + 2) * lg (n + 1) ^ 8 :=
    Nat.le_mul_of_pos_right _ hlg1
  have hlin : 600 * m + 1450 * n + 2000 ≤ 1500 * (2 * n + m + 2) := by omega
  calc C_rs * ((2 * n + m + 2) * lg (n + 1) ^ 8) + 600 * m + 1450 * n + 2000
      ≤ C_rs * ((2 * n + m + 2) * lg (n + 1) ^ 8) + 1500 * (2 * n + m + 2) := by omega
    _ ≤ C_rs * ((2 * n + m + 2) * lg (n + 1) ^ 8) +
          1500 * ((2 * n + m + 2) * lg (n + 1) ^ 8) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left 1500 hmul) _
    _ = (C_rs + 1500) * ((2 * n + m + 2) * lg (n + 1) ^ 8) := by ring

/-- Explicit time constant `K` (depending only on `C_rs, C_dij`) for `ssspTime K G`. -/
noncomputable def ssspTimeConst (C_rs C_dij : ℕ) : ℝ :=
  (ssspEntryCost C_rs C_dij 1 1 0 0 + 3000 : ℕ) +
    ((C_rs + C_dij + computeSCCConst + 2000 : ℕ) : ℝ) * 300000000

/-- The total running time of `ssspEntry` plus the `2` entry-call steps is at most
`ssspTime (ssspTimeConst C_rs C_dij) G` for every valid graph `G` and `s < G.n`. -/
theorem ssspEntryCost_le_ssspTime {G : Graph} (hG : G.IsValid) {s : ℕ} (hs : s < G.n)
    (C_rs C_dij : ℕ) :
    ((ssspEntryCost C_rs C_dij G.n (compactGraph G s).n G.m
        (minNegWeight (compactGraph G s)) + 2 : ℕ) : ℝ) ≤
      ssspTime (ssspTimeConst C_rs C_dij) G := by
  set G' := compactGraph G s
  set K := ssspTimeConst C_rs C_dij
  have hn1 : 1 ≤ G.n := by omega
  have hG'_n_le : G'.n ≤ G.n := activeVerts_length_le_n G s
  have hG'_n_pos : 1 ≤ G'.n := activeVerts_length_pos hs
  have hG'_n_m : G'.n ≤ 2 * G.m + 1 := activeVerts_length_le_two_m_add_one hG s
  have hG'_W : G'.maxWeight = G.maxWeight := compactGraph_maxWeight hG s
  have hWneg : minNegWeight G' ≤ G.maxWeight := by
    have := minNegWeight_le_maxWeight G'; omega
  have hlogn_ge1 : 1 ≤ Real.logb 2 ((G.n : ℝ) + 2) :=
    one_le_logb_two (by linarith [Nat.cast_nonneg (α := ℝ) G.n])
  have hlogW_ge1 : 1 ≤ Real.logb 2 ((G.n : ℝ) * (G.maxWeight : ℝ) + 2) :=
    one_le_logb_two (by nlinarith [Nat.cast_nonneg (α := ℝ) G.n, Nat.cast_nonneg (α := ℝ) G.maxWeight])
  have hK_nn : 0 ≤ K := by unfold K ssspTimeConst; positivity
  by_cases hm0 : G.m = 0
  · -- Case `G.m = 0`: `G'.n = 1`, `minNegWeight G' = 0`, so solve cost is constant!
    have hn'1 : G'.n = 1 := by omega
    have hW0 : minNegWeight G' = 0 := by
      have hm' : G'.m = 0 := by rw [compactGraph_m hG s, hm0]
      have hed : G'.edges = [] := List.eq_nil_of_length_eq_zero hm'
      unfold minNegWeight; rw [hed]; simp
    have hcost_le :
        ssspEntryCost C_rs C_dij G.n G'.n G.m (minNegWeight G') + 2 ≤
          (ssspEntryCost C_rs C_dij 1 1 0 0 + 3000) * G.n := by
      rw [hm0, hn'1, hW0]
      unfold ssspEntryCost ssspSolveCompactCost buildGraphSpace
      simp only [↓reduceIte, Nat.mul_zero, Nat.add_zero]
      have hsc_le : scalingSSSPCost C_rs C_dij 1 0 0 ≤
          scalingSSSPCost C_rs C_dij 1 0 0 * G.n :=
        Nat.le_mul_of_pos_right _ hn1
      have hlin_le : 2 * G.n + 2 + 350 * G.n + 800 + 160 * G.n + 200 + 2 ≤ 3000 * G.n := by omega
      calc 2 * G.n + 2 + 350 * G.n + 800 + (scalingSSSPCost C_rs C_dij 1 0 0 + 160 * G.n + 200) + 2
          = scalingSSSPCost C_rs C_dij 1 0 0 + (2 * G.n + 2 + 350 * G.n + 800 + 160 * G.n + 200 + 2) := by
            ring
        _ ≤ scalingSSSPCost C_rs C_dij 1 0 0 * G.n + 3000 * G.n := Nat.add_le_add hsc_le hlin_le
        _ ≤ (2 * 1 + 2 + 350 * 1 + 800 + (scalingSSSPCost C_rs C_dij 1 0 0 + 160 * 1 + 200) + 3000) * G.n := by
            have : scalingSSSPCost C_rs C_dij 1 0 0 + 3000 ≤
                2 * 1 + 2 + 350 * 1 + 800 + (scalingSSSPCost C_rs C_dij 1 0 0 + 160 * 1 + 200) + 3000 := by
              omega
            calc scalingSSSPCost C_rs C_dij 1 0 0 * G.n + 3000 * G.n
                = (scalingSSSPCost C_rs C_dij 1 0 0 + 3000) * G.n := by ring
              _ ≤ _ := Nat.mul_le_mul_right G.n this
    have hcost_r :
        ((ssspEntryCost C_rs C_dij G.n G'.n G.m (minNegWeight G') + 2 : ℕ) : ℝ) ≤
          ((ssspEntryCost C_rs C_dij 1 1 0 0 + 3000 : ℕ) : ℝ) * (G.n : ℝ) := by
      exact_mod_cast hcost_le
    unfold ssspTime
    have hK_ge : ((ssspEntryCost C_rs C_dij 1 1 0 0 + 3000 : ℕ) : ℝ) ≤ K := by
      unfold K ssspTimeConst; linarith [show (0 : ℝ) ≤
        ((C_rs + C_dij + computeSCCConst + 2000 : ℕ) : ℝ) * 300000000 by positivity]
    have hKn : ((ssspEntryCost C_rs C_dij 1 1 0 0 + 3000 : ℕ) : ℝ) * (G.n : ℝ) ≤ K * (G.n : ℝ) :=
      mul_le_mul_of_nonneg_right hK_ge (Nat.cast_nonneg _)
    have h2nd_nn : 0 ≤ K * G.m * Real.logb 2 (G.n + 2) ^ 8 *
        Real.logb 2 (G.n * G.maxWeight + 2) := by positivity
    linarith
  · -- Case `1 ≤ G.m`: `G'.n ≤ 3 * G.m`, `G'.n ≤ G.n`, every term bounded by `ssspTime K G`!
    have hm1 : 1 ≤ G.m := by omega
    have hn'_3m : G'.n ≤ 3 * G.m := by omega
    set Ln := Real.logb 2 ((G.n : ℝ) + 2)
    set Lw := Real.logb 2 ((G.n : ℝ) * (G.maxWeight : ℝ) + 2)
    set A : ℕ := C_rs + C_dij + computeSCCConst + 2000
    set P : ℝ := (G.m : ℝ) * Ln ^ 8 * Lw
    have hLn_pos : 1 ≤ Ln := hlogn_ge1
    have hLw_pos : 1 ≤ Lw := hlogW_ge1
    have hLn8_ge1 : 1 ≤ Ln ^ 8 := one_le_pow₀ hLn_pos
    have hm_r1 : (1 : ℝ) ≤ (G.m : ℝ) := by exact_mod_cast hm1
    have hA_r1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast (show 1 ≤ A by dsimp [A]; omega)
    have hP_ge_m : (G.m : ℝ) ≤ P := by
      have h1 : 1 ≤ Ln ^ 8 * Lw := by
        calc (1 : ℝ) = 1 * 1 := by ring
          _ ≤ Ln ^ 8 * Lw := mul_le_mul hLn8_ge1 hLw_pos (by norm_num) (by positivity)
      calc (G.m : ℝ) = (G.m : ℝ) * 1 := by ring
        _ ≤ (G.m : ℝ) * (Ln ^ 8 * Lw) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = P := by dsimp [P]; ring
    have h1_le_P : 1 ≤ P := le_trans hm_r1 hP_ge_m
    have hLw_le_P : Lw ≤ P := by
      have h1 : 1 ≤ (G.m : ℝ) * Ln ^ 8 := by
        calc (1 : ℝ) = 1 * 1 := by ring
          _ ≤ (G.m : ℝ) * Ln ^ 8 := mul_le_mul hm_r1 hLn8_ge1 (by norm_num) (by positivity)
      calc Lw = 1 * Lw := by ring
        _ ≤ ((G.m : ℝ) * Ln ^ 8) * Lw := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = P := rfl
    have hP_le_AP : P ≤ (A : ℝ) * P := by
      calc P = 1 * P := by ring
        _ ≤ (A : ℝ) * P := mul_le_mul_of_nonneg_right hA_r1 (by positivity)
    -- Helper: bound `scalingPotCost` given `((Nat.log 2 (4 * n₁ * W₁) + 1 : ℕ) : ℝ) ≤ 9 * Lw`
    have hpot_bnd_gen : ∀ n₁ m₁ W₁, n₁ ≤ G.n + 1 → n₁ ≤ 4 * G.m → m₁ ≤ 4 * G.m →
        ((Nat.log 2 (4 * n₁ * W₁) + 1 : ℕ) : ℝ) ≤ 9 * Lw →
        (scalingPotCost C_rs n₁ m₁ W₁ : ℝ) ≤ 3000000 * (A : ℝ) * P := by
      intro n₁ m₁ W₁ hn₁_n hn₁_m hm₁_m hlog_bnd
      have hlg : (lg (n₁ + 1) : ℝ) ≤ 3 * Ln := lg_le_three_logb (by omega)
      have hlg8 : (lg (n₁ + 1) : ℝ) ^ 8 ≤ 6561 * Ln ^ 8 := by
        have h1 : (lg (n₁ + 1) : ℝ) ^ 8 ≤ (3 * Ln) ^ 8 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hlg 8
        linarith [show (3 * Ln) ^ 8 = 6561 * Ln ^ 8 by ring]
      have hiter_nat : scalingIterCost C_rs n₁ m₁ ≤
          (C_rs + 1700) * ((2 * n₁ + m₁ + 2) * lg (n₁ + 1) ^ 8) := by
        unfold scalingIterCost
        have hcs := csStepCost_le_nat C_rs n₁ m₁
        have hlg1 : 1 ≤ lg (n₁ + 1) ^ 8 := Nat.one_le_pow 8 _ (by
          unfold lg; exact Nat.clog_pos one_lt_two (by omega))
        have hmul : 2 * n₁ + m₁ + 2 ≤ (2 * n₁ + m₁ + 2) * lg (n₁ + 1) ^ 8 :=
          Nat.le_mul_of_pos_right _ hlg1
        have hlin : 150 * m₁ + 180 * n₁ + 200 ≤ 200 * (2 * n₁ + m₁ + 2) := by omega
        calc csStepCost C_rs n₁ m₁ + 150 * m₁ + 180 * n₁ + 200
            ≤ (C_rs + 1500) * ((2 * n₁ + m₁ + 2) * lg (n₁ + 1) ^ 8) +
                200 * ((2 * n₁ + m₁ + 2) * lg (n₁ + 1) ^ 8) := by
              have := Nat.mul_le_mul_left 200 hmul; omega
          _ = (C_rs + 1700) * ((2 * n₁ + m₁ + 2) * lg (n₁ + 1) ^ 8) := by ring
      have h2nm : (2 * n₁ + m₁ + 2 : ℕ) ≤ 14 * G.m := by omega
      have hiter_r : (scalingIterCost C_rs n₁ m₁ : ℝ) ≤
          (A : ℝ) * (14 * (G.m : ℝ)) * (6561 * Ln ^ 8) := by
        have h1 : (scalingIterCost C_rs n₁ m₁ : ℝ) ≤
            ((C_rs + 1700 : ℕ) : ℝ) * (((2 * n₁ + m₁ + 2 : ℕ) : ℝ) * (lg (n₁ + 1) : ℝ) ^ 8) := by
          exact_mod_cast hiter_nat
        have hA_ge : ((C_rs + 1700 : ℕ) : ℝ) ≤ (A : ℝ) := by
          exact_mod_cast (show C_rs + 1700 ≤ A by dsimp [A]; omega)
        have h2nm_r : ((2 * n₁ + m₁ + 2 : ℕ) : ℝ) ≤ 14 * (G.m : ℝ) := by exact_mod_cast h2nm
        have hprod1 : ((2 * n₁ + m₁ + 2 : ℕ) : ℝ) * (lg (n₁ + 1) : ℝ) ^ 8 ≤
            (14 * (G.m : ℝ)) * (6561 * Ln ^ 8) :=
          mul_le_mul h2nm_r hlg8 (by positivity) (by positivity)
        calc (scalingIterCost C_rs n₁ m₁ : ℝ)
            ≤ ((C_rs + 1700 : ℕ) : ℝ) *
                (((2 * n₁ + m₁ + 2 : ℕ) : ℝ) * (lg (n₁ + 1) : ℝ) ^ 8) := h1
          _ ≤ (A : ℝ) * ((14 * (G.m : ℝ)) * (6561 * Ln ^ 8)) :=
              mul_le_mul hA_ge hprod1 (by positivity) (by positivity)
          _ = (A : ℝ) * (14 * (G.m : ℝ)) * (6561 * Ln ^ 8) := by ring
      have hcnt_r : (scalingIterCount (4 * n₁ * W₁) : ℝ) ≤ 18 * Lw := by
        have h1 : (scalingIterCount (4 * n₁ * W₁) : ℝ) =
            2 * ((Nat.log 2 (4 * n₁ * W₁) + 1 : ℕ) : ℝ) := by
          unfold scalingIterCount; push_cast; ring
        rw [h1]; linarith
      have hsz_r : (Nat.size (4 * n₁ * W₁) : ℝ) ≤ 9 * Lw := by
        have h1 : (Nat.size (4 * n₁ * W₁) : ℝ) ≤ ((Nat.log 2 (4 * n₁ * W₁) + 1 : ℕ) : ℝ) := by
          exact_mod_cast nat_size_le_log_add_one (4 * n₁ * W₁)
        exact le_trans h1 hlog_bnd
      have hloop_mul :
          (scalingIterCount (4 * n₁ * W₁) : ℝ) * (scalingIterCost C_rs n₁ m₁ : ℝ) ≤
            1653372 * (A : ℝ) * P := by
        calc (scalingIterCount (4 * n₁ * W₁) : ℝ) * (scalingIterCost C_rs n₁ m₁ : ℝ)
            ≤ (18 * Lw) * ((A : ℝ) * (14 * (G.m : ℝ)) * (6561 * Ln ^ 8)) :=
              mul_le_mul hcnt_r hiter_r (by positivity) (by positivity)
          _ = 1653372 * (A : ℝ) * P := by dsimp [P]; ring
      have hrest_nat : 60 * m₁ + 60 * n₁ + 180 + 130 * m₁ + 280 ≤ 1500 * G.m := by omega
      have hrest_r : ((60 * m₁ + 60 * n₁ + 180 + 130 * m₁ + 280 : ℕ) : ℝ) ≤ 1500 * (A : ℝ) * P := by
        have h1 : ((60 * m₁ + 60 * n₁ + 180 + 130 * m₁ + 280 : ℕ) : ℝ) ≤ 1500 * (G.m : ℝ) := by
          exact_mod_cast hrest_nat
        linarith
      have hsz_AP : 20 * (Nat.size (4 * n₁ * W₁) : ℝ) ≤ 180 * (A : ℝ) * P := by
        have : Lw ≤ (A : ℝ) * P := le_trans hLw_le_P hP_le_AP
        linarith
      unfold scalingPotCost scalingLoopCost
      have hcast :
          ((scalingIterCount (4 * n₁ * W₁) * scalingIterCost C_rs n₁ m₁ +
              60 * m₁ + 60 * n₁ + 180 + 130 * m₁ + 20 * (4 * n₁ * W₁).size + 280 : ℕ) : ℝ) =
          (scalingIterCount (4 * n₁ * W₁) : ℝ) * (scalingIterCost C_rs n₁ m₁ : ℝ) +
            ((60 * m₁ + 60 * n₁ + 180 + 130 * m₁ + 280 : ℕ) : ℝ) +
            20 * ((4 * n₁ * W₁).size : ℝ) := by
        push_cast; ring
      rw [hcast]
      linarith
    -- Helper: bound `scalingSSSPCost`
    have hsssp_bnd : ∀ n₁ m₁ W₁, n₁ ≤ G.n + 1 → n₁ ≤ 4 * G.m → m₁ ≤ 4 * G.m →
        4 * n₁ * W₁ ≤ 16 * G.n ^ 4 * G.maxWeight →
        (scalingSSSPCost C_rs C_dij n₁ m₁ W₁ : ℝ) ≤ 4000000 * (A : ℝ) * P := by
      intro n₁ m₁ W₁ hn₁_n hn₁_m hm₁_m harg
      have hp := hpot_bnd_gen n₁ m₁ W₁ hn₁_n hn₁_m hm₁_m (nat_log_arg_le_nine_logb hn1 harg)
      have hlg : (lg n₁ : ℝ) ≤ 3 * Ln := lg_le_three_logb (by omega)
      have hlg_le_Ln8 : (lg n₁ : ℝ) ≤ 3 * Ln ^ 8 := by
        have : Ln ≤ Ln ^ 8 := le_self_pow₀ hLn_pos (by norm_num)
        linarith
      have hnm1 : (n₁ + m₁ + 1 : ℕ) ≤ 9 * G.m := by omega
      have hdij_r : (C_dij : ℝ) * (((n₁ + m₁ + 1 : ℕ) : ℝ) * (lg n₁ : ℝ)) ≤ 27 * (A : ℝ) * P := by
        have hC : (C_dij : ℝ) ≤ (A : ℝ) := by exact_mod_cast (show C_dij ≤ A by dsimp [A]; omega)
        have hnm_r : ((n₁ + m₁ + 1 : ℕ) : ℝ) ≤ 9 * (G.m : ℝ) := by exact_mod_cast hnm1
        have h1 : ((n₁ + m₁ + 1 : ℕ) : ℝ) * (lg n₁ : ℝ) ≤ (9 * (G.m : ℝ)) * (3 * Ln ^ 8) :=
          mul_le_mul hnm_r hlg_le_Ln8 (by positivity) (by positivity)
        have h2 : (9 * (G.m : ℝ)) * (3 * Ln ^ 8) ≤ 27 * P := by
          calc (9 * (G.m : ℝ)) * (3 * Ln ^ 8) = 27 * ((G.m : ℝ) * Ln ^ 8) * 1 := by ring
            _ ≤ 27 * ((G.m : ℝ) * Ln ^ 8) * Lw :=
                mul_le_mul_of_nonneg_left hLw_pos (by positivity)
            _ = 27 * P := by dsimp [P]; ring
        calc (C_dij : ℝ) * (((n₁ + m₁ + 1 : ℕ) : ℝ) * (lg n₁ : ℝ))
            ≤ (A : ℝ) * (27 * P) := mul_le_mul hC (le_trans h1 h2) (by positivity) (by positivity)
          _ = 27 * (A : ℝ) * P := by ring
      have hlin : (360 * m₁ + 700 * n₁ + 700 : ℕ) ≤ 5100 * G.m := by omega
      have hlin_r : ((360 * m₁ + 700 * n₁ + 700 : ℕ) : ℝ) ≤
          5100 * (A : ℝ) * P := by
        have h1 : ((360 * m₁ + 700 * n₁ + 700 : ℕ) : ℝ) ≤ 5100 * (G.m : ℝ) := by
          exact_mod_cast hlin
        linarith
      unfold scalingSSSPCost
      have hcast :
          ((scalingPotCost C_rs n₁ m₁ W₁ + C_dij * ((n₁ + m₁ + 1) * lg n₁) +
              360 * m₁ + 700 * n₁ + 700 : ℕ) : ℝ) =
          (scalingPotCost C_rs n₁ m₁ W₁ : ℝ) +
            (C_dij : ℝ) * (((n₁ + m₁ + 1 : ℕ) : ℝ) * (lg n₁ : ℝ)) +
            ((360 * m₁ + 700 * n₁ + 700 : ℕ) : ℝ) := by
        push_cast; ring
      rw [hcast]
      linarith
    -- 1. First `scalingSSSPCost` call (on `G'`)
    have harg1 : 4 * G'.n * minNegWeight G' ≤ 16 * G.n ^ 4 * G.maxWeight := by
      have hn4 : G'.n ≤ G.n ^ 4 := le_trans hG'_n_le (Nat.le_self_pow (by norm_num) G.n)
      calc 4 * G'.n * minNegWeight G'
          ≤ 4 * G.n ^ 4 * G.maxWeight := Nat.mul_le_mul (Nat.mul_le_mul_left 4 hn4) hWneg
        _ ≤ 16 * G.n ^ 4 * G.maxWeight :=
            Nat.mul_le_mul_right G.maxWeight (Nat.mul_le_mul_right (G.n ^ 4) (by norm_num))
    have hcost_sssp1 :
        (scalingSSSPCost C_rs C_dij G'.n G.m (minNegWeight G') : ℝ) ≤ 4000000 * (A : ℝ) * P :=
      hsssp_bnd G'.n G.m (minNegWeight G') (by omega) (by omega) (by omega) harg1
    -- 2. Conditional `findNegCycleCost` on `G'` (only nonzero when `minNegWeight G' ≠ 0`)
    have hcost_fnc_cond :
        ((if minNegWeight G' = 0 then 0
          else findNegCycleCost C_rs C_dij G'.n G.m (minNegWeight G') : ℕ) : ℝ) ≤
          250000000 * (A : ℝ) * P := by
      by_cases hWn0 : minNegWeight G' = 0
      · simp only [hWn0, ↓reduceIte, Nat.cast_zero]
        positivity
      · simp only [hWn0, ↓reduceIte]
        have hW1 : 1 ≤ G.maxWeight := by omega
        have hLn_le_Lw : Ln ≤ Lw := by
          refine Real.logb_le_logb_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) G.n]) ?_
          have h1 : (G.n : ℝ) ≤ (G.n : ℝ) * (G.maxWeight : ℝ) := by
            have : (1 : ℝ) ≤ (G.maxWeight : ℝ) := by exact_mod_cast hW1
            calc (G.n : ℝ) = (G.n : ℝ) * 1 := by ring
              _ ≤ (G.n : ℝ) * (G.maxWeight : ℝ) := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)
          linarith
        set Ksc := G'.n ^ 3 + 1
        have harg2 : 4 * (G'.n + 1) * (Ksc * minNegWeight G') ≤ 16 * G.n ^ 4 * G.maxWeight := by
          have hn1_2n : G'.n + 1 ≤ 2 * G.n := by omega
          have hK_2n3 : Ksc ≤ 2 * G.n ^ 3 := by
            have h1 : G'.n ^ 3 ≤ G.n ^ 3 := Nat.pow_le_pow_left hG'_n_le 3
            have h2 : 1 ≤ G.n ^ 3 := Nat.one_le_pow 3 G.n hn1
            omega
          calc 4 * (G'.n + 1) * (Ksc * minNegWeight G')
              ≤ 4 * (2 * G.n) * ((2 * G.n ^ 3) * G.maxWeight) :=
                Nat.mul_le_mul (Nat.mul_le_mul_left 4 hn1_2n) (Nat.mul_le_mul hK_2n3 hWneg)
            _ = 16 * G.n ^ 4 * G.maxWeight := by ring
        have hcost_sssp2 :
            (scalingSSSPCost C_rs C_dij (G'.n + 1) (G.m + G'.n) (Ksc * minNegWeight G') : ℝ) ≤
              4000000 * (A : ℝ) * P :=
          hsssp_bnd (G'.n + 1) (G.m + G'.n) (Ksc * minNegWeight G') (by omega) (by omega)
            (by omega) harg2
        have hcost_th :
            (slowThresholdCost C_rs G'.n G.m (Ksc * minNegWeight G') : ℝ) ≤
              200000000 * (A : ℝ) * P := by
          have hlg : (lg (G'.n + 1) : ℝ) ≤ 3 * Ln := lg_le_three_logb (by omega)
          have hlg8 : (lg (G'.n + 1) : ℝ) ^ 8 ≤ 6561 * Ln ^ 8 := by
            have h1 : (lg (G'.n + 1) : ℝ) ^ 8 ≤ (3 * Ln) ^ 8 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hlg 8
            linarith [show (3 * Ln) ^ 8 = 6561 * Ln ^ 8 by ring]
          have hth_iter_nat : thresholdIterCost C_rs G'.n G.m ≤
              (C_rs + 1800) * ((2 * G'.n + G.m + 2) * lg (G'.n + 1) ^ 8) := by
            unfold thresholdIterCost thresholdStepCost
            have hcs := csStepCost_le_nat C_rs G'.n G.m
            have hlg1 : 1 ≤ lg (G'.n + 1) ^ 8 := Nat.one_le_pow 8 _ (by
              unfold lg; exact Nat.clog_pos one_lt_two (by omega))
            have hmul : 2 * G'.n + G.m + 2 ≤ (2 * G'.n + G.m + 2) * lg (G'.n + 1) ^ 8 :=
              Nat.le_mul_of_pos_right _ hlg1
            have hlin : 230 * G.m + 80 * G'.n + 160 + 120 ≤ 300 * (2 * G'.n + G.m + 2) := by omega
            calc csStepCost C_rs G'.n G.m + 230 * G.m + 80 * G'.n + 160 + 120
                ≤ (C_rs + 1500) * ((2 * G'.n + G.m + 2) * lg (G'.n + 1) ^ 8) +
                    300 * ((2 * G'.n + G.m + 2) * lg (G'.n + 1) ^ 8) := by
                  have := Nat.mul_le_mul_left 300 hmul; omega
              _ = (C_rs + 1800) * ((2 * G'.n + G.m + 2) * lg (G'.n + 1) ^ 8) := by ring
          have h2nm : 2 * G'.n + G.m + 2 ≤ 9 * G.m := by omega
          have hth_iter_r : (thresholdIterCost C_rs G'.n G.m : ℝ) ≤
              (A : ℝ) * (9 * (G.m : ℝ)) * (6561 * Ln ^ 8) := by
            have h1 : (thresholdIterCost C_rs G'.n G.m : ℝ) ≤
                ((C_rs + 1800 : ℕ) : ℝ) *
                  (((2 * G'.n + G.m + 2 : ℕ) : ℝ) * (lg (G'.n + 1) : ℝ) ^ 8) := by
              exact_mod_cast hth_iter_nat
            have hA_ge : ((C_rs + 1800 : ℕ) : ℝ) ≤ (A : ℝ) := by
              exact_mod_cast (show C_rs + 1800 ≤ A by dsimp [A]; omega)
            have h2nm_r : ((2 * G'.n + G.m + 2 : ℕ) : ℝ) ≤ 9 * (G.m : ℝ) := by exact_mod_cast h2nm
            have hprod1 : ((2 * G'.n + G.m + 2 : ℕ) : ℝ) * (lg (G'.n + 1) : ℝ) ^ 8 ≤
                (9 * (G.m : ℝ)) * (6561 * Ln ^ 8) :=
              mul_le_mul h2nm_r hlg8 (by positivity) (by positivity)
            calc (thresholdIterCost C_rs G'.n G.m : ℝ)
                ≤ ((C_rs + 1800 : ℕ) : ℝ) *
                    (((2 * G'.n + G.m + 2 : ℕ) : ℝ) * (lg (G'.n + 1) : ℝ) ^ 8) := h1
              _ ≤ (A : ℝ) * ((9 * (G.m : ℝ)) * (6561 * Ln ^ 8)) :=
                  mul_le_mul hA_ge hprod1 (by positivity) (by positivity)
              _ = (A : ℝ) * (9 * (G.m : ℝ)) * (6561 * Ln ^ 8) := by ring
          have hKW_arg : Ksc * minNegWeight G' ≤ 16 * G.n ^ 4 * G.maxWeight := by
            have : 1 ≤ 4 * (G'.n + 1) := by omega
            calc Ksc * minNegWeight G'
                ≤ 4 * (G'.n + 1) * (Ksc * minNegWeight G') := Nat.le_mul_of_pos_left _ this
              _ ≤ 16 * G.n ^ 4 * G.maxWeight := harg2
          have hlogKW : ((Nat.log 2 (Ksc * minNegWeight G') + 1 : ℕ) : ℝ) ≤ 9 * Lw :=
            nat_log_arg_le_nine_logb hn1 hKW_arg
          have hcnt_r : (thresholdIterCount (Ksc * minNegWeight G') : ℝ) ≤ 81 * Lw := by
            have h1 : (thresholdIterCount (Ksc * minNegWeight G') : ℝ) =
                9 * ((Nat.log 2 (Ksc * minNegWeight G') + 1 : ℕ) : ℝ) := by
              unfold thresholdIterCount; push_cast; ring
            rw [h1]; linarith
          have hsz_r : (Nat.size (Ksc * minNegWeight G') : ℝ) ≤ 9 * Lw :=
            le_trans (by exact_mod_cast nat_size_le_log_add_one _) hlogKW
          have hloop_mul :
              (thresholdIterCount (Ksc * minNegWeight G') : ℝ) *
                (thresholdIterCost C_rs G'.n G.m : ℝ) ≤ 4782969 * (A : ℝ) * P := by
            calc (thresholdIterCount (Ksc * minNegWeight G') : ℝ) *
                  (thresholdIterCost C_rs G'.n G.m : ℝ)
                ≤ (81 * Lw) * ((A : ℝ) * (9 * (G.m : ℝ)) * (6561 * Ln ^ 8)) :=
                  mul_le_mul hcnt_r hth_iter_r (by positivity) (by positivity)
              _ = 4782969 * (A : ℝ) * P := by dsimp [P]; ring
          -- Base threshold call (`Wneg = 48`): `48 * (scalingPotCost ... 48 + 100 * m + 180) + 80`
          have hbase_r : (baseThresholdCost C_rs G'.n G.m 48 : ℝ) ≤ 150000000 * (A : ℝ) * P := by
            have h192 : 4 * G'.n * 48 ≤ (G.n + 2) ^ 8 := by
              have h1 : 3 ≤ G.n + 2 := by omega
              have h3 : 2187 ≤ (G.n + 2) ^ 7 := by
                calc 2187 = 3 ^ 7 := by norm_num
                  _ ≤ (G.n + 2) ^ 7 := Nat.pow_le_pow_left h1 7
              have h4 : 192 * G'.n ≤ 2187 * (G.n + 2) := by omega
              calc 4 * G'.n * 48 = 192 * G'.n := by ring
                _ ≤ 2187 * (G.n + 2) := h4
                _ ≤ (G.n + 2) ^ 7 * (G.n + 2) := Nat.mul_le_mul_right _ h3
                _ = (G.n + 2) ^ 8 := by ring
            have hlog48 : ((Nat.log 2 (4 * G'.n * 48) + 1 : ℕ) : ℝ) ≤ 9 * Lw := by
              have h1 : Nat.log 2 (4 * G'.n * 48) ≤ Nat.log 2 ((G.n + 2) ^ 8) :=
                Nat.log_mono_right h192
              have h2 : (Nat.log 2 ((G.n + 2) ^ 8) : ℝ) ≤ Real.logb 2 (((G.n + 2) ^ 8 : ℕ) : ℝ) :=
                nat_log_two_le_logb (Nat.one_le_pow 8 _ (by omega))
              have hcast : (((G.n + 2) ^ 8 : ℕ) : ℝ) = ((G.n : ℝ) + 2) ^ 8 := by push_cast; ring
              rw [hcast, Real.logb_pow] at h2
              have h1r : (Nat.log 2 (4 * G'.n * 48) : ℝ) ≤ (Nat.log 2 ((G.n + 2) ^ 8) : ℝ) := by
                exact_mod_cast h1
              push_cast at h2 ⊢
              linarith
            have hpot48 := hpot_bnd_gen G'.n G.m 48 (by omega) (by omega) (by omega) hlog48
            have hbase_lin : ((48 * (100 * G.m + 180) + 80 : ℕ) : ℝ) ≤ 20000 * (A : ℝ) * P := by
              have h1 : 48 * (100 * G.m + 180) + 80 ≤ 20000 * G.m := by omega
              have h2 : ((48 * (100 * G.m + 180) + 80 : ℕ) : ℝ) ≤ 20000 * (G.m : ℝ) := by
                exact_mod_cast h1
              linarith
            unfold baseThresholdCost baseIterCost
            have hcast :
                ((48 * (scalingPotCost C_rs G'.n G.m 48 + 100 * G.m + 180) + 80 : ℕ) : ℝ) =
                48 * (scalingPotCost C_rs G'.n G.m 48 : ℝ) +
                  ((48 * (100 * G.m + 180) + 80 : ℕ) : ℝ) := by
              push_cast; ring
            rw [hcast]
            linarith
          have hth_lin : ((25 * G.m + 100 + 60 * G.m + 200 : ℕ) : ℝ) ≤ 500 * (A : ℝ) * P := by
            have h1 : 25 * G.m + 100 + 60 * G.m + 200 ≤ 500 * G.m := by omega
            have h2 : ((25 * G.m + 100 + 60 * G.m + 200 : ℕ) : ℝ) ≤ 500 * (G.m : ℝ) := by
              exact_mod_cast h1
            linarith
          have hsz_AP : 20 * ((Ksc * minNegWeight G').size : ℝ) ≤ 180 * (A : ℝ) * P := by
            have : Lw ≤ (A : ℝ) * P := le_trans hLw_le_P hP_le_AP
            linarith
          unfold slowThresholdCost thresholdLoopCost
          have hcast :
              ((thresholdIterCount (Ksc * minNegWeight G') * thresholdIterCost C_rs G'.n G.m +
                  baseThresholdCost C_rs G'.n G.m 48 + 25 * G.m + 100 + 60 * G.m +
                  20 * (Ksc * minNegWeight G').size + 200 : ℕ) : ℝ) =
              (thresholdIterCount (Ksc * minNegWeight G') : ℝ) *
                (thresholdIterCost C_rs G'.n G.m : ℝ) +
              (baseThresholdCost C_rs G'.n G.m 48 : ℝ) +
              ((25 * G.m + 100 + 60 * G.m + 200 : ℕ) : ℝ) +
              20 * ((Ksc * minNegWeight G').size : ℝ) := by
            push_cast; ring
          rw [hcast]
          linarith
        -- 2b. `findCycleCost` and linear terms of `findNegCycleCost`
        have hfc_r : (findCycleCost G'.n G.m : ℝ) ≤ 1000 * (A : ℝ) * P := by
          unfold findCycleCost
          set sccC := computeSCCConst
          have h1 : sccC * (G'.n + G.m + 1) + 55 * G.m + 160 * G'.n + 200 ≤
              (5 * sccC + 800) * G.m := by
            have : G'.n + G.m + 1 ≤ 5 * G.m := by omega
            have hcm : sccC * (G'.n + G.m + 1) ≤ sccC * (5 * G.m) :=
              Nat.mul_le_mul_left sccC this
            have hlin : 55 * G.m + 160 * G'.n + 200 ≤ 800 * G.m := by omega
            calc sccC * (G'.n + G.m + 1) + 55 * G.m + 160 * G'.n + 200
                = sccC * (G'.n + G.m + 1) + (55 * G.m + 160 * G'.n + 200) := by ring
              _ ≤ sccC * (5 * G.m) + 800 * G.m := Nat.add_le_add hcm hlin
              _ = (5 * sccC + 800) * G.m := by ring
          have h2 : ((sccC * (G'.n + G.m + 1) + 55 * G.m + 160 * G'.n + 200 : ℕ) : ℝ) ≤
              ((5 * sccC + 800 : ℕ) : ℝ) * (G.m : ℝ) := by exact_mod_cast h1
          have hA_ge : ((5 * sccC + 800 : ℕ) : ℝ) ≤ 5 * (A : ℝ) := by
            have : 5 * sccC + 800 ≤ 5 * A := by dsimp only [A]; omega
            exact_mod_cast this
          have h3 : ((5 * sccC + 800 : ℕ) : ℝ) * (G.m : ℝ) ≤ (5 * (A : ℝ)) * P :=
            mul_le_mul hA_ge hP_ge_m (by positivity) (by positivity)
          linarith
        have hlin_fnc :
            ((240 * G.m + 60 * G'.n + 260 + filterSpace G'.n G.m + 300 * G.m + 160 * G'.n +
              320 + 120 : ℕ) : ℝ) ≤ 2500 * (A : ℝ) * P := by
          have h1 : 240 * G.m + 60 * G'.n + 260 + filterSpace G'.n G.m + 300 * G.m + 160 * G'.n +
              320 + 120 ≤ 2500 * G.m := by
            unfold filterSpace; omega
          have h2 : ((240 * G.m + 60 * G'.n + 260 + filterSpace G'.n G.m + 300 * G.m + 160 * G'.n +
              320 + 120 : ℕ) : ℝ) ≤ 2500 * (G.m : ℝ) := by exact_mod_cast h1
          linarith
        unfold findNegCycleCost fncPhase1Cost fncPhase2Cost
        dsimp only [Ksc] at hcost_th hcost_sssp2
        have hcast :
            ((slowThresholdCost C_rs G'.n G.m ((G'.n ^ 3 + 1) * minNegWeight G') +
                240 * G.m + 60 * G'.n + 260 +
                (scalingSSSPCost C_rs C_dij (G'.n + 1) (G.m + G'.n)
                  ((G'.n ^ 3 + 1) * minNegWeight G') +
                  findCycleCost G'.n G.m + filterSpace G'.n G.m + 300 * G.m + 160 * G'.n + 320) +
                120 : ℕ) : ℝ) =
            (slowThresholdCost C_rs G'.n G.m ((G'.n ^ 3 + 1) * minNegWeight G') : ℝ) +
              (scalingSSSPCost C_rs C_dij (G'.n + 1) (G.m + G'.n)
                ((G'.n ^ 3 + 1) * minNegWeight G') : ℝ) +
              (findCycleCost G'.n G.m : ℝ) +
              ((240 * G.m + 60 * G'.n + 260 + filterSpace G'.n G.m + 300 * G.m + 160 * G'.n +
                320 + 120 : ℕ) : ℝ) := by
          push_cast; ring
        rw [hcast]
        linarith
    -- 3. Combine all terms of `ssspEntryCost + 2` against `ssspTime K G`
    have hpre_lin :
        ((buildGraphSpace G.n G.m + 550 * G.m + 350 * G.n + 800 + 160 * G.n + 200 + 2 : ℕ) : ℝ) ≤
          3000 * (G.n : ℝ) + 1000 * (A : ℝ) * P := by
      have h1 : buildGraphSpace G.n G.m + 550 * G.m + 350 * G.n + 800 + 160 * G.n + 200 + 2 ≤
          3000 * G.n + 1000 * G.m := by
        unfold buildGraphSpace; omega
      have h2 : ((buildGraphSpace G.n G.m + 550 * G.m + 350 * G.n + 800 + 160 * G.n + 200 + 2 : ℕ) : ℝ) ≤
          3000 * (G.n : ℝ) + 1000 * (G.m : ℝ) := by exact_mod_cast h1
      linarith
    have hK_ge_3000 : (3000 : ℝ) ≤ K := by
      unfold K ssspTimeConst
      have h1 : (3000 : ℝ) ≤ ((ssspEntryCost C_rs C_dij 1 1 0 0 + 3000 : ℕ) : ℝ) := by
        exact_mod_cast (show 3000 ≤ ssspEntryCost C_rs C_dij 1 1 0 0 + 3000 by omega)
      linarith [show (0 : ℝ) ≤ (A : ℝ) * 300000000 by positivity]
    have hK_ge_A : (A : ℝ) * 300000000 ≤ K := by
      unfold K ssspTimeConst
      dsimp [A]
      linarith [Nat.cast_nonneg (α := ℝ) (ssspEntryCost C_rs C_dij 1 1 0 0 + 3000)]
    have htot :
        ((ssspEntryCost C_rs C_dij G.n G'.n G.m (minNegWeight G') + 2 : ℕ) : ℝ) ≤
          3000 * (G.n : ℝ) + 254001000 * (A : ℝ) * P := by
      unfold ssspEntryCost ssspSolveCompactCost
      have hcast :
          ((buildGraphSpace G.n G.m + 550 * G.m + 350 * G.n + 800 +
              (scalingSSSPCost C_rs C_dij G'.n G.m (minNegWeight G') +
                (if minNegWeight G' = 0 then 0 else findNegCycleCost C_rs C_dij G'.n G.m (minNegWeight G')) +
                160 * G.n + 200) + 2 : ℕ) : ℝ) =
          ((buildGraphSpace G.n G.m + 550 * G.m + 350 * G.n + 800 + 160 * G.n + 200 + 2 : ℕ) : ℝ) +
            (scalingSSSPCost C_rs C_dij G'.n G.m (minNegWeight G') : ℝ) +
            ((if minNegWeight G' = 0 then 0 else findNegCycleCost C_rs C_dij G'.n G.m (minNegWeight G') : ℕ) : ℝ) := by
        push_cast; ring
      rw [hcast]
      linarith
    unfold ssspTime
    have hKP : 254001000 * (A : ℝ) * P ≤ K * P :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hKn : 3000 * (G.n : ℝ) ≤ K * (G.n : ℝ) :=
      mul_le_mul_of_nonneg_right hK_ge_3000 (Nat.cast_nonneg _)
    have hKP_eq : K * P = K * G.m * Real.logb 2 (G.n + 2) ^ 8 *
        Real.logb 2 (G.n * G.maxWeight + 2) := by
      dsimp [P, Ln, Lw]; ring
    linarith

/-! ## Top-level `MeetsO`, `RunsTo`, and `SSSPStatement` theorems -/

/-- `Meets` theorem at fixed word size `w` taking `MeetsO` for both callees (`restrictedSSSP`
and `nonnegSSSP`). -/
theorem ssspEntry_meets_of_meetsO {w : ℕ} {p : Program} {idx : String → ℕ}
    {rsName dijName : String}
    {space : ℕ → ℕ → ℕ} {S E : ℕ}
    (hw : 1 < 2 ^ w)
    (hpl : SSSPReductionPlaced p idx rsName dijName)
    (hsp : PolySpaceBounded space S E)
    (hRS : MeetsO w p (idx rsName) (restrictedSSSPSpec w space)
      (fun x _ => restrictedSSSPCost x.1))
    (hDij : MeetsO w p (idx dijName) (nonnegSSSPSpec w)
      (fun x _ => nonnegSSSPCost x.1)) :
    ∃ C_rs C_dij, Meets w p (idx "ssspEntry") (ssspInputSpec w S E C_rs C_dij) := by
  obtain ⟨C_rs, hRS_m⟩ := hRS
  obtain ⟨C_dij, hDij_m⟩ := hDij
  exact ⟨C_rs, C_dij, ssspEntry_meets_of_placed hw hpl hsp hRS_m hDij_m⟩

/-- Turn `Meets w p 0 (ssspInputSpec w S E C_rs C_dij)` into `RunsTo` on `s :: G.encode`
(analogous to `WordRAM.runsTo_of_meets_entry`, specialized to valid SSSP inputs). -/
theorem runsTo_of_meets_ssspInput {w S E C_rs C_dij : ℕ} {p : Program}
    (hp : Meets w p 0 (ssspInputSpec w S E C_rs C_dij))
    {G : Graph} (hG : G.IsValid) {s : ℕ} (hs : s < G.n)
    (hlen : (s :: G.encode).length < 2 ^ w)
    (hwords : ∀ x ∈ s :: G.encode, x < 2 ^ w)
    (hwt : ∀ e ∈ G.edges, encInt e.2.2 < 2 ^ w)
    (hsFits : ScalingSSSPFits (compactGraph G s) w)
    (hfFits : FindNegCycleFits (compactGraph G s) w)
    (hsp : ssspEntrySpace S E G.n (compactGraph G s).n G.m
      (minNegWeight (compactGraph G s)) < 2 ^ w)
    (ω : ℕ → Bool) :
    ∃ out cost,
      RunsTo w p (s :: G.encode) ω out cost ∧
      IsSSSPAnswer G s out ∧
      cost ≤ ssspEntryCost C_rs C_dij G.n (compactGraph G s).n G.m
        (minNegWeight (compactGraph G s)) + 2 := by
  set input := s :: G.encode
  set G' := compactGraph G s
  set T := ssspEntryCost C_rs C_dij G.n G'.n G.m (minNegWeight G')
  obtain ⟨body, hproc, ht⟩ := hp
  have hlist : ListAt (initMem input) 0 (input ++ List.replicate (2 ^ w - input.length) 0) :=
    listAt_append.mpr ⟨listAt_initMem input,
      (zeroFrom_initMem input).listAt_replicate (by omega)⟩
  obtain ⟨h, hl, hin, hok⟩ := Assn.exists_list_of_listAt (w := w) hlist (by simp; omega)
  rw [Assn.list_append, zero_add] at hl
  have hmem : ∀ a, initMem input a < 2 ^ w := by
    intro a
    simp only [initMem]
    rcases Nat.lt_or_ge a input.length with ha | ha
    · rw [List.getD_eq_getElem _ _ ha]; exact hwords _ (List.getElem_mem ha)
    · rw [List.getD_eq_default _ _ ha]; exact Nat.two_pow_pos w
  have hpre : (⌜argRegs [input.length] = argRegs [input.length]⌝ *
      (ssspInputSpec w S E C_rs C_dij).pre (G, s) [input.length]) h (T : ℤ) :=
    Assn.pure_mul_apply.mpr ⟨rfl, Assn.pure_credits_apply.mpr
      ⟨⟨rfl, hG, hs, hwt, hsFits, hfFits, hsp⟩, by rw [sub_self]; exact hl⟩⟩
  obtain ⟨o, st', k, h', hrun, ⟨c', hq⟩, hin', -, -, -, hk⟩ :=
    (ht (G, s) [input.length]).runs
      (fun _ _ => Assn.noDebt_iSup fun _ => (Assn.noDebt_pure _).mul (Assn.noDebt_list _ _))
      (st := startState [input.length] (initMem input) 0) hpre hin hok
      (wordsOk_startState (by simpa using hlen) hmem) ω
  obtain ⟨h₁, h₂, c₁, c₂, hd, rfl, -, hpost, -⟩ := hq
  obtain ⟨out, hout⟩ := (Assn.iSup_apply _ _ _).mp hpost
  obtain ⟨⟨hv, hgood⟩, hlo⟩ := Assn.pure_mul_apply.mp hout
  have hat : ListAt st'.mem 0 out := Assn.listAt_of_list hlo ((Heap.in_union hd).mp hin').1
  refine ⟨out, argsSize [.const input.length] + k + 1, ?_, hgood, ?_⟩
  · refine runsTo_iff_exists_runs.mpr ⟨.normal,
      { st' with regs := Function.update (fun _ => 0) 0 o.value },
      runs_call_iff.mpr ⟨[input.length], body, o, st', k, by simp [evalArgs, Expr.eval, hlen],
        hproc, hrun, rfl, rfl, rfl⟩, ?_⟩
    simp only [Function.update_self]
    refine List.ext_getElem (by simp [hv]) fun i hi _ => ?_
    simp only [List.getElem_map, List.getElem_range]
    simpa using hat i (by simp at hi; omega)
  · simp only [argsSize, Expr.size]
    omega

/-- **Main reduction theorem (Lemma 5.2 on the word RAM).**
For any program `p` and index map `idx` placing the reduction modules with `"ssspEntry"` at
procedure `0`, given uniform-constant correctness proofs for `rsName` (meeting
`restrictedSSSPSpec` with polynomial space bound `PolySpaceBounded space S E`) and `dijName`
(meeting `nonnegSSSPSpec`), `p` solves negative-weight SSSP on every valid graph `G` and
source `s < G.n` at word size `wordSize (ssspWordConst S E) (s :: G.encode)`, producing an
`IsSSSPAnswer G s` within `ssspTime (ssspTimeConst C_rs C_dij) G` steps. -/
theorem sssp_runsTo_of_callees {p : Program} {idx : String → ℕ}
    {rsName dijName : String}
    {space : ℕ → ℕ → ℕ} {S E C_rs C_dij : ℕ}
    (hpl : SSSPReductionPlaced p idx rsName dijName)
    (h0 : idx "ssspEntry" = 0)
    (hsp : PolySpaceBounded space S E)
    (hRS : ∀ w, 1 < 2 ^ w → Meets w p (idx rsName)
      ((restrictedSSSPSpec w space).withCost fun x _ => C_rs * restrictedSSSPCost x.1))
    (hDij : ∀ w, 1 < 2 ^ w → Meets w p (idx dijName)
      ((nonnegSSSPSpec w).withCost fun x _ => C_dij * nonnegSSSPCost x.1)) :
    ∀ G, G.IsValid → ∀ s < G.n, ∀ ω,
      ∃ out cost,
        RunsTo (wordSize (ssspWordConst S E) (s :: G.encode)) p (s :: G.encode) ω out cost ∧
        IsSSSPAnswer G s out ∧
        (cost : ℝ) ≤ ssspTime (ssspTimeConst C_rs C_dij) G := by
  intro G hG s hs ω
  set c := ssspWordConst S E
  set w := wordSize c (s :: G.encode)
  have hc1 : 1 ≤ c := one_le_ssspWordConst S E
  obtain ⟨hw1, hwt, hsFits, hfFits, hspace⟩ := wordSize_covers_ssspInput hG hs S E
  have hentry : Meets w p 0 (ssspInputSpec w S E C_rs C_dij) := by
    rw [← h0]
    exact ssspEntry_meets_of_placed hw1 hpl hsp (hRS w hw1) (hDij w hw1)
  have hlen : (s :: G.encode).length < 2 ^ w := length_lt_two_pow_wordSize hc1 (s :: G.encode)
  have hwords : ∀ x ∈ s :: G.encode, x < 2 ^ w := fun _ hx =>
    lt_two_pow_wordSize_of_mem hc1 hx
  obtain ⟨out, cost, hrun, hans, hcost⟩ :=
    runsTo_of_meets_ssspInput hentry hG hs hlen hwords hwt hsFits hfFits hspace ω
  refine ⟨out, cost, hrun, hans, ?_⟩
  have hcost_r : (cost : ℝ) ≤
      ((ssspEntryCost C_rs C_dij G.n (compactGraph G s).n G.m
        (minNegWeight (compactGraph G s)) + 2 : ℕ) : ℝ) := by
    exact_mod_cast hcost
  exact le_trans hcost_r (ssspEntryCost_le_ssspTime hG hs C_rs C_dij)

/-- **Theorem 1.1 assembly from external callee modules.**
Supplying deterministic modules `extra` (with procedure names disjoint from
`ssspReductionCoreMods rsName dijName` and `sccRunnerMod`) whose `rsName` and `dijName`
procedures uniformly meet `restrictedSSSPSpec` (with polynomial space bound
`∀ n m, space n m ≤ S * (n + m + 2) ^ E`) and `nonnegSSSPSpec` immediately yields
`SSSPStatement`. -/
theorem ssspStatement_of_callees {rsName dijName : String} (extra : List (Module String))
    (hnd : (linkNames (ssspReductionCoreMods rsName dijName ++ extra ++ [sccRunnerMod])).Nodup)
    (hdet : ∀ m ∈ extra, m.NoRand)
    {space : ℕ → ℕ → ℕ} {S E C_rs C_dij : ℕ}
    (hsp : PolySpaceBounded space S E)
    (hRS : ∀ w, 1 < 2 ^ w →
      let ms := ssspReductionCoreMods rsName dijName ++ extra ++ [sccRunnerMod]
      Meets w (link ms) (linkIndex ms rsName)
        ((restrictedSSSPSpec w space).withCost fun x _ => C_rs * restrictedSSSPCost x.1))
    (hDij : ∀ w, 1 < 2 ^ w →
      let ms := ssspReductionCoreMods rsName dijName ++ extra ++ [sccRunnerMod]
      Meets w (link ms) (linkIndex ms dijName)
        ((nonnegSSSPSpec w).withCost fun x _ => C_dij * nonnegSSSPCost x.1)) :
    SSSPStatement := by
  set ms := ssspReductionCoreMods rsName dijName ++ extra ++ [sccRunnerMod]
  obtain ⟨hpl, h0⟩ := ssspReductionPlaced_of_link extra hnd
  refine ⟨ssspWordConst S E, ssspTimeConst C_rs C_dij, link ms,
    ssspProgram_isDeterministic extra hdet, ?_⟩
  exact sssp_runsTo_of_callees hpl h0 hsp hRS hDij

/-- Every procedure name in `ssspReductionCoreMods rsName dijName` avoids `"sccRunner"` and the
`"__sccRunner_"` prefix reserved by `sccRunnerMod`. -/
theorem ssspReductionCoreMods_disj_sccRunner {rsName dijName : String} :
    ∀ s ∈ linkNames (ssspReductionCoreMods rsName dijName),
      s ≠ "sccRunner" ∧ s.toList.take 12 ≠ "__sccRunner_".toList := by
  rw [linkNames_ssspReductionCoreMods]
  decide

/-- Non-vacuity witness for the structural hypotheses (`PolySpaceBounded`, `SSSPReductionPlaced`,
`idx "ssspEntry" = 0`, and `IsDeterministic`): linking `ssspReductionCoreMods ++ [sccRunnerMod]`
satisfies all of them simultaneously. -/
theorem ssspReduction_hypotheses_inhabited :
    (∃ space S E, PolySpaceBounded space S E) ∧
    (∃ p idx, p.IsDeterministic ∧ SSSPReductionPlaced p idx ∧ idx "ssspEntry" = 0) := by
  refine ⟨⟨fun n m => (n + m + 2) ^ 2, 1, 2, fun n m => by simp⟩, ?_⟩
  have hnd : (linkNames (ssspReductionCoreMods ++ [] ++ [sccRunnerMod])).Nodup := by
    simpa using nodup_append_sccRunnerMod ssspReductionCoreMods_nodup
      ssspReductionCoreMods_disj_sccRunner
  obtain ⟨hpl, h0⟩ := ssspReductionPlaced_of_link [] hnd
  exact ⟨_, _, ssspProgram_isDeterministic [] (by simp), hpl, h0⟩

end NegSSSP.Reduction
