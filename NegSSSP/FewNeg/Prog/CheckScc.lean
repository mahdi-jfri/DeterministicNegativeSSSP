module

public import WordRAM.Sep.Tactic
public import WordRAM.Sep.CostSpec
public import WordRAM.Std.Adjacency
public import WordRAM.Syntax
public import NegSSSP.Wram.GraphLayout
public import NegSSSP.Wram.SCC
public import NegSSSP.FewNeg.Layered
public import NegSSSP.Spec.Programs
import NegSSSP.Graph.Dist
import NegSSSP.Graph.NegCycle

/-!
# Intra-SCC nonnegativity check and `IsDistShape` bounds

This file supports the total specifications of Lemmas 5.4 and 5.5 (`NegSSSP/Spec/Programs.lean`):

1. **`checkSccNonnegVertex` and `checkSccNonneg`**: given `wadj o b wt G` and a topological SCC
   numbering `comp` (`NegSSSP.Wram.IsTopoSCC G comp`), checks in `O(n + m + 1)` time whether
   every edge `(u, v, w)` inside an SCC (`comp[u] = comp[v]`) has nonnegative weight `0 ≤ w`.
2. **`IsDistShape` lemmas**:
   * `isDistShape_replicate_zero`: `n` zeros (`+∞`) always satisfy `IsDistShape G`.
   * `isDistShape_of_isDistList_no_negCycle`: distances of any graph without negative cycles
     satisfy `IsDistShape G`.
   * `layeredGraph_no_negCycle` and `distWord_layered_shape`: on any valid graph `G` with
     `k ≤ G.n`, every finite distance in `layeredGraph G k` has absolute value at most
     `(G.n + 1) ^ 2 * (G.maxWeight + 1)`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std
open NegSSSP.Wram NegSSSP.Spec

namespace NegSSSP.FewNeg

/-! ### Boolean characterization of intra-SCC nonnegativity -/

/-- `1` iff the first `r` outgoing edges of `u` have nonnegative weight whenever their head lies
in the same component as `u`, and `0` otherwise. -/
def sccVertexOkB (G : Graph) (comp : List ℕ) (u r : ℕ) : ℕ :=
  if ((outEdges G u).take r).all
      (fun vw => decide (comp.getD vw.1 0 ≠ comp.getD u 0 ∨ 0 ≤ vw.2))
  then 1 else 0

/-- `1` iff all outgoing edges of vertices `0, …, u - 1` have nonnegative weight whenever their
endpoints lie in the same component, and `0` otherwise. -/
def sccPrefixOkB (G : Graph) (comp : List ℕ) (u : ℕ) : ℕ :=
  if (List.range u).all (fun x => decide (sccVertexOkB G comp x (outEdges G x).length = 1))
  then 1 else 0

theorem sccVertexOkB_zero (G : Graph) (comp : List ℕ) (u : ℕ) :
    sccVertexOkB G comp u 0 = 1 := rfl

theorem sccVertexOkB_zero_or_one (G : Graph) (comp : List ℕ) (u r : ℕ) :
    sccVertexOkB G comp u r = 0 ∨ sccVertexOkB G comp u r = 1 := by
  unfold sccVertexOkB; split_ifs <;> simp

theorem sccVertexOkB_succ (G : Graph) (comp : List ℕ) {u r : ℕ} (hr : r < (outEdges G u).length) :
    let vw := (outEdges G u).getD r (0, 0)
    sccVertexOkB G comp u (r + 1) =
      if comp.getD vw.1 0 = comp.getD u 0 ∧ vw.2 < 0 then 0 else sccVertexOkB G comp u r := by
  intro vw
  unfold sccVertexOkB
  rw [List.take_add_one, List.getElem?_eq_getElem hr, Option.toList_some, List.all_append,
    List.all_cons, List.all_nil, Bool.and_true]
  have hvw : (outEdges G u)[r]'hr = vw := (List.getD_eq_getElem _ _ hr).symm
  rw [hvw]
  by_cases hc : comp.getD vw.1 0 = comp.getD u 0
  · by_cases hw : vw.2 < 0
    · have hnot : ¬ (comp.getD vw.1 0 ≠ comp.getD u 0 ∨ 0 ≤ vw.2) := by omega
      rw [decide_eq_false hnot]
      simp only [hc, hw, and_self, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    · have hok : comp.getD vw.1 0 ≠ comp.getD u 0 ∨ 0 ≤ vw.2 := Or.inr (by omega)
      rw [decide_eq_true hok]
      simp only [hw, and_false, Bool.and_true, ↓reduceIte]
  · have hok : comp.getD vw.1 0 ≠ comp.getD u 0 ∨ 0 ≤ vw.2 := Or.inl hc
    rw [decide_eq_true hok]
    simp only [hc, false_and, Bool.and_true, ↓reduceIte]

theorem sccPrefixOkB_zero (G : Graph) (comp : List ℕ) :
    sccPrefixOkB G comp 0 = 1 := rfl

theorem sccPrefixOkB_zero_or_one (G : Graph) (comp : List ℕ) (u : ℕ) :
    sccPrefixOkB G comp u = 0 ∨ sccPrefixOkB G comp u = 1 := by
  unfold sccPrefixOkB; split_ifs <;> simp

theorem sccPrefixOkB_succ (G : Graph) (comp : List ℕ) (u : ℕ) :
    sccPrefixOkB G comp (u + 1) =
      if sccVertexOkB G comp u (outEdges G u).length = 0 then 0 else sccPrefixOkB G comp u := by
  unfold sccPrefixOkB
  rw [List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true]
  rcases sccVertexOkB_zero_or_one G comp u (outEdges G u).length with h | h
  · simp only [h, Nat.zero_ne_one, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  · simp only [h, decide_true, Bool.and_true, Nat.one_ne_zero, ↓reduceIte]

theorem sccPrefixOkB_eq_one_iff {G : Graph} (hG : G.IsValid) {comp : List ℕ}
    (htopo : NegSSSP.Wram.IsTopoSCC G comp) :
    sccPrefixOkB G comp G.n = 1 ↔ ∀ e ∈ G.edges, e.2.1 ∈ G.scc e.1 → 0 ≤ e.2.2 := by
  unfold sccPrefixOkB
  simp only [ite_eq_left_iff, Nat.zero_ne_one, imp_false, Classical.not_not, List.all_eq_true,
    List.mem_range, decide_eq_true_eq]
  constructor
  · intro h e he hscc
    have hlt := hG.1 e he
    have hu := h e.1 hlt.1
    unfold sccVertexOkB at hu
    simp only [List.take_length, ite_eq_left_iff, Nat.zero_ne_one, imp_false, Classical.not_not,
      List.all_eq_true, decide_eq_true_eq] at hu
    have hmem : (e.2.1, e.2.2) ∈ outEdges G e.1 := mem_outEdges_iff.mpr he
    have hcomp : comp.getD e.1 0 = comp.getD e.2.1 0 := (htopo.2.2.1 e.1 hlt.1 e.2.1 hlt.2).mpr hscc
    rcases hu (e.2.1, e.2.2) hmem with hne | hnn
    · exact absurd hcomp.symm hne
    · exact hnn
  · intro hscc u hu
    unfold sccVertexOkB
    simp only [List.take_length, ite_eq_left_iff, Nat.zero_ne_one, imp_false, Classical.not_not,
      List.all_eq_true, decide_eq_true_eq]
    intro vw hmem
    have he : (u, vw.1, vw.2) ∈ G.edges := mem_outEdges_iff.mp hmem
    have hv : vw.1 < G.n := (hG.1 _ he).2
    by_cases hcomp : comp.getD vw.1 0 = comp.getD u 0
    · right
      exact hscc (u, vw.1, vw.2) he ((htopo.2.2.1 u hu vw.1 hv).mp hcomp.symm)
    · exact Or.inl hcomp

/-! ### Procedures: `checkSccNonnegVertex` and `checkSccNonneg` -/

/-- Check whether all outgoing edges of vertex `u` in `[lo, hi)` whose head has component `cu`
have nonnegative weight (`w0 % 2 == 0`). Returns `1` if so, `0` otherwise. -/
wram_def checkSccNonnegVertex (b, wt, comp, lo, hi, cu) {
  ok := 1
  for e in lo .. hi {
    v := mem[b + e]
    cv := mem[comp + v]
    if cv == cu {
      w0 := mem[wt + e]
      if w0 % 2 == 1 {
        ok := 0
      }
    }
  }
  return ok
}

def checkSccNonnegVertexSpec (w : ℕ) : Spec (Graph × List ℕ × ℕ) where
  pre := fun (G, comp, u) args => ⨆ (b : ℕ) (wt : ℕ) (cAddr : ℕ),
    ⌜args = [b, wt, cAddr, start (outAdj G) u, start (outAdj G) (u + 1), comp.getD u 0] ∧
      EdgesValid G ∧ comp.length = G.n ∧ u < G.n ∧ 2 < 2 ^ w⌝ *
      Assn.list b (targets G.n (outAdj G)) *
      Assn.list wt (wTargets G) *
      Assn.list cAddr comp
  post := fun (G, comp, u) args v => ⨆ (b : ℕ) (wt : ℕ) (cAddr : ℕ),
    ⌜args = [b, wt, cAddr, start (outAdj G) u, start (outAdj G) (u + 1), comp.getD u 0] ∧
      v = sccVertexOkB G comp u (outEdges G u).length⌝ *
      Assn.list b (targets G.n (outAdj G)) *
      Assn.list wt (wTargets G) *
      Assn.list cAddr comp

theorem checkSccNonnegVertex_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some checkSccNonnegVertex) :
    Meets w p f ((checkSccNonnegVertexSpec w).withCost fun x _ => 55 * x.1.outDeg x.2.2 + 20) := by
  sep_enter ⟨G, comp, u⟩ with hG hclen hu hw
  have htlen : (targets G.n (outAdj G)).length = G.m := length_targets_outAdj hG
  have hwlen : (wTargets G).length = G.m := length_wTargets_eq hG
  have hsu1_le : start (outAdj G) (u + 1) ≤ G.m := by
    have := start_mono (outAdj G) (show u + 1 ≤ G.n by omega)
    rwa [start_outAdj_n hG] at this
  have hsu_le : start (outAdj G) u ≤ start (outAdj G) (u + 1) := start_mono (outAdj G) (by omega)
  have hdeg : start (outAdj G) (u + 1) - start (outAdj G) u = G.outDeg u := by
    rw [start_succ, length_outAdj]; omega
  have hok0 : sccVertexOkB G comp u (start (outAdj G) u - start (outAdj G) u) = 1 := by
    rw [Nat.sub_self]; rfl
  sep_step
  sep_for (fun e (t : ℕ × ℕ × ℕ) =>
      ⟨[b, wt, cAddr, start (outAdj G) u, start (outAdj G) (u + 1), comp.getD u 0,
        sccVertexOkB G comp u (e - start (outAdj G) u), e, t.1, t.2.1, t.2.2],
       start (outAdj G) u ≤ e ∧ e ≤ start (outAdj G) (u + 1),
       45 * (start (outAdj G) (u + 1) - e) + 5,
       [Assn.list b (targets G.n (outAdj G)), Assn.list wt (wTargets G), Assn.list cAddr comp]⟩)
    with ⟨v, cv, w0⟩
  · set r := e - start (outAdj G) u
    have hr : r < (outEdges G u).length := by
      rw [start_succ, length_outAdj] at hhi; rw [length_outEdges]; omega
    have hkr : start (outAdj G) u + r = e := by omega
    have hr1 : e + 1 - start (outAdj G) u = r + 1 := by omega
    set vw := (outEdges G u).getD r (0, 0)
    have hmem_e : (u, vw.1, vw.2) ∈ G.edges := by
      rw [← mem_outEdges_iff]; simp only [vw, List.getD_eq_getElem _ _ hr]; exact List.getElem_mem hr
    have hv_lt : vw.1 < G.n := (hG _ hmem_e).2
    have hv_get : (targets G.n (outAdj G))[e]'(by omega) = vw.1 := by
      rw [← List.getD_eq_getElem _ 0 (by omega), ← hkr]; exact targets_outAdj_getD hu hr
    have hw_get : (wTargets G)[e]'(by omega) = encInt vw.2 := by
      rw [← List.getD_eq_getElem _ 0 (by omega), ← hkr]; exact wTargets_getD hu hr
    have hsucc := sccVertexOkB_succ G comp hr
    sep_step
    have hv_eq : v_1 = vw.1 := by rw [hv_1]; exact hv_get
    subst hv_eq
    sep_step
    have hcv_eq : cv_1 = comp.getD vw.1 0 := by
      rw [hcv_1, List.getD_eq_getElem _ _ (by omega)]
    subst hcv_eq
    sep_step
    · sep_step
      have hw0_eq : w0_1 = encInt vw.2 := by rw [hw0_1]; exact hw_get
      subst hw0_eq
      sep_step
      · have hneg : vw.2 < 0 := (encInt_mod_two_eq_one_iff vw.2).mp hcond_1
        sep_run
        rw [hr1, hsucc]
        have hc' : comp.getD ((outEdges G u).getD r (0, 0)).1 0 = comp.getD u 0 := hcond
        have hn' : ((outEdges G u).getD r (0, 0)).2 < 0 := hneg
        simp only [hc', hn', and_self, ↓reduceIte]
      · have hnn : ¬ vw.2 < 0 := by
          intro hlt; exact hcond_1 ((encInt_mod_two_eq_one_iff vw.2).mpr hlt)
        sep_run
        rw [hr1, hsucc]
        have hn' : ¬ ((outEdges G u).getD r (0, 0)).2 < 0 := hnn
        simp only [hn', and_false, ↓reduceIte]
    · sep_run
      rw [hr1, hsucc]
      have hc' : comp.getD ((outEdges G u).getD r (0, 0)).1 0 ≠ comp.getD u 0 := hcond
      simp only [hc', false_and, ↓reduceIte]
  · sep_run

/-- Check in `O(n + m + 1)` time whether every edge of `G` inside an SCC has nonnegative weight. -/
wram_def checkSccNonneg (vtxP : ℕ) (o, b, wt, comp, n) {
  ok := 1
  for u in 0 .. n {
    cu := mem[comp + u]
    lo := mem[o + u]
    hi := mem[o + u + 1]
    r := vtxP(b, wt, comp, lo, hi, cu)
    if r == 0 {
      ok := 0
    }
  }
  return ok
}

def checkSccNonnegSpec (w : ℕ) : Spec (Graph × List ℕ) where
  pre := fun (G, comp) args => ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (cAddr : ℕ),
    ⌜args = [o, b, wt, cAddr, G.n] ∧ EdgesValid G ∧ comp.length = G.n ∧ 2 < 2 ^ w⌝ *
      wadj o b wt G * Assn.list cAddr comp
  post := fun (G, comp) args v => ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (cAddr : ℕ),
    ⌜args = [o, b, wt, cAddr, G.n] ∧ v = sccPrefixOkB G comp G.n⌝ *
      wadj o b wt G * Assn.list cAddr comp

theorem checkSccNonneg_meets {w : ℕ} {p : Program} {f vtxP : ℕ}
    (hp : p.procs[f]? = some (checkSccNonneg vtxP))
    (hvtx : Meets w p vtxP ((checkSccNonnegVertexSpec w).withCost fun x _ =>
      55 * x.1.outDeg x.2.2 + 20)) :
    Meets w p f ((checkSccNonnegSpec w).withCost fun x _ => 60 * x.1.m + 75 * x.1.n + 35) := by
  sep_enter ⟨G, comp⟩ with hG hclen hw
  have hwadj : wadj o b wt G =
      Assn.list o (offsets G.n (outAdj G)) * Assn.list b (targets G.n (outAdj G)) *
        Assn.list wt (wTargets G) := rfl
  sep_apply hwadj
  sep_step
  sep_for (fun u (t : ℕ × ℕ × ℕ × ℕ) =>
      ⟨[o, b, wt, cAddr, G.n, sccPrefixOkB G comp u, u, t.1, t.2.1, t.2.2.1, t.2.2.2],
       u ≤ G.n, 60 * (G.m - start (outAdj G) u) + 65 * (G.n - u) + 5,
       [Assn.list o (offsets G.n (outAdj G)), Assn.list b (targets G.n (outAdj G)),
        Assn.list wt (wTargets G), Assn.list cAddr comp]⟩)
    with ⟨cu, lo, hi, r⟩
  · have hlo_get : (offsets G.n (outAdj G))[u]'(by simp; omega) = start (outAdj G) u := by
      simp [offsets]
    have hhi_get : (offsets G.n (outAdj G))[u + 1]'(by simp; omega) = start (outAdj G) (u + 1) := by
      simp [offsets]
    have hsu_succ : start (outAdj G) (u + 1) = start (outAdj G) u + G.outDeg u := by
      rw [start_succ, length_outAdj]
    have hsu1_le : start (outAdj G) (u + 1) ≤ G.m := by
      have := start_mono (outAdj G) (show u + 1 ≤ G.n by omega)
      rwa [start_outAdj_n hG] at this
    have hcu_get : comp[u]'(by omega) = comp.getD u 0 :=
      (List.getD_eq_getElem _ 0 (by omega)).symm
    sep_step
    sep_step
    have hlo_eq : lo_1 = start (outAdj G) u := by rw [hlo_1]; exact hlo_get
    subst hlo_eq
    sep_step
    have hhi_eq : hi_1 = start (outAdj G) (u + 1) := by rw [hhi_1]; exact hhi_get
    subst hhi_eq
    sep_step from (G, comp, u)
    sep_run
    · rw [hr_1] at hcond; rw [sccPrefixOkB_succ]; simp only [hcond, ↓reduceIte]
    · rw [hr_1] at hcond; rw [sccPrefixOkB_succ]; simp only [hcond, ↓reduceIte]
  · sep_run
    rw [hwadj]; sep_entail
    rw [start_outAdj_n hG]; omega

/-! ### `IsDistShape` lemmas for Lemmas 5.4 and 5.5 -/

/-- `n` zeros (`+∞`) trivially have distance shape `IsDistShape G`. -/
theorem isDistShape_replicate_zero (G : Graph) : IsDistShape G (List.replicate G.n 0) := by
  refine ⟨List.length_replicate, fun v hv => Or.inl ?_⟩
  rw [List.getD_eq_getElem _ _ (by simp; exact hv), List.getElem_replicate]

/-- Distances of any graph without negative cycles satisfy `IsDistShape G`. -/
theorem isDistShape_of_isDistList_no_negCycle {G : Graph} (hno : ∀ c, ¬ G.IsNegCycle c)
    {s : ℕ} {ds : List ℕ} (hds : IsDistList G s ds) :
    IsDistShape G ds := by
  refine ⟨hds.1, fun v hv => ?_⟩
  rcases hds.2 v hv with ⟨_, h0⟩ | ⟨z, hz, henc⟩
  · exact Or.inl h0
  · right
    refine ⟨z, ?_, henc⟩
    have hle := Graph.dist_natAbs_le_of_no_negCycle hno hz
    have h1 : G.n * G.maxWeight ≤ (G.n + 1) ^ 2 * (G.maxWeight + 1) := by
      have hn : G.n ≤ (G.n + 1) ^ 2 := by nlinarith
      exact Nat.mul_le_mul hn (by omega)
    omega

/-- `layeredGraph G k` never has a negative cycle, for any valid graph `G` (even if `G` itself
has negative cycles), because every cycle stays inside a single layer whose edges are nonnegative. -/
theorem layeredGraph_no_negCycle {G : Graph} (hG : G.IsValid) (k : ℕ) :
    ∀ c, ¬ (layeredGraph G k).IsNegCycle c := by
  intro c hnc
  obtain ⟨hc, _, hneg⟩ := Graph.isNegCycle_iff.mp hnc
  have hG' := layeredGraph_isValid hG k
  have hmem_c : ∀ x ∈ c ++ c.take 1, x ∈ c := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hx
    · exact List.mem_of_mem_take hx
  have hwt_nn : ∀ (l : List ℕ), (∀ x ∈ l, x ∈ c) → l.IsChain (layeredGraph G k).Adj →
      0 ≤ (layeredGraph G k).weight l := by
    intro l
    induction l with
    | nil => intro _ _; simp
    | cons a rest ih =>
      intro hin hch
      cases rest with
      | nil => simp
      | cons b tail =>
        obtain ⟨hadj, hch'⟩ := List.isChain_cons_cons.mp hch
        rw [Graph.weight_cons_cons]
        have ha : a ∈ c := hin a List.mem_cons_self
        have hb : b ∈ c := hin b (List.mem_cons_of_mem _ List.mem_cons_self)
        have hscc : b ∈ (layeredGraph G k).scc a := ⟨hc.reaches ha hb, hc.reaches hb ha⟩
        have hedge : (a, b, (layeredGraph G k).wt a b) ∈ (layeredGraph G k).edges :=
          hG'.mem_edges_of_adj hadj
        have hw0 : 0 ≤ (layeredGraph G k).wt a b := layeredGraph_scc_edges_nonneg hG k _ hedge hscc
        have hrest := ih (fun x hx => hin x (List.mem_cons_of_mem _ hx)) hch'
        omega
  have hnn : 0 ≤ (layeredGraph G k).cycleWeight c :=
    hwt_nn (c ++ c.take 1) hmem_c hc.2.2.2
  omega

/-- Every `DistWord` of a distance in `layeredGraph G k` (for `k ≤ G.n`) satisfies the
`IsDistShape G` element bound, even when `G` has negative cycles. -/
theorem distWord_layered_shape {G : Graph} (hG : G.IsValid) {k s : ℕ} (hk : k ≤ G.n)
    {x d : ℕ} (hd : DistWord ((layeredGraph G k).dist s x) d) :
    d = 0 ∨ ∃ z : ℤ, z.natAbs ≤ (G.n + 1) ^ 2 * (G.maxWeight + 1) ∧ d = encInt z + 1 := by
  rcases hd with ⟨_, h0⟩ | ⟨z, hz, henc⟩
  · exact Or.inl h0
  · right
    refine ⟨z, ?_, henc⟩
    have hle := Graph.dist_natAbs_le_of_no_negCycle (layeredGraph_no_negCycle hG k) hz
    have hmw : (layeredGraph G k).maxWeight ≤ G.maxWeight := layeredGraph_maxWeight_le G k
    have hn : (layeredGraph G k).n ≤ (G.n + 1) ^ 2 := by
      change (k + 1) * G.n ≤ (G.n + 1) ^ 2
      have h1 : (k + 1) * G.n ≤ (G.n + 1) * G.n := Nat.mul_le_mul_right G.n (by omega)
      have h2 : (G.n + 1) * G.n ≤ (G.n + 1) * (G.n + 1) := Nat.mul_le_mul_left _ (by omega)
      rw [Nat.pow_two]; omega
    exact le_trans hle (Nat.mul_le_mul hn (by omega))

end NegSSSP.FewNeg
