module

public import WordRAM.Sep.Tactic
public import WordRAM.Sep.CostSpec
public import WordRAM.Syntax
public import WordRAM.Module
public import WordRAM.Std.Array
public import NegSSSP.PathCover.Prog.Case1Fwd
public import NegSSSP.PathCover.Prog.Case1Bwd
public import NegSSSP.PathCover.Prog.Case2Fwd
public import NegSSSP.PathCover.Prog.Case2Bwd

/-!
# Recursive `PathCover` procedure (`pcRec`)

Assembles the base cases (`|A| = 0`, `|A| = 1`), the interleaved ball-growing and case-dispatch
helper (`pcGrowBranch`), and the four recursive case handlers (`pcCase1Fwd`, `pcCase1Bwd`,
`pcCase2Fwd`, `pcCase2Bwd`) into the recursive procedure `pcRec`.

Proves unconditionally via `meets_of_below pcRecMeasure` that, in any program placing all required
sub-modules (`pcRecAllMod`), there exists a constant `K : ℕ` such that `pcRec` meets `pcRecSpec w K`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std NegSSSP.Graph NegSSSP.Wram NegSSSP.Dijkstra

namespace NegSSSP.PathCover

/-! ## Pure base-case lemmas (`|A| = 0` and `|A| = 1`) -/

theorem arenaSlice_singleton {G : Graph} (hGval : G.IsValid) (hGnn : G.IsNonneg)
    {n0 u : ℕ} (hu_lt : u < G.n)
    {b0 : ℕ → List ℕ} {r0 : List ℕ}
    (hb0_nil : b0 u = []) (hrlen : r0.length = G.n) :
    ArenaSlice G {u} n0 [u] (selfLoopEdges G u n0 (G.outDeg u))
      b0 (Function.update b0 u (b0 u ++ [n0])) r0 (r0.set u n0)
      (compactInduce G {u} {u}) id := by
  have hsort : ({u} : Finset ℕ).sort (· ≤ ·) = [u] := Finset.sort_singleton _ _
  have hgn : (compactInduce G {u} {u}).graph.n = 1 := by simp [compactInduce, hsort]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · rw [hgn]
    refine ⟨fun x hx => hx, fun _ _ _ _ h => h, fun y hy => ⟨y, hy, rfl⟩⟩
  · intro x hx
    rw [hgn] at hx
    have hx0 : x = 0 := by omega
    subst hx0
    simp [compactInduce, hsort]
  · have hp := (selfLoopEdges_full_perm hGval hGnn hu_lt (x := n0)).map
        (fun e : ℕ × ℕ × ℕ => (e.1, e.2.1, (e.2.2 : ℤ)))
    change (castEdges (selfLoopEdges G u n0 (G.outDeg u))).Perm _
    refine hp.trans ?_
    rw [List.map_map]
    have heq : (List.map ((fun e : ℕ × ℕ × ℕ => (e.1, e.2.1, (e.2.2 : ℤ))) ∘
          fun e : ℕ × ℕ × ℤ => (n0 + e.1, n0 + e.2.1, e.2.2.toNat))
          (compactInduce G {u} {u}).graph.edges) =
        mapEdgeEnds (fun x => n0 + id x) (compactInduce G {u} {u}).graph.edges := by
      unfold mapEdgeEnds
      apply List.map_congr_left
      intro e he
      have hw_nn : 0 ≤ e.2.2 := by
        unfold compactInduce at he
        simp only [hsort, List.length_singleton, List.range_one, List.flatMap_cons,
          List.flatMap_nil, List.append_nil, List.getD_cons_zero, Finset.mem_singleton,
          List.mem_filterMap] at he
        obtain ⟨e', he', heq'⟩ := he
        split_ifs at heq'
        simp only [Option.some.injEq] at heq'
        have hwe : e'.2.2 = e.2.2 := congrArg (fun p => p.2.2) heq'
        rw [← hwe]; exact hGnn e' he'
      simp only [Function.comp_apply, id, Int.toNat_of_nonneg hw_nn]
    rw [heq]; exact List.Perm.refl _
  · intro v hv
    simp only [Finset.mem_singleton] at hv
    subst hv
    simp only [Function.update_self, hb0_nil, List.nil_append]
    refine ⟨List.nodup_singleton _, fun z => ?_⟩
    simp only [List.mem_singleton, hgn]
    constructor
    · rintro rfl
      exact ⟨0, by omega, by simp [compactInduce, hsort], by simp⟩
    · rintro ⟨x, hx, _, rfl⟩
      have hx0 : x = 0 := by omega
      subst hx0; simp
  · intro v hv
    simp only [Finset.mem_singleton] at hv
    exact Function.update_of_ne hv _ _
  · simp [hrlen]
  · intro v hv
    by_cases hvu : v = u
    · subst hvu
      have hrep : (compactInduce G {v} {v}).rep v = some 0 := by
        simp [compactInduce, hsort]
      rw [hrep]
      rw [List.getD_eq_getElem _ _ (by simp [hrlen]; exact hv), List.getElem_set_self]
      simp
    · have hrep : (compactInduce G {u} {u}).rep v = none := by
        simp [compactInduce, hvu]
      rw [hrep]
      rw [List.getD_eq_getElem _ _ (by simp [hrlen]; exact hv),
        List.getD_eq_getElem _ _ (by omega), List.getElem_set_ne (Ne.symm hvu)]

theorem pcRecCharge_empty (K : ℕ) (G : Graph) (dEff lam : ℕ)
    (chs : List ℕ → PathCoverChoices G (dEff : ℝ) (lam : ℝ)) :
    pcRecCharge K G dEff lam chs ∅ = K * (Nat.log 2 G.n + 1) := by
  unfold pcRecCharge pathCoverWorkAt
  have h1 : pathCoverScanWorkAt G (dEff : ℝ) (lam : ℝ) chs [] ∅ = 0 := by
    rw [pathCoverScanWorkAt]; simp
  have h2 : pathCoverInterWorkAt G (dEff : ℝ) (lam : ℝ) chs [] ∅ = 0 := by
    rw [pathCoverInterWorkAt]; simp
  have h3 : pathCoverCallsAt G (dEff : ℝ) (lam : ℝ) chs [] ∅ = 1 := by
    rw [pathCoverCallsAt]; simp
  rw [h1, h2, h3]; ring

theorem pcRecCharge_singleton (K : ℕ) (G : Graph) (dEff lam u : ℕ)
    (chs : List ℕ → PathCoverChoices G (dEff : ℝ) (lam : ℝ)) :
    pcRecCharge K G dEff lam chs {u} = K * (Nat.log 2 G.n + 1) * (G.deg u + 1) := by
  unfold pcRecCharge pathCoverWorkAt
  have h1 : pathCoverScanWorkAt G (dEff : ℝ) (lam : ℝ) chs [] {u} = G.deg u := by
    rw [pathCoverScanWorkAt]; simp [Graph.degSum]
  have h2 : pathCoverInterWorkAt G (dEff : ℝ) (lam : ℝ) chs [] {u} = 0 := by
    rw [pathCoverInterWorkAt]; simp
  have h3 : pathCoverCallsAt G (dEff : ℝ) (lam : ℝ) chs [] {u} = 1 := by
    rw [pathCoverCallsAt]; simp
  rw [h1, h2, h3]

/-! ## Helper 1: `pcFirstVert` (`O(1)`) -/

/-- Read the first element `u` of the nonempty sparse set `A` stored at `ssBase`. -/
wram_def pcFirstVert (ctx, ssBase) {
  n := mem[ctx + 6]
  u := mem[ssBase + n]
  return u
}

structure FirstVertIn where
  G : Graph
  Grev : Graph
  dEff : ℕ
  lam : ℕ
  nCap : ℕ
  mCap : ℕ
  c : PcCtx
  ssBase : ℕ
  A : Finset ℕ

def pcFirstVertSpec (w : ℕ) : Spec FirstVertIn where
  pre := fun x args =>
    ⌜args = [x.c.ctx, x.ssBase] ∧
      PcCtxValid w x.G x.Grev x.dEff x.lam x.nCap x.mCap x.c ∧
      x.A ⊆ Finset.range x.G.n ∧ 1 ≤ x.A.card ∧
      x.ssBase + 3 * x.G.n < 2 ^ w⌝ *
      pcReadOnly x.c x.G x.Grev x.dEff x.lam *
      sparseSet x.ssBase x.G.n x.A
  post := fun x args ret =>
    ⌜args = [x.c.ctx, x.ssBase] ∧ ret ∈ x.A⌝ *
      pcReadOnly x.c x.G x.Grev x.dEff x.lam *
      sparseSet x.ssBase x.G.n x.A

attribute [local irreducible] wadjNat offsets targets wTargetsNat outAdj in
theorem pcFirstVert_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some pcFirstVert) :
    Meets w p f ((pcFirstVertSpec w).withCost fun _ _ => 40) := by
  sep_enter x with hctxV hAsub hcard hss_lt
  sep_apply (show pcReadOnly x.c x.G x.Grev x.dEff x.lam =
    Assn.list x.c.ctx (x.c.toList x.G x.dEff x.lam) *
    wadjNat x.c.oG x.c.bG x.c.wtG x.G * wadjNat x.c.oRev x.c.bRev x.c.wtRev x.Grev from rfl)
  sep_apply (show sparseSet x.ssBase x.G.n x.A =
    ⨆ ssRaw : SparseSetRaw, ⌜IsSparseSet x.G.n x.A ssRaw⌝ *
      Assn.list x.ssBase ssRaw.mark * Assn.list (x.ssBase + x.G.n) ssRaw.elems *
      Assn.list (x.ssBase + 2 * x.G.n) ssRaw.pos from rfl)
  have hss : IsSparseSet x.G.n x.A ssRaw := by assumption
  have helems_len : ssRaw.elems.length = x.G.n := hss.2.2.1
  have hpos_0 : 0 < x.A.card := by omega
  have hcard_le_n : x.A.card ≤ x.G.n := by
    have := Finset.card_le_card hAsub; simpa using this
  sep_step
  have hn_v : n = x.G.n := by simpa [PcCtx.toList] using hn
  subst hn_v
  sep_step
  have hu_mem : u ∈ x.A := by
    have h0_lt : 0 < ssRaw.elems.length := by omega
    have hu_eq : u = ssRaw.elems.getD 0 0 := by rw [hu, List.getD_eq_getElem _ _ h0_lt]
    rw [hu_eq]
    have hmem_take : ssRaw.elems.getD 0 0 ∈ ssRaw.elems.take x.A.card := by
      rw [List.getD_eq_getElem _ _ h0_lt]
      have htk : 0 < (ssRaw.elems.take x.A.card).length := by rw [List.length_take]; omega
      have : ssRaw.elems[0]'h0_lt = (ssRaw.elems.take x.A.card)[0]'htk := by simp
      rw [this]; exact List.getElem_mem htk
    rw [← hss.2.2.2.2.2.1]; exact List.mem_toFinset.2 hmem_take
  sep_apply lists_le_sparseSet hss
  sep_apply (show Assn.list x.c.ctx (x.c.toList x.G x.dEff x.lam) *
    wadjNat x.c.oG x.c.bG x.c.wtG x.G * wadjNat x.c.oRev x.c.bRev x.c.wtRev x.Grev =
    pcReadOnly x.c x.G x.Grev x.dEff x.lam from rfl)
  sep_step

/-! ## Helper 2: `pcBaseOneWrap` (`O(G.outDeg u + 1)`) -/

/-- Wrapper around `arenaBaseOne` reading `oG..edgeW` from `ctx`. -/
wram_def pcBaseOneWrap (baseOneP : ℕ) (ctx, state, u) {
  oG := mem[ctx + 0]
  bG := mem[ctx + 1]
  wtG := mem[ctx + 2]
  piArr := mem[ctx + 19]
  nextArr := mem[ctx + 20]
  headArr := mem[ctx + 21]
  tailArr := mem[ctx + 22]
  repArr := mem[ctx + 23]
  edgeU := mem[ctx + 24]
  edgeV := mem[ctx + 25]
  edgeW := mem[ctx + 26]
  x := baseOneP(oG, bG, wtG, piArr, nextArr, headArr, tailArr, repArr, edgeU, edgeV, edgeW, state, u)
  return 0
}

structure BaseOneWrapIn where
  G : Graph
  Grev : Graph
  dEff : ℕ
  lam : ℕ
  nCap : ℕ
  mCap : ℕ
  c : PcCtx
  state : ℕ
  pis : List ℕ
  nexts : List ℕ
  heads : List ℕ
  tails : List ℕ
  reps : List ℕ
  buckets : ℕ → List ℕ
  edges : List (ℕ × ℕ × ℕ)
  tankPtr : ℕ
  u : ℕ

def pcBaseOneWrapSpec (w : ℕ) : Spec BaseOneWrapIn where
  pre := fun x args =>
    ⌜args = [x.c.ctx, x.state, x.u] ∧
      PcCtxValid w x.G x.Grev x.dEff x.lam x.nCap x.mCap x.c ∧
      x.u < x.G.n ∧ x.pis.length < x.nCap ∧
      x.nexts.length = x.nCap ∧ x.reps.length = x.G.n ∧
      x.edges.length + (selfLoopEdges x.G x.u x.pis.length (x.G.outDeg x.u)).length ≤ x.mCap ∧
      ValidBuckets x.G.n x.nexts x.heads x.tails x.buckets ∧
      (∀ v < x.G.n, ∀ z ∈ x.buckets v, z < x.pis.length)⌝ *
      pcReadOnly x.c x.G x.Grev x.dEff x.lam *
      pcArena x.c x.nCap x.mCap x.state x.pis x.nexts x.heads x.tails x.reps x.edges x.tankPtr
  post := fun x args ret =>
    let k := x.pis.length
    let t := x.tails.getD x.u 0
    let nexts' := addVertNexts x.nexts t k
    let heads' := if t = 0 then x.heads.set x.u (k + 1) else x.heads
    let tails' := x.tails.set x.u (k + 1)
    let buckets' := Function.update x.buckets x.u (x.buckets x.u ++ [k])
    let edges' := x.edges ++ selfLoopEdges x.G x.u k (x.G.outDeg x.u)
    ⌜args = [x.c.ctx, x.state, x.u] ∧ ret = 0 ∧
      ValidBuckets x.G.n nexts' heads' tails' buckets' ∧
      (∀ v < x.G.n, ∀ z ∈ buckets' v, z < k + 1) ∧
      (∀ z < k, (∀ y ∈ x.buckets x.u, z ≠ y) → nexts'.getD z 0 = x.nexts.getD z 0)⌝ *
      pcReadOnly x.c x.G x.Grev x.dEff x.lam *
      pcArena x.c x.nCap x.mCap x.state (x.pis ++ [x.u]) nexts' heads' tails' (x.reps.set x.u k)
        edges' x.tankPtr

attribute [local irreducible] wadjNat offsets targets wTargetsNat outAdj in
theorem pcBaseOneWrap_meets {w : ℕ} {p : Program} {f baseOneP Kbo : ℕ}
    (hp : p.procs[f]? = some (pcBaseOneWrap baseOneP))
    (hbo : Meets w p baseOneP ((arenaBaseOneSpec w).withCost fun x _ =>
      Kbo * (x.1.outDeg x.2.2.2.2.2.2.2.2.2.2.2 + 1))) :
    Meets w p f ((pcBaseOneWrapSpec w).withCost fun x _ => Kbo * (x.G.outDeg x.u + 1) + 120) := by
  sep_enter x with hctxV hu_lt hpis_lt hnlen hrlen hmcap_le hvb hblt
  have hGval : x.G.IsValid := hctxV.1
  have hGnn : x.G.IsNonneg := hctxV.2.1
  have hncap_lt : x.nCap < 2 ^ w := hctxV.2.2.2.2.2.2.1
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
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step
  have hoG_v : oG = x.c.oG := by simpa [PcCtx.toList] using hoG
  have hbG_v : bG = x.c.bG := by simpa [PcCtx.toList] using hbG
  have hwtG_v : wtG = x.c.wtG := by simpa [PcCtx.toList] using hwtG
  have hpiArr_v : piArr = x.c.piArr := by simpa [PcCtx.toList] using hpiArr
  have hnextArr_v : nextArr = x.c.nextArr := by simpa [PcCtx.toList] using hnextArr
  have hheadArr_v : headArr = x.c.headArr := by simpa [PcCtx.toList] using hheadArr
  have htailArr_v : tailArr = x.c.tailArr := by simpa [PcCtx.toList] using htailArr
  have hrepArr_v : repArr = x.c.repArr := by simpa [PcCtx.toList] using hrepArr
  have hedgeU_v : edgeU = x.c.edgeU := by simpa [PcCtx.toList] using hedgeU
  have hedgeV_v : edgeV = x.c.edgeV := by simpa [PcCtx.toList] using hedgeV
  have hedgeW_v : edgeW = x.c.edgeW := by simpa [PcCtx.toList] using hedgeW
  subst hoG_v; subst hbG_v; subst hwtG_v; subst hpiArr_v; subst hnextArr_v; subst hheadArr_v
  subst htailArr_v; subst hrepArr_v; subst hedgeU_v; subst hedgeV_v; subst hedgeW_v
  sep_step from (x.G, x.nCap, x.mCap, x.pis, x.nexts, x.heads, x.tails, x.reps, x.buckets,
    x.edges, x.tankPtr, x.u)
  sep_apply (show Assn.list x.c.ctx (x.c.toList x.G x.dEff x.lam) *
    wadjNat x.c.oG x.c.bG x.c.wtG x.G * wadjNat x.c.oRev x.c.bRev x.c.wtRev x.Grev =
    pcReadOnly x.c x.G x.Grev x.dEff x.lam from rfl)
  set k := x.pis.length
  set t := x.tails.getD x.u 0
  set nexts' := addVertNexts x.nexts t k
  set heads' := if t = 0 then x.heads.set x.u (k + 1) else x.heads
  set tails' := x.tails.set x.u (k + 1)
  set edges' := x.edges ++ selfLoopEdges x.G x.u k (x.G.outDeg x.u)
  have hlen_pi : (x.pis ++ [x.u]).length = k + 1 := by simp [k]
  sep_apply (show Assn.list x.c.piArr ((x.pis ++ [x.u]) ++ List.replicate (x.nCap - (k + 1)) 0) *
    Assn.list x.c.nextArr nexts' * Assn.list x.c.headArr heads' *
    Assn.list x.c.tailArr tails' * Assn.list x.c.repArr (x.reps.set x.u k) *
    Assn.list x.c.edgeU (edges'.map (·.1) ++ List.replicate (x.mCap - edges'.length) 0) *
    Assn.list x.c.edgeV (edges'.map (·.2.1) ++ List.replicate (x.mCap - edges'.length) 0) *
    Assn.list x.c.edgeW (edges'.map (·.2.2) ++ List.replicate (x.mCap - edges'.length) 0) *
    Assn.list x.state [k + 1, edges'.length, x.tankPtr] =
    pcArena x.c x.nCap x.mCap x.state (x.pis ++ [x.u]) nexts' heads' tails' (x.reps.set x.u k)
      edges' x.tankPtr by
      unfold pcArena; rw [hlen_pi])
  sep_step

/-! ## Helper 3: `pcGrowBranch` (`O((min(degSum Bout, degSum Bin) + 1) * (log₂ n + 1))`) -/

/-- Run interleaved ball growing from `u`, read `degB` of the side that finished first, test
Case 1 vs Case 2, and return `2 * side + isC1` (`0 = C2Fwd, 1 = C1Fwd, 2 = C2Bwd, 3 = C1Bwd`). -/
wram_def pcGrowBranch (interleaveP accP c1TestP : ℕ) (ctx, ssBase, degA, u) {
  oG := mem[ctx + 0]
  bG := mem[ctx + 1]
  wtG := mem[ctx + 2]
  oRev := mem[ctx + 3]
  bRev := mem[ctx + 4]
  wtRev := mem[ctx + 5]
  n := mem[ctx + 6]
  dEff := mem[ctx + 8]
  lam := mem[ctx + 9]
  aStop := mem[ctx + 10]
  bStop := mem[ctx + 11]
  st1 := mem[ctx + 12]
  st2 := mem[ctx + 13]
  md := mem[ctx + 14]
  side := interleaveP(oG, bG, wtG, oRev, bRev, wtRev, ssBase, st1, st2, md, n, u, dEff, aStop, bStop)
  degB := 0
  if side == 0 {
    degB := accP(st1, n)
  } else {
    degB := accP(st2, n)
  }
  isC1 := c1TestP(degB, degA, lam)
  br := side + side + isC1
  return br
}

structure GrowBranchIn where
  G : Graph
  Grev : Graph
  dEff : ℕ
  lam : ℕ
  nCap : ℕ
  mCap : ℕ
  c : PcCtx
  ssBase : ℕ
  A : Finset ℕ
  u : ℕ

structure GrowBranchOut where
  gs1 : GrowSide
  gs2 : GrowSide

def pcGrowBranchSpec (w : ℕ) : Spec GrowBranchIn where
  pre := fun x args =>
    ⌜args = [x.c.ctx, x.ssBase, x.G.degSum x.A, x.u] ∧
      PcCtxValid w x.G x.Grev x.dEff x.lam x.nCap x.mCap x.c ∧
      x.A ⊆ Finset.range x.G.n ∧ x.u ∈ x.A⌝ *
      pcReadOnly x.c x.G x.Grev x.dEff x.lam *
      Assn.list x.c.st1 (List.replicate (dijStateSize x.G.n) 0) *
      Assn.list x.c.st2 (List.replicate (dijStateSize x.G.n) 0) *
      Assn.list x.c.md (List.replicate 6 0) *
      sparseSet x.ssBase x.G.n x.A
  post := fun x args ret => ⨆ (res : GrowBranchOut),
    let bStop := x.lam + 9 * Nat.clog 2 x.G.n
    let Bout := outBall x.G x.A x.u (x.dEff : ℝ) (stopOut x.G x.A x.u x.dEff x.lam bStop)
    let Bin := inBall x.G x.A x.u (x.dEff : ℝ) (stopIn x.G x.A x.u x.dEff x.lam bStop)
    ⌜args = [x.c.ctx, x.ssBase, x.G.degSum x.A, x.u] ∧
      GrowSideInv x.G (graphWAdj x.G) x.A x.u x.dEff x.lam bStop res.gs1 ∧
      GrowSideInv x.G.reverse (graphWAdj x.Grev) x.A x.u x.dEff x.lam bStop res.gs2 ∧
      res.gs1.core.accesses ≤ min (x.G.degSum Bout) (x.G.degSum Bin) ∧
      res.gs2.core.accesses ≤ min (x.G.degSum Bout) (x.G.degSum Bin) ∧
      (ret = 0 ∨ ret = 1 ∨ ret = 2 ∨ ret = 3) ∧
      (ret = 0 → res.gs1.done = true ∧ x.G.degSum Bout ≤ x.G.degSum Bin ∧
        ¬ ((x.G.degSum Bout : ℝ) < (1 - eps (x.lam : ℝ)) * (x.G.degSum x.A : ℝ))) ∧
      (ret = 1 → res.gs1.done = true ∧ x.G.degSum Bout ≤ x.G.degSum Bin ∧
        (x.G.degSum Bout : ℝ) < (1 - eps (x.lam : ℝ)) * (x.G.degSum x.A : ℝ)) ∧
      (ret = 2 → res.gs2.done = true ∧ ¬ (x.G.degSum Bout ≤ x.G.degSum Bin) ∧
        ¬ ((x.G.degSum Bin : ℝ) < (1 - eps (x.lam : ℝ)) * (x.G.degSum x.A : ℝ))) ∧
      (ret = 3 → res.gs2.done = true ∧ ¬ (x.G.degSum Bout ≤ x.G.degSum Bin) ∧
        (x.G.degSum Bin : ℝ) < (1 - eps (x.lam : ℝ)) * (x.G.degSum x.A : ℝ))⌝ *
      pcReadOnly x.c x.G x.Grev x.dEff x.lam *
      dijState x.c.st1 x.G.n (graphWAdj x.G) res.gs1.core *
      dijState x.c.st2 x.G.n (graphWAdj x.Grev) res.gs2.core *
      Assn.list x.c.md (growMeta res.gs1 ++ growMeta res.gs2) *
      sparseSet x.ssBase x.G.n x.A

attribute [local irreducible] wadjNat offsets targets wTargetsNat outAdj dijState in
theorem pcGrowBranch_meets {w : ℕ} {p : Program} {f interleaveP accP c1TestP Kil : ℕ}
    (hp : p.procs[f]? = some (pcGrowBranch interleaveP accP c1TestP))
    (hil : Meets w p interleaveP ((dijGrowInterleaveSpec w).withCost fun x _ =>
      Kil * dijGrowInterleaveBound x.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1))
    (hacc : Meets w p accP ((dijAccessesSpec w).withCost fun _ _ => dijQueryCost))
    (hc1 : Meets w p c1TestP ((case1TestSpec w).withCost fun _ _ => 60)) :
    Meets w p f ((pcGrowBranchSpec w).withCost fun x _ =>
      let bStop := x.lam + 9 * Nat.clog 2 x.G.n
      let Bout := outBall x.G x.A x.u (x.dEff : ℝ) (stopOut x.G x.A x.u x.dEff x.lam bStop)
      let Bin := inBall x.G x.A x.u (x.dEff : ℝ) (stopIn x.G x.A x.u x.dEff x.lam bStop)
      (Kil + dijQueryCost + 240) * (Nat.log 2 x.G.n + 1) * (min (x.G.degSum Bout) (x.G.degSum Bin) + 1)) := by
  sep_enter x with hctxV hAsub huA
  have hGval : x.G.IsValid := hctxV.1
  have hGnn : x.G.IsNonneg := hctxV.2.1
  have hGrev : SameGraph x.Grev x.G.reverse := hctxV.2.2.1
  have hlam10000 : 10000 ≤ x.lam := hctxV.lam_ge_10000
  have hu_lt : x.u < x.G.n := Finset.mem_range.1 (hAsub huA)
  have hdegA_le : x.G.degSum x.A ≤ 2 * x.G.m := hctxV.degSum_le_two_m hAsub
  have h2m_sq : (2 * x.G.m) * (2 * x.G.m) < 2 ^ w := hctxV.2.2.2.2.2.2.2.2.2.1
  have hdegA_sq : x.G.degSum x.A * x.G.degSum x.A < 2 ^ w :=
    lt_of_le_of_lt (Nat.mul_le_mul hdegA_le hdegA_le) h2m_sq
  have hrad_fit : x.G.n * x.G.maxWeight + 2 * x.dEff + 2 < 2 ^ w := hctxV.2.2.2.2.2.2.2.2.2.2.1
  have hm_fit : (x.lam + 9 * Nat.clog 2 x.G.n) * (2 * x.G.m) + 1 < 2 ^ w := hctxV.2.2.2.2.2.2.2.2.2.2.2.1
  have hst1_fit : x.c.st1 + dijStateSize x.G.n < 2 ^ w := hctxV.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hst2_fit : x.c.st2 + dijStateSize x.G.n < 2 ^ w := hctxV.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hmd_fit : x.c.md + 6 < 2 ^ w := hctxV.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hw1 : 1 < 2 ^ w := hctxV.2.2.2.2.2.2.2.2.1
  set bStop := x.lam + 9 * Nat.clog 2 x.G.n
  set Bout := outBall x.G x.A x.u (x.dEff : ℝ) (stopOut x.G x.A x.u x.dEff x.lam bStop)
  set Bin := inBall x.G x.A x.u (x.dEff : ℝ) (stopIn x.G x.A x.u x.dEff x.lam bStop)
  sep_apply (show pcReadOnly x.c x.G x.Grev x.dEff x.lam =
    Assn.list x.c.ctx (x.c.toList x.G x.dEff x.lam) *
    wadjNat x.c.oG x.c.bG x.c.wtG x.G * wadjNat x.c.oRev x.c.bRev x.c.wtRev x.Grev from rfl)
  sep_apply (show sparseSet x.ssBase x.G.n x.A =
    ⨆ ssRaw : SparseSetRaw, ⌜IsSparseSet x.G.n x.A ssRaw⌝ *
      Assn.list x.ssBase ssRaw.mark * Assn.list (x.ssBase + x.G.n) ssRaw.elems *
      Assn.list (x.ssBase + 2 * x.G.n) ssRaw.pos from rfl)
  have hss : IsSparseSet x.G.n x.A ssRaw := by assumption
  sep_words
  have hlam_lt_w : x.lam < 2 ^ w := by
    have hlist : ∀ y ∈ x.c.toList x.G x.dEff x.lam, y < 2 ^ w := by assumption
    exact hlist x.lam (by simp [PcCtx.toList])
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  have hoG_v : oG = x.c.oG := by simpa [PcCtx.toList] using hoG
  have hbG_v : bG = x.c.bG := by simpa [PcCtx.toList] using hbG
  have hwtG_v : wtG = x.c.wtG := by simpa [PcCtx.toList] using hwtG
  have hoRev_v : oRev = x.c.oRev := by simpa [PcCtx.toList] using hoRev
  have hbRev_v : bRev = x.c.bRev := by simpa [PcCtx.toList] using hbRev
  have hwtRev_v : wtRev = x.c.wtRev := by simpa [PcCtx.toList] using hwtRev
  have hn_v : n = x.G.n := by simpa [PcCtx.toList] using hn
  have hdEff_v : dEff = x.dEff := by simpa [PcCtx.toList] using hdEff
  have hlam_v : lam = x.lam := by simpa [PcCtx.toList] using hlam
  have haStop_v : aStop = x.lam := by simpa [PcCtx.toList] using haStop
  have hbStop_v : bStop_1 = bStop := by simpa [PcCtx.toList, bStop] using hbStop_1
  have hst1_v : st1 = x.c.st1 := by simpa [PcCtx.toList] using hst1
  have hst2_v : st2 = x.c.st2 := by simpa [PcCtx.toList] using hst2
  have hmd_v : md = x.c.md := by simpa [PcCtx.toList] using hmd
  subst hoG_v; subst hbG_v; subst hwtG_v; subst hoRev_v; subst hbRev_v; subst hwtRev_v
  subst hn_v; subst hdEff_v; subst hlam_v; subst haStop_v; subst hbStop_v
  subst hst1_v; subst hst2_v; subst hmd_v
  have hpreIL : GrowInterleavePre w x.G x.Grev x.A x.u x.dEff x.lam bStop ssRaw.mark x.c.st1 x.c.st2 x.c.md :=
    ⟨hGval, hGnn, hGrev, hu_lt, huA, by omega, Nat.le_add_right _ _, hss.2.1,
     hst1_fit, hst2_fit, hmd_fit, hrad_fit, hm_fit⟩
  sep_step from (x.G, x.Grev, x.A, x.u, x.dEff, x.lam, bStop, ssRaw.mark)
  have hpostIL : GrowInterleavePost x.G x.Grev x.A x.u x.dEff x.lam bStop gs1 gs2 side := by assumption
  obtain ⟨hgs1, hgs2, hside01, hside_iff, hside0, hside1, hacc1_le, hacc2_le⟩ := hpostIL
  sep_step
  have hbr_cred : Kil * dijGrowInterleaveBound x.G x.A x.u x.dEff x.lam bStop + dijQueryCost + 240 ≤
      (Kil + dijQueryCost + 240) * (Nat.log 2 x.G.n + 1) * (min (x.G.degSum Bout) (x.G.degSum Bin) + 1) := by
    set L := Nat.log 2 x.G.n + 1
    set M := min (x.G.degSum Bout) (x.G.degSum Bin) + 1
    have hL : 1 ≤ L := show 1 ≤ Nat.log 2 x.G.n + 1 by omega
    have hM : 1 ≤ M := by omega
    have hLM : 1 ≤ L * M := Nat.mul_pos hL hM
    have hbound_eq : dijGrowInterleaveBound x.G x.A x.u x.dEff x.lam bStop = M * L := rfl
    rw [hbound_eq]
    calc Kil * (M * L) + dijQueryCost + 240
        = Kil * L * M + (dijQueryCost + 240) * 1 := by ring
      _ ≤ Kil * L * M + (dijQueryCost + 240) * (L * M) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left _ hLM) _
      _ = (Kil + dijQueryCost + 240) * L * M := by ring
  sep_step
  · -- `side == 0`
    have hside_eq : side = 0 := hcond
    subst hside_eq
    have hfwd : x.G.degSum Bout ≤ x.G.degSum Bin := hside_iff.1 rfl
    have hdone1 : gs1.done = true := (hside0 rfl).1
    have hacc_eq : gs1.core.accesses = x.G.degSum Bout := hgs1.done_accesses_eq hdone1
    have hdegB_le : x.G.degSum Bout ≤ x.G.degSum x.A := Finset.sum_le_sum_of_subset (outBall_subset_of_mem huA)
    sep_step from (x.G.n, graphWAdj x.G, gs1.core)
    have hdegB_lt_w : x.G.degSum Bout < 2 ^ w := by
      have : x.G.degSum Bout ≤ 2 * x.G.m := le_trans hdegB_le hdegA_le
      have : 2 * x.G.m ≤ (2 * x.G.m) * (2 * x.G.m) := Nat.le_mul_self _
      omega
    have hdegA_lt_w : x.G.degSum x.A < 2 ^ w := by
      have : 2 * x.G.m ≤ (2 * x.G.m) * (2 * x.G.m) := Nat.le_mul_self _
      omega
    sep_step from (x.G.degSum Bout, x.G.degSum x.A, x.lam)
    have hisC1_01 : isC1 = 0 ∨ isC1 = 1 := by assumption
    have hisC1_iff : isC1 = 1 ↔ (x.G.degSum Bout : ℝ) < (1 - eps (x.lam : ℝ)) * (x.G.degSum x.A : ℝ) := by
      assumption
    sep_step
    sep_apply lists_le_sparseSet hss
    sep_apply (show Assn.list x.c.ctx (x.c.toList x.G x.dEff x.lam) *
      wadjNat x.c.oG x.c.bG x.c.wtG x.G * wadjNat x.c.oRev x.c.bRev x.c.wtRev x.Grev =
      pcReadOnly x.c x.G x.Grev x.dEff x.lam from rfl)
    have hbr_cases : isC1 = 0 ∨ isC1 = 1 ∨ isC1 = 2 ∨ isC1 = 3 := by omega
    have hbr0 : isC1 = 0 → gs1.done = true ∧ x.G.degSum Bout ≤ x.G.degSum Bin ∧
        ¬ ((x.G.degSum Bout : ℝ) < (1 - eps (x.lam : ℝ)) * (x.G.degSum x.A : ℝ)) := fun h =>
      ⟨hdone1, hfwd, fun hc => by have := hisC1_iff.2 hc; omega⟩
    have hbr1 : isC1 = 1 → gs1.done = true ∧ x.G.degSum Bout ≤ x.G.degSum Bin ∧
        (x.G.degSum Bout : ℝ) < (1 - eps (x.lam : ℝ)) * (x.G.degSum x.A : ℝ) := fun h =>
      ⟨hdone1, hfwd, hisC1_iff.1 h⟩
    have hbr2 : isC1 = 2 → gs2.done = true ∧ ¬ (x.G.degSum Bout ≤ x.G.degSum Bin) ∧
        ¬ ((x.G.degSum Bin : ℝ) < (1 - eps (x.lam : ℝ)) * (x.G.degSum x.A : ℝ)) := fun h => by omega
    have hbr3 : isC1 = 3 → gs2.done = true ∧ ¬ (x.G.degSum Bout ≤ x.G.degSum Bin) ∧
        (x.G.degSum Bin : ℝ) < (1 - eps (x.lam : ℝ)) * (x.G.degSum x.A : ℝ) := fun h => by omega
    let out : GrowBranchOut := ⟨gs1, gs2⟩
    refine SE.ret (EvalsTo.reg _) rfl rfl ?_
    refine le_trans ?_ (Assn.mul_le_mul_of_le (Assn.le_iSup_of out le_rfl) le_rfl)
    dsimp only [argRegs, List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.getD_some, Expr.size, out]
    have hadd0 : 0 + 0 + isC1 = isC1 := by omega
    rw [hadd0]
    sep_entail
  · -- `side == 1`
    have hside_eq : side = 1 := by omega
    subst hside_eq
    have hbwd : ¬ (x.G.degSum Bout ≤ x.G.degSum Bin) := fun h => by have := hside_iff.2 h; omega
    have hdone2 : gs2.done = true := (hside1 rfl).1
    have hacc_eq : gs2.core.accesses = x.G.degSum Bin := by
      have h1 := hgs2.done_accesses_eq hdone2
      have hrev_b : outBall x.G.reverse x.A x.u (x.dEff : ℝ)
          (stopOut x.G.reverse x.A x.u x.dEff x.lam bStop) = Bin := by
        rw [stopOut_reverse hGval, outBall_reverse hGval]
      rw [hrev_b, x.G.degSum_reverse Bin] at h1
      exact h1
    have hdegB_le : x.G.degSum Bin ≤ x.G.degSum x.A := Finset.sum_le_sum_of_subset (inBall_subset_of_mem huA)
    sep_step from (x.G.n, graphWAdj x.Grev, gs2.core)
    have hdegB_lt_w : x.G.degSum Bin < 2 ^ w := by
      have : x.G.degSum Bin ≤ 2 * x.G.m := le_trans hdegB_le hdegA_le
      have : 2 * x.G.m ≤ (2 * x.G.m) * (2 * x.G.m) := Nat.le_mul_self _
      omega
    have hdegA_lt_w : x.G.degSum x.A < 2 ^ w := by
      have : 2 * x.G.m ≤ (2 * x.G.m) * (2 * x.G.m) := Nat.le_mul_self _
      omega
    sep_step from (x.G.degSum Bin, x.G.degSum x.A, x.lam)
    have hisC1_01 : isC1 = 0 ∨ isC1 = 1 := by assumption
    have hisC1_iff : isC1 = 1 ↔ (x.G.degSum Bin : ℝ) < (1 - eps (x.lam : ℝ)) * (x.G.degSum x.A : ℝ) := by
      assumption
    sep_step
    sep_apply lists_le_sparseSet hss
    sep_apply (show Assn.list x.c.ctx (x.c.toList x.G x.dEff x.lam) *
      wadjNat x.c.oG x.c.bG x.c.wtG x.G * wadjNat x.c.oRev x.c.bRev x.c.wtRev x.Grev =
      pcReadOnly x.c x.G x.Grev x.dEff x.lam from rfl)
    have hbr_cases : 1 + 1 + isC1 = 0 ∨ 1 + 1 + isC1 = 1 ∨ 1 + 1 + isC1 = 2 ∨ 1 + 1 + isC1 = 3 := by omega
    have hbr0 : 1 + 1 + isC1 = 0 → gs1.done = true ∧ x.G.degSum Bout ≤ x.G.degSum Bin ∧
        ¬ ((x.G.degSum Bout : ℝ) < (1 - eps (x.lam : ℝ)) * (x.G.degSum x.A : ℝ)) := fun h => by omega
    have hbr1 : 1 + 1 + isC1 = 1 → gs1.done = true ∧ x.G.degSum Bout ≤ x.G.degSum Bin ∧
        (x.G.degSum Bout : ℝ) < (1 - eps (x.lam : ℝ)) * (x.G.degSum x.A : ℝ) := fun h => by omega
    have hbr2 : 1 + 1 + isC1 = 2 → gs2.done = true ∧ ¬ (x.G.degSum Bout ≤ x.G.degSum Bin) ∧
        ¬ ((x.G.degSum Bin : ℝ) < (1 - eps (x.lam : ℝ)) * (x.G.degSum x.A : ℝ)) := fun h =>
      ⟨hdone2, hbwd, fun hc => by have := hisC1_iff.2 hc; omega⟩
    have hbr3 : 1 + 1 + isC1 = 3 → gs2.done = true ∧ ¬ (x.G.degSum Bout ≤ x.G.degSum Bin) ∧
        (x.G.degSum Bin : ℝ) < (1 - eps (x.lam : ℝ)) * (x.G.degSum x.A : ℝ) := fun h =>
      ⟨hdone2, hbwd, hisC1_iff.1 (by omega)⟩
    let out : GrowBranchOut := ⟨gs1, gs2⟩
    refine SE.ret (EvalsTo.reg _) rfl rfl ?_
    refine le_trans ?_ (Assn.mul_le_mul_of_le (Assn.le_iSup_of out le_rfl) le_rfl)
    dsimp only [argRegs, List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.getD_some, Expr.size, out]
    sep_entail

/-! ## The recursive `PathCover` procedure `pcRec` -/

/-- Recursive `PathCover(A)` procedure on the word RAM. -/
wram_def pcRec (firstVertP base1P growBranchP c1FwdP c2FwdP c1BwdP c2BwdP : ℕ)
    (ctx, state, ssBase, lenA, degA, framePtr) {
  if lenA == 0 {
    return 0
  } else {
    u := firstVertP(ctx, ssBase)
    if lenA == 1 {
      x := base1P(ctx, state, u)
      return 0
    } else {
      br := growBranchP(ctx, ssBase, degA, u)
      if br == 0 {
        x := c2FwdP(ctx, state, ssBase, lenA, degA, framePtr, u)
      } else {
        if br == 1 {
          x := c1FwdP(ctx, state, ssBase, lenA, degA, framePtr)
        } else {
          if br == 2 {
            x := c2BwdP(ctx, state, ssBase, lenA, degA, framePtr, u)
          } else {
            x := c1BwdP(ctx, state, ssBase, lenA, degA, framePtr)
          }
        }
      }
      return 0
    }
  }
}

private def pcRecSpecEq (w K N : ℕ) : Spec PcRecIn where
  pre := fun x args =>
    ⌜args = [x.c.ctx, x.state, x.ssBase, x.A.card, x.G.degSum x.A, x.framePtr] ∧
      PcRecPrePure w K x args ∧ x.A.card = N⌝ *
    pcReadOnly x.c x.G x.Grev x.dEff x.lam *
    pcScratch x.c x.G.n *
    pcArena x.c x.nCap x.mCap x.state x.pis0 x.nexts0 x.heads0 x.tails0 x.reps0 x.edges0 x.tankPtr0 *
    sparseSet x.ssBase x.G.n x.A *
    Assn.list x.framePtr (List.replicate (x.A.card * (3 * x.G.n)) 0) *
    Assn.list x.tankPtr0 (List.replicate x.tankRem0 0) *
    Assn.credits (x.budget : ℤ)
  post := (pcRecSpec w K).post

attribute [local irreducible] wadjNat offsets targets wTargetsNat outAdj dijState sparseSet pcReadOnly pcArena in
private theorem pcRec_step_eq {w K N : ℕ} {p : Program}
    {f firstVertP base1P growBranchP c1FwdP c2FwdP c1BwdP c2BwdP Kbo Kgb : ℕ}
    (hp : p.procs[f]? = some (pcRec firstVertP base1P growBranchP c1FwdP c2FwdP c1BwdP c2BwdP))
    (hfv : Meets w p firstVertP ((pcFirstVertSpec w).withCost fun _ _ => 40))
    (hbo : Meets w p base1P ((pcBaseOneWrapSpec w).withCost fun x _ => Kbo * (x.G.outDeg x.u + 1) + 120))
    (hgb : Meets w p growBranchP ((pcGrowBranchSpec w).withCost fun x _ =>
      let bStop := x.lam + 9 * Nat.clog 2 x.G.n
      let Bout := outBall x.G x.A x.u (x.dEff : ℝ) (stopOut x.G x.A x.u x.dEff x.lam bStop)
      let Bin := inBall x.G x.A x.u (x.dEff : ℝ) (stopIn x.G x.A x.u x.dEff x.lam bStop)
      Kgb * (Nat.log 2 x.G.n + 1) * (min (x.G.degSum Bout) (x.G.degSum Bin) + 1)))
    (hc1f : Meets w p c1FwdP (pcCase1FwdSpec w K (Kgb + 160) N))
    (hc2f : Meets w p c2FwdP (pcCase2FwdSpec w K (Kgb + 160) N))
    (hc1b : Meets w p c1BwdP (pcCase1BwdSpec w K (Kgb + 160) N))
    (hc2b : Meets w p c2BwdP (pcCase2BwdSpec w K (Kgb + 160) N))
    (hK_base : Kbo + Kgb + 300 ≤ K) :
    Meets w p f (pcRecSpecEq w K N) := by
  sep_enter r with hpre hcardN
  by_cases _hTrue : True
  · have hctxV := hpre.2.1
    have hAsub := hpre.2.2.1
    have hnext_len := hpre.2.2.2.1
    have hrep_len := hpre.2.2.2.2.1
    have hvb0 := hpre.2.2.2.2.2.1
    have hbuck_lt0 := hpre.2.2.2.2.2.2.1
    have hbuck_nil0 := hpre.2.2.2.2.2.2.2.1
    have hss_lt := hpre.2.2.2.2.2.2.2.2.1
    have hboundAll := hpre.2.2.2.2.2.2.2.2.2.2.2
    have hGval : r.G.IsValid := hctxV.1
    have hGnn : r.G.IsNonneg := hctxV.2.1
    have hw1 : 1 < 2 ^ w := hctxV.2.2.2.2.2.2.2.2.1
    have hd_nn : (0 : ℝ) ≤ (r.dEff : ℝ) := Nat.cast_nonneg r.dEff
    have hlam1 : 1 ≤ r.lam := by have := hctxV.lam_ge_10000; omega
    have hlam_pos : (0 : ℝ) < (r.lam : ℝ) := hctxV.lam_pos_real
    set chBase : PathCoverChoices r.G (r.dEff : ℝ) (r.lam : ℝ) :=
      (exists_pathCoverChoices hGnn (r.dEff : ℝ) (r.lam : ℝ)).some
    let chsBase : List ℕ → PathCoverChoices r.G (r.dEff : ℝ) (r.lam : ℝ) := fun _ => chBase
    sep_step
    · -- Base case `|A| = 0` (`A = ∅`)
      have hA_emp : r.A = ∅ := Finset.card_eq_zero.1 hcond
      have hpc0 : pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) chsBase [] r.A = compactInduce r.G ∅ ∅ := by
        rw [hA_emp, pathCoverAt]; simp
      let out0 : PcRecOut r.G r.dEff r.lam := {
        chs := chsBase, σ := id, newPis := [], nexts1 := r.nexts0,
        heads1 := r.heads0, tails1 := r.tails0, reps1 := r.reps0,
        buckets1 := r.buckets0, newEdges := [], tankUsed := 0 }
      have hpost0 : PcRecPostPure K r
          [r.c.ctx, r.state, r.ssBase, r.A.card, r.G.degSum r.A, r.framePtr] 0 out0 := by
        refine ⟨rfl, rfl, ?_, hnext_len, hvb0, ?_, fun _ _ _ => rfl, Nat.zero_le _⟩
        · rw [hpc0, hA_emp]; exact arenaSlice_empty r.G r.pis0.length r.buckets0 hrep_len
        · simpa [out0] using hbuck_lt0
      sep_apply (show pcArena r.c r.nCap r.mCap r.state r.pis0 r.nexts0 r.heads0 r.tails0 r.reps0 r.edges0 r.tankPtr0 =
        pcArena r.c r.nCap r.mCap r.state (r.pis0 ++ out0.newPis) out0.nexts1 out0.heads1 out0.tails1
          out0.reps1 (r.edges0 ++ out0.newEdges) (r.tankPtr0 + out0.tankUsed) by simp [out0])
      sep_apply (show Assn.list r.tankPtr0 (List.replicate r.tankRem0 0) =
        Assn.list (r.tankPtr0 + out0.tankUsed) (List.replicate (r.tankRem0 - out0.tankUsed) 0) by simp [out0])
      refine SE.ret (EvalsTo.const (by omega)) rfl rfl ?_
      refine le_trans ?_ (Assn.mul_le_mul_of_le (Assn.le_iSup_of out0 le_rfl) le_rfl)
      dsimp only [argRegs, List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.getD_some, Expr.size]
      sep_entail
      · have hbud := (hboundAll chsBase).2.2.2
        have hchg : pcRecCharge K r.G r.dEff r.lam chsBase r.A = K * (Nat.log 2 r.G.n + 1) := by
          rw [hA_emp]; exact pcRecCharge_empty ..
        have hK_le : K ≤ K * (Nat.log 2 r.G.n + 1) :=
          Nat.le_mul_of_pos_right K (show 0 < Nat.log 2 r.G.n + 1 by omega)
        dsimp only [out0]
        omega
    · -- `|A| ≥ 1`: read pivot `u := firstVertP(ctx, ssBase)`
      have hcard1 : 1 ≤ r.A.card := by omega
      let fvIn : FirstVertIn := ⟨r.G, r.Grev, r.dEff, r.lam, r.nCap, r.mCap, r.c, r.ssBase, r.A⟩
      sep_step from fvIn
      have huA : u ∈ r.A := by assumption
      have hu_lt : u < r.G.n := Finset.mem_range.1 (hAsub huA)
      sep_step
      · -- Base case `|A| = 1` (`A = {u}`)
        have hA_sing : r.A = {u} := (Finset.card_eq_one.1 hcond_1).elim fun v hv => by
          have : u = v := Finset.mem_singleton.1 (hv ▸ huA); subst this; exact hv
        have hpc1 : pathCoverAt r.G (r.dEff : ℝ) (r.lam : ℝ) chsBase [] r.A = compactInduce r.G {u} {u} := by
          rw [hA_sing, pathCoverAt]; simp
        have hbound1 := hboundAll chsBase
        have hpis_lt : r.pis0.length < r.nCap := by
          have h1 := hbound1.1; rw [hpc1] at h1
          have hgn : (compactInduce r.G {u} {u}).graph.n = 1 := by
            simp [compactInduce, Finset.sort_singleton]
          omega
        have hmcap_le : r.edges0.length + (selfLoopEdges r.G u r.pis0.length (r.G.outDeg u)).length ≤ r.mCap := by
          have h1 := hbound1.2.1; rw [hpc1] at h1
          have hperm := (selfLoopEdges_full_perm hGval hGnn hu_lt (x := r.pis0.length)).length_eq
          simp only [List.length_map] at hperm
          change r.edges0.length + (compactInduce r.G {u} {u}).graph.edges.length ≤ r.mCap at h1
          omega
        let boIn : BaseOneWrapIn := ⟨r.G, r.Grev, r.dEff, r.lam, r.nCap, r.mCap, r.c, r.state,
          r.pis0, r.nexts0, r.heads0, r.tails0, r.reps0, r.buckets0, r.edges0, r.tankPtr0, u⟩
        sep_step from boIn
        set k := r.pis0.length
        set t := r.tails0.getD u 0
        set nexts1 := addVertNexts r.nexts0 t k
        set heads1 := if t = 0 then r.heads0.set u (k + 1) else r.heads0
        set tails1 := r.tails0.set u (k + 1)
        set buckets1 := Function.update r.buckets0 u (r.buckets0 u ++ [k])
        set newEdges1 := selfLoopEdges r.G u k (r.G.outDeg u)
        have hvb1 : ValidBuckets r.G.n nexts1 heads1 tails1 buckets1 := by assumption
        have hblt1 : ∀ v < r.G.n, ∀ z ∈ buckets1 v, z < k + 1 := by assumption
        have hpres1 : ∀ z < k, (∀ y ∈ r.buckets0 u, z ≠ y) → nexts1.getD z 0 = r.nexts0.getD z 0 := by
          assumption
        let out1 : PcRecOut r.G r.dEff r.lam := {
          chs := chsBase, σ := id, newPis := [u], nexts1 := nexts1,
          heads1 := heads1, tails1 := tails1, reps1 := r.reps0.set u k,
          buckets1 := buckets1, newEdges := newEdges1, tankUsed := 0 }
        have hpost1 : PcRecPostPure K r
            [r.c.ctx, r.state, r.ssBase, r.A.card, r.G.degSum r.A, r.framePtr] 0 out1 := by
          refine ⟨rfl, rfl, ?_, by simp [out1, nexts1, hnext_len], hvb1, ?_, ?_, Nat.zero_le _⟩
          · rw [hpc1, hA_sing]; exact arenaSlice_singleton hGval hGnn hu_lt (hbuck_nil0 u huA) hrep_len
          · intro v hv z hz; have := hblt1 v hv z hz; simp only [out1, List.length_append, List.length_singleton]; exact this
          · intro z hz hnot; exact hpres1 z hz fun y hy heq => hnot u huA (heq ▸ hy)
        sep_apply (show Assn.list r.tankPtr0 (List.replicate r.tankRem0 0) =
          Assn.list (r.tankPtr0 + out1.tankUsed) (List.replicate (r.tankRem0 - out1.tankUsed) 0) by simp [out1])
        sep_apply (show pcArena r.c r.nCap r.mCap r.state (r.pis0 ++ [u]) nexts1 heads1 tails1
            (r.reps0.set u k) (r.edges0 ++ newEdges1) r.tankPtr0 =
          pcArena r.c r.nCap r.mCap r.state (r.pis0 ++ out1.newPis) out1.nexts1 out1.heads1 out1.tails1
            out1.reps1 (r.edges0 ++ out1.newEdges) (r.tankPtr0 + out1.tankUsed) by simp [out1])
        refine SE.ret (EvalsTo.const (by omega)) rfl rfl ?_
        refine le_trans ?_ (Assn.mul_le_mul_of_le (Assn.le_iSup_of out1 le_rfl) le_rfl)
        dsimp only [argRegs, List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.getD_some, Expr.size, boIn, fvIn]
        sep_entail
        · have hbud := hbound1.2.2.2
          have hchg : pcRecCharge K r.G r.dEff r.lam chsBase r.A =
              K * (Nat.log 2 r.G.n + 1) * (r.G.deg u + 1) := by
            rw [hA_sing]; exact pcRecCharge_singleton ..
          have hout_le : r.G.outDeg u ≤ r.G.deg u := by unfold Graph.deg; omega
          have hlog : 1 ≤ Nat.log 2 r.G.n + 1 := show 1 ≤ Nat.log 2 r.G.n + 1 by omega
          have hc1 : Kbo * (r.G.outDeg u + 1) + 200 ≤ K * (r.G.deg u + 1) := by
            have h1 : Kbo * (r.G.outDeg u + 1) ≤ Kbo * (r.G.deg u + 1) := Nat.mul_le_mul_left _ (by omega)
            have h2 : 200 ≤ 200 * (r.G.deg u + 1) := Nat.le_mul_of_pos_right 200 (by omega)
            have h3 : (Kbo + 200) * (r.G.deg u + 1) ≤ K * (r.G.deg u + 1) :=
              Nat.mul_le_mul_right _ (by omega)
            have hexp : (Kbo + 200) * (r.G.deg u + 1) = Kbo * (r.G.deg u + 1) + 200 * (r.G.deg u + 1) := by ring
            omega
          have hc2 : K * (r.G.deg u + 1) ≤ K * (Nat.log 2 r.G.n + 1) * (r.G.deg u + 1) := by
            have := Nat.mul_le_mul_left K hlog
            exact le_trans (by simp) (Nat.mul_le_mul_right (r.G.deg u + 1) this)
          dsimp only [out1]
          omega
      · -- Recursive case `|A| ≥ 2`
        have hcard2 : 2 ≤ r.A.card := by omega
        sep_apply (show pcScratch r.c r.G.n =
          Assn.list r.c.st1 (List.replicate (dijStateSize r.G.n) 0) *
          Assn.list r.c.st2 (List.replicate (dijStateSize r.G.n) 0) *
          Assn.list r.c.md (List.replicate 6 0) *
          Assn.list r.c.tmpMark (List.replicate r.G.n 0) *
          Assn.list r.c.tmpMark2 (List.replicate r.G.n 0) *
          Assn.list r.c.parOut (List.replicate r.G.n 0) *
          Assn.list r.c.parIn (List.replicate r.G.n 0) from rfl)
        let gbIn : GrowBranchIn := ⟨r.G, r.Grev, r.dEff, r.lam, r.nCap, r.mCap, r.c, r.ssBase, r.A, u⟩
        sep_step from gbIn
        rename GrowBranchOut => gb
        set bStop := r.lam + 9 * Nat.clog 2 r.G.n
        set Bout := outBall r.G r.A u (r.dEff : ℝ) (stopOut r.G r.A u r.dEff r.lam bStop)
        set Bin := inBall r.G r.A u (r.dEff : ℝ) (stopIn r.G r.A u r.dEff r.lam bStop)
        have hgs1 : GrowSideInv r.G (graphWAdj r.G) r.A u r.dEff r.lam bStop gb.gs1 := by assumption
        have hgs2 : GrowSideInv r.G.reverse (graphWAdj r.Grev) r.A u r.dEff r.lam bStop gb.gs2 := by assumption
        have hacc1_le : gb.gs1.core.accesses ≤ min (r.G.degSum Bout) (r.G.degSum Bin) := by assumption
        have hacc2_le : gb.gs2.core.accesses ≤ min (r.G.degSum Bout) (r.G.degSum Bin) := by assumption
        have hbr_cases : br = 0 ∨ br = 1 ∨ br = 2 ∨ br = 3 := by assumption
        have hbr0 : br = 0 → gb.gs1.done = true ∧ r.G.degSum Bout ≤ r.G.degSum Bin ∧
            ¬ ((r.G.degSum Bout : ℝ) < (1 - eps (r.lam : ℝ)) * (r.G.degSum r.A : ℝ)) := by assumption
        have hbr1 : br = 1 → gb.gs1.done = true ∧ r.G.degSum Bout ≤ r.G.degSum Bin ∧
            (r.G.degSum Bout : ℝ) < (1 - eps (r.lam : ℝ)) * (r.G.degSum r.A : ℝ) := by assumption
        have hbr2 : br = 2 → gb.gs2.done = true ∧ ¬ (r.G.degSum Bout ≤ r.G.degSum Bin) ∧
            ¬ ((r.G.degSum Bin : ℝ) < (1 - eps (r.lam : ℝ)) * (r.G.degSum r.A : ℝ)) := by assumption
        have hbr3 : br = 3 → gb.gs2.done = true ∧ ¬ (r.G.degSum Bout ≤ r.G.degSum Bin) ∧
            (r.G.degSum Bin : ℝ) < (1 - eps (r.lam : ℝ)) * (r.G.degSum r.A : ℝ) := by assumption
        set logN := Nat.log 2 r.G.n + 1
        set cGB := Kgb * logN * (min (r.G.degSum Bout) (r.G.degSum Bin) + 1)
        set preCost := cGB + 160
        have hlogN : 1 ≤ logN := show 1 ≤ Nat.log 2 r.G.n + 1 by omega
        have hpre_le_min : preCost ≤ (Kgb + 160) * logN * (min (r.G.degSum Bout) (r.G.degSum Bin) + 1) := by
          set M := min (r.G.degSum Bout) (r.G.degSum Bin) + 1
          have hM : 1 ≤ M := by omega
          have h160 : 160 ≤ 160 * logN * M := le_mul_log_S hlogN hM
          have hexp : (Kgb + 160) * logN * M = Kgb * logN * M + 160 * logN * M := by ring
          have hpre_eq : preCost = Kgb * logN * M + 160 := rfl
          omega
        -- Prove `preCost ≤ r.budget` (using any root choice with pivot `u`)
        obtain ⟨chR, hpivR⟩ : ∃ ch : PathCoverChoices r.G (r.dEff : ℝ) (r.lam : ℝ), ch.pivot r.A = u :=
          ⟨mkRootChoice hGnn (r.dEff : ℝ) (r.lam : ℝ) r.A u huA,
           mkRootChoice_pivot hGnn (r.dEff : ℝ) (r.lam : ℝ) r.A u huA⟩
        have hstopO : stopOut r.G r.A u r.dEff r.lam bStop = iOut r.G r.A u (r.dEff : ℝ) (r.lam : ℝ) :=
          stopOut_eq_iOut hlam1
        have hstopI : stopIn r.G r.A u r.dEff r.lam bStop = iIn r.G r.A u (r.dEff : ℝ) (r.lam : ℝ) :=
          stopIn_eq_iIn hlam1
        have hpre_le_bud : preCost ≤ r.budget := by
          have hb := (hboundAll (fun _ => chR)).2.2.2
          have hscan_ge : min (r.G.degSum Bout) (r.G.degSum Bin) ≤
              pathCoverScanWorkAt r.G (r.dEff : ℝ) (r.lam : ℝ) (fun _ => chR) [] r.A := by
            have h0 : r.A.card ≠ 0 := by omega
            have h1 : r.A.card ≠ 1 := by omega
            conv_rhs => rw [pathCoverScanWorkAt]
            simp only [h0, h1, ↓reduceIte, hpivR]
            dsimp only [Bout, Bin]
            rw [hstopO, hstopI]
            split_ifs <;> omega
          have hcalls_ge : 1 ≤ pathCoverCallsAt r.G (r.dEff : ℝ) (r.lam : ℝ) (fun _ => chR) [] r.A := by
            have h0 : r.A.card ≠ 0 := by omega
            have h1 : r.A.card ≠ 1 := by omega
            conv_rhs => rw [pathCoverCallsAt]
            simp only [h0, h1, ↓reduceIte]
            split_ifs <;> omega
          have hmulK : (Kgb + 160) * logN * (min (r.G.degSum Bout) (r.G.degSum Bin) + 1) ≤
              K * logN * (pathCoverWorkAt r.G (r.dEff : ℝ) (r.lam : ℝ) (fun _ => chR) [] r.A +
                pathCoverCallsAt r.G (r.dEff : ℝ) (r.lam : ℝ) (fun _ => chR) [] r.A) := by
            have h1 : (Kgb + 160) * logN ≤ K * logN := Nat.mul_le_mul_right _ (by omega)
            have h2 : min (r.G.degSum Bout) (r.G.degSum Bin) + 1 ≤
                pathCoverWorkAt r.G (r.dEff : ℝ) (r.lam : ℝ) (fun _ => chR) [] r.A +
                pathCoverCallsAt r.G (r.dEff : ℝ) (r.lam : ℝ) (fun _ => chR) [] r.A := by
              unfold pathCoverWorkAt; omega
            exact Nat.mul_le_mul h1 h2
          unfold pcRecCharge at hb
          dsimp only [logN] at hpre_le_min hmulK
          omega
        sep_step
        · -- `br == 0`: Case 2 forward
          obtain ⟨hdone1, hfwd, hcase2⟩ := hbr0 hcond_2
          have hpre_O : preCost ≤ (Kgb + 160) * logN * (r.G.degSum Bout + 1) :=
            le_trans hpre_le_min (Nat.mul_le_mul_left _ (by omega))
          let cIn : Case2FwdIn := ⟨r, u, gb.gs1, gb.gs2, preCost⟩
          sep_step from cIn
          rename PcRecOut _ _ _ => outAll
          have hout_post : PcRecPostPure K r
              [r.c.ctx, r.state, r.ssBase, r.A.card, r.G.degSum r.A, r.framePtr] x outAll := by assumption
          have hx0 : x = 0 := hout_post.2.1
          have hout_post0 : PcRecPostPure K r
              [r.c.ctx, r.state, r.ssBase, r.A.card, r.G.degSum r.A, r.framePtr] 0 outAll := hx0 ▸ hout_post
          refine SE.ret (EvalsTo.const (by omega)) rfl rfl ?_
          refine le_trans ?_ (Assn.mul_le_mul_of_le (Assn.le_iSup_of outAll le_rfl) le_rfl)
          dsimp only [argRegs, List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
            Option.getD_some, Expr.size, fvIn, gbIn, cIn]
          sep_entail
        · sep_step
          · -- `br == 1`: Case 1 forward
            obtain ⟨hdone1, hfwd, hcase1⟩ := hbr1 hcond_3
            have hpre_O : preCost ≤ (Kgb + 160) * logN * (r.G.degSum Bout + 1) :=
              le_trans hpre_le_min (Nat.mul_le_mul_left _ (by omega))
            have hacc1_O : gb.gs1.core.accesses ≤ r.G.degSum Bout := le_trans hacc1_le (min_le_left _ _)
            have hacc2_O : gb.gs2.core.accesses ≤ r.G.degSum Bout := le_trans hacc2_le (min_le_left _ _)
            let cIn : Case1FwdIn := ⟨r, u, gb.gs1, gb.gs2, preCost⟩
            sep_step from cIn
            rename PcRecOut _ _ _ => outAll
            have hout_post : PcRecPostPure K r
                [r.c.ctx, r.state, r.ssBase, r.A.card, r.G.degSum r.A, r.framePtr] x outAll := by assumption
            have hx0 : x = 0 := hout_post.2.1
            have hout_post0 : PcRecPostPure K r
                [r.c.ctx, r.state, r.ssBase, r.A.card, r.G.degSum r.A, r.framePtr] 0 outAll := hx0 ▸ hout_post
            refine SE.ret (EvalsTo.const (by omega)) rfl rfl ?_
            refine le_trans ?_ (Assn.mul_le_mul_of_le (Assn.le_iSup_of outAll le_rfl) le_rfl)
            dsimp only [argRegs, List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
              Option.getD_some, Expr.size, fvIn, gbIn, cIn]
            sep_entail
          · sep_step
            · -- `br == 2`: Case 2 backward
              obtain ⟨hdone2, hbwd, hcase2⟩ := hbr2 hcond_4
              have hpre_I : preCost ≤ (Kgb + 160) * logN * (r.G.degSum Bin + 1) :=
                le_trans hpre_le_min (Nat.mul_le_mul_left _ (by omega))
              let cIn : Case2FwdIn := ⟨r, u, gb.gs1, gb.gs2, preCost⟩
              sep_step from cIn
              rename PcRecOut _ _ _ => outAll
              have hout_post : PcRecPostPure K r
                  [r.c.ctx, r.state, r.ssBase, r.A.card, r.G.degSum r.A, r.framePtr] x outAll := by assumption
              have hx0 : x = 0 := hout_post.2.1
              have hout_post0 : PcRecPostPure K r
                  [r.c.ctx, r.state, r.ssBase, r.A.card, r.G.degSum r.A, r.framePtr] 0 outAll := hx0 ▸ hout_post
              refine SE.ret (EvalsTo.const (by omega)) rfl rfl ?_
              refine le_trans ?_ (Assn.mul_le_mul_of_le (Assn.le_iSup_of outAll le_rfl) le_rfl)
              dsimp only [argRegs, List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
                Option.getD_some, Expr.size, fvIn, gbIn, cIn]
              sep_entail
            · -- `br == 3`: Case 1 backward
              have hbr_3 : br = 3 := by omega
              obtain ⟨hdone2, hbwd, hcase1⟩ := hbr3 hbr_3
              have hpre_I : preCost ≤ (Kgb + 160) * logN * (r.G.degSum Bin + 1) :=
                le_trans hpre_le_min (Nat.mul_le_mul_left _ (by omega))
              have hacc1_I : gb.gs1.core.accesses ≤ r.G.degSum Bin := le_trans hacc1_le (min_le_right _ _)
              have hacc2_I : gb.gs2.core.accesses ≤ r.G.degSum Bin := le_trans hacc2_le (min_le_right _ _)
              let cIn : Case1BwdIn := ⟨r, u, gb.gs1, gb.gs2, preCost⟩
              sep_step from cIn
              rename PcRecOut _ _ _ => outAll
              have hout_post : PcRecPostPure K r
                  [r.c.ctx, r.state, r.ssBase, r.A.card, r.G.degSum r.A, r.framePtr] x outAll := by assumption
              have hx0 : x = 0 := hout_post.2.1
              have hout_post0 : PcRecPostPure K r
                  [r.c.ctx, r.state, r.ssBase, r.A.card, r.G.degSum r.A, r.framePtr] 0 outAll := hx0 ▸ hout_post
              refine SE.ret (EvalsTo.const (by omega)) rfl rfl ?_
              refine le_trans ?_ (Assn.mul_le_mul_of_le (Assn.le_iSup_of outAll le_rfl) le_rfl)
              dsimp only [argRegs, List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
                Option.getD_some, Expr.size, fvIn, gbIn, cIn]
              sep_entail
  · exact absurd trivial _hTrue

theorem pcRec_step {w K N : ℕ} {p : Program}
    {f firstVertP base1P growBranchP c1FwdP c2FwdP c1BwdP c2BwdP Kbo Kgb : ℕ}
    (hp : p.procs[f]? = some (pcRec firstVertP base1P growBranchP c1FwdP c2FwdP c1BwdP c2BwdP))
    (hfv : Meets w p firstVertP ((pcFirstVertSpec w).withCost fun _ _ => 40))
    (hbo : Meets w p base1P ((pcBaseOneWrapSpec w).withCost fun x _ => Kbo * (x.G.outDeg x.u + 1) + 120))
    (hgb : Meets w p growBranchP ((pcGrowBranchSpec w).withCost fun x _ =>
      let bStop := x.lam + 9 * Nat.clog 2 x.G.n
      let Bout := outBall x.G x.A x.u (x.dEff : ℝ) (stopOut x.G x.A x.u x.dEff x.lam bStop)
      let Bin := inBall x.G x.A x.u (x.dEff : ℝ) (stopIn x.G x.A x.u x.dEff x.lam bStop)
      Kgb * (Nat.log 2 x.G.n + 1) * (min (x.G.degSum Bout) (x.G.degSum Bin) + 1)))
    (hc1f : Meets w p c1FwdP (pcCase1FwdSpec w K (Kgb + 160) N))
    (hc2f : Meets w p c2FwdP (pcCase2FwdSpec w K (Kgb + 160) N))
    (hc1b : Meets w p c1BwdP (pcCase1BwdSpec w K (Kgb + 160) N))
    (hc2b : Meets w p c2BwdP (pcCase2BwdSpec w K (Kgb + 160) N))
    (hrec_below : Meets w p f ((pcRecSpec w K).below pcRecMeasure N))
    (hK_base : Kbo + Kgb + 300 ≤ K) :
    Meets w p f ((pcRecSpec w K).below pcRecMeasure (N + 1)) := by
  have heq := pcRec_step_eq hp hfv hbo hgb hc1f hc2f hc1b hc2b hK_base
  refine ⟨_, hp, fun r args => ?_⟩
  refine Tri.mono_pre (Tri.pure_pre fun hlt_succ => ?_) fun ρ => le_of_eq (mul_left_comm _ _ _)
  by_cases hltN : r.A.card < N
  · exact ((hrec_below.tri hp r args).mono_pre fun ρ =>
      le_trans (Assn.le_pure_mul hltN le_rfl) (le_of_eq (mul_left_comm _ _ _)))
  · have hcardN : r.A.card = N := by unfold pcRecMeasure at hlt_succ; omega
    refine (heq.tri hp r args).mono_pre fun ρ => ?_
    simp only [pcRecSpec, pcRecSpecEq]
    refine Assn.mul_le_mul_of_le le_rfl ?_
    simp only [mul_assoc]
    refine Assn.pure_mul_le.mpr fun hpre => ?_
    exact Assn.le_pure_mul ⟨hpre.1, hpre, hcardN⟩ le_rfl

/-! ## Module assembly and full recursion theorem `pcRec_meets_exists` -/

/-- Core recursive module (`pcFirstVert`, `pcBaseOneWrap`, `pcGrowBranch`, `midVertsFromM`, `pcRec`). -/
def pcRecCoreMod : Module String := ⟨[
  ("midVertsFromM", fun idx => midVertsFromM (idx "walkAncestors") (idx "setUnion")),
  ("pcFirstVert", fun _ => pcFirstVert),
  ("pcBaseOneWrap", fun idx => pcBaseOneWrap (idx "arenaBaseOne")),
  ("pcGrowBranch", fun idx =>
    pcGrowBranch (idx "dijGrowInterleave") (idx "dijAccesses") (idx "case1Test")),
  ("pcRec", fun idx =>
    pcRec (idx "pcFirstVert") (idx "pcBaseOneWrap") (idx "pcGrowBranch")
      (idx "pcCase1Fwd") (idx "pcCase2Fwd") (idx "pcCase1Bwd") (idx "pcCase2Bwd"))
]⟩

theorem pcRecCoreMod_noRand : pcRecCoreMod.NoRand := by
  unfold pcRecCoreMod
  wram_no_rand

/-- List of all modules required by `pcRec` (excluding `arrayMod`, which is shared with `Wram`
graph builders in `TopLevel.lean`). -/
def pcRecSubMods : List (Module String) :=
  [dijMod, dijGrowMod, setOpsMod, walkAncestorsMod, intTestsMod, sparseSetMod,
   arenaMod, arenaLayerMod, arenaMidMod, recSpecMod, caseHelpersMod,
   case1FwdMod, case1BwdMod, case2PrepMod, case2FwdMod, case2BwdMod, pcRecCoreMod]

/-- Bundled module of all `pcRec` procedures (depends only on `arrayMod` for `"copy"`). -/
def pcRecAllMod : Module String := ⟨pcRecSubMods.flatMap Module.procs⟩

private theorem setOpsMod_noRand : setOpsMod.NoRand := by
  unfold setOpsMod; wram_no_rand

private theorem walkAncestorsMod_noRand : walkAncestorsMod.NoRand := by
  unfold walkAncestorsMod; wram_no_rand

theorem pcRecAllMod_noRand : pcRecAllMod.NoRand := by
  intro q hq
  simp only [pcRecAllMod, pcRecSubMods, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with ⟨m, hm, hqm⟩
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact dijMod_noRand q hqm
  · exact dijGrowMod_noRand q hqm
  · exact setOpsMod_noRand q hqm
  · exact walkAncestorsMod_noRand q hqm
  · exact intTestsMod_noRand q hqm
  · exact sparseSetMod_noRand q hqm
  · exact arenaMod_noRand q hqm
  · exact arenaLayerMod_noRand q hqm
  · exact arenaMidMod_noRand q hqm
  · exact recSpecMod_noRand q hqm
  · exact caseHelpersMod_noRand q hqm
  · exact case1FwdMod_noRand q hqm
  · exact case1BwdMod_noRand q hqm
  · exact case2PrepMod_noRand q hqm
  · exact case2FwdMod_noRand q hqm
  · exact case2BwdMod_noRand q hqm
  · exact pcRecCoreMod_noRand q hqm

/-- Helper to extract placement of a constituent module by index (zero `whnf` on skipped modules). -/
private theorem placed_submod {p : Program} {idx : String → ℕ}
    (hp : pcRecAllMod.Placed p idx) (i : ℕ) (hi : i < pcRecSubMods.length) :
    (pcRecSubMods[i]'hi).Placed p idx :=
  fun n b h => hp n b (List.mem_flatMap.2 ⟨pcRecSubMods[i], List.getElem_mem hi, h⟩)

/-- Helper to extract a procedure placement from a module by index (zero `whnf` on skipped procs). -/
private theorem placed_proc {p : Program} {idx : String → ℕ} {m : Module String}
    (hp : m.Placed p idx) (i : ℕ) (hi : i < m.procs.length) :
    p.procs[idx (m.procs[i]'hi).1]? = some ((m.procs[i]'hi).2 idx) :=
  hp _ _ (List.getElem_mem hi)

public section

def kMk0 : ℕ := 25
def kCl0 : ℕ := 25
def kDf0 : ℕ := 150
def kIn0 : ℕ := 150
def kUn0 : ℕ := 210
def kWk0 : ℕ := 190
def kIl0 : ℕ := 5000
def kFin0 : ℕ := 2500
def kRd0 : ℕ := 4 * dijQueryCost + 200
def kGcl0 : ℕ := 1200
def kIns0 : ℕ := 150
def kDel0 : ℕ := 210
def kScl0 : ℕ := 50
def kDet0 : ℕ := 60
def kMrg0 : ℕ := 100
def kBo0 : ℕ := 200
def kRg0 : ℕ := 200
def kSc0 : ℕ := 35
def kBm0 : ℕ := 550

def kMrk0 : ℕ := kMk0 + kRg0 + kCl0 + 50
def kMrk20 : ℕ := 2 * kMk0 + kRg0 + 2 * kCl0 + 10
def kRo0 : ℕ := kRd0 + kGcl0 + dijQueryCost + 210
def kRi0 : ℕ := kRd0 + kGcl0 + dijQueryCost + 210
def kP0 : ℕ :=
  ((kFin0 + 120) + 4 * (2 * kRd0 + 2 * dijQueryCost + 260) + 40) +
    6 * (kGcl0 + 2 * kSc0 + 180) + 4 * (2 * (kIn0 + (2 * kWk0 + kUn0 + 45) + kCl0) + 220) + 80
def kGb0 : ℕ := kIl0 + dijQueryCost + 240

def kPre0 : ℕ := kGb0 + 160
def kSm0 : ℕ := kIns0 + kScl0 + 100
def kLg0 : ℕ := kDel0 + kIns0 + 100
def kS1f0 : ℕ := (4 * kDf0 + 2 * kLg0 + 120) + 4 * kBm0 + 250
def kS2f0 : ℕ := kDet0 + kSm0 + kMrg0
def kS1b0 : ℕ := (4 * kDf0 + 2 * kSm0 + 120) + 4 * kBm0 + 250
def kS2b0 : ℕ := 6 * kMrk20 + 3 * kUn0 + 3 * kDet0 + 400
def kPre2c1f0 : ℕ := kPre0 + 4 * kRo0 + 2 * (kSm0 + kDet0) + 200
def kC1f0 : ℕ := kPre2c1f0 + 2 * kLg0 + 2 * 330 + 2 * kMrg0 + 200
def kPre2c1b0 : ℕ := kPre0 + 4 * kRi0 + 2 * (kLg0 + kDet0) + 200
def kC1b0 : ℕ := kPre2c1b0 + 6 * kSm0 + 6 * kMrk0 + 2 * kMrg0 + 300
def kC2f0 : ℕ := kPre0 + kP0 + kS1f0 + 2 * kS2f0 + 12 * kMrk0 + 450
def kPre2c2b0 : ℕ := kPre0 + kP0 + kS1b0 + kS2b0 + 120
def kC2b0 : ℕ := kPre2c2b0 + 2 * kLg0 + 3 * 300 + 4 * kMrg0 + 360
def kBase0 : ℕ := kBo0 + kGb0 + 300

/-- Word-size-independent cost constant for `pcRec`. -/
def pcRecConst : ℕ := kC1f0 + kC1b0 + kC2f0 + kC2b0 + kBase0

end

/-- Bundled non-recursive `Meets` witnesses with fixed word-size-independent constants. -/
private structure PcNonRecCtx (w : ℕ) (p : Program) (idx : String → ℕ) where
  hdf : Meets w p (idx "setDiff") ((setDiffSpec w).withCost fun x _ => kDf0 * (x.2.1.card + x.2.2.card + 1))
  hun : Meets w p (idx "setUnion") ((setUnionSpec w).withCost fun x _ => kUn0 * (x.2.1.card + x.2.2.card + 1))
  hins : Meets w p (idx "ssInsertList") ((ssInsertListSpec w).withCost fun x _ => kIns0 * (x.2.2.2.length + 1))
  hdel : Meets w p (idx "ssDeleteList") ((ssDeleteListSpec w).withCost fun x _ => kDel0 * (x.2.2.2.length + 1))
  hscl : Meets w p (idx "ssClear") ((ssClearSpec w).withCost fun x _ => kScl0 * (x.2.card + 1))
  hdet : Meets w p (idx "arenaDetach") ((arenaDetachSpec w).withCost fun x _ => kDet0 * (x.2.2.2.length + 1))
  hmrg : Meets w p (idx "arenaMerge") ((arenaMergeSpec w).withCost fun x _ => kMrg0 * (x.2.2.2.2.2.1.length + 1))
  hif1 : Meets w p (idx "addInterFwd") ((addInterFwdSpec w).withCost fun x _ =>
    let Grev := x.1; let reps := x.2.2.2.2.2.2.1; let buckets := x.2.2.2.2.2.2.2.1
    let A := x.2.2.2.2.2.2.2.2.1; let xs := x.2.2.2.2.2.2.2.2.2.2.2.2
    330 * (xs.length + revDegPrefix Grev xs xs.length + (interFwdEdges Grev buckets A reps xs xs.length).length + 1))
  hmrk1 : Meets w p (idx "pcAddInterMarked") ((pcAddInterMarkedSpec w).withCost fun x _ =>
    let G := x.1
    let pis := x.2.2.2.1
    let forbs := x.2.2.2.2.2.2.2.1
    let nLo := x.2.2.2.2.2.2.2.2.2.2.1
    let nHi := x.2.2.2.2.2.2.2.2.2.2.2
    kMrk0 * (forbs.length + (nHi - nLo) + rangeOutDegSum G pis nLo (nHi - nLo) + 1))
  hro : Meets w p (idx "pcReadOutSide") ((pcReadOutSideSpec w).withCost fun x _ =>
    let Bout := outBall x.G x.A x.u (x.dEff : ℝ) (stopOut x.G x.A x.u x.dEff x.lam (x.lam + 9 * Nat.clog 2 x.G.n))
    kRo0 * (Bout.card + seenCard x.G.n x.gs1.core + seenCard x.G.n x.gs2.core + 1))
  hri : Meets w p (idx "pcReadInSide") ((pcReadInSideSpec w).withCost fun x _ =>
    let Bin := inBall x.G x.A x.u (x.dEff : ℝ) (stopIn x.G x.A x.u x.dEff x.lam (x.lam + 9 * Nat.clog 2 x.G.n))
    kRi0 * (Bin.card + seenCard x.G.n x.gs1.core + seenCard x.G.n x.gs2.core + 1))
  hc2fp : Meets w p (idx "pcCase2FwdPrep") ((pcCase2FwdPrepSpec w).withCost fun x _ =>
    let bStop := x.lam + 9 * Nat.clog 2 x.G.n
    let Bout := outBall x.G x.A x.u (x.dEff : ℝ) (stopOut x.G x.A x.u x.dEff x.lam bStop)
    let Bin := inBall x.G x.A x.u (x.dEff : ℝ) (stopIn x.G x.A x.u x.dEff x.lam bStop)
    kP0 * (Nat.log 2 x.G.n + 1) * (x.G.degSum Bout + x.G.degSum Bin + 1))
  hc2bm : Meets w p (idx "pcCase2BuildMidWrap") ((pcCase2BuildMidWrapSpec w).withCost fun x _ =>
    kBm0 * (x.midList.length + midDegPrefix x.G x.midList x.midList.length + x.mList.length + 1) + 150)
  hc2fs3 : Meets w p (idx "pcCase2FwdStage3") ((pcCase2FwdStage3Spec w).withCost fun x _ =>
    kMrk0 * (x.s1List.length + (x.pis.length - x.nMidHi) +
      rangeOutDegSum x.G x.pis x.nMidHi (x.pis.length - x.nMidHi) + 1) +
    kMrk0 * (x.bInL.length + (x.nMidHi - x.nMidLo) +
      rangeOutDegSum x.G x.pis x.nMidLo (x.nMidHi - x.nMidLo) + 1) + 160)
  hc2bp : Meets w p (idx "pcCase2BwdPrep") ((pcCase2BwdPrepSpec w).withCost fun x _ =>
    let bStop := x.lam + 9 * Nat.clog 2 x.G.n
    let Bout := outBall x.G x.A x.u (x.dEff : ℝ) (stopOut x.G x.A x.u x.dEff x.lam bStop)
    let Bin := inBall x.G x.A x.u (x.dEff : ℝ) (stopIn x.G x.A x.u x.dEff x.lam bStop)
    kP0 * (Nat.log 2 x.G.n + 1) * (x.G.degSum Bout + x.G.degSum Bin + 1))
  hc2bii : Meets w p (idx "pcCase2BwdInterInner") ((pcCase2BwdInterInnerSpec w).withCost fun x _ =>
    kMrk20 * (x.bOutL.length + x.bInL.length + (x.nMidHi - x.nMidLo) +
      rangeOutDegSum x.G x.pis x.nMidLo (x.nMidHi - x.nMidLo) + 1) + 180)
  hc2bud : Meets w p (idx "pcCase2BwdUnionDetach") ((pcCase2BwdUnionDetachSpec w).withCost fun x _ =>
    kUn0 * (x.Bout.card + x.Bin.card + 1) + kDet0 * ((x.Bout ∪ x.Bin).card + 1) + 160)
  hc2baif : Meets w p (idx "pcCase2BwdAddInterFwd") ((pcCase2BwdAddInterFwdSpec w).withCost fun x _ =>
    300 * (x.prevOutL.length + revDegPrefix x.Grev x.prevOutL x.prevOutL.length +
      (interFwdEdges x.Grev x.buckets x.A x.reps x.prevOutL x.prevOutL.length).length) + 160)
  hc2bmg : Meets w p (idx "pcCase2BwdMerge") ((pcCase2BwdMergeSpec w).withCost fun x _ =>
    kMrg0 * (x.uList.length + 1) + 90)
  hfv : Meets w p (idx "pcFirstVert") ((pcFirstVertSpec w).withCost fun _ _ => 40)
  hbow : Meets w p (idx "pcBaseOneWrap") ((pcBaseOneWrapSpec w).withCost fun x _ => kBo0 * (x.G.outDeg x.u + 1) + 120)
  hgb : Meets w p (idx "pcGrowBranch") ((pcGrowBranchSpec w).withCost fun x _ =>
    let bStop := x.lam + 9 * Nat.clog 2 x.G.n
    let Bout := outBall x.G x.A x.u (x.dEff : ℝ) (stopOut x.G x.A x.u x.dEff x.lam bStop)
    let Bin := inBall x.G x.A x.u (x.dEff : ℝ) (stopIn x.G x.A x.u x.dEff x.lam bStop)
    kGb0 * (Nat.log 2 x.G.n + 1) * (min (x.G.degSum Bout) (x.G.degSum Bin) + 1))

private structure PcDijGrowFixed (w : ℕ) (p : Program) (idx : String → ℕ) where
  hil : Meets w p (idx "dijGrowInterleave") ((dijGrowInterleaveSpec w).withCost fun x _ =>
    kIl0 * dijGrowInterleaveBound x.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1)
  hfin : Meets w p (idx "dijGrowFinish") ((dijGrowFinishSpec w).withCost fun x _ =>
    kFin0 * (Nat.log 2 x.1.n + 1) *
      (x.1.degSum (outBall x.1 x.2.2.2.1 x.2.2.2.2.1 (x.2.2.2.2.2.1 : ℝ)
        (stopOut x.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1)) + 1))
  hrd : Meets w p (idx "dijGrowRead") ((dijGrowReadSpec w).withCost fun x _ =>
    kRd0 * ((outBall x.1 x.2.2.1 x.2.2.2.1 (x.2.2.2.2.1 : ℝ)
      (stopOut x.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1)).card + 1))
  hgcl : Meets w p (idx "dijGrowCleanup") ((dijGrowCleanupSpec w).withCost fun x _ =>
    kGcl0 * (seenCard x.1 x.2.2.2.1 + seenCard x.1 x.2.2.2.2.1 + 1))

private theorem pcDijGrow_fixed {w : ℕ} {p : Program} {idx : String → ℕ}
    (hdgP : dijGrowMod.Placed p idx) (hdijP : dijMod.Placed p idx) :
    Nonempty (PcDijGrowFixed w p idx) := by
  have hm_start := dijStart_meets (w := w) (placed_proc hdijP 5 (by decide))
  have hm_hsz := dijHeapSize_meets (w := w) (placed_proc hdijP 6 (by decide))
  have hm_mk := dijMinKey_meets (w := w) (placed_proc hdijP 7 (by decide))
  have hm_sc := dijIsScanning_meets (w := w) (placed_proc hdijP 8 (by decide))
  have hm_sct := dijSettledCount_meets (w := w) (placed_proc hdijP 9 (by decide))
  have hm_acc := dijAccesses_meets (w := w) (placed_proc hdijP 10 (by decide))
  have hm_sat := dijSettledAt_meets (w := w) (placed_proc hdijP 11 (by decide))
  have hm_dat := dijDistAt_meets (w := w) (placed_proc hdijP 12 (by decide))
  have hm_pat := dijParAt_meets (w := w) (placed_proc hdijP 13 (by decide))
  have hsu := heapSiftUp_meets (w := w) (placed_proc hdijP 0 (by decide))
  have hm_step := dijStep_meets (w := w) (placed_proc hdijP 22 (by decide))
    (dijPopSettle_meets (placed_proc hdijP 16 (by decide))
      (heapPop_meets (placed_proc hdijP 4 (by decide))
        (heapSiftDown_meets (placed_proc hdijP 2 (by decide))
          (heapBestChild_meets (placed_proc hdijP 1 (by decide))))))
    (dijStepWork_meets (placed_proc hdijP 21 (by decide))
      (dijRelaxEdge_meets (placed_proc hdijP 19 (by decide))
        (dijRelaxUnseen_meets (placed_proc hdijP 17 (by decide))
          (heapPush_meets (placed_proc hdijP 3 (by decide)) hsu))
        (dijRelaxDecKey_meets (placed_proc hdijP 18 (by decide)) hsu))
      (dijCheckFinish_meets (placed_proc hdijP 20 (by decide))))
  have hm_shd := growShellDone_meets (w := w) (placed_proc hdgP 0 (by decide)) hm_hsz hm_mk
  have hm_adv := growAdvanceShell_meets (w := w) (placed_proc hdgP 1 (by decide)) hm_shd
  have hm_chk := growCheckShell_meets (w := w) (placed_proc hdgP 2 (by decide)) hm_sc hm_acc hm_shd hm_adv
  have hm_one := growOneStep_meets (w := w) (placed_proc hdgP 3 (by decide)) hm_step hm_chk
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
    omega
  have hil : Meets w p (idx "dijGrowInterleave") ((dijGrowInterleaveSpec w).withCost fun x _ =>
      kIl0 * dijGrowInterleaveBound x.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1) :=
    (dijGrowInterleave_meets (placed_proc hdgP 4 (by decide)) hm_start hm_one).withCost_mono
    fun x _ => by
      dsimp only [dijGrowInterleaveCost, dijGrowInterleaveBound, kIl0]
      set L := Nat.log 2 x.1.n
      set K := min (x.1.degSum (outBall x.1 x.2.2.1 x.2.2.2.1 (x.2.2.2.2.1 : ℝ)
        (stopOut x.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1)))
        (x.1.degSum (inBall x.1 x.2.2.1 x.2.2.2.1 (x.2.2.2.2.1 : ℝ)
          (stopIn x.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1)))
      have hT := hone_le x.1.n
      have h1 : 2 * growOneStepCost (dijStepCost
        (dijPopSettleCost (heapPopCost (heapSiftDownCost heapBestChildCost)))
        (dijStepWorkCost (dijRelaxEdgeCost
          (dijRelaxUnseenCost (heapPushCost heapSiftUpCost))
          (dijRelaxDecKeyCost heapSiftUpCost)))) x.1.n + 100 ≤ 4100 * (L + 1) := by omega
      have h2 := Nat.mul_le_mul_right (K + 1) h1
      have h3 : 2 * dijStartCost + 200 ≤ 900 * ((K + 1) * (L + 1)) := by
        have hpos : 1 ≤ (K + 1) * (L + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
        simp only [dijStartCost]; omega
      have hmul : 4100 * (L + 1) * (K + 1) + 900 * ((K + 1) * (L + 1)) = 5000 * ((K + 1) * (L + 1)) := by ring
      omega
  have hfin : Meets w p (idx "dijGrowFinish") ((dijGrowFinishSpec w).withCost fun x _ =>
      kFin0 * (Nat.log 2 x.1.n + 1) *
        (x.1.degSum (outBall x.1 x.2.2.2.1 x.2.2.2.2.1 (x.2.2.2.2.2.1 : ℝ)
          (stopOut x.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1)) + 1)) :=
    (dijGrowFinish_meets (placed_proc hdgP 5 (by decide)) hm_one).withCost_mono
    fun x _ => by
      dsimp only [dijGrowFinishCost, kFin0]
      set L := Nat.log 2 x.1.n
      set K := x.1.degSum (outBall x.1 x.2.2.2.1 x.2.2.2.2.1 (x.2.2.2.2.2.1 : ℝ)
        (stopOut x.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1))
      have hT := hone_le x.1.n
      have h1 : growOneStepCost (dijStepCost
        (dijPopSettleCost (heapPopCost (heapSiftDownCost heapBestChildCost)))
        (dijStepWorkCost (dijRelaxEdgeCost
          (dijRelaxUnseenCost (heapPushCost heapSiftUpCost))
          (dijRelaxDecKeyCost heapSiftUpCost)))) x.1.n + 40 ≤ 2040 * (L + 1) := by omega
      have h2 := Nat.mul_le_mul_right (K + 1) h1
      have h3 : 80 ≤ 460 * ((L + 1) * (K + 1)) := by
        have hpos : 1 ≤ (L + 1) * (K + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
        omega
      have hmul : 2040 * (L + 1) * (K + 1) + 460 * ((L + 1) * (K + 1)) = 2500 * (L + 1) * (K + 1) := by ring
      omega
  have hrd : Meets w p (idx "dijGrowRead") ((dijGrowReadSpec w).withCost fun x _ =>
      kRd0 * ((outBall x.1 x.2.2.1 x.2.2.2.1 (x.2.2.2.2.1 : ℝ)
        (stopOut x.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1)).card + 1)) :=
    (dijGrowRead_meets (placed_proc hdgP 6 (by decide)) hm_sct hm_sat hm_dat hm_pat).withCost_mono
    fun x _ => by
      dsimp only [dijGrowReadCost, kRd0, dijQueryCost]
      omega
  have hcln := dijCleanup_meets (w := w) (placed_proc hdijP 15 (by decide))
    (dijZeroPrefix_meets (w := w) (placed_proc hdijP 14 (by decide)))
  have hgcl : Meets w p (idx "dijGrowCleanup") ((dijGrowCleanupSpec w).withCost fun x _ =>
      kGcl0 * (seenCard x.1 x.2.2.2.1 + seenCard x.1 x.2.2.2.2.1 + 1)) :=
    (dijGrowCleanup_meets (placed_proc hdgP 7 (by decide)) hcln).withCost_mono
    fun x _ => by
      dsimp only [dijGrowCleanupCost, dijCleanupCost, kGcl0]
      omega
  exact ⟨{ hil := hil, hfin := hfin, hrd := hrd, hgcl := hgcl }⟩

private structure PcPrimCtx (w : ℕ) (p : Program) (idx : String → ℕ) where
  hmk : Meets w p (idx "markVerts") ((markVertsSpec w).withCost fun x _ => kMk0 * (x.2.1.length + 1))
  hcl : Meets w p (idx "clearVerts") ((clearVertsSpec w).withCost fun x _ => kCl0 * (x.1.length + 1))
  hdf : Meets w p (idx "setDiff") ((setDiffSpec w).withCost fun x _ => kDf0 * (x.2.1.card + x.2.2.card + 1))
  hin : Meets w p (idx "setInter") ((setInterSpec w).withCost fun x _ => kIn0 * (x.2.1.card + x.2.2.card + 1))
  hun : Meets w p (idx "setUnion") ((setUnionSpec w).withCost fun x _ => kUn0 * (x.2.1.card + x.2.2.card + 1))
  hwk : Meets w p (idx "walkAncestors") ((walkAncestorsSpec w).withCost fun x _ => kWk0 * (x.2.2.2.2.1.card + 1))
  hil : Meets w p (idx "dijGrowInterleave") ((dijGrowInterleaveSpec w).withCost fun x _ =>
    kIl0 * dijGrowInterleaveBound x.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1)
  hfin : Meets w p (idx "dijGrowFinish") ((dijGrowFinishSpec w).withCost fun x _ =>
    kFin0 * (Nat.log 2 x.1.n + 1) *
      (x.1.degSum (outBall x.1 x.2.2.2.1 x.2.2.2.2.1 (x.2.2.2.2.2.1 : ℝ)
        (stopOut x.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1)) + 1))
  hrd : Meets w p (idx "dijGrowRead") ((dijGrowReadSpec w).withCost fun x _ =>
    kRd0 * ((outBall x.1 x.2.2.1 x.2.2.2.1 (x.2.2.2.2.1 : ℝ)
      (stopOut x.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1)).card + 1))
  hgcl : Meets w p (idx "dijGrowCleanup") ((dijGrowCleanupSpec w).withCost fun x _ =>
    kGcl0 * (seenCard x.1 x.2.2.2.1 + seenCard x.1 x.2.2.2.2.1 + 1))
  hsct : Meets w p (idx "dijSettledCount") ((dijSettledCountSpec w).withCost fun _ _ => dijQueryCost)
  hacc : Meets w p (idx "dijAccesses") ((dijAccessesSpec w).withCost fun _ _ => dijQueryCost)
  hc1t : Meets w p (idx "case1Test") ((case1TestSpec w).withCost fun _ _ => 60)
  hins : Meets w p (idx "ssInsertList") ((ssInsertListSpec w).withCost fun x _ => kIns0 * (x.2.2.2.length + 1))
  hdel : Meets w p (idx "ssDeleteList") ((ssDeleteListSpec w).withCost fun x _ => kDel0 * (x.2.2.2.length + 1))
  hscl : Meets w p (idx "ssClear") ((ssClearSpec w).withCost fun x _ => kScl0 * (x.2.card + 1))
  hdet : Meets w p (idx "arenaDetach") ((arenaDetachSpec w).withCost fun x _ => kDet0 * (x.2.2.2.length + 1))
  hmrg : Meets w p (idx "arenaMerge") ((arenaMergeSpec w).withCost fun x _ => kMrg0 * (x.2.2.2.2.2.1.length + 1))
  hbo : Meets w p (idx "arenaBaseOne") ((arenaBaseOneSpec w).withCost fun x _ => kBo0 * (x.1.outDeg x.2.2.2.2.2.2.2.2.2.2.2 + 1))
  hrg : Meets w p (idx "addInterRange") ((addInterRangeSpec w).withCost fun x _ =>
    let G := x.1
    let pis := x.2.2.2.1
    let nLo := x.2.2.2.2.2.2.2.2.2.2.2.1
    let nHi := x.2.2.2.2.2.2.2.2.2.2.2.2
    kRg0 * ((nHi - nLo) + rangeOutDegSum G pis nLo (nHi - nLo) + 1))
  hsc : Meets w p (idx "scatterArr") ((scatterArrSpec w).withCost fun x _ => kSc0 * (x.2.1.length + 1))
  hifM : Meets w p (idx "addInterFwd") ((addInterFwdSpec w).withCost fun x _ =>
    let Grev := x.1; let reps := x.2.2.2.2.2.2.1; let buckets := x.2.2.2.2.2.2.2.1
    let A := x.2.2.2.2.2.2.2.2.1; let xs := x.2.2.2.2.2.2.2.2.2.2.2.2
    300 * (xs.length + revDegPrefix Grev xs xs.length +
      (interFwdEdges Grev buckets A reps xs xs.length).length) + 30)
  hif1 : Meets w p (idx "addInterFwd") ((addInterFwdSpec w).withCost fun x _ =>
    let Grev := x.1; let reps := x.2.2.2.2.2.2.1; let buckets := x.2.2.2.2.2.2.2.1
    let A := x.2.2.2.2.2.2.2.2.1; let xs := x.2.2.2.2.2.2.2.2.2.2.2.2
    330 * (xs.length + revDegPrefix Grev xs xs.length +
      (interFwdEdges Grev buckets A reps xs xs.length).length + 1))
  hbm : Meets w p (idx "arenaBuildMid") ((arenaBuildMidSpec w).withCost fun x _ =>
    let G := x.1
    let midVerts := x.2.2.2.2.2.2.2.2.2.2.2.1
    let mVerts := x.2.2.2.2.2.2.2.2.2.2.2.2
    kBm0 * (midVerts.length + midDegPrefix G midVerts midVerts.length + mVerts.length + 1))

private theorem pcPrim_exists {w : ℕ} {p : Program} {idx : String → ℕ}
    (hp : pcRecAllMod.Placed p idx) (harr : arrayMod.Placed p idx) :
    Nonempty (PcPrimCtx w p idx) := by
  have hdijP : dijMod.Placed p idx := placed_submod hp 0 (by decide)
  have hdgP : dijGrowMod.Placed p idx := placed_submod hp 1 (by decide)
  have hsoP : setOpsMod.Placed p idx := placed_submod hp 2 (by decide)
  have hwaP : walkAncestorsMod.Placed p idx := placed_submod hp 3 (by decide)
  have hitP : intTestsMod.Placed p idx := placed_submod hp 4 (by decide)
  have hssP : sparseSetMod.Placed p idx := placed_submod hp 5 (by decide)
  have harP : arenaMod.Placed p idx := placed_submod hp 6 (by decide)
  have halP : arenaLayerMod.Placed p idx := placed_submod hp 7 (by decide)
  have hamP : arenaMidMod.Placed p idx := placed_submod hp 8 (by decide)
  have hcopy : Meets w p (idx "copy") ((copySpec w).withCost fun x _ => 20 * (x.1.length + 1)) :=
    (copy_meets (w := w) (placed_proc harr 0 (by decide))).withCost_mono fun _ _ => by omega
  have hmk : Meets w p (idx "markVerts") ((markVertsSpec w).withCost fun x _ => kMk0 * (x.2.1.length + 1)) :=
    (markVerts_meets (w := w) (placed_proc hsoP 0 (by decide))).withCost_mono fun _ _ => by dsimp [kMk0]; omega
  have hcl : Meets w p (idx "clearVerts") ((clearVertsSpec w).withCost fun x _ => kCl0 * (x.1.length + 1)) :=
    (clearVerts_meets (w := w) (placed_proc hsoP 1 (by decide))).withCost_mono fun _ _ => by dsimp [kCl0]; omega
  have hflt : Meets w p (idx "filterByMark") ((filterByMarkSpec w).withCost fun x _ => 50 * (x.2.1.length + 1)) :=
    (filterByMark_meets (w := w) (placed_proc hsoP 2 (by decide))).withCost_mono fun _ _ => by omega
  have hdf : Meets w p (idx "setDiff") ((setDiffSpec w).withCost fun x _ => kDf0 * (x.2.1.card + x.2.2.card + 1)) :=
    (setDiff_meets (placed_proc hsoP 3 (by decide)) hmk hflt hcl).withCost_mono fun _ _ => by
      dsimp [kDf0, kMk0, kCl0]; omega
  have hin : Meets w p (idx "setInter") ((setInterSpec w).withCost fun x _ => kIn0 * (x.2.1.card + x.2.2.card + 1)) :=
    (setInter_meets (placed_proc hsoP 4 (by decide)) hmk hflt hcl).withCost_mono fun _ _ => by
      dsimp [kIn0, kMk0, kCl0]; omega
  have hun : Meets w p (idx "setUnion") ((setUnionSpec w).withCost fun x _ => kUn0 * (x.2.1.card + x.2.2.card + 1)) :=
    (setUnion_meets (placed_proc hsoP 5 (by decide)) hcopy hdf).withCost_mono fun _ _ => by
      dsimp [kUn0, kDf0]; omega
  have hwk : Meets w p (idx "walkAncestors") ((walkAncestorsSpec w).withCost fun x _ => kWk0 * (x.2.2.2.2.1.card + 1)) :=
    (walkAncestors_meets (placed_proc hwaP 1 (by decide))
      (walkOne_meets (w := w) (placed_proc hwaP 0 (by decide))) hcl).withCost_mono fun _ _ => by
      dsimp [kWk0, kCl0]; omega
  obtain ⟨dg⟩ := pcDijGrow_fixed (w := w) hdgP hdijP
  have hsct := dijSettledCount_meets (w := w) (placed_proc hdijP 9 (by decide))
  have hacc := dijAccesses_meets (w := w) (placed_proc hdijP 10 (by decide))
  have hc1t := case1Test_meets (w := w) (placed_proc hitP 0 (by decide))
  have hins : Meets w p (idx "ssInsertList") ((ssInsertListSpec w).withCost fun x _ => kIns0 * (x.2.2.2.length + 1)) :=
    (ssInsertList_meets (placed_proc hssP 2 (by decide))
      (ssInsert_meets (w := w) (placed_proc hssP 0 (by decide)))).withCost_mono fun _ _ => by
      dsimp [kIns0]; omega
  have hdel : Meets w p (idx "ssDeleteList") ((ssDeleteListSpec w).withCost fun x _ => kDel0 * (x.2.2.2.length + 1)) :=
    (ssDeleteList_meets (placed_proc hssP 3 (by decide))
      (ssDelete_meets (w := w) (placed_proc hssP 1 (by decide)))).withCost_mono fun _ _ => by
      dsimp [kDel0]; omega
  have hscl : Meets w p (idx "ssClear") ((ssClearSpec w).withCost fun x _ => kScl0 * (x.2.card + 1)) :=
    (ssClear_meets (w := w) (placed_proc hssP 4 (by decide))).withCost_mono fun _ _ => by dsimp [kScl0]; omega
  have hav0 := arenaAddVert_meets (w := w) (placed_proc harP 0 (by decide))
  have hae := arenaAddEdge_meets (w := w) (placed_proc harP 1 (by decide))
  have hdet : Meets w p (idx "arenaDetach") ((arenaDetachSpec w).withCost fun x _ => kDet0 * (x.2.2.2.length + 1)) :=
    (arenaDetach_meets (w := w) (placed_proc harP 2 (by decide))).withCost_mono fun _ _ => by dsimp [kDet0]; omega
  have hmrg : Meets w p (idx "arenaMerge") ((arenaMergeSpec w).withCost fun x _ => kMrg0 * (x.2.2.2.2.2.1.length + 1)) :=
    (arenaMerge_meets (w := w) (placed_proc harP 3 (by decide))).withCost_mono fun _ _ => by dsimp [kMrg0]; omega
  have hbo : Meets w p (idx "arenaBaseOne") ((arenaBaseOneSpec w).withCost fun x _ => kBo0 * (x.1.outDeg x.2.2.2.2.2.2.2.2.2.2.2 + 1)) :=
    (arenaBaseOne_meets (placed_proc harP 4 (by decide)) hav0 hae).withCost_mono fun _ _ => by dsimp [kBo0]; omega
  have hachM : Meets w p (idx "addInterChain")
      ((addInterChainSpec w).withCost fun x _ => 150 * (x.2.2.2.2.2.2.2.1.length + 1)) :=
    (addInterChain_meets (placed_proc halP 0 (by decide)) hae).withCost_mono fun _ _ => by dsimp; omega
  have havM : Meets w p (idx "addInterVertex")
      ((addInterVertexSpec w).withCost fun x _ =>
        250 * (x.1.outDeg x.2.2.2.2.2.2.2.2.2.2.2.1 +
          (interVertexEdges x.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1
            x.2.2.2.2.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.2.2.2.2
            (x.1.outDeg x.2.2.2.2.2.2.2.2.2.2.2.1)).length + 1)) :=
    (addInterVertex_meets (placed_proc halP 1 (by decide)) hachM).withCost_mono fun _ _ => by dsimp; omega
  have hifM : Meets w p (idx "addInterFwd")
      ((addInterFwdSpec w).withCost fun x _ =>
        let Grev := x.1; let reps := x.2.2.2.2.2.2.1; let buckets := x.2.2.2.2.2.2.2.1
        let A := x.2.2.2.2.2.2.2.2.1; let xs := x.2.2.2.2.2.2.2.2.2.2.2.2
        300 * (xs.length + revDegPrefix Grev xs xs.length +
          (interFwdEdges Grev buckets A reps xs xs.length).length) + 30) :=
    addInterFwd_meets (placed_proc halP 2 (by decide)) havM
  have hif1 : Meets w p (idx "addInterFwd")
      ((addInterFwdSpec w).withCost fun x _ =>
        let Grev := x.1; let reps := x.2.2.2.2.2.2.1; let buckets := x.2.2.2.2.2.2.2.1
        let A := x.2.2.2.2.2.2.2.2.1; let xs := x.2.2.2.2.2.2.2.2.2.2.2.2
        330 * (xs.length + revDegPrefix Grev xs xs.length +
          (interFwdEdges Grev buckets A reps xs xs.length).length + 1)) :=
    hifM.withCost_mono fun _ _ => by dsimp; omega
  have hmo : Meets w p (idx "addInterOutVert")
      ((addInterOutVertSpec w).withCost fun x _ => 140 * (x.1.outDeg x.2.2.2.2.2.2.2.2.2.2.2 + 1)) :=
    (addInterOutVert_meets (placed_proc halP 3 (by decide)) hae).withCost_mono fun _ _ => by dsimp; omega
  have hrg : Meets w p (idx "addInterRange") ((addInterRangeSpec w).withCost fun x _ =>
      let G := x.1; let pis := x.2.2.2.1
      let nLo := x.2.2.2.2.2.2.2.2.2.2.2.1; let nHi := x.2.2.2.2.2.2.2.2.2.2.2.2
      kRg0 * ((nHi - nLo) + rangeOutDegSum G pis nLo (nHi - nLo) + 1)) :=
    (addInterRange_meets (placed_proc halP 4 (by decide)) hmo).withCost_mono fun _ _ => by dsimp [kRg0]; omega
  have hsc : Meets w p (idx "scatterArr") ((scatterArrSpec w).withCost fun x _ => kSc0 * (x.2.1.length + 1)) :=
    (scatterArr_meets (w := w) (placed_proc halP 5 (by decide))).withCost_mono fun _ _ => by dsimp [kSc0]; omega
  have hma : Meets w p (idx "midAllocVerts")
      ((midAllocVertsSpec w).withCost fun x _ => 160 * (x.2.2.2.2.2.2.2.2.2.length + 1)) :=
    (midAllocVerts_meets (placed_proc hamP 0 (by decide)) hav0).withCost_mono fun _ _ => by dsimp; omega
  have hmve : Meets w p (idx "midAddEdgesVert")
      ((midAddEdgesVertSpec w).withCost fun x _ => 140 * (x.1.outDeg x.2.2.2.2.2.2.2.1 + 1)) :=
    (midAddEdgesVert_meets (placed_proc hamP 1 (by decide)) hae).withCost_mono fun _ _ => by dsimp; omega
  have hmed : Meets w p (idx "midAddEdges")
      ((midAddEdgesSpec w).withCost fun x _ =>
        190 * (x.2.2.2.2.1.length + midDegPrefix x.1 x.2.2.2.2.1 x.2.2.2.2.1.length + 1)) :=
    (midAddEdges_meets (placed_proc hamP 2 (by decide)) hmve).withCost_mono fun _ _ => by dsimp; omega
  have hmsr : Meets w p (idx "midSetReps") ((midSetRepsSpec w).withCost fun x _ => 40 * (x.2.2.2.2.length + 1)) :=
    (midSetReps_meets (w := w) (placed_proc hamP 3 (by decide))).withCost_mono fun _ _ => by omega
  have hbm : Meets w p (idx "arenaBuildMid") ((arenaBuildMidSpec w).withCost fun x _ =>
      let G := x.1
      let midVerts := x.2.2.2.2.2.2.2.2.2.2.2.1
      let mVerts := x.2.2.2.2.2.2.2.2.2.2.2.2
      kBm0 * (midVerts.length + midDegPrefix G midVerts midVerts.length + mVerts.length + 1)) :=
    (arenaBuildMid_meets (placed_proc hamP 4 (by decide)) hma hmed hmsr hcl).withCost_mono fun _ _ => by
      dsimp [kBm0, kCl0]; omega
  exact ⟨{
    hmk := hmk, hcl := hcl, hdf := hdf, hin := hin, hun := hun, hwk := hwk,
    hil := dg.hil, hfin := dg.hfin, hrd := dg.hrd, hgcl := dg.hgcl, hsct := hsct, hacc := hacc, hc1t := hc1t,
    hins := hins, hdel := hdel, hscl := hscl, hdet := hdet, hmrg := hmrg, hbo := hbo,
    hrg := hrg, hsc := hsc, hifM := hifM, hif1 := hif1, hbm := hbm }⟩

private structure PcPrepCtx (w : ℕ) (p : Program) (idx : String → ℕ) where
  hc2fi : Meets w p (idx "pcCase2FinishIn") ((pcCase2FinishInSpec w).withCost fun x _ =>
    let bStop := x.lam + 9 * Nat.clog 2 x.G.n
    let Bin := inBall x.G x.A x.u (x.dEff : ℝ) (stopIn x.G x.A x.u x.dEff x.lam bStop)
    (kFin0 + 120) * (Nat.log 2 x.G.n + 1) * (x.G.degSum Bin + 1))
  hc2fo : Meets w p (idx "pcCase2FinishOut") ((pcCase2FinishOutSpec w).withCost fun x _ =>
    let bStop := x.lam + 9 * Nat.clog 2 x.G.n
    let Bout := outBall x.G x.A x.u (x.dEff : ℝ) (stopOut x.G x.A x.u x.dEff x.lam bStop)
    kFin0 * (Nat.log 2 x.G.n + 1) * (x.G.degSum Bout + 1) + 120)
  hc2rb : Meets w p (idx "pcCase2ReadBoth") ((pcCase2ReadBothSpec w).withCost fun x _ =>
    let bStop := x.lam + 9 * Nat.clog 2 x.G.n
    let Bout := outBall x.G x.A x.u (x.dEff : ℝ) (stopOut x.G x.A x.u x.dEff x.lam bStop)
    let Bin := inBall x.G x.A x.u (x.dEff : ℝ) (stopIn x.G x.A x.u x.dEff x.lam bStop)
    (2 * kRd0 + 2 * dijQueryCost + 260) * (Bout.card + Bin.card + 1))
  hc2cs : Meets w p (idx "pcCase2CleanupScatter") ((pcCase2CleanupScatterSpec w).withCost fun x _ =>
    let io := iOut x.G x.A x.u (x.dEff : ℝ) (x.lam : ℝ)
    let ii := iIn x.G x.A x.u (x.dEff : ℝ) (x.lam : ℝ)
    let Bout := outBall x.G x.A x.u (x.dEff : ℝ) io
    let Bin := inBall x.G x.A x.u (x.dEff : ℝ) ii
    (kGcl0 + 2 * kSc0 + 180) * (Bout.card + Bin.card + seenCard x.G.n x.gs1.core + seenCard x.G.n x.gs2.core + 1))
  hc2cm : Meets w p (idx "pcCase2ComputeMid") ((pcCase2ComputeMidSpec w).withCost fun x _ =>
    let io := iOut x.G x.A x.u (x.dEff : ℝ) (x.lam : ℝ)
    let ii := iIn x.G x.A x.u (x.dEff : ℝ) (x.lam : ℝ)
    let Bout := outBall x.G x.A x.u (x.dEff : ℝ) io
    let Bin := inBall x.G x.A x.u (x.dEff : ℝ) ii
    (2 * (kIn0 + (2 * kWk0 + kUn0 + 45) + kCl0) + 220) * (Bout.card + Bin.card + 1))

private theorem pcPrep_exists {w : ℕ} {p : Program} {idx : String → ℕ}
    (hp : pcRecAllMod.Placed p idx) (b : PcPrimCtx w p idx) :
    Nonempty (PcPrepCtx w p idx) := by
  have hc2pP : case2PrepMod.Placed p idx := placed_submod hp 13 (by decide)
  have hcoP : pcRecCoreMod.Placed p idx := placed_submod hp 16 (by decide)
  have hmvf := midVertsFromM_meets (placed_proc hcoP 0 (by decide)) b.hwk b.hun
  have hmvfM : Meets w p (idx "midVertsFromM")
      ((midVertsFromMSpec w).withCost fun x _ =>
        (2 * kWk0 + kUn0 + 45) * (x.2.2.2.2.2.2.1.card + x.2.2.2.2.2.2.2.card + 1)) :=
    hmvf.withCost_mono fun x _ => by
      set S := x.2.2.2.2.2.2.1.card + x.2.2.2.2.2.2.2.card + 1
      have h1 : kWk0 + 45 ≤ (kWk0 + 45) * S := Nat.le_mul_of_pos_right _ (by omega)
      have hexp : (2 * kWk0 + kUn0 + 45) * S = (kWk0 + kUn0) * S + (kWk0 + 45) * S := by ring
      omega
  have hc2fi_raw := pcCase2FinishIn_meets (placed_proc hc2pP 0 (by decide)) b.hfin
  have hc2fi : Meets w p (idx "pcCase2FinishIn") ((pcCase2FinishInSpec w).withCost fun x _ =>
      let bStop := x.lam + 9 * Nat.clog 2 x.G.n
      let Bin := inBall x.G x.A x.u (x.dEff : ℝ) (stopIn x.G x.A x.u x.dEff x.lam bStop)
      (kFin0 + 120) * (Nat.log 2 x.G.n + 1) * (x.G.degSum Bin + 1)) :=
    hc2fi_raw.withCost_mono fun x _ => by
      dsimp only
      set L := Nat.log 2 x.G.n + 1
      set S := x.G.degSum (inBall x.G x.A x.u (x.dEff : ℝ) (stopIn x.G x.A x.u x.dEff x.lam (x.lam + 9 * Nat.clog 2 x.G.n))) + 1
      have h1 : 120 ≤ 120 * L * S := le_mul_log_S (by omega) (by omega)
      have hexp : (kFin0 + 120) * L * S = kFin0 * L * S + 120 * L * S := by ring
      omega
  have hc2fo := pcCase2FinishOut_meets (placed_proc hc2pP 1 (by decide)) b.hfin
  have hc2rb_raw := pcCase2ReadBoth_meets (placed_proc hc2pP 2 (by decide)) b.hsct b.hrd
  have hc2rb : Meets w p (idx "pcCase2ReadBoth") ((pcCase2ReadBothSpec w).withCost fun x _ =>
      let bStop := x.lam + 9 * Nat.clog 2 x.G.n
      let Bout := outBall x.G x.A x.u (x.dEff : ℝ) (stopOut x.G x.A x.u x.dEff x.lam bStop)
      let Bin := inBall x.G x.A x.u (x.dEff : ℝ) (stopIn x.G x.A x.u x.dEff x.lam bStop)
      (2 * kRd0 + 2 * dijQueryCost + 260) * (Bout.card + Bin.card + 1)) :=
    hc2rb_raw.withCost_mono fun x _ => by
      dsimp only
      set bStop := x.lam + 9 * Nat.clog 2 x.G.n
      set B1 := (outBall x.G x.A x.u (x.dEff : ℝ) (stopOut x.G x.A x.u x.dEff x.lam bStop)).card
      set B2 := (inBall x.G x.A x.u (x.dEff : ℝ) (stopIn x.G x.A x.u x.dEff x.lam bStop)).card
      have h1 : kRd0 * (B1 + B2 + 2) ≤ 2 * kRd0 * (B1 + B2 + 1) := by
        have : B1 + B2 + 2 ≤ 2 * (B1 + B2 + 1) := by omega
        calc kRd0 * (B1 + B2 + 2) ≤ kRd0 * (2 * (B1 + B2 + 1)) := Nat.mul_le_mul_left _ this
          _ = 2 * kRd0 * (B1 + B2 + 1) := by ring
      have h2 : 2 * dijQueryCost + 260 ≤ (2 * dijQueryCost + 260) * (B1 + B2 + 1) :=
        Nat.le_mul_of_pos_right _ (by omega)
      have hexp : (2 * kRd0 + 2 * dijQueryCost + 260) * (B1 + B2 + 1) =
          2 * kRd0 * (B1 + B2 + 1) + (2 * dijQueryCost + 260) * (B1 + B2 + 1) := by ring
      omega
  have hc2cs_raw := pcCase2CleanupScatter_meets (placed_proc hc2pP 3 (by decide)) b.hgcl b.hsc
  have hc2cs : Meets w p (idx "pcCase2CleanupScatter") ((pcCase2CleanupScatterSpec w).withCost fun x _ =>
      let io := iOut x.G x.A x.u (x.dEff : ℝ) (x.lam : ℝ)
      let ii := iIn x.G x.A x.u (x.dEff : ℝ) (x.lam : ℝ)
      let Bout := outBall x.G x.A x.u (x.dEff : ℝ) io
      let Bin := inBall x.G x.A x.u (x.dEff : ℝ) ii
      (kGcl0 + 2 * kSc0 + 180) * (Bout.card + Bin.card + seenCard x.G.n x.gs1.core + seenCard x.G.n x.gs2.core + 1)) :=
    hc2cs_raw.withCost_mono fun x _ => by
      dsimp only
      set B1 := (outBall x.G x.A x.u (x.dEff : ℝ) (iOut x.G x.A x.u (x.dEff : ℝ) (x.lam : ℝ))).card
      set B2 := (inBall x.G x.A x.u (x.dEff : ℝ) (iIn x.G x.A x.u (x.dEff : ℝ) (x.lam : ℝ))).card
      set S := B1 + B2 + seenCard x.G.n x.gs1.core + seenCard x.G.n x.gs2.core + 1
      have h1 : kGcl0 * (seenCard x.G.n x.gs1.core + seenCard x.G.n x.gs2.core + 1) ≤ kGcl0 * S :=
        Nat.mul_le_mul_left _ (by omega)
      have h2 : kSc0 * (B1 + B2 + 2) ≤ 2 * kSc0 * S := by
        have : B1 + B2 + 2 ≤ 2 * S := by omega
        calc kSc0 * (B1 + B2 + 2) ≤ kSc0 * (2 * S) := Nat.mul_le_mul_left _ this
          _ = 2 * kSc0 * S := by ring
      have h3 : 180 ≤ 180 * S := Nat.le_mul_of_pos_right 180 (by omega)
      have hexp : (kGcl0 + 2 * kSc0 + 180) * S = kGcl0 * S + 2 * kSc0 * S + 180 * S := by ring
      omega
  have hc2cm_raw := pcCase2ComputeMid_meets (placed_proc hc2pP 4 (by decide)) b.hin hmvfM b.hcl
  have hc2cm : Meets w p (idx "pcCase2ComputeMid") ((pcCase2ComputeMidSpec w).withCost fun x _ =>
      let io := iOut x.G x.A x.u (x.dEff : ℝ) (x.lam : ℝ)
      let ii := iIn x.G x.A x.u (x.dEff : ℝ) (x.lam : ℝ)
      let Bout := outBall x.G x.A x.u (x.dEff : ℝ) io
      let Bin := inBall x.G x.A x.u (x.dEff : ℝ) ii
      (2 * (kIn0 + (2 * kWk0 + kUn0 + 45) + kCl0) + 220) * (Bout.card + Bin.card + 1)) :=
    hc2cm_raw.withCost_mono fun x _ => by
      dsimp only
      set B1 := (outBall x.G x.A x.u (x.dEff : ℝ) (iOut x.G x.A x.u (x.dEff : ℝ) (x.lam : ℝ))).card
      set B2 := (inBall x.G x.A x.u (x.dEff : ℝ) (iIn x.G x.A x.u (x.dEff : ℝ) (x.lam : ℝ))).card
      set C := kIn0 + (2 * kWk0 + kUn0 + 45) + kCl0
      have h1 : C * (B1 + B2 + 2) ≤ 2 * C * (B1 + B2 + 1) := by
        have : B1 + B2 + 2 ≤ 2 * (B1 + B2 + 1) := by omega
        calc C * (B1 + B2 + 2) ≤ C * (2 * (B1 + B2 + 1)) := Nat.mul_le_mul_left _ this
          _ = 2 * C * (B1 + B2 + 1) := by ring
      have h2 : 220 ≤ 220 * (B1 + B2 + 1) := Nat.le_mul_of_pos_right 220 (by omega)
      have hexp : (2 * C + 220) * (B1 + B2 + 1) = 2 * C * (B1 + B2 + 1) + 220 * (B1 + B2 + 1) := by ring
      omega
  exact ⟨{ hc2fi := hc2fi, hc2fo := hc2fo, hc2rb := hc2rb, hc2cs := hc2cs, hc2cm := hc2cm }⟩

private theorem pcNonRec_exists {w : ℕ} {p : Program} {idx : String → ℕ}
    (hp : pcRecAllMod.Placed p idx) (harr : arrayMod.Placed p idx) :
    Nonempty (PcNonRecCtx w p idx) := by
  obtain ⟨b⟩ := pcPrim_exists (w := w) hp harr
  obtain ⟨pr⟩ := pcPrep_exists hp b
  have hchP : caseHelpersMod.Placed p idx := placed_submod hp 10 (by decide)
  have hc2fP : case2FwdMod.Placed p idx := placed_submod hp 14 (by decide)
  have hc2bP : case2BwdMod.Placed p idx := placed_submod hp 15 (by decide)
  have hcoP : pcRecCoreMod.Placed p idx := placed_submod hp 16 (by decide)
  have hmrk1_raw := pcAddInterMarked_meets (placed_proc hchP 0 (by decide)) b.hmk b.hrg b.hcl
  have hmrk1 : Meets w p (idx "pcAddInterMarked") ((pcAddInterMarkedSpec w).withCost fun x _ =>
      let G := x.1; let pis := x.2.2.2.1; let forbs := x.2.2.2.2.2.2.2.1
      let nLo := x.2.2.2.2.2.2.2.2.2.2.1; let nHi := x.2.2.2.2.2.2.2.2.2.2.2
      kMrk0 * (forbs.length + (nHi - nLo) + rangeOutDegSum G pis nLo (nHi - nLo) + 1)) :=
    hmrk1_raw.withCost_mono fun x _ => by
      dsimp only [kMrk0]
      set S := x.2.2.2.2.2.2.2.1.length + (x.2.2.2.2.2.2.2.2.2.2.2 - x.2.2.2.2.2.2.2.2.2.2.1) +
        rangeOutDegSum x.1 x.2.2.2.1 x.2.2.2.2.2.2.2.2.2.2.1
          (x.2.2.2.2.2.2.2.2.2.2.2 - x.2.2.2.2.2.2.2.2.2.2.1) + 1
      have h40 : 40 ≤ 40 * S := Nat.le_mul_of_pos_right 40 (by omega)
      have hexp : (kMk0 + kRg0 + kCl0 + 50) * S = (kMk0 + kRg0 + kCl0 + 10) * S + 40 * S := by ring
      omega
  have hmrk2 := pcAddInterMarked2_meets (placed_proc hchP 1 (by decide)) b.hmk b.hrg b.hcl
  have hro_raw := pcReadOutSide_meets (placed_proc hchP 4 (by decide)) b.hsct b.hrd b.hgcl
  have hro : Meets w p (idx "pcReadOutSide") ((pcReadOutSideSpec w).withCost fun x _ =>
      let Bout := outBall x.G x.A x.u (x.dEff : ℝ) (stopOut x.G x.A x.u x.dEff x.lam (x.lam + 9 * Nat.clog 2 x.G.n))
      kRo0 * (Bout.card + seenCard x.G.n x.gs1.core + seenCard x.G.n x.gs2.core + 1)) :=
    hro_raw.withCost_mono fun x _ => by
      dsimp only [kRo0]
      set S := (outBall x.G x.A x.u (x.dEff : ℝ) (stopOut x.G x.A x.u x.dEff x.lam (x.lam + 9 * Nat.clog 2 x.G.n))).card +
        seenCard x.G.n x.gs1.core + seenCard x.G.n x.gs2.core + 1
      have h1 : dijQueryCost + 200 ≤ (dijQueryCost + 200) * S := Nat.le_mul_of_pos_right _ (by omega)
      have hexp : (kRd0 + kGcl0 + dijQueryCost + 210) * S = (kRd0 + kGcl0 + 10) * S + (dijQueryCost + 200) * S := by ring
      omega
  have hri_raw := pcReadInSide_meets (placed_proc hchP 5 (by decide)) b.hsct b.hrd b.hgcl
  have hri : Meets w p (idx "pcReadInSide") ((pcReadInSideSpec w).withCost fun x _ =>
      let Bin := inBall x.G x.A x.u (x.dEff : ℝ) (stopIn x.G x.A x.u x.dEff x.lam (x.lam + 9 * Nat.clog 2 x.G.n))
      kRi0 * (Bin.card + seenCard x.G.n x.gs1.core + seenCard x.G.n x.gs2.core + 1)) :=
    hri_raw.withCost_mono fun x _ => by
      dsimp only [kRi0]
      set S := (inBall x.G x.A x.u (x.dEff : ℝ) (stopIn x.G x.A x.u x.dEff x.lam (x.lam + 9 * Nat.clog 2 x.G.n))).card +
        seenCard x.G.n x.gs1.core + seenCard x.G.n x.gs2.core + 1
      have h1 : dijQueryCost + 200 ≤ (dijQueryCost + 200) * S := Nat.le_mul_of_pos_right _ (by omega)
      have hexp : (kRd0 + kGcl0 + dijQueryCost + 210) * S = (kRd0 + kGcl0 + 10) * S + (dijQueryCost + 200) * S := by ring
      omega
  have hc2fp1 := pcCase2FwdPrep1_meets (placed_proc hc2fP 0 (by decide)) pr.hc2fi pr.hc2rb
  have hc2p2 := pcCase2Prep2_meets (placed_proc hc2fP 1 (by decide)) pr.hc2cs pr.hc2cm
  have hc2fp := pcCase2FwdPrep_meets (placed_proc hc2fP 2 (by decide)) hc2fp1 hc2p2
  have hc2bm := pcCase2BuildMidWrap_meets (placed_proc hc2fP 3 (by decide)) b.hbm
  have hc2fs3 := pcCase2FwdStage3_meets (placed_proc hc2fP 7 (by decide)) hmrk1
  have hc2bp1 := pcCase2BwdPrep1_meets (placed_proc hc2bP 0 (by decide)) pr.hc2fo pr.hc2rb
  have hc2bp_raw := pcCase2BwdPrep_meets (placed_proc hc2bP 1 (by decide)) hc2bp1 hc2p2
  have hc2bp : Meets w p (idx "pcCase2BwdPrep") ((pcCase2BwdPrepSpec w).withCost fun x _ =>
      let bStop := x.lam + 9 * Nat.clog 2 x.G.n
      let Bout := outBall x.G x.A x.u (x.dEff : ℝ) (stopOut x.G x.A x.u x.dEff x.lam bStop)
      let Bin := inBall x.G x.A x.u (x.dEff : ℝ) (stopIn x.G x.A x.u x.dEff x.lam bStop)
      kP0 * (Nat.log 2 x.G.n + 1) * (x.G.degSum Bout + x.G.degSum Bin + 1)) :=
    hc2bp_raw.withCost_mono fun _ _ => by dsimp only [kP0]; exact le_of_eq (by ring)
  have hc2bii := pcCase2BwdInterInner_meets (placed_proc hc2bP 4 (by decide)) hmrk2
  have hc2bud := pcCase2BwdUnionDetach_meets (placed_proc hc2bP 5 (by decide)) b.hun b.hdet
  have hc2baif := pcCase2BwdAddInterFwd_meets (placed_proc hc2bP 7 (by decide)) b.hifM
  have hc2bmg := pcCase2BwdMerge_meets (placed_proc hc2bP 8 (by decide)) b.hmrg
  have hfv := pcFirstVert_meets (w := w) (placed_proc hcoP 1 (by decide))
  have hbow := pcBaseOneWrap_meets (placed_proc hcoP 2 (by decide)) b.hbo
  have hgb := pcGrowBranch_meets (placed_proc hcoP 3 (by decide)) b.hil b.hacc b.hc1t
  exact ⟨{
    hdf := b.hdf, hun := b.hun, hins := b.hins, hdel := b.hdel, hscl := b.hscl,
    hdet := b.hdet, hmrg := b.hmrg, hif1 := b.hif1, hmrk1 := hmrk1, hro := hro, hri := hri,
    hc2fp := hc2fp, hc2bm := hc2bm, hc2fs3 := hc2fs3, hc2bp := hc2bp, hc2bii := hc2bii,
    hc2bud := hc2bud, hc2baif := hc2baif, hc2bmg := hc2bmg, hfv := hfv, hbow := hbow, hgb := hgb }⟩

/-- Full unconditional specification of `pcRec` with the explicit word-size-independent constant
`pcRecConst`. -/
theorem pcRec_meets_const {w : ℕ} {p : Program} {idx : String → ℕ}
    (hp : pcRecAllMod.Placed p idx) (harr : arrayMod.Placed p idx) :
    Meets w p (idx "pcRec") (pcRecSpec w pcRecConst) := by
  obtain ⟨ctx⟩ := pcNonRec_exists (w := w) hp harr
  have hchP : caseHelpersMod.Placed p idx := placed_submod hp 10 (by decide)
  have hc1fP : case1FwdMod.Placed p idx := placed_submod hp 11 (by decide)
  have hc1bP : case1BwdMod.Placed p idx := placed_submod hp 12 (by decide)
  have hc2fP : case2FwdMod.Placed p idx := placed_submod hp 14 (by decide)
  have hc2bP : case2BwdMod.Placed p idx := placed_submod hp 15 (by decide)
  have hcoP : pcRecCoreMod.Placed p idx := placed_submod hp 16 (by decide)
  have hpcRec_body := placed_proc hcoP 4 (by decide)
  refine meets_of_below pcRecMeasure hpcRec_body fun N ih => ?_
  have hsm_raw := pcRunSmallChild_meets (placed_proc hchP 2 (by decide)) ctx.hins ih ctx.hscl
  have hsm : Meets w p (idx "pcRunSmallChild")
      ((pcRunSmallChildSpec w pcRecConst N).withCost fun x _ => kSm0 * (x.sList.length + 1)) :=
    hsm_raw.withCost_mono fun x _ => by
      have h100 : 100 ≤ 100 * (x.sList.length + 1) := Nat.le_mul_of_pos_right 100 (by omega)
      have hexp : kSm0 * (x.sList.length + 1) = (kIns0 + kScl0) * (x.sList.length + 1) + 100 * (x.sList.length + 1) := by
        dsimp only [kSm0]; ring
      omega
  have hlg_raw := pcRunLargeChild_meets (placed_proc hchP 3 (by decide)) ctx.hdel ih ctx.hins
  have hlg : Meets w p (idx "pcRunLargeChild")
      ((pcRunLargeChildSpec w pcRecConst N).withCost fun x _ => kLg0 * (x.prevList.length + 1)) :=
    hlg_raw.withCost_mono fun x _ => by
      have h100 : 100 ≤ 100 * (x.prevList.length + 1) := Nat.le_mul_of_pos_right 100 (by omega)
      have hexp : kLg0 * (x.prevList.length + 1) = (kDel0 + kIns0) * (x.prevList.length + 1) + 100 * (x.prevList.length + 1) := by
        dsimp only [kLg0]; ring
      omega
  -- Case 1 forward
  have hc1fs1 := pcCase1FwdStage1_meets (placed_proc hc1fP 0 (by decide)) ctx.hro hsm ctx.hdet
  have hc1fs2 := pcCase1FwdStage2_meets (placed_proc hc1fP 1 (by decide))
    hlg ctx.hif1 ctx.hmrg (Kpre2 := kPre2c1f0) (by dsimp only [pcRecConst, kC1f0, kPre2c1f0, kLg0]; omega)
  have hc1f := pcCase1Fwd_meets (placed_proc hc1fP 2 (by decide))
    hc1fs1 hc1fs2 (Kpre := kPre0) le_rfl (by dsimp only [pcRecConst, kC1f0, kPre2c1f0]; omega)
  -- Case 1 backward
  have hc1bs1 := pcCase1BwdStage1_meets (placed_proc hc1bP 0 (by decide)) ctx.hri hlg ctx.hdet
  have hc1bs2 := pcCase1BwdStage2_meets (placed_proc hc1bP 1 (by decide))
    hsm ctx.hmrk1 ctx.hmrg (Kpre2 := kPre2c1b0) (by dsimp only [pcRecConst, kC1b0, kPre2c1b0, kSm0]; omega)
  have hc1b := pcCase1Bwd_meets (placed_proc hc1bP 2 (by decide))
    hc1bs1 hc1bs2 (Kpre := kPre0) le_rfl (by dsimp only [pcRecConst, kC1b0, kPre2c1b0]; omega)
  -- Case 2 forward
  have hc2fdl := pcCase2FwdDiffLarge_meets (placed_proc hc2fP 4 (by decide)) ctx.hdf hlg
  have hc2fs1 := pcCase2FwdStage1_meets (placed_proc hc2fP 5 (by decide)) hc2fdl ctx.hc2bm
  have hc2fs2 := pcCase2FwdStage2_meets (placed_proc hc2fP 6 (by decide)) ctx.hdet hsm ctx.hmrg
  have hc2f := pcCase2Fwd_meets (placed_proc hc2fP 8 (by decide))
    ctx.hc2fp hc2fs1 hc2fs2 ctx.hc2fs3 (Kpre := kPre0)
    (by dsimp only [pcRecConst, kC2f0, kPre0, kS1f0, kS2f0, kLg0, kSm0]; omega)
  -- Case 2 backward
  have hc2bds := pcCase2BwdDiffSmall_meets (placed_proc hc2bP 2 (by decide)) ctx.hdf hsm
  have hc2bs1 := pcCase2BwdStage1_meets (placed_proc hc2bP 3 (by decide)) hc2bds ctx.hc2bm
  have hc2bs2 := pcCase2BwdStage2_meets (K := pcRecConst) (N := N) (placed_proc hc2bP 6 (by decide)) ctx.hc2bii ctx.hc2bud
  have hc2bs3 := pcCase2BwdStage3_meets (placed_proc hc2bP 9 (by decide))
    hlg ctx.hc2baif ctx.hc2bmg (Kpre2 := kPre2c2b0)
    (by dsimp only [pcRecConst, kC2b0, kPre2c2b0, kLg0]; omega)
  have hc2b := pcCase2Bwd_meets (placed_proc hc2bP 10 (by decide))
    ctx.hc2bp hc2bs1 hc2bs2 hc2bs3 (Kpre := kPre0)
    (by dsimp only [pcRecConst, kC2b0, kPre2c2b0, kS1b0, kS2b0]; omega)
  exact pcRec_step hpcRec_body ctx.hfv ctx.hbow ctx.hgb hc1f hc2f hc1b hc2b ih (by dsimp only [pcRecConst, kBase0]; omega)

/-- Existential corollary of `pcRec_meets_const`. -/
theorem pcRec_meets_exists {w : ℕ} {p : Program} {idx : String → ℕ}
    (hp : pcRecAllMod.Placed p idx) (harr : arrayMod.Placed p idx) :
    ∃ K : ℕ, Meets w p (idx "pcRec") (pcRecSpec w K) :=
  ⟨pcRecConst, pcRec_meets_const hp harr⟩

end NegSSSP.PathCover
