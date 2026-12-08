module

public import WordRAM.Sep.Tactic
public import WordRAM.Sep.CostSpec
public import WordRAM.Syntax
public import WordRAM.Module
public import NegSSSP.PathCover.Prog.ArenaRelabel
public import NegSSSP.PathCover.Prog.SparseSet
public import NegSSSP.PathCover.Prog.IntTests
public import NegSSSP.Dijkstra.GrowModule

/-!
# Shared recursion context, `sumDegs`, and `pcRecSpec`

This file defines the shared read-only context (`PcCtx`), mutable arena/scratch assertions,
`sumDegs` (`O(|xs| + 1)` degree sum from forward and reverse CSR offset arrays), `SameGraph`
transfer lemmas for `Grev`, and the exact recursive specification `pcRecSpec` (with credit-refund
accounting so every recursive call pays its exact choice-dependent work `pcRecCharge`) used by
`Case1Fwd`, `Case1Bwd`, `Case2Fwd`, `Case2Bwd`, `Recurse`, and `TopLevel`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std NegSSSP.Graph NegSSSP.Wram NegSSSP.Dijkstra NegSSSP.Spec

namespace NegSSSP.PathCover

/-! ## `SameGraph` transfer lemmas for `Grev` -/

theorem sameGraph_outEdges_perm {G₁ G₂ : Graph} (h : SameGraph G₁ G₂) (v : ℕ) :
    (outEdges G₁ v).Perm (outEdges G₂ v) := by
  unfold outEdges
  exact (h.2.filter _).map _

theorem sameGraph_interVertexEdges_perm {G₁ G₂ : Graph} (h : SameGraph G₁ G₂)
    (buckets : ℕ → List ℕ) (A : Finset ℕ) (v y : ℕ) :
    (interVertexEdges G₁ buckets A v y (G₁.outDeg v)).Perm
      (interVertexEdges G₂ buckets A v y (G₂.outDeg v)) := by
  unfold interVertexEdges
  rw [show G₁.outDeg v = (outEdges G₁ v).length from (length_outEdges ..).symm,
    show G₂.outDeg v = (outEdges G₂ v).length from (length_outEdges ..).symm,
    List.take_length, List.take_length]
  exact (sameGraph_outEdges_perm h v).flatMap fun _ _ => List.Perm.refl _

theorem sameGraph_interFwdEdges_perm {G₁ G₂ : Graph} (h : SameGraph G₁ G₂)
    (buckets : ℕ → List ℕ) (A : Finset ℕ) (reps prevs : List ℕ) :
    (interFwdEdges G₁ buckets A reps prevs prevs.length).Perm
      (interFwdEdges G₂ buckets A reps prevs prevs.length) := by
  unfold interFwdEdges
  rw [List.take_length]
  induction prevs with
  | nil => exact List.Perm.refl _
  | cons v rest ih =>
    simp only [List.flatMap_cons]
    exact (sameGraph_interVertexEdges_perm h buckets A v (reps.getD v 0)).append ih

theorem sameGraph_revDegPrefix_eq {G₁ G₂ : Graph} (h : SameGraph G₁ G₂) (prevs : List ℕ) (k : ℕ) :
    revDegPrefix G₁ prevs k = revDegPrefix G₂ prevs k := by
  unfold revDegPrefix
  congr 1
  exact List.map_congr_left fun v _ => h.outDeg v

/-! ## `sumDegs`: compute `∑_{v ∈ xs} deg_G(v)` in `O(|xs| + 1)` -/

/-- Sum `G.deg v = outDeg v + inDeg v` over `xs[0 .. len - 1]` using the CSR offset arrays
`oG` of `G` and `oRev` of `Grev` (`SameGraph Grev G.reverse`). -/
wram_def sumDegs (oG, oRev, xs, len) {
  acc := 0
  for i in 0 .. len {
    v := mem[xs + i]
    lo1 := mem[oG + v]
    hi1 := mem[oG + v + 1]
    lo2 := mem[oRev + v]
    hi2 := mem[oRev + v + 1]
    d1 := hi1 - lo1
    d2 := hi2 - lo2
    acc := acc + d1 + d2
  }
  return acc
}

/-- Prefix sum of `G.deg` over `xs.take k`. -/
def degPrefix (G : Graph) (xs : List ℕ) (k : ℕ) : ℕ :=
  ((xs.take k).map G.deg).sum

private theorem degPrefix_zero (G : Graph) (xs : List ℕ) : degPrefix G xs 0 = 0 := by
  simp [degPrefix]

private theorem degPrefix_succ {G : Graph} {xs : List ℕ} {k : ℕ} (hk : k < xs.length) :
    degPrefix G xs (k + 1) = degPrefix G xs k + G.deg xs[k] := by
  unfold degPrefix
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.map_append,
    List.sum_append]
  simp

theorem degPrefix_full_eq_degSum {G : Graph} {xs : List ℕ} (hnd : xs.Nodup) :
    degPrefix G xs xs.length = G.degSum xs.toFinset := by
  unfold degPrefix Graph.degSum
  rw [List.take_length, ← List.sum_toFinset _ hnd]

def sumDegsSpec (w : ℕ) : Spec (Graph × Graph × List ℕ) where
  pre := fun (G, Grev, xs) args => ⨆ (oG : ℕ) (bG : ℕ) (wtG : ℕ) (oRev : ℕ) (bRev : ℕ) (wtRev : ℕ)
      (xsAddr : ℕ),
    ⌜args = [oG, oRev, xsAddr, xs.length] ∧
      G.IsValid ∧ SameGraph Grev G.reverse ∧
      (∀ v ∈ xs, v < G.n) ∧ degPrefix G xs xs.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      wadjNat oG bG wtG G *
      wadjNat oRev bRev wtRev Grev *
      Assn.list xsAddr xs
  post := fun (G, Grev, xs) args r => ⨆ (oG : ℕ) (bG : ℕ) (wtG : ℕ) (oRev : ℕ) (bRev : ℕ) (wtRev : ℕ)
      (xsAddr : ℕ),
    ⌜args = [oG, oRev, xsAddr, xs.length] ∧ r = degPrefix G xs xs.length⌝ *
      wadjNat oG bG wtG G *
      wadjNat oRev bRev wtRev Grev *
      Assn.list xsAddr xs

attribute [local irreducible] wadjNat offsets targets wTargetsNat outAdj start in
theorem sumDegs_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some sumDegs) :
    Meets w p f ((sumDegsSpec w).withCost fun x _ => 70 * x.2.2.length + 25) := by
  sep_enter ⟨G, Grev, xs⟩ with hv hrev hlt htot hw1
  sep_apply wadjNat_eq oG bG wtG G
  sep_apply wadjNat_eq oRev bRev wtRev Grev
  have hgn : Grev.n = G.n := hrev.1
  have hlenO : (offsets G.n (outAdj G)).length = G.n + 1 := length_offsets _ _
  have hlenOR : (offsets Grev.n (outAdj Grev)).length = Grev.n + 1 := length_offsets _ _
  sep_step
  sep_for (fun i (s : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[oG, oRev, xsAddr, xs.length, degPrefix G xs i, i, s.1, s.2.1, s.2.2.1, s.2.2.2.1,
      s.2.2.2.2.1, s.2.2.2.2.2.1, s.2.2.2.2.2.2],
     i ≤ xs.length,
     (((60 * (xs.length - i) + 10 : ℕ) : ℤ)),
     [Assn.list oG (offsets G.n (outAdj G)),
      Assn.list bG (targets G.n (outAdj G)),
      Assn.list wtG (wTargetsNat G),
      Assn.list oRev (offsets Grev.n (outAdj Grev)),
      Assn.list bRev (targets Grev.n (outAdj Grev)),
      Assn.list wtRev (wTargetsNat Grev),
      Assn.list xsAddr xs]⟩) with ⟨v, lo1, hi1, lo2, hi2, d1, d2⟩
  · have hvi : xs[i] < G.n := hlt xs[i] (List.getElem_mem hhi)
    have hvi_rev : xs[i] < Grev.n := by omega
    have hlo1 : (offsets G.n (outAdj G))[xs[i]]'(by omega) = start (outAdj G) xs[i] := by
      rw [← List.getD_eq_getElem _ 0 (by omega), offsets_getD _ (by omega)]
    have hhi1 : (offsets G.n (outAdj G))[xs[i] + 1]'(by omega) = start (outAdj G) (xs[i] + 1) := by
      rw [← List.getD_eq_getElem _ 0 (by omega), offsets_getD _ (by omega)]
    have hlo2 : (offsets Grev.n (outAdj Grev))[xs[i]]'(by omega) = start (outAdj Grev) xs[i] := by
      rw [← List.getD_eq_getElem _ 0 (by omega), offsets_getD _ (by omega)]
    have hhi2 : (offsets Grev.n (outAdj Grev))[xs[i] + 1]'(by omega) = start (outAdj Grev) (xs[i] + 1) := by
      rw [← List.getD_eq_getElem _ 0 (by omega), offsets_getD _ (by omega)]
    have hd1_eq : start (outAdj G) (xs[i] + 1) - start (outAdj G) xs[i] = G.outDeg xs[i] := by
      rw [start_succ, length_outAdj]; omega
    have hd2_eq : start (outAdj Grev) (xs[i] + 1) - start (outAdj Grev) xs[i] = G.inDeg xs[i] := by
      rw [start_succ, length_outAdj, Nat.add_sub_cancel_left, hrev.outDeg, outDeg_reverse]
    have hstep := degPrefix_succ (G := G) hhi
    have hle_tot : degPrefix G xs (i + 1) ≤ degPrefix G xs xs.length := by
      unfold degPrefix
      conv_rhs => rw [List.take_length, ← List.take_append_drop (i + 1) xs, List.map_append,
        List.sum_append]
      exact Nat.le_add_right _ _
    have hdeg_def : G.deg xs[i] = G.outDeg xs[i] + G.inDeg xs[i] := rfl
    sep_run
  · sep_apply (wadjNat_eq oG bG wtG G).symm
    sep_apply (wadjNat_eq oRev bRev wtRev Grev).symm
    sep_run

theorem sumDegs_meetsO {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some sumDegs) :
    MeetsO w p f (sumDegsSpec w) fun x _ => x.2.2.length + 1 :=
  MeetsO.of_meets (sumDegs_meets hp) (by wram_dominated)

/-! ## Shared read-only context `PcCtx` and memory bundles -/

/-- The 21 fixed addresses stored in the 27-word read-only context block `ctx`. -/
structure PcCtx where
  ctx : ℕ
  oG : ℕ
  bG : ℕ
  wtG : ℕ
  oRev : ℕ
  bRev : ℕ
  wtRev : ℕ
  st1 : ℕ
  st2 : ℕ
  md : ℕ
  tmpMark : ℕ
  tmpMark2 : ℕ
  parOut : ℕ
  parIn : ℕ
  piArr : ℕ
  nextArr : ℕ
  headArr : ℕ
  tailArr : ℕ
  repArr : ℕ
  edgeU : ℕ
  edgeV : ℕ
  edgeW : ℕ

/-- The 27-word list written at `c.ctx`. -/
def PcCtx.toList (c : PcCtx) (G : Graph) (dEff lam : ℕ) : List ℕ :=
  [c.oG, c.bG, c.wtG, c.oRev, c.bRev, c.wtRev,
   G.n, G.m, dEff, lam, lam, lam + 9 * Nat.clog 2 G.n,
   c.st1, c.st2, c.md, c.tmpMark, c.tmpMark2, c.parOut, c.parIn,
   c.piArr, c.nextArr, c.headArr, c.tailArr, c.repArr,
   c.edgeU, c.edgeV, c.edgeW]

@[simp, sep_len] theorem PcCtx.length_toList (c : PcCtx) (G : Graph) (dEff lam : ℕ) :
    (c.toList G dEff lam).length = 27 := rfl

/-- Constant validity and word-size invariants held throughout the entire `pcRec` recursion. -/
def PcCtxValid (w : ℕ) (G Grev : Graph) (dEff lam nCap mCap : ℕ) (c : PcCtx) : Prop :=
  G.IsValid ∧ G.IsNonneg ∧ SameGraph Grev G.reverse ∧
  1 ≤ dEff ∧ dEff ≤ G.n * G.maxWeight + 1 ∧
  10000 * Real.logb 2 ((G.n : ℝ) + 2) ^ 4 ≤ (lam : ℝ) ∧
  nCap < 2 ^ w ∧ mCap < 2 ^ w ∧ 1 < 2 ^ w ∧
  (2 * G.m) * (2 * G.m) < 2 ^ w ∧
  G.n * G.maxWeight + 2 * dEff + 2 < 2 ^ w ∧
  (lam + 9 * Nat.clog 2 G.n) * (2 * G.m) + 1 < 2 ^ w ∧
  c.st1 + dijStateSize G.n < 2 ^ w ∧
  c.st2 + dijStateSize G.n < 2 ^ w ∧
  c.md + 6 < 2 ^ w

/-- Read-only context block + forward and reverse graphs. -/
def pcReadOnly (c : PcCtx) (G Grev : Graph) (dEff lam : ℕ) : Assn :=
  Assn.list c.ctx (c.toList G dEff lam) *
  wadjNat c.oG c.bG c.wtG G *
  wadjNat c.oRev c.bRev c.wtRev Grev

/-- Zeroed shared scratch arrays (two Dijkstra states, 6-word metadata, two mark arrays, two
parent arrays). Restored to all zeros before and after every recursive call. -/
def pcScratch (c : PcCtx) (n : ℕ) : Assn :=
  Assn.list c.st1 (List.replicate (dijStateSize n) 0) *
  Assn.list c.st2 (List.replicate (dijStateSize n) 0) *
  Assn.list c.md (List.replicate 6 0) *
  Assn.list c.tmpMark (List.replicate n 0) *
  Assn.list c.tmpMark2 (List.replicate n 0) *
  Assn.list c.parOut (List.replicate n 0) *
  Assn.list c.parIn (List.replicate n 0)

/-- Mutable arena arrays + 3-word state `[pis.length, edges.length, tankPtr]`. -/
def pcArena (c : PcCtx) (nCap mCap state : ℕ) (pis nexts heads tails reps : List ℕ)
    (edges : List (ℕ × ℕ × ℕ)) (tankPtr : ℕ) : Assn :=
  Assn.list c.piArr (pis ++ List.replicate (nCap - pis.length) 0) *
  Assn.list c.nextArr nexts *
  Assn.list c.headArr heads *
  Assn.list c.tailArr tails *
  Assn.list c.repArr reps *
  Assn.list c.edgeU (edges.map (·.1) ++ List.replicate (mCap - edges.length) 0) *
  Assn.list c.edgeV (edges.map (·.2.1) ++ List.replicate (mCap - edges.length) 0) *
  Assn.list c.edgeW (edges.map (·.2.2) ++ List.replicate (mCap - edges.length) 0) *
  Assn.list state [pis.length, edges.length, tankPtr]

/-! ## Credit and tank charges, and `pcRecSpec` -/

/-- Total credits charged to a recursive call `pcRec` on subset `A` with realized choices `chs`. -/
noncomputable def pcRecCharge (K : ℕ) (G : Graph) (dEff lam : ℕ)
    (chs : List ℕ → PathCoverChoices G (dEff : ℝ) (lam : ℝ)) (A : Finset ℕ) : ℕ :=
  K * (Nat.log 2 G.n + 1) *
    (pathCoverWorkAt G (dEff : ℝ) (lam : ℝ) chs [] A +
     pathCoverCallsAt G (dEff : ℝ) (lam : ℝ) chs [] A)

/-- Total bump-tank cells charged to a recursive call `pcRec` on subset `A` with realized choices
`chs`. -/
noncomputable def pcTankCharge (G : Graph) (dEff lam : ℕ)
    (chs : List ℕ → PathCoverChoices G (dEff : ℝ) (lam : ℝ)) (A : Finset ℕ) : ℕ :=
  64 * (pathCoverScanWorkAt G (dEff : ℝ) (lam : ℝ) chs [] A +
        pathCoverCallsAt G (dEff : ℝ) (lam : ℝ) chs [] A)

/-- Logical input to `pcRec`. -/
structure PcRecIn where
  G : Graph
  Grev : Graph
  dEff : ℕ
  lam : ℕ
  nCap : ℕ
  mCap : ℕ
  c : PcCtx
  state : ℕ
  ssBase : ℕ
  framePtr : ℕ
  A : Finset ℕ
  pis0 : List ℕ
  nexts0 : List ℕ
  heads0 : List ℕ
  tails0 : List ℕ
  reps0 : List ℕ
  buckets0 : ℕ → List ℕ
  edges0 : List (ℕ × ℕ × ℕ)
  tankPtr0 : ℕ
  tankRem0 : ℕ
  budget : ℕ

/-- Existential output witness bundled into a single `⨆` for `pcRecSpec.post`. -/
structure PcRecOut (G : Graph) (dEff lam : ℕ) where
  chs : List ℕ → PathCoverChoices G (dEff : ℝ) (lam : ℝ)
  σ : ℕ → ℕ
  newPis : List ℕ
  nexts1 : List ℕ
  heads1 : List ℕ
  tails1 : List ℕ
  reps1 : List ℕ
  buckets1 : ℕ → List ℕ
  newEdges : List (ℕ × ℕ × ℕ)
  tankUsed : ℕ

/-- Pure precondition of `pcRec`. -/
def PcRecPrePure (w K : ℕ) (x : PcRecIn) (args : List ℕ) : Prop :=
  args = [x.c.ctx, x.state, x.ssBase, x.A.card, x.G.degSum x.A, x.framePtr] ∧
  PcCtxValid w x.G x.Grev x.dEff x.lam x.nCap x.mCap x.c ∧
  x.A ⊆ Finset.range x.G.n ∧
  x.nexts0.length = x.nCap ∧
  x.reps0.length = x.G.n ∧
  ValidBuckets x.G.n x.nexts0 x.heads0 x.tails0 x.buckets0 ∧
  (∀ u < x.G.n, ∀ z ∈ x.buckets0 u, z < x.pis0.length) ∧
  (∀ v ∈ x.A, x.buckets0 v = []) ∧
  x.ssBase + 3 * x.G.n < 2 ^ w ∧
  x.framePtr + x.A.card * (3 * x.G.n) < 2 ^ w ∧
  x.tankPtr0 + x.tankRem0 < 2 ^ w ∧
  (∀ chs : List ℕ → PathCoverChoices x.G (x.dEff : ℝ) (x.lam : ℝ),
    x.pis0.length + (pathCoverAt x.G (x.dEff : ℝ) (x.lam : ℝ) chs [] x.A).graph.n ≤ x.nCap ∧
    x.edges0.length + (pathCoverAt x.G (x.dEff : ℝ) (x.lam : ℝ) chs [] x.A).graph.m ≤ x.mCap ∧
    pcTankCharge x.G x.dEff x.lam chs x.A ≤ x.tankRem0 ∧
    pcRecCharge K x.G x.dEff x.lam chs x.A ≤ x.budget)

/-- Pure postcondition of `pcRec` for witness `out`. -/
def PcRecPostPure (_K : ℕ) (x : PcRecIn) (args : List ℕ) (r : ℕ)
    (out : PcRecOut x.G x.dEff x.lam) : Prop :=
  let P := pathCoverAt x.G (x.dEff : ℝ) (x.lam : ℝ) out.chs [] x.A
  args = [x.c.ctx, x.state, x.ssBase, x.A.card, x.G.degSum x.A, x.framePtr] ∧
  r = 0 ∧
  ArenaSlice x.G x.A x.pis0.length out.newPis out.newEdges
    x.buckets0 out.buckets1 x.reps0 out.reps1 P out.σ ∧
  out.nexts1.length = x.nCap ∧
  ValidBuckets x.G.n out.nexts1 out.heads1 out.tails1 out.buckets1 ∧
  (∀ u < x.G.n, ∀ z ∈ out.buckets1 u, z < (x.pis0 ++ out.newPis).length) ∧
  (∀ z < x.pis0.length, (∀ v ∈ x.A, z ∉ x.buckets0 v) →
    out.nexts1.getD z 0 = x.nexts0.getD z 0) ∧
  out.tankUsed ≤ pcTankCharge x.G x.dEff x.lam out.chs x.A

/-- Specification of the recursive `PathCover` procedure `pcRec`.
Takes `budget` credits in `pre` and refunds `budget - pcRecCharge K ... out.chs A` in `post`. -/
def pcRecSpec (w K : ℕ) : Spec PcRecIn where
  pre := fun x args =>
    ⌜PcRecPrePure w K x args⌝ *
    pcReadOnly x.c x.G x.Grev x.dEff x.lam *
    pcScratch x.c x.G.n *
    pcArena x.c x.nCap x.mCap x.state x.pis0 x.nexts0 x.heads0 x.tails0 x.reps0 x.edges0 x.tankPtr0 *
    sparseSet x.ssBase x.G.n x.A *
    Assn.list x.framePtr (List.replicate (x.A.card * (3 * x.G.n)) 0) *
    Assn.list x.tankPtr0 (List.replicate x.tankRem0 0) *
    Assn.credits (x.budget : ℤ)
  post := fun x args r =>
    ⨆ (out : PcRecOut x.G x.dEff x.lam),
      ⌜PcRecPostPure K x args r out⌝ *
      pcReadOnly x.c x.G x.Grev x.dEff x.lam *
      pcScratch x.c x.G.n *
      pcArena x.c x.nCap x.mCap x.state (x.pis0 ++ out.newPis) out.nexts1 out.heads1 out.tails1
        out.reps1 (x.edges0 ++ out.newEdges) (x.tankPtr0 + out.tankUsed) *
      sparseSet x.ssBase x.G.n x.A *
      Assn.list x.framePtr (List.replicate (x.A.card * (3 * x.G.n)) 0) *
      Assn.list (x.tankPtr0 + out.tankUsed) (List.replicate (x.tankRem0 - out.tankUsed) 0) *
      Assn.credits ((x.budget - pcRecCharge K x.G x.dEff x.lam out.chs x.A : ℕ) : ℤ) *
      Assn.gc

/-- Recursion measure for `meets_of_below`: cardinality `|A|`. -/
def pcRecMeasure (x : PcRecIn) (_args : List ℕ) : ℕ := x.A.card

/-! ## Helper lemmas for `PcCtxValid` and `pcRecSpec` -/

theorem PcCtxValid.lam_ge_10000 {w : ℕ} {G Grev : Graph} {dEff lam nCap mCap : ℕ} {c : PcCtx}
    (h : PcCtxValid w G Grev dEff lam nCap mCap c) : 10000 ≤ lam := by
  have h1 := (slack_n_of_add_two G.n h.2.2.2.2.2.1).1
  exact_mod_cast h1

theorem PcCtxValid.lam_pos_real {w : ℕ} {G Grev : Graph} {dEff lam nCap mCap : ℕ} {c : PcCtx}
    (h : PcCtxValid w G Grev dEff lam nCap mCap c) : (0 : ℝ) < (lam : ℝ) := by
  have := h.lam_ge_10000
  exact_mod_cast (by omega : 0 < lam)

theorem PcCtxValid.lam_slack_n {w : ℕ} {G Grev : Graph} {dEff lam nCap mCap : ℕ} {c : PcCtx}
    (h : PcCtxValid w G Grev dEff lam nCap mCap c) :
    10000 * Real.logb 2 (G.n : ℝ) ^ 4 ≤ (lam : ℝ) :=
  (slack_n_of_add_two G.n h.2.2.2.2.2.1).2

theorem PcCtxValid.aStop_le_bStop {w : ℕ} {G Grev : Graph} {dEff lam nCap mCap : ℕ} {c : PcCtx}
    (_h : PcCtxValid w G Grev dEff lam nCap mCap c) :
    lam ≤ lam + 9 * Nat.clog 2 G.n := Nat.le_add_right _ _

theorem PcCtxValid.degSum_le_two_m {w : ℕ} {G Grev : Graph} {dEff lam nCap mCap : ℕ} {c : PcCtx}
    (h : PcCtxValid w G Grev dEff lam nCap mCap c) {A : Finset ℕ} (hA : A ⊆ Finset.range G.n) :
    G.degSum A ≤ 2 * G.m := by
  calc G.degSum A ≤ G.degSum (Finset.range G.n) := Finset.sum_le_sum_of_subset hA
    _ = 2 * G.m := h.1.degSum_range

/-- Split a zeroed list of length `m` at `k ≤ m`. -/
theorem list_replicate_zero_carve (p k m : ℕ) (h : k ≤ m) :
    Assn.list p (List.replicate m 0) =
      Assn.list p (List.replicate k 0) * Assn.list (p + k) (List.replicate (m - k) 0) := by
  conv_lhs => rw [show m = k + (m - k) by omega]
  exact list_replicate_split p k (m - k)

/-- `markArr n S 1` satisfies `ValidMarks n S`. -/
theorem validMarks_markArr (n : ℕ) (S : Finset ℕ) : ValidMarks n S (markArr n S 1) := by
  refine ⟨length_markArr n S 1, fun v hv => ?_⟩
  rw [List.getD_eq_getElem _ 0 (by rw [length_markArr]; exact hv), markArr_getElem]

/-- `markArr n S 1` is zero outside `xs` when `xs.toFinset = S`. -/
theorem markArr_zero_outside {n : ℕ} {xs : List ℕ} {S : Finset ℕ} (hset : xs.toFinset = S) :
    ∀ v < (markArr n S 1).length, v ∉ xs → (markArr n S 1).getD v 0 = 0 := by
  intro v hv hnot
  rw [length_markArr] at hv
  rw [List.getD_eq_getElem _ 0 (by rw [length_markArr]; exact hv), markArr_getElem]
  have hvS : v ∉ S := by rwa [← hset, List.mem_toFinset]
  simp [hvS]

/-! ## Module -/

def recSpecMod : Module String := ⟨[
  ("sumDegs", fun _ => sumDegs)
]⟩

theorem recSpecMod_noRand : recSpecMod.NoRand := by
  unfold recSpecMod
  wram_no_rand

theorem recSpecMod_meetsO {w : ℕ} {p : Program} {idx : String → ℕ}
    (hp : recSpecMod.Placed p idx) :
    MeetsO w p (idx "sumDegs") (sumDegsSpec w) fun x _ => x.2.2.length + 1 :=
  sumDegs_meetsO (hp.get (n := "sumDegs") (b := fun _ => sumDegs) (by simp [recSpecMod]))

end NegSSSP.PathCover
