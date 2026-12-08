module

public import NegSSSP.Dijkstra.GrowStep
public import NegSSSP.Dijkstra.Start

/-!
# Interleaved ball growing and finish-other-side (`GrowInterleave.lean`)

This file implements the two main growing loops of Section 4.2 of arXiv:2511.08551v1:

* `dijGrowInterleave (startP, oneStepP) (o1, b1, wt1, o2, b2, wt2, mark, st1, st2, md, n, u, d, a, b)`:
  takes `G` and `Grev` (`SameGraph Grev G.reverse`) in `NegSSSP.Wram.wadjNat` layout (using each
  other's offset arrays as `off2`), marks of `A`, pivot `u ∈ A`, integer parameters `d, a, b`
  (`1 ≤ a ≤ b`), two zeroed state blocks of size `dijStateSize n`, and a 6-word metadata block `md`.
  Alternates 1 step out and 1 step in (out first), stopping when one side reaches its stopping
  index. Returns `0` (out-side) iff `G.degSum (outBall ... (stopOut ...)) ≤ G.degSum (inBall ... (stopIn ...))`
  (ties go out, matching `pathCover`), and `1` (in-side) otherwise. Leaves both `dijState`s and
  `md = growMeta gs1 ++ growMeta gs2` intact.
  Cost: `O((min(deg_G(B^out), deg_G(B^in)) + 1) * (log₂ n + 1))` with no `O(n)` term.

* `dijGrowFinish (oneStepP) (off1, tgt1, wt1, off2, mark, st, md, n, d, a, b)`:
  finishes an unfinished growing side (out-side on `G` or in-side on `G.reverse`) from the state
  left by `dijGrowInterleave` to its stopping index, returning `stopOut` (resp. `stopIn`).
  Cost: `O((deg_G(ball) + 1) * (log₂ n + 1))` with no `O(n)` term.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace NegSSSP.Dijkstra

open NegSSSP NegSSSP.PathCover NegSSSP.Wram

/-! ### Helper facts for `G.reverse` and `SameGraph` -/

theorem maxWeight_reverse (G : Graph) : G.reverse.maxWeight = G.maxWeight := by
  unfold Graph.maxWeight Graph.reverse
  rw [List.map_map]
  rfl

theorem offsets_end_graphWAdj {G₁ G₂ : Graph} (h : SameGraph G₁ G₂)
    (hv₂ : G₂.IsValid) (hn₂ : G₂.IsNonneg) :
    (offsets G₂.n (adjOfW (graphWAdj G₁))).getD G₂.n 0 = G₂.m := by
  have hrep := representsGraph_of_sameGraph h hv₂ hn₂
  rw [WordRAM.Std.offsets_getD _ le_rfl, start_adjOfW_eq_m hv₂ hrep]

private theorem list_replicate_six_split (md : ℕ) :
    Assn.list md (List.replicate 6 0) =
      Assn.list md [0, 0, 0] * Assn.list (md + 3) [0, 0, 0] := by
  have h : List.replicate 6 0 = [0, 0, 0] ++ [0, 0, 0] := rfl
  rw [h, Assn.list_append]
  rfl

private theorem growMeta_split (md : ℕ) (gs1 gs2 : GrowSide) :
    Assn.list md (growMeta gs1 ++ growMeta gs2) =
      Assn.list md (growMeta gs1) * Assn.list (md + 3) (growMeta gs2) := by
  rw [Assn.list_append, length_growMeta]

private theorem cost_interleave_step {T a b : ℕ} (h : a + 1 ≤ b) :
    (2 * (T : ℤ) + 100) * (a : ℤ) + (2 * (T : ℤ) + 100) ≤ (2 * (T : ℤ) + 100) * (b : ℤ) := by
  have h1 : (2 * T + 100) * a + (2 * T + 100) ≤ (2 * T + 100) * b := by
    rw [← Nat.mul_add_one]; exact Nat.mul_le_mul_left _ h
  exact_mod_cast h1

private theorem cost_interleave_done {T b : ℕ} (h : 1 ≤ b) :
    2 * (T : ℤ) + 100 ≤ (2 * (T : ℤ) + 100) * (b : ℤ) := by
  have h1 : (2 * T + 100) * 1 ≤ (2 * T + 100) * b := Nat.mul_le_mul_left _ h
  have h2 : (((2 * T + 100) * 1 : ℕ) : ℤ) ≤ (((2 * T + 100) * b : ℕ) : ℤ) := by exact_mod_cast h1
  push_cast at h2
  linarith

/-! ### `dijGrowInterleave`: interleaved forward/backward ball growing -/

/-- Interleaved forward/backward ball growing (Section 4.2).
Returns `0` if out-side finishes first (including ties), `1` if in-side finishes first. -/
wram_def dijGrowInterleave (startP oneStepP : ℕ)
    (o1, b1, wt1, o2, b2, wt2, mark, st1, st2, md, n, u, d, a, b) {
  x := startP(st1, n, u)
  x := startP(st2, n, u)
  md2 := md + 3
  mem[md + 0] := 0
  mem[md + 1] := 0
  mem[md + 2] := 0
  mem[md2 + 0] := 0
  mem[md2 + 1] := 0
  mem[md2 + 2] := 0
  side := 0
  go := 1
  while go {
    d1 := oneStepP(o1, b1, wt1, o2, mark, st1, md, n, d, a, b)
    if d1 == 0 {
      d2 := oneStepP(o2, b2, wt2, o1, mark, st2, md2, n, d, a, b)
      if d2 == 0 {
        go := 1
      } else {
        side := 1
        go := 0
      }
    } else {
      side := 0
      go := 0
    }
  }
  return side
}

/-- Precondition facts for `dijGrowInterleave`. -/
def GrowInterleavePre (w : ℕ) (G Grev : Graph) (A : Finset ℕ) (u d a b : ℕ)
    (marks : List ℕ) (st1 st2 md : ℕ) : Prop :=
  G.IsValid ∧ G.IsNonneg ∧ SameGraph Grev G.reverse ∧
  u < G.n ∧ u ∈ A ∧ 1 ≤ a ∧ a ≤ b ∧
  ValidMarks G.n A marks ∧
  st1 + dijStateSize G.n < 2 ^ w ∧
  st2 + dijStateSize G.n < 2 ^ w ∧
  md + 6 < 2 ^ w ∧
  G.n * G.maxWeight + 2 * d + 2 < 2 ^ w ∧
  b * (2 * G.m) + 1 < 2 ^ w

/-- Postcondition facts for `dijGrowInterleave`. -/
def GrowInterleavePost (G Grev : Graph) (A : Finset ℕ) (u d a b : ℕ)
    (gs1 gs2 : GrowSide) (ret : ℕ) : Prop :=
  let Bout := outBall G A u (d : ℝ) (stopOut G A u d a b)
  let Bin := inBall G A u (d : ℝ) (stopIn G A u d a b)
  GrowSideInv G (graphWAdj G) A u d a b gs1 ∧
  GrowSideInv G.reverse (graphWAdj Grev) A u d a b gs2 ∧
  (ret = 0 ∨ ret = 1) ∧
  (ret = 0 ↔ G.degSum Bout ≤ G.degSum Bin) ∧
  (ret = 0 → gs1.done = true ∧ gs1.idx = stopOut G A u d a b ∧ gs1.core.sett.toFinset = Bout) ∧
  (ret = 1 → gs2.done = true ∧ gs2.idx = stopIn G A u d a b ∧ gs2.core.sett.toFinset = Bin) ∧
  gs1.core.accesses ≤ min (G.degSum Bout) (G.degSum Bin) ∧
  gs2.core.accesses ≤ min (G.degSum Bout) (G.degSum Bin)

/-- Specification of `dijGrowInterleave`. -/
def dijGrowInterleaveSpec (w : ℕ) :
    Spec (Graph × Graph × Finset ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ) where
  pre := fun (G, Grev, A, u, d, a, b, marks) args =>
    ⨆ (o1 : ℕ) (b1 : ℕ) (wt1 : ℕ) (o2 : ℕ) (b2 : ℕ) (wt2 : ℕ)
      (mark : ℕ) (st1 : ℕ) (st2 : ℕ) (md : ℕ),
      ⌜args = [o1, b1, wt1, o2, b2, wt2, mark, st1, st2, md, G.n, u, d, a, b] ∧
        GrowInterleavePre w G Grev A u d a b marks st1 st2 md⌝ *
      NegSSSP.Wram.wadjNat o1 b1 wt1 G *
      NegSSSP.Wram.wadjNat o2 b2 wt2 Grev *
      Assn.list mark marks *
      Assn.list st1 (List.replicate (dijStateSize G.n) 0) *
      Assn.list st2 (List.replicate (dijStateSize G.n) 0) *
      Assn.list md (List.replicate 6 0)
  post := fun (G, Grev, A, u, d, a, b, marks) args ret =>
    ⨆ (o1 : ℕ) (b1 : ℕ) (wt1 : ℕ) (o2 : ℕ) (b2 : ℕ) (wt2 : ℕ)
      (mark : ℕ) (st1 : ℕ) (st2 : ℕ) (md : ℕ) (gs1 : GrowSide) (gs2 : GrowSide),
      ⌜args = [o1, b1, wt1, o2, b2, wt2, mark, st1, st2, md, G.n, u, d, a, b] ∧
        GrowInterleavePost G Grev A u d a b gs1 gs2 ret⌝ *
      NegSSSP.Wram.wadjNat o1 b1 wt1 G *
      NegSSSP.Wram.wadjNat o2 b2 wt2 Grev *
      Assn.list mark marks *
      dijState st1 G.n (graphWAdj G) gs1.core *
      dijState st2 G.n (graphWAdj Grev) gs2.core *
      Assn.list md (growMeta gs1 ++ growMeta gs2)

/-- Cost of `dijGrowInterleave`: `O((min(deg_G(B^out), deg_G(B^in)) + 1) * (log₂ n + 1))`. -/
noncomputable def dijGrowInterleaveCost (Tstart : ℕ) (ToneStep : ℕ → ℕ)
    (G : Graph) (A : Finset ℕ) (u d a b : ℕ) : ℕ :=
  let K := min (G.degSum (outBall G A u (d : ℝ) (stopOut G A u d a b)))
    (G.degSum (inBall G A u (d : ℝ) (stopIn G A u d a b)))
  (2 * ToneStep G.n + 100) * (K + 1) + 2 * Tstart + 200

private structure InterleaveState where
  side : ℕ
  go : ℕ
  d1 : ℕ
  d2 : ℕ
  gs1 : GrowSide
  gs2 : GrowSide

private def InterleaveInv (G Grev : Graph) (A : Finset ℕ) (u d a b : ℕ)
    (side go : ℕ) (gs1 gs2 : GrowSide) : Prop :=
  let K1 := G.degSum (outBall G A u (d : ℝ) (stopOut G A u d a b))
  let K2 := G.degSum (inBall G A u (d : ℝ) (stopIn G A u d a b))
  let K := min K1 K2
  GrowSideInv G (graphWAdj G) A u d a b gs1 ∧
  GrowSideInv G.reverse (graphWAdj Grev) A u d a b gs2 ∧
  (go = 0 ∨ go = 1) ∧
  (go = 1 →
    gs1.done = false ∧ gs2.done = false ∧
    gs1.core.accesses = gs2.core.accesses ∧
    gs1.core.accesses ≤ K ∧
    (0 < G.deg u → gs1.core.accesses < K)) ∧
  (go = 0 →
    (side = 0 ∨ side = 1) ∧
    (side = 0 ↔ K1 ≤ K2) ∧
    (side = 0 → gs1.done = true) ∧
    (side = 1 → gs2.done = true) ∧
    gs1.core.accesses ≤ K ∧ gs2.core.accesses ≤ K)

theorem dijGrowInterleave_meets {w : ℕ} {p : Program} {f startP oneStepP : ℕ}
    {Tstart : ℕ} {ToneStep : ℕ → ℕ}
    (hp : p.procs[f]? = some (dijGrowInterleave startP oneStepP))
    (hstart : Meets w p startP ((dijStartSpec w).withCost fun _ _ => Tstart))
    (hone : Meets w p oneStepP ((growOneStepSpec w).withCost fun x _ => ToneStep x.1.n)) :
    Meets w p f ((dijGrowInterleaveSpec w).withCost fun x _ =>
      dijGrowInterleaveCost Tstart ToneStep x.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1
        x.2.2.2.2.2.1 x.2.2.2.2.2.2.1) := by
  sep_enter ⟨G, Grev, A, u, d, a, b, marks⟩ with hpre
  obtain ⟨hv, hn, hrev, hu, huA, ha, hab, hmarks, hfit1, hfit2, hmd, hrad_fit, hm_fit⟩ := hpre
  have h1w : 1 < 2 ^ w := by unfold dijStateSize at hfit1; wr_omega
  have hv_rev : G.reverse.IsValid := hv.reverse
  have hn_rev : G.reverse.IsNonneg := Graph.isNonneg_reverse hn
  have hrep1 : RepresentsGraph G (graphWAdj G) := representsGraph_graphWAdj hv hn
  have hrep2 : RepresentsGraph G.reverse (graphWAdj Grev) :=
    representsGraph_of_sameGraph hrev hv_rev hn_rev
  have hoff2_out : ValidOff2 G.n (offsets G.n (adjOfW (graphWAdj Grev))) G.inDeg :=
    validOff2_sameGraph_reverse hrev hv hn
  have hoff2_in : ValidOff2 G.reverse.n (offsets G.n (adjOfW (graphWAdj G))) G.reverse.inDeg :=
    validOff2_reverse_self hv hn
  have hend_rev : (offsets G.n (adjOfW (graphWAdj Grev))).getD G.n 0 = G.m := by
    have := offsets_end_graphWAdj hrev hv_rev hn_rev
    change (offsets G.n (adjOfW (graphWAdj Grev))).getD G.n 0 = G.reverse.m at this
    rwa [Graph.m_reverse] at this
  have hend_fwd : (offsets G.n (adjOfW (graphWAdj G))).getD G.n 0 = G.m :=
    offsets_end_graphWAdj (SameGraph.refl G) hv hn
  have htot_out : G.m + (offsets G.n (adjOfW (graphWAdj Grev))).getD G.n 0 + 1 < 2 ^ w := by
    rw [hend_rev]
    have h1 : 2 * G.m ≤ b * (2 * G.m) := Nat.le_mul_of_pos_left _ (by wr_omega)
    wr_omega
  have htot_in : G.reverse.m + (offsets G.reverse.n (adjOfW (graphWAdj G))).getD G.reverse.n 0 + 1 < 2 ^ w := by
    rw [Graph.m_reverse]
    change G.m + (offsets G.n (adjOfW (graphWAdj G))).getD G.n 0 + 1 < 2 ^ w
    rw [hend_fwd]
    have h1 : 2 * G.m ≤ b * (2 * G.m) := Nat.le_mul_of_pos_left _ (by wr_omega)
    wr_omega
  have hrad_rev : G.reverse.n * G.reverse.maxWeight + 2 * d + 2 < 2 ^ w := by
    change G.n * G.reverse.maxWeight + 2 * d + 2 < 2 ^ w
    rw [maxWeight_reverse]; exact hrad_fit
  have hm_rev : b * (2 * G.reverse.m) + 1 < 2 ^ w := by
    rw [Graph.m_reverse]; exact hm_fit
  set Bout := outBall G A u (d : ℝ) (stopOut G A u d a b)
  set Bin := inBall G A u (d : ℝ) (stopIn G A u d a b)
  set K1 := G.degSum Bout
  set K2 := G.degSum Bin
  set K := min K1 K2
  have hBin_rev : outBall G.reverse A u (d : ℝ) (stopOut G.reverse A u d a b) = Bin := by
    rw [stopOut_reverse hv, outBall_reverse hv]
  have hK2_rev : G.reverse.degSum (outBall G.reverse A u (d : ℝ) (stopOut G.reverse A u d a b)) = K2 := by
    rw [hBin_rev, Graph.degSum_reverse]
  -- Start both Dijkstra states
  sep_step from (G.n, graphWAdj G, u)
  sep_step from (G.n, graphWAdj Grev, u)
  -- Split `wadjNat` into offset/target/weight lists and `md` into two 3-word blocks
  sep_apply wadjNat_eq_dijWadj o1 b1 wt1 G
  sep_apply wadj_eq o1 b1 wt1 G.n (graphWAdj G)
  sep_apply wadjNat_sameGraph_eq (o := o2) (b := b2) (wt := wt2) hrev
  sep_apply wadj_eq o2 b2 wt2 G.reverse.n (graphWAdj Grev)
  sep_apply list_replicate_six_split md
  -- Zero `md` and `md + 3`, initialize `side := 0`, `go := 1`
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_apply (show Assn.list md ((([0, 0, 0].set 0 0).set 1 0).set 2 0) =
    Assn.list md (growMeta (growSideInit u)) from rfl)
  sep_apply (show Assn.list (md + 3) ((([0, 0, 0].set 0 0).set 1 0).set 2 0) =
    Assn.list (md + 3) (growMeta (growSideInit u)) from rfl)
  sep_apply (show dijState st2 G.n (graphWAdj Grev) (dijCoreInit u) =
    dijState st2 G.reverse.n (graphWAdj Grev) (dijCoreInit u) from rfl)
  have hinv1_0 : GrowSideInv G (graphWAdj G) A u d a b (growSideInit u) :=
    growSideInv_init hv hn hrep1 hu huA ha hab
  have hinv2_0 : GrowSideInv G.reverse (graphWAdj Grev) A u d a b (growSideInit u) :=
    growSideInv_init hv_rev hn_rev hrep2 hu huA ha hab
  have hinit_inv : InterleaveInv G Grev A u d a b 0 1 (growSideInit u) (growSideInit u) := by
    refine ⟨hinv1_0, hinv2_0, Or.inr rfl, ?_, by intro h0; cases h0⟩
    refine fun _ => ⟨rfl, rfl, rfl, Nat.zero_le _, fun hdeg => ?_⟩
    have h1 := hinv1_0.not_done_accesses_lt rfl hdeg
    have h2 := hinv2_0.not_done_accesses_lt rfl (by rwa [Graph.deg_reverse])
    rw [hK2_rev] at h2
    exact lt_min h1 h2
  have hcost_def : dijGrowInterleaveCost Tstart ToneStep G A u d a b =
      (2 * ToneStep G.n + 100) * (K + 1) + 2 * Tstart + 200 := rfl
  -- Main interleaved loop
  sep_while (fun (q : InterleaveState) =>
    (⟨[o1, b1, wt1, o2, b2, wt2, mark, st1, st2, md, G.n, u, d, a, b, 0, md + 3,
        q.side, q.go, q.d1, q.d2],
      InterleaveInv G Grev A u d a b q.side q.go q.gs1 q.gs2,
      ((((2 * ToneStep G.n + 100) *
        (if q.go = 0 then 0 else (K - q.gs1.core.accesses) + 1) + 40 : ℕ) : ℤ)),
      [Assn.list o1 (offsets G.n (adjOfW (graphWAdj G))),
       Assn.list b1 (targets G.n (adjOfW (graphWAdj G))),
       Assn.list wt1 (targets G.n (wtOfW (graphWAdj G))),
       Assn.list o2 (offsets G.reverse.n (adjOfW (graphWAdj Grev))),
       Assn.list b2 (targets G.reverse.n (adjOfW (graphWAdj Grev))),
       Assn.list wt2 (targets G.reverse.n (wtOfW (graphWAdj Grev))),
       Assn.list mark marks,
       dijState st1 G.n (graphWAdj G) q.gs1.core,
       dijState st2 G.reverse.n (graphWAdj Grev) q.gs2.core,
       Assn.list md (growMeta q.gs1),
       Assn.list (md + 3) (growMeta q.gs2)]⟩ : SInv))
    (fun q => if q.go = 0 then 0 else (K - q.gs1.core.accesses) + 1)
    from ⟨0, 1, 0, 0, growSideInit u, growSideInit u⟩ with ⟨side, go, d1_0, d2_0, gs1, gs2⟩
  · -- Loop body (`go ≠ 0`)
    obtain ⟨hgs1, hgs2, hgo_or, hgo1_inv, _⟩ := hinv
    have hgo1 : go = 1 := by rcases hgo_or with h0 | h1 <;> [exact absurd h0 hcond; exact h1]
    obtain ⟨hnd1, hnd2, hacc_eq, hacc_leK, hacc_ltK⟩ := hgo1_inv hgo1
    -- Step 1: out-side `growOneStep`
    sep_apply (wadj_eq o1 b1 wt1 G.n (graphWAdj G)).symm
    have hpre1 : GrowOneStepPre w G (graphWAdj G) (offsets G.n (adjOfW (graphWAdj Grev)))
        A u d a b marks gs1 st1 md :=
      ⟨hfit1, by wr_omega, hrad_fit, hm_fit, htot_out, hoff2_out, hmarks, hgs1, hnd1⟩
    sep_step from (G, graphWAdj G, offsets G.n (adjOfW (graphWAdj Grev)), A, u, d, a, b, marks, gs1)
      with hgs1' hacc1_pos hdeg0_1
    sep_apply wadj_eq o1 b1 wt1 G.n (graphWAdj G)
    sep_apply (show Assn.list o2 (offsets G.n (adjOfW (graphWAdj Grev))) =
      Assn.list o2 (offsets G.reverse.n (adjOfW (graphWAdj Grev))) from rfl)
    sep_step
    · -- `d1 == 0`: out-side not done yet -> step in-side!
      have hnd1' : gs'.done = false := by
        rw [hd1] at hcond_1; cases h1 : gs'.done with | false => rfl | true => simp [h1] at hcond_1
      have hdeg_pos : 0 < G.deg u := by
        by_contra h0
        have := (hdeg0_1 (by wr_omega)).1
        simp [hnd1'] at this
      have hacc1' : gs'.core.accesses = gs1.core.accesses + 1 := hacc1_pos hdeg_pos
      have hacc1_lt1 : gs'.core.accesses < K1 := hgs1'.not_done_accesses_lt hnd1' hdeg_pos
      -- Step 2: in-side `growOneStep`
      sep_apply (wadj_eq o2 b2 wt2 G.reverse.n (graphWAdj Grev)).symm
      have hpre2 : GrowOneStepPre w G.reverse (graphWAdj Grev)
          (offsets G.reverse.n (adjOfW (graphWAdj G))) A u d a b marks gs2 st2 (md + 3) :=
        ⟨hfit2, by wr_omega, hrad_rev, hm_rev, htot_in, hoff2_in, hmarks, hgs2, hnd2⟩
      sep_step from (G.reverse, graphWAdj Grev, offsets G.reverse.n (adjOfW (graphWAdj G)),
        A, u, d, a, b, marks, gs2) with _ hgs2' hacc2_pos hdeg0_2
      sep_apply wadj_eq o2 b2 wt2 G.reverse.n (graphWAdj Grev)
      sep_apply (show Assn.list o1 (offsets G.reverse.n (adjOfW (graphWAdj G))) =
        Assn.list o1 (offsets G.n (adjOfW (graphWAdj G))) from rfl)
      have hacc2' : gs'_1.core.accesses = gs2.core.accesses + 1 :=
        hacc2_pos (by rwa [Graph.deg_reverse])
      sep_step
      · -- `d2 == 0`: neither side done -> continue loop
        have hnd2' : gs'_1.done = false := by
          rw [hd2] at hcond_2; cases h1 : gs'_1.done with | false => rfl | true => simp [h1] at hcond_2
        have hacc2_lt2 : gs'_1.core.accesses < K2 := by
          have := hgs2'.not_done_accesses_lt hnd2' (by rwa [Graph.deg_reverse])
          rwa [hK2_rev] at this
        have hlt_K : gs'.core.accesses < K := lt_min hacc1_lt1 (by wr_omega)
        have hinv_next : InterleaveInv G Grev A u d a b side 1 gs' gs'_1 :=
          ⟨hgs1', hgs2', Or.inr rfl,
            fun _ => ⟨hnd1', hnd2', by wr_omega, le_of_lt hlt_K, fun _ => hlt_K⟩,
            (fun h0 => by cases h0)⟩
        sep_run
        refine le_trans ?_ (Assn.mul_le_mul_of_le
          (Assn.le_iSup_of ⟨side, 1, d1, d2, gs', gs'_1⟩ le_rfl) le_rfl)
        sep_entail
        · simp only [hgo1, one_ne_zero, ↓reduceIte]
          change (0 : ℤ) ≤ _ - (ToneStep G.n : ℤ) - _ - (ToneStep G.n : ℤ) - _ - _
          have hmul' := cost_interleave_step (T := ToneStep G.n)
            (a := K - gs'.core.accesses + 1) (b := K - gs1.core.accesses + 1) (by wr_omega)
          push_cast at hmul' ⊢; wr_omega
        · simp only [hgo1, one_ne_zero, ↓reduceIte]; wr_omega
      · -- `d2 != 0`: in-side finished strictly first (`K2 < K1`)!
        have hd2_true : gs'_1.done = true := by
          rw [hd2] at hcond_2; cases h1 : gs'_1.done with | true => rfl | false => simp [h1] at hcond_2
        have hK2_eq : gs'_1.core.accesses = K2 := by
          have := hgs2'.done_accesses_eq hd2_true
          rwa [hK2_rev] at this
        have hK2_lt_K1 : K2 < K1 := by wr_omega
        have hacc2_leK : gs'_1.core.accesses ≤ K := by
          rw [hK2_eq]; exact le_min (le_of_lt hK2_lt_K1) le_rfl
        have hinv_next : InterleaveInv G Grev A u d a b 1 0 gs' gs'_1 :=
          ⟨hgs1', hgs2', Or.inl rfl, (fun h1 => by cases h1),
            fun _ => ⟨Or.inr rfl, ⟨(fun h0 => by cases h0), fun hle => absurd hle (not_le_of_gt hK2_lt_K1)⟩,
              (fun h0 => by cases h0), fun _ => hd2_true, by wr_omega, hacc2_leK⟩⟩
        sep_run
        refine le_trans ?_ (Assn.mul_le_mul_of_le
          (Assn.le_iSup_of ⟨1, 0, d1, d2, gs', gs'_1⟩ le_rfl) le_rfl)
        sep_entail
        · simp only [hgo1, one_ne_zero, ↓reduceIte]
          change (0 : ℤ) ≤ _ - (ToneStep G.n : ℤ) - _ - (ToneStep G.n : ℤ) - _ - _
          have hmul' := cost_interleave_done (T := ToneStep G.n)
            (b := K - gs1.core.accesses + 1) (by wr_omega)
          push_cast at hmul' ⊢; wr_omega
        · simp only [hgo1, one_ne_zero, ↓reduceIte]; wr_omega
    · -- `d1 != 0`: out-side finished first (`K1 ≤ K2`)!
      have hd1_true : gs'.done = true := by
        rw [hd1] at hcond_1; cases h1 : gs'.done with | true => rfl | false => simp [h1] at hcond_1
      have hK1_eq : gs'.core.accesses = K1 := hgs1'.done_accesses_eq hd1_true
      have hK1_le_K2 : K1 ≤ K2 := by
        by_cases hdeg : G.deg u = 0
        · have hK1_0 : K1 = 0 := degSum_outBall_eq_zero_of_deg_zero hu hdeg d _
          wr_omega
        · have hdeg_pos : 0 < G.deg u := by wr_omega
          have hacc1' := hacc1_pos hdeg_pos
          have hacc2_lt : gs2.core.accesses < K2 := by
            have := hgs2.not_done_accesses_lt hnd2 (by rwa [Graph.deg_reverse])
            rwa [hK2_rev] at this
          wr_omega
      have hacc1_leK : gs'.core.accesses ≤ K := by
        rw [hK1_eq]; exact le_min le_rfl hK1_le_K2
      have hinv_next : InterleaveInv G Grev A u d a b 0 0 gs' gs2 :=
        ⟨hgs1', hgs2, Or.inl rfl, (fun h1 => by cases h1),
          fun _ => ⟨Or.inl rfl, ⟨fun _ => hK1_le_K2, fun _ => rfl⟩,
            fun _ => hd1_true, (fun h1 => by cases h1), hacc1_leK, by wr_omega⟩⟩
      sep_run
      refine le_trans ?_ (Assn.mul_le_mul_of_le
        (Assn.le_iSup_of ⟨0, 0, d1, d2_0, gs', gs2⟩ le_rfl) le_rfl)
      sep_entail
      · simp only [hgo1, one_ne_zero, ↓reduceIte]
        have hmul' := cost_interleave_done (T := ToneStep G.n)
          (b := K - gs1.core.accesses + 1) (by wr_omega)
        push_cast at hmul' ⊢; wr_omega
      · simp only [hgo1, one_ne_zero, ↓reduceIte]; wr_omega
  · -- Loop exit (`go = 0`): re-pack `wadjNat` and `growMeta` and return `side`
    obtain ⟨hgs1, hgs2, _, _, hgo0_inv⟩ := hinv
    obtain ⟨hside_or, hside_iff, hside0, hside1, hacc1_le, hacc2_le⟩ := hgo0_inv rfl
    sep_apply (wadj_eq o1 b1 wt1 G.n (graphWAdj G)).symm
    sep_apply (wadjNat_eq_dijWadj o1 b1 wt1 G).symm
    sep_apply (wadj_eq o2 b2 wt2 G.reverse.n (graphWAdj Grev)).symm
    sep_apply (wadjNat_sameGraph_eq (o := o2) (b := b2) (wt := wt2) hrev).symm
    sep_apply (show dijState st2 G.reverse.n (graphWAdj Grev) gs2.core =
      dijState st2 G.n (graphWAdj Grev) gs2.core from rfl)
    sep_apply (growMeta_split md gs1 gs2).symm
    have hpost : GrowInterleavePost G Grev A u d a b gs1 gs2 side := by
      refine ⟨hgs1, hgs2, hside_or, hside_iff, ?_, ?_, hacc1_le, hacc2_le⟩
      · intro h0
        have hd1 := hside0 h0
        exact ⟨hd1, (hgs1.done_spec hd1).1, hgs1.done_sett_eq hd1⟩
      · intro h1
        have hd2 := hside1 h1
        have hidx2 := (hgs2.done_spec hd2).1
        rw [stopOut_reverse hv] at hidx2
        have hsett2 := hgs2.done_sett_eq hd2
        rw [hBin_rev] at hsett2
        exact ⟨hd2, hidx2, hsett2⟩
    sep_run
  · -- Entry cost
    rw [hcost_def]
    simp only [growSideInit, dijCoreInit, one_ne_zero, ↓reduceIte, Nat.sub_zero]
    push_cast; wr_omega

/-! ### `dijGrowFinish`: finish an unfinished side to its stopping index -/

/-- Finish a growing side from its current state to its stopping index, returning `stopOut`. -/
wram_def dijGrowFinish (oneStepP : ℕ) (off1, tgt1, wt1, off2, mark, st, md, n, d, a, b) {
  done := mem[md + 2]
  go := 1 - done
  while go {
    done := oneStepP(off1, tgt1, wt1, off2, mark, st, md, n, d, a, b)
    go := 1 - done
  }
  res := mem[md + 0]
  return res
}

/-- Precondition facts for `dijGrowFinish`. -/
def GrowFinishPre (w : ℕ) (G : Graph) (W : ℕ → List (ℕ × ℕ)) (off2L : List ℕ)
    (A : Finset ℕ) (u d a b : ℕ) (marks : List ℕ) (gs : GrowSide) (st md : ℕ) : Prop :=
  st + dijStateSize G.n < 2 ^ w ∧
  md + 3 < 2 ^ w ∧
  G.n * G.maxWeight + 2 * d + 2 < 2 ^ w ∧
  b * (2 * G.m) + 1 < 2 ^ w ∧
  G.m + off2L.getD G.n 0 + 1 < 2 ^ w ∧
  ValidOff2 G.n off2L G.inDeg ∧
  ValidMarks G.n A marks ∧
  GrowSideInv G W A u d a b gs

/-- Specification of `dijGrowFinish`. -/
def dijGrowFinishSpec (w : ℕ) :
    Spec (Graph × (ℕ → List (ℕ × ℕ)) × List ℕ × Finset ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × GrowSide) where
  pre := fun (G, W, off2L, A, u, d, a, b, marks, gs) args =>
    ⨆ (off1 : ℕ) (tgt1 : ℕ) (wt1 : ℕ) (off2 : ℕ) (mark : ℕ) (st : ℕ) (md : ℕ),
      ⌜args = [off1, tgt1, wt1, off2, mark, st, md, G.n, d, a, b] ∧
        GrowFinishPre w G W off2L A u d a b marks gs st md⌝ *
      wadj off1 tgt1 wt1 G.n W *
      Assn.list off2 off2L *
      Assn.list mark marks *
      dijState st G.n W gs.core *
      Assn.list md (growMeta gs)
  post := fun (G, W, off2L, A, u, d, a, b, marks, _gs) args ret =>
    ⨆ (off1 : ℕ) (tgt1 : ℕ) (wt1 : ℕ) (off2 : ℕ) (mark : ℕ) (st : ℕ) (md : ℕ) (gs' : GrowSide),
      ⌜args = [off1, tgt1, wt1, off2, mark, st, md, G.n, d, a, b] ∧
        GrowSideInv G W A u d a b gs' ∧
        gs'.done = true ∧
        ret = stopOut G A u d a b ∧
        gs'.core.sett.toFinset = outBall G A u (d : ℝ) (stopOut G A u d a b) ∧
        gs'.core.accesses = G.degSum (outBall G A u (d : ℝ) (stopOut G A u d a b))⌝ *
      wadj off1 tgt1 wt1 G.n W *
      Assn.list off2 off2L *
      Assn.list mark marks *
      dijState st G.n W gs'.core *
      Assn.list md (growMeta gs')

/-- Cost of `dijGrowFinish`: `O((deg_G(ball) + 1) * (log₂ n + 1))`. -/
noncomputable def dijGrowFinishCost (ToneStep : ℕ → ℕ) (G : Graph) (A : Finset ℕ) (u d a b : ℕ) : ℕ :=
  (ToneStep G.n + 40) * (G.degSum (outBall G A u (d : ℝ) (stopOut G A u d a b)) + 1) + 80

theorem dijGrowFinish_meets {w : ℕ} {p : Program} {f oneStepP : ℕ} {ToneStep : ℕ → ℕ}
    (hp : p.procs[f]? = some (dijGrowFinish oneStepP))
    (hone : Meets w p oneStepP ((growOneStepSpec w).withCost fun x _ => ToneStep x.1.n)) :
    Meets w p f ((dijGrowFinishSpec w).withCost fun x _ =>
      dijGrowFinishCost ToneStep x.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1
        x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1) := by
  sep_enter ⟨G, W, off2L, A, u, d, a, b, marks, gs0⟩ with hpre
  obtain ⟨hfit, hmd, hrad_fit, hm_fit, htot, hoff2, hmarks, hgs0⟩ := hpre
  have h1w : 1 < 2 ^ w := by unfold dijStateSize at hfit; wr_omega
  set K := G.degSum (outBall G A u (d : ℝ) (stopOut G A u d a b))
  sep_step
  have hdone0 : done = if gs0.done then 1 else 0 := by simpa [growMeta] using hdone
  subst done
  sep_step
  have hgo0 : go = if gs0.done then 0 else 1 := by
    rw [hgo, hdone0]; cases gs0.done <;> simp
  have hcost_def : dijGrowFinishCost ToneStep G A u d a b =
      (ToneStep G.n + 40) * (K + 1) + 80 := rfl
  sep_while (fun (q : ℕ × GrowSide) =>
    (⟨[off1, tgt1, wt1, off2, mark, st, md, G.n, d, a, b,
        if q.2.done then 1 else 0, q.1, 0],
      GrowSideInv G W A u d a b q.2 ∧ q.1 = (if q.2.done then 0 else 1),
      ((((ToneStep G.n + 40) * (if q.2.done then 0 else (K - q.2.core.accesses) + 1) + 30 : ℕ) : ℤ)),
      [wadj off1 tgt1 wt1 G.n W,
       Assn.list off2 off2L,
       Assn.list mark marks,
       dijState st G.n W q.2.core,
       Assn.list md (growMeta q.2)]⟩ : SInv))
    (fun q => if q.2.done then 0 else (K - q.2.core.accesses) + 1)
    from (if gs0.done then 0 else 1, gs0) with ⟨go, gs⟩
  · -- Loop body (`go ≠ 0`, so `gs.done = false`)
    have hnd : gs.done = false := by
      rw [hinv_1] at hcond
      cases h1 : gs.done
      · rfl
      · simp [h1] at hcond
    have hpre1 : GrowOneStepPre w G W off2L A u d a b marks gs st md :=
      ⟨hfit, hmd, hrad_fit, hm_fit, htot, hoff2, hmarks, hinv, hnd⟩
    sep_step from (G, W, off2L, A, u, d, a, b, marks, gs) with hgs' hacc_pos hdeg0
    have hmeas_lt : (if gs'.done then 0 else (K - gs'.core.accesses) + 1) <
        (if gs.done then 0 else (K - gs.core.accesses) + 1) := by
      simp only [hnd, Bool.false_eq_true, ↓reduceIte]
      cases hd' : gs'.done with
      | true => simp
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hdeg_pos : 0 < G.deg u := by
          by_contra h0
          have := (hdeg0 (by wr_omega)).1
          simp [hd'] at this
        have hacc' := hacc_pos hdeg_pos
        have hlt := hgs'.not_done_accesses_lt hd' hdeg_pos
        wr_omega
    have hgo_next : 1 - done = if gs'.done then 0 else 1 := by
      rw [hdone]; cases gs'.done <;> simp
    sep_run
    have hmul : (ToneStep G.n + 40) * (if gs'.done then 0 else (K - gs'.core.accesses) + 1) +
        (ToneStep G.n + 40) ≤
        (ToneStep G.n + 40) * (if gs.done then 0 else (K - gs.core.accesses) + 1) := by
      rw [← Nat.mul_add_one]
      exact Nat.mul_le_mul_left _ (by wr_omega)
    have hmul' : (((ToneStep G.n + 40) * (if gs'.done then 0 else (K - gs'.core.accesses) + 1) +
        (ToneStep G.n + 40) : ℕ) : ℤ) ≤
        (((ToneStep G.n + 40) * (if gs.done then 0 else (K - gs.core.accesses) + 1) : ℕ) : ℤ) := by
      exact_mod_cast hmul
    push_cast at hmul' ⊢; wr_omega
  · -- Loop exit (`go = 0`, so `gs.done = true`)
    have hd_true : gs.done = true := by
      cases h1 : gs.done
      · simp [h1] at hinv_1
      · rfl
    have hidx_eq : gs.idx = stopOut G A u d a b := (hinv.done_spec hd_true).1
    have hsett_eq : gs.core.sett.toFinset = outBall G A u (d : ℝ) (stopOut G A u d a b) :=
      hinv.done_sett_eq hd_true
    have hacc_eq : gs.core.accesses = K := hinv.done_accesses_eq hd_true
    sep_step
    have hres_eq : res = stopOut G A u d a b := by
      have : res = gs.idx := by simpa [growMeta] using hres
      exact this.trans hidx_eq
    sep_run
  · -- Entry cost
    rw [hcost_def]
    cases gs0.done
    · have hle : (K - gs0.core.accesses) + 1 ≤ K + 1 := by wr_omega
      have hmul : (ToneStep G.n + 40) * ((K - gs0.core.accesses) + 1) ≤
          (ToneStep G.n + 40) * (K + 1) := Nat.mul_le_mul_left _ hle
      have hmul' : (((ToneStep G.n + 40) * ((K - gs0.core.accesses) + 1) : ℕ) : ℤ) ≤
          (((ToneStep G.n + 40) * (K + 1) : ℕ) : ℤ) := by exact_mod_cast hmul
      simp only [Bool.false_eq_true, ↓reduceIte]
      push_cast at hmul' ⊢; wr_omega
    · have hnn : (0 : ℤ) ≤ (((ToneStep G.n + 40) * (K + 1) : ℕ) : ℤ) := Int.natCast_nonneg _
      simp only [↓reduceIte, mul_zero]; push_cast at hnn ⊢; wr_omega

/-- In-side specialization of the `dijGrowFinish` postcondition (running on `G.reverse` with
`W = graphWAdj Grev`, `SameGraph Grev G.reverse`). -/
theorem growFinish_post_in {G : Graph} (hv : G.IsValid) {W : ℕ → List (ℕ × ℕ)}
    {A : Finset ℕ} {u d a b ret : ℕ} {gs' : GrowSide}
    (hgs : GrowSideInv G.reverse W A u d a b gs') (hd : gs'.done = true)
    (hret : ret = stopOut G.reverse A u d a b) :
    ret = stopIn G A u d a b ∧
    gs'.core.sett.toFinset = inBall G A u (d : ℝ) (stopIn G A u d a b) ∧
    gs'.core.accesses = G.degSum (inBall G A u (d : ℝ) (stopIn G A u d a b)) := by
  have h1 : ret = stopIn G A u d a b := by rw [hret, stopOut_reverse hv]
  have h2 : gs'.core.sett.toFinset = inBall G A u (d : ℝ) (stopIn G A u d a b) := by
    rw [hgs.done_sett_eq hd, stopOut_reverse hv, outBall_reverse hv]
  have h3 : gs'.core.accesses = G.degSum (inBall G A u (d : ℝ) (stopIn G A u d a b)) := by
    rw [hgs.done_accesses_eq hd, stopOut_reverse hv, outBall_reverse hv, Graph.degSum_reverse]
  exact ⟨h1, h2, h3⟩

end NegSSSP.Dijkstra
