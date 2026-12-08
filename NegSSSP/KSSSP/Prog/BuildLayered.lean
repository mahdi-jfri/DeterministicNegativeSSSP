module

public import NegSSSP.KSSSP.Prog.BuildLayeredHelpers
import WordRAM.Sep.Tactic

/-!
# Building the layered graph `G''` on the word RAM

Implements `buildLayeredGraph`, which constructs the exact CSR representation
`wadj o'' b'' wt'' (layeredGraph H G' π rep s x)` of the layered graph `G''` of Section 5.1 in
`O(G''.n + G''.m + x + 1)` time and `layeredSpace G'.n G''.m x = x * G'.n + 2 + 2 * G''.m` words
of space (zero scratch beyond the output CSR arrays and the 4-word output header).
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std NegSSSP.Wram

namespace NegSSSP.KSSSP

/-! ## Layer prefix/start arithmetic and full CSR decomposition of `G''` -/

/-- Number of edges emitted by the first `k` vertices of a single layer of `G''`. -/
def layerPrefix (H G' : Graph) (π : ℕ → ℕ) (hasNext : Bool) (k : ℕ) : ℕ :=
  start (outAdj G') k + if hasNext then layeredDegSum H π k else 0

/-- Total number of edges emitted by all `G'.n` vertices of a single layer of `G''`. -/
def layerTotal (H G' : Graph) (π : ℕ → ℕ) (hasNext : Bool) : ℕ :=
  G'.m + if hasNext then layeredDegSum H π G'.n else 0

/-- Starting edge index of layer `i` (`0 ≤ i ≤ x`) in `G''`. -/
def layerStart (H G' : Graph) (π : ℕ → ℕ) (x i : ℕ) : ℕ :=
  i * G'.m + min i (x - 1) * layeredDegSum H π G'.n

theorem layerPrefix_zero (H G' : Graph) (π : ℕ → ℕ) (hasNext : Bool) :
    layerPrefix H G' π hasNext 0 = 0 := by
  cases hasNext <;> simp [layerPrefix, start_zero, layeredDegSum]

theorem layerPrefix_succ (H G' : Graph) (π : ℕ → ℕ) (hasNext : Bool) (k : ℕ) :
    layerPrefix H G' π hasNext (k + 1) =
      layerPrefix H G' π hasNext k + G'.outDeg k + if hasNext then H.outDeg (π k) else 0 := by
  cases hasNext <;> simp [layerPrefix, start_succ, length_outAdj, layeredDegSum, List.range_succ]
  omega

theorem layerPrefix_n {H G' : Graph} (hG' : EdgesValid G') (π : ℕ → ℕ) (hasNext : Bool) :
    layerPrefix H G' π hasNext G'.n = layerTotal H G' π hasNext := by
  unfold layerPrefix layerTotal
  rw [start_outAdj_n hG']

theorem layerPrefix_mono (H G' : Graph) (π : ℕ → ℕ) (hasNext : Bool) {a b : ℕ} (h : a ≤ b) :
    layerPrefix H G' π hasNext a ≤ layerPrefix H G' π hasNext b := by
  induction b with
  | zero => rcases Nat.le_zero.mp h with rfl; exact le_rfl
  | succ b ih =>
    rcases Nat.le_succ_iff.mp h with hle | rfl
    · exact le_trans (ih hle) (by rw [layerPrefix_succ]; omega)
    · exact le_rfl

theorem layerStart_zero (H G' : Graph) (π : ℕ → ℕ) (x : ℕ) :
    layerStart H G' π x 0 = 0 := by
  simp [layerStart]

theorem layerStart_succ (H G' : Graph) (π : ℕ → ℕ) {x i : ℕ} (hi : i < x) :
    layerStart H G' π x (i + 1) =
      layerStart H G' π x i + layerTotal H G' π (decide (i + 1 < x)) := by
  unfold layerStart layerTotal
  by_cases h : i + 1 < x
  · simp only [h, decide_true, ↓reduceIte]
    have h1 : min (i + 1) (x - 1) = i + 1 := Nat.min_eq_left (by omega)
    have h2 : min i (x - 1) = i := Nat.min_eq_left (by omega)
    rw [h1, h2]; ring
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    have h1 : min (i + 1) (x - 1) = x - 1 := Nat.min_eq_right (by omega)
    have h2 : min i (x - 1) = x - 1 := by omega
    rw [h1, h2]; ring

theorem layerStart_x (H G' : Graph) (π : ℕ → ℕ) (x : ℕ) :
    layerStart H G' π x x = x * G'.m + (x - 1) * layeredDegSum H π G'.n := by
  unfold layerStart
  rw [Nat.min_eq_right (by omega)]

theorem layerStart_mono (H G' : Graph) (π : ℕ → ℕ) {x a b : ℕ} (hab : a ≤ b) (hb : b ≤ x) :
    layerStart H G' π x a ≤ layerStart H G' π x b := by
  induction b with
  | zero => rcases Nat.le_zero.mp hab with rfl; exact le_rfl
  | succ b ih =>
    rcases Nat.le_succ_iff.mp hab with hle | rfl
    · exact le_trans (ih hle (by omega)) (by rw [layerStart_succ H G' π (by omega)]; omega)
    · exact le_rfl

theorem start_layeredGraph_eq {H G' : Graph} (hG' : EdgesValid G')
    (π rep : ℕ → ℕ) (s x : ℕ) :
    ∀ (i : ℕ), i ≤ x → ∀ (u' : ℕ), (i < x → u' ≤ G'.n) → (i = x → u' = 0) →
      start (outAdj (layeredGraph H G' π rep s x)) (i * G'.n + u') =
        layerStart H G' π x i + layerPrefix H G' π (decide (i + 1 < x)) u' := by
  intro i
  induction i with
  | zero =>
    intro hx u' hlt heq
    by_cases hx0 : x = 0
    · have hu0 : u' = 0 := heq hx0.symm
      subst hu0; simp [start_zero, layerStart_zero, layerPrefix_zero]
    · have hu' : u' ≤ G'.n := hlt (by omega)
      induction u' with
      | zero => simp [start_zero, layerStart_zero, layerPrefix_zero]
      | succ u' ihu =>
        rw [Nat.zero_mul, Nat.zero_add, start_succ]
        have h0 := ihu (by omega) (fun h => absurd h (by omega)) (by omega)
        rw [Nat.zero_mul, Nat.zero_add] at h0
        rw [h0, layerPrefix_succ, length_outAdj, ← length_outEdges]
        have hoe := outEdges_layeredGraph_lt (H := H) hG' π rep s x 0 u' (by omega) (by omega)
        rw [Nat.zero_mul, Nat.zero_add] at hoe
        rw [hoe, length_layerOutEdges]
        omega
  | succ i ihi =>
    intro hi u' hlt heq
    by_cases hix : i + 1 = x
    · have hu0 : u' = 0 := heq hix
      subst hu0
      rw [Nat.add_zero, layerPrefix_zero, Nat.add_zero]
      have hprev := ihi (by omega) G'.n (fun _ => le_rfl) (fun h => by omega)
      have hidx : i * G'.n + G'.n = (i + 1) * G'.n := by ring
      rw [hidx] at hprev
      rw [hprev, layerPrefix_n hG', ← layerStart_succ H G' π (by omega)]
      simp
    · have hu' : u' ≤ G'.n := hlt (by omega)
      induction u' with
      | zero =>
        rw [Nat.add_zero, layerPrefix_zero, Nat.add_zero]
        have hprev := ihi (by omega) G'.n (fun _ => le_rfl) (fun h => by omega)
        have hidx : i * G'.n + G'.n = (i + 1) * G'.n := by ring
        rw [hidx] at hprev
        rw [hprev, layerPrefix_n hG', ← layerStart_succ H G' π (by omega)]
        simp
      | succ u' ihu =>
        have hsucc : (i + 1) * G'.n + (u' + 1) = ((i + 1) * G'.n + u') + 1 := by omega
        rw [hsucc, start_succ, ihu (by omega) (fun h => absurd h hix) (by omega),
          layerPrefix_succ, length_outAdj, ← length_outEdges,
          outEdges_layeredGraph_lt (H := H) hG' π rep s x (i + 1) u' (by omega) (by omega),
          length_layerOutEdges]
        omega

private theorem range_mul_eq (x n' : ℕ) :
    List.range (x * n') = (List.range x).flatMap fun i => (List.range n').map (i * n' + ·) := by
  induction x with
  | zero => simp
  | succ x ih =>
    have hmul : (x + 1) * n' = x * n' + n' := by ring
    rw [hmul, List.range_add, ih, List.range_succ, List.flatMap_append, List.flatMap_singleton]

theorem offsets_layeredGraph_eq {H G' : Graph} (hG' : EdgesValid G')
    (π rep : ℕ → ℕ) (s x : ℕ) :
    offsets (x * G'.n + 1) (outAdj (layeredGraph H G' π rep s x)) =
      ((List.range x).flatMap fun i =>
        (List.range G'.n).map fun u' =>
          layerStart H G' π x i + layerPrefix H G' π (decide (i + 1 < x)) u') ++
      [layerStart H G' π x x, (layeredGraph H G' π rep s x).m] := by
  unfold offsets
  rw [List.range_succ, List.map_append, List.map_singleton,
    List.range_succ, List.map_append, List.map_singleton, List.append_assoc]
  congr 1
  · rw [range_mul_eq, List.map_flatMap]
    apply List.flatMap_congr
    intro i hi
    have hi' : i < x := List.mem_range.1 hi
    rw [List.map_map]
    apply List.map_congr_left
    intro u' hu'
    have hu'' : u' < G'.n := List.mem_range.1 hu'
    exact start_layeredGraph_eq hG' π rep s x i (by omega) u' (fun _ => by omega) (fun h => by omega)
  · simp only [List.cons_append, List.nil_append]
    congr 1
    · have h := start_layeredGraph_eq (H := H) hG' π rep s x x le_rfl 0 (fun h => by omega) (fun _ => rfl)
      rw [Nat.add_zero, layerPrefix_zero, Nat.add_zero] at h
      exact h
    · congr 1
      have h := start_layeredGraph_eq (H := H) hG' π rep s x x le_rfl 0 (fun h => by omega) (fun _ => rfl)
      rw [Nat.add_zero, layerPrefix_zero, Nat.add_zero] at h
      rw [start_succ, h, layerStart_x, length_outAdj, ← length_outEdges,
        outEdges_layeredGraph_src hG', layeredGraph_m_eq_meta]
      simp [layeredSCount, List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul]

theorem targets_layeredGraph_eq {H G' : Graph} (hG' : EdgesValid G')
    (π rep : ℕ → ℕ) (s x : ℕ) :
    targets (x * G'.n + 1) (outAdj (layeredGraph H G' π rep s x)) =
      ((List.range x).flatMap fun i =>
        (List.range G'.n).flatMap fun u' =>
          layerOutAdj H G' π rep (i * G'.n) (decide (i + 1 < x)) u') ++
      outAdj (layeredGraph H G' π rep s x) (x * G'.n) := by
  unfold targets
  rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
  congr 1
  rw [range_mul_eq, List.flatMap_assoc]
  apply List.flatMap_congr
  intro i hi
  have hi' : i < x := List.mem_range.1 hi
  rw [List.flatMap_map]
  apply List.flatMap_congr
  intro u' hu'
  have hu'' : u' < G'.n := List.mem_range.1 hu'
  simp only [outAdj, layerOutAdj, outEdges_layeredGraph_lt hG' π rep s x i u' hi' hu'']

theorem wTargets_layeredGraph_eq {H G' : Graph} (hG' : EdgesValid G')
    (π rep : ℕ → ℕ) (s x : ℕ) :
    wTargets (layeredGraph H G' π rep s x) =
      ((List.range x).flatMap fun i =>
        (List.range G'.n).flatMap fun u' =>
          (layerOutWts H G' π rep (i * G'.n) (decide (i + 1 < x)) u').map encInt) ++
      List.replicate (x * layeredSCount π G'.n s) 0 := by
  unfold wTargets
  change (((List.range (x * G'.n + 1)).flatMap (outWts (layeredGraph H G' π rep s x))).map encInt) = _
  rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.map_append,
    outWts_layeredGraph_src_enc hG']
  congr 1
  rw [range_mul_eq, List.flatMap_assoc, List.map_flatMap]
  apply List.flatMap_congr
  intro i hi
  have hi' : i < x := List.mem_range.1 hi
  rw [List.flatMap_map, List.map_flatMap]
  apply List.flatMap_congr
  intro u' hu'
  have hu'' : u' < G'.n := List.mem_range.1 hu'
  simp only [outWts, layerOutWts, outEdges_layeredGraph_lt hG' π rep s x i u' hi' hu'']

private theorem length_layerOutAdj_flatMap {H G' : Graph} (π rep : ℕ → ℕ)
    (base : ℕ) (hasNext : Bool) (k : ℕ) :
    ((List.range k).flatMap fun u' => layerOutAdj H G' π rep base hasNext u').length =
      layerPrefix H G' π hasNext k := by
  induction k with
  | zero => simp [layerPrefix_zero]
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append, ih,
      layerPrefix_succ]
    simp only [layerOutAdj, List.length_map, length_layerOutEdges]
    omega

private theorem length_layerOutWts_flatMap {H G' : Graph} (π rep : ℕ → ℕ)
    (base : ℕ) (hasNext : Bool) (k : ℕ) :
    ((List.range k).flatMap fun u' => (layerOutWts H G' π rep base hasNext u').map encInt).length =
      layerPrefix H G' π hasNext k := by
  induction k with
  | zero => simp [layerPrefix_zero]
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append, ih,
      layerPrefix_succ]
    simp only [layerOutWts, List.length_map, length_layerOutEdges]
    omega

/-! ## Procedure 1: `copyIntraVertex`, `copyInterVertex`, and `fillLayeredLayer` -/

/-- Copies all intra-layer outgoing edges of vertex `u'` in `G'` into `dstB` and `dstW`,
returning `G'.outDeg u'`. -/
wram_def copyIntraVertex (copyIntraP : ℕ) (o', b', wt', base, u', dstB, dstW) {
  k0 := mem[o' + u']
  k1 := mem[o' + u' + 1]
  len := k1 - k0
  ign := copyIntraP(b', wt', k0, len, base, dstB, dstW)
  return len
}

def copyIntraVertexSpec (w : ℕ) : Spec (Graph × ℕ × ℕ) where
  pre := fun (G', base, u') args => ⨆ (o' : ℕ) (b' : ℕ) (wt' : ℕ) (dstB : ℕ) (dstW : ℕ),
    ⌜args = [o', b', wt', base, u', dstB, dstW] ∧
      EdgesValid G' ∧ u' < G'.n ∧
      base + G'.n < 2 ^ w ∧ G'.m < 2 ^ w ∧
      dstB + G'.outDeg u' < 2 ^ w ∧ dstW + G'.outDeg u' < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      wadj o' b' wt' G' *
      Assn.list dstB (List.replicate (G'.outDeg u') 0) *
      Assn.list dstW (List.replicate (G'.outDeg u') 0)
  post := fun (G', base, u') args v => ⨆ (o' : ℕ) (b' : ℕ) (wt' : ℕ) (dstB : ℕ) (dstW : ℕ),
    ⌜args = [o', b', wt', base, u', dstB, dstW] ∧ v = G'.outDeg u'⌝ *
      wadj o' b' wt' G' *
      Assn.list dstB ((outAdj G' u').map (base + ·)) *
      Assn.list dstW ((outWts G' u').map encInt)

theorem copyIntraVertex_meets {w : ℕ} {p : Program} {f copyIntraP : ℕ}
    (hp : p.procs[f]? = some (copyIntraVertex copyIntraP))
    (hintra : Meets w p copyIntraP ((copyIntraEdgesSpec w).withCost fun x _ => 40 * x.2.2.2 + 25)) :
    Meets w p f ((copyIntraVertexSpec w).withCost fun x _ => 40 * x.1.outDeg x.2.2 + 55) := by
  sep_enter ⟨G', base, u'⟩ with hG' hu' hbase hm' hdstB hdstW hw
  have hwadjG' : wadj o' b' wt' G' =
      Assn.list o' (offsets G'.n (outAdj G')) * Assn.list b' (targets G'.n (outAdj G')) *
        Assn.list wt' (wTargets G') := rfl
  sep_apply hwadjG'
  have ho'0 : (offsets G'.n (outAdj G'))[u']'(by simp; omega) = start (outAdj G') u' := by
    simp [offsets]
  have ho'1 : (offsets G'.n (outAdj G'))[u' + 1]'(by simp; omega) =
      start (outAdj G') (u' + 1) := by simp [offsets]
  have hdiff' : start (outAdj G') (u' + 1) - start (outAdj G') u' = G'.outDeg u' := by
    rw [start_succ, length_outAdj]; omega
  have hst'_le : start (outAdj G') u' + G'.outDeg u' ≤ G'.m := by
    have := start_mono (outAdj G') (show u' + 1 ≤ G'.n by omega)
    rw [start_succ, length_outAdj, start_outAdj_n hG'] at this; exact this
  have htG'_len : (targets G'.n (outAdj G')).length = G'.m := length_targets_outAdj hG'
  have hwG'_len : (wTargets G').length = G'.m := length_wTargets_eq hG'
  have hbase_intra : ∀ j < G'.outDeg u',
      base + (targets G'.n (outAdj G')).getD (start (outAdj G') u' + j) 0 < 2 ^ w := by
    intro j hj
    have hj' : j < (outEdges G' u').length := by rw [length_outEdges]; exact hj
    rw [targets_outAdj_getD hu' hj']
    have hmem : ((outEdges G' u').getD j (0, 0)) ∈ outEdges G' u' := by
      rw [List.getD_eq_getElem _ _ hj']; exact List.getElem_mem _
    have hlt : ((outEdges G' u').getD j (0, 0)).1 < G'.n := (hG' _ (mem_outEdges_iff.1 hmem)).2
    omega
  sep_step
  have hk0_eq : k0 = start (outAdj G') u' := by rw [hk0]; exact ho'0
  rw [hk0_eq]
  sep_step
  have hk1_eq : k1 = start (outAdj G') (u' + 1) := by rw [hk1]; exact ho'1
  rw [hk1_eq]
  sep_step
  have hlen_eq : len = G'.outDeg u' := by rw [hlen]; exact hdiff'
  rw [hlen_eq]
  sep_step from (targets G'.n (outAdj G'), wTargets G', start (outAdj G') u', G'.outDeg u')
  have htb_eq : ((targets G'.n (outAdj G')).drop (start (outAdj G') u')).take (G'.outDeg u') =
      outAdj G' u' := take_drop_targets_eq_outAdj hu'
  have htw_eq : ((wTargets G').drop (start (outAdj G') u')).take (G'.outDeg u') =
      (outWts G' u').map encInt := take_drop_wTargets_eq_outWts hu'
  sep_apply (congrArg (fun l => Assn.list dstB (l.map (base + ·))) htb_eq)
  sep_apply (congrArg (Assn.list dstW) htw_eq)
  sep_apply hwadjG'.symm
  sep_run

/-- Copies all inter-layer outgoing edges of vertex `u'` (projected to `π u'` in `H`, landing at
`baseNext + rep v` in the next layer) into `dstB` and `dstW`, returning `H.outDeg (π u')`. -/
wram_def copyInterVertex (copyInterP : ℕ) (o, b, wt, pi, rep, baseNext, u', dstB, dstW) {
  u := mem[pi + u']
  k0 := mem[o + u]
  k1 := mem[o + u + 1]
  len := k1 - k0
  ign := copyInterP(b, wt, rep, k0, len, baseNext, dstB, dstW)
  return len
}

def copyInterVertexSpec (w : ℕ) : Spec (Graph × Graph × List ℕ × List ℕ × ℕ × ℕ) where
  pre := fun (H, G', πs, reps, baseNext, u') args =>
      ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (pi : ℕ) (rep : ℕ) (dstB : ℕ) (dstW : ℕ),
    let π := fun x => πs.getD x 0
    ⌜args = [o, b, wt, pi, rep, baseNext, u', dstB, dstW] ∧
      EdgesValid H ∧ πs.length = G'.n ∧ reps.length = H.n ∧ u' < G'.n ∧
      π u' < H.n ∧ (∀ v < H.n, reps.getD v 0 < G'.n) ∧
      baseNext + G'.n < 2 ^ w ∧ H.m < 2 ^ w ∧
      dstB + H.outDeg (π u') < 2 ^ w ∧ dstW + H.outDeg (π u') < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      wadj o b wt H * Assn.list pi πs * Assn.list rep reps *
      Assn.list dstB (List.replicate (H.outDeg (π u')) 0) *
      Assn.list dstW (List.replicate (H.outDeg (π u')) 0)
  post := fun (H, _, πs, reps, baseNext, u') args v =>
      ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (pi : ℕ) (rep : ℕ) (dstB : ℕ) (dstW : ℕ),
    let π := fun x => πs.getD x 0
    let repf := fun x => reps.getD x 0
    ⌜args = [o, b, wt, pi, rep, baseNext, u', dstB, dstW] ∧ v = H.outDeg (π u')⌝ *
      wadj o b wt H * Assn.list pi πs * Assn.list rep reps *
      Assn.list dstB ((outAdj H (π u')).map fun t => baseNext + repf t) *
      Assn.list dstW ((outWts H (π u')).map encInt)

theorem copyInterVertex_meets {w : ℕ} {p : Program} {f copyInterP : ℕ}
    (hp : p.procs[f]? = some (copyInterVertex copyInterP))
    (hinter : Meets w p copyInterP
      ((copyInterEdgesSpec w).withCost fun x _ => 50 * x.2.2.2.2 + 25)) :
    Meets w p f ((copyInterVertexSpec w).withCost fun x _ =>
      50 * x.1.outDeg (x.2.2.1.getD x.2.2.2.2.2 0) + 65) := by
  sep_enter ⟨H, G', πs, reps, baseNext, u'⟩
    with hH hπlen hreplen hu' hπu hreplt hbase hHm_lt hdstB hdstW hw
  set π : ℕ → ℕ := fun x => πs.getD x 0
  set repf : ℕ → ℕ := fun x => reps.getD x 0
  change π u' < H.n at hπu
  change dstB + H.outDeg (π u') < 2 ^ w at hdstB
  change dstW + H.outDeg (π u') < 2 ^ w at hdstW
  have hwadjH : wadj o b wt H =
      Assn.list o (offsets H.n (outAdj H)) * Assn.list b (targets H.n (outAdj H)) *
        Assn.list wt (wTargets H) := rfl
  sep_apply hwadjH
  have hpi_get : πs[u']'(by omega) = π u' := (List.getD_eq_getElem _ 0 (by omega)).symm
  have ho0 : (offsets H.n (outAdj H))[π u']'(by simp; omega) = start (outAdj H) (π u') := by
    simp only [offsets, List.getElem_map, List.getElem_range]
  have ho1 : (offsets H.n (outAdj H))[π u' + 1]'(by simp; omega) = start (outAdj H) (π u' + 1) := by
    simp only [offsets, List.getElem_map, List.getElem_range]
  have hdiff : start (outAdj H) (π u' + 1) - start (outAdj H) (π u') = H.outDeg (π u') := by
    rw [start_succ, length_outAdj]; omega
  have hstH_le : start (outAdj H) (π u') + H.outDeg (π u') ≤ H.m := by
    have := start_mono (outAdj H) (show π u' + 1 ≤ H.n by omega)
    rw [start_succ, length_outAdj, start_outAdj_n hH] at this; exact this
  have htH_len : (targets H.n (outAdj H)).length = H.m := length_targets_outAdj hH
  have hwH_len : (wTargets H).length = H.m := length_wTargets_eq hH
  have hinter_val : ∀ j < H.outDeg (π u'),
      (targets H.n (outAdj H)).getD (start (outAdj H) (π u') + j) 0 < reps.length ∧
      baseNext + reps.getD ((targets H.n (outAdj H)).getD
        (start (outAdj H) (π u') + j) 0) 0 < 2 ^ w := by
    intro j hj
    have hj' : j < (outEdges H (π u')).length := by rw [length_outEdges]; exact hj
    rw [targets_outAdj_getD hπu hj']
    have hmem : ((outEdges H (π u')).getD j (0, 0)) ∈ outEdges H (π u') := by
      rw [List.getD_eq_getElem _ _ hj']; exact List.getElem_mem _
    have hvlt : ((outEdges H (π u')).getD j (0, 0)).1 < H.n := (hH _ (mem_outEdges_iff.1 hmem)).2
    have hrlt : reps.getD ((outEdges H (π u')).getD j (0, 0)).1 0 < G'.n := hreplt _ hvlt
    exact ⟨by omega, by omega⟩
  sep_step
  rw [hpi_get]
  sep_step
  have hk0_eq : k0 = start (outAdj H) (π u') := by rw [hk0]; exact ho0
  rw [hk0_eq]
  sep_step
  have hk1_eq : k1 = start (outAdj H) (π u' + 1) := by rw [hk1]; exact ho1
  rw [hk1_eq]
  sep_step
  have hlen_eq : len = H.outDeg (π u') := by rw [hlen]; exact hdiff
  rw [hlen_eq]
  sep_step from (targets H.n (outAdj H), wTargets H, reps, start (outAdj H) (π u'), H.outDeg (π u'))
  have htbH : ((targets H.n (outAdj H)).drop (start (outAdj H) (π u'))).take (H.outDeg (π u')) =
      outAdj H (π u') := take_drop_targets_eq_outAdj hπu
  have htwH : ((wTargets H).drop (start (outAdj H) (π u'))).take (H.outDeg (π u')) =
      (outWts H (π u')).map encInt := take_drop_wTargets_eq_outWts hπu
  sep_apply (congrArg (fun l => Assn.list dstB (l.map fun v => baseNext + repf v)) htbH)
  sep_apply (congrArg (Assn.list dstW) htwH)
  sep_apply hwadjH.symm
  sep_run
  dsimp only [π]; omega

/-- Fills the offsets, targets, and encoded weights of one layer (all `n'` vertices) of `G''`
into `dstO[0..n']`, `dstB[0..layerTotal]`, `dstW[0..layerTotal]`, returning `pos0 + layerTotal`. -/
wram_def fillLayeredLayer (intraVP interVP : ℕ)
    (o, b, wt, o', b', wt', pi, rep, base, n', hasNext, dstO, dstB, dstW, pos0) {
  off := 0
  for u' in 0 .. n' {
    mem[dstO + u'] := pos0 + off
    len := intraVP(o', b', wt', base, u', dstB + off, dstW + off)
    off := off + len
    if hasNext == 1 {
      len := interVP(o, b, wt, pi, rep, base + n', u', dstB + off, dstW + off)
      off := off + len
    }
  }
  return pos0 + off
}

def fillLayeredLayerSpec (w : ℕ) : Spec (Graph × Graph × List ℕ × List ℕ × ℕ × Bool × ℕ) where
  pre := fun (H, G', πs, reps, base, hasNext, pos0) args =>
      ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (o' : ℕ) (b' : ℕ) (wt' : ℕ) (pi : ℕ) (rep : ℕ)
        (dstO : ℕ) (dstB : ℕ) (dstW : ℕ),
    let π := fun u' => πs.getD u' 0
    let tot := layerTotal H G' π hasNext
    ⌜args = [o, b, wt, o', b', wt', pi, rep, base, G'.n, if hasNext then 1 else 0,
        dstO, dstB, dstW, pos0] ∧
      EdgesValid H ∧ EdgesValid G' ∧
      πs.length = G'.n ∧ reps.length = H.n ∧
      (∀ u' < G'.n, π u' < H.n) ∧ (∀ v < H.n, reps.getD v 0 < G'.n) ∧
      base + G'.n + (if hasNext then G'.n else 0) < 2 ^ w ∧
      dstO + G'.n < 2 ^ w ∧ dstB + tot < 2 ^ w ∧ dstW + tot < 2 ^ w ∧
      pos0 + tot < 2 ^ w ∧ H.m < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      wadj o b wt H * wadj o' b' wt' G' * Assn.list pi πs * Assn.list rep reps *
      Assn.list dstO (List.replicate G'.n 0) *
      Assn.list dstB (List.replicate tot 0) *
      Assn.list dstW (List.replicate tot 0)
  post := fun (H, G', πs, reps, base, hasNext, pos0) args v =>
      ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (o' : ℕ) (b' : ℕ) (wt' : ℕ) (pi : ℕ) (rep : ℕ)
        (dstO : ℕ) (dstB : ℕ) (dstW : ℕ),
    let π := fun u' => πs.getD u' 0
    let repf := fun u => reps.getD u 0
    let tot := layerTotal H G' π hasNext
    ⌜args = [o, b, wt, o', b', wt', pi, rep, base, G'.n, if hasNext then 1 else 0,
        dstO, dstB, dstW, pos0] ∧ v = pos0 + tot⌝ *
      wadj o b wt H * wadj o' b' wt' G' * Assn.list pi πs * Assn.list rep reps *
      Assn.list dstO ((List.range G'.n).map fun u' => pos0 + layerPrefix H G' π hasNext u') *
      Assn.list dstB ((List.range G'.n).flatMap fun u' => layerOutAdj H G' π repf base hasNext u') *
      Assn.list dstW ((List.range G'.n).flatMap fun u' =>
        (layerOutWts H G' π repf base hasNext u').map encInt)

private theorem set_map_range_step {n' u' : ℕ} (f : ℕ → ℕ) (hu' : u' < n') :
    ((List.range u').map f ++ List.replicate (n' - u') 0).set u' (f u') =
      (List.range (u' + 1)).map f ++ List.replicate (n' - (u' + 1)) 0 := by
  apply List.ext_getElem
  · simp; omega
  · intro idx h1 h2
    simp only [List.getElem_set]
    by_cases hlt : idx < u'
    · have hne : u' ≠ idx := by omega
      simp only [hne, ↓reduceIte]
      rw [List.getElem_append_left (by simp; omega),
        List.getElem_append_left (by simp; omega)]
      simp
    · by_cases heq : idx = u'
      · subst heq
        simp only [↓reduceIte]
        rw [List.getElem_append_left (by simp)]
        simp
      · have hne : u' ≠ idx := by omega
        simp only [hne, ↓reduceIte]
        rw [List.getElem_append_right (by simp; omega),
          List.getElem_append_right (by simp; omega)]
        simp

private theorem list_replicate_split_layer (a m k : ℕ) :
    Assn.list a (List.replicate (m + k) 0) =
      Assn.list a (List.replicate m 0) * Assn.list (a + m) (List.replicate k 0) := by
  rw [List.replicate_add, Assn.list_append, List.length_replicate]

theorem fillLayeredLayer_meets {w : ℕ} {p : Program} {f intraVP interVP : ℕ}
    (hp : p.procs[f]? = some (fillLayeredLayer intraVP interVP))
    (hintra : Meets w p intraVP ((copyIntraVertexSpec w).withCost fun x _ =>
      40 * x.1.outDeg x.2.2 + 55))
    (hinter : Meets w p interVP ((copyInterVertexSpec w).withCost fun x _ =>
      50 * x.1.outDeg (x.2.2.1.getD x.2.2.2.2.2 0) + 65)) :
    Meets w p f ((fillLayeredLayerSpec w).withCost fun x _ =>
      let (H, G', πs, _, _, hasNext, _) := x
      60 * layerTotal H G' (fun u' => πs.getD u' 0) hasNext + 200 * G'.n + 60) := by
  sep_enter ⟨H, G', πs, reps, base, hasNext, pos0⟩
    with hH hG' hπlen hreplen hπlt hreplt hbase hdstO hdstB hdstW hpos0 hHm_lt hw
  set π : ℕ → ℕ := fun u' => πs.getD u' 0
  set repf : ℕ → ℕ := fun u => reps.getD u 0
  set tot := layerTotal H G' π hasNext
  have h0O : List.replicate G'.n 0 =
      (List.range 0).map (fun u' => pos0 + layerPrefix H G' π hasNext u') ++
        List.replicate (G'.n - 0) 0 := by simp
  have h0B : Assn.list dstB (List.replicate tot 0) =
      Assn.list dstB ((List.range 0).flatMap fun u' => layerOutAdj H G' π repf base hasNext u') *
      Assn.list (dstB + layerPrefix H G' π hasNext 0)
        (List.replicate (tot - layerPrefix H G' π hasNext 0) 0) := by
    simp [layerPrefix_zero, Assn.list_nil]
  have h0W : Assn.list dstW (List.replicate tot 0) =
      Assn.list dstW ((List.range 0).flatMap fun u' =>
        (layerOutWts H G' π repf base hasNext u').map encInt) *
      Assn.list (dstW + layerPrefix H G' π hasNext 0)
        (List.replicate (tot - layerPrefix H G' π hasNext 0) 0) := by
    simp [layerPrefix_zero, Assn.list_nil]
  sep_apply (congrArg (Assn.list dstO) h0O)
  sep_apply h0B
  sep_apply h0W
  have hlp0 : layerPrefix H G' π hasNext 0 = 0 := layerPrefix_zero H G' π hasNext
  sep_step
  sep_for (fun u' (len0 : ℕ) =>
      ⟨[o, b, wt, o', b', wt', pi, rep, base, G'.n, if hasNext then 1 else 0,
        dstO, dstB, dstW, pos0, layerPrefix H G' π hasNext u', u', len0],
       u' ≤ G'.n,
       60 * (tot - layerPrefix H G' π hasNext u') + 190 * (G'.n - u') + 20,
       [wadj o b wt H, wadj o' b' wt' G', Assn.list pi πs, Assn.list rep reps,
        Assn.list dstO ((List.range u').map (fun j => pos0 + layerPrefix H G' π hasNext j) ++
          List.replicate (G'.n - u') 0),
        Assn.list dstB ((List.range u').flatMap fun j => layerOutAdj H G' π repf base hasNext j),
        Assn.list (dstB + layerPrefix H G' π hasNext u')
          (List.replicate (tot - layerPrefix H G' π hasNext u') 0),
        Assn.list dstW ((List.range u').flatMap fun j =>
          (layerOutWts H G' π repf base hasNext j).map encInt),
        Assn.list (dstW + layerPrefix H G' π hasNext u')
          (List.replicate (tot - layerPrefix H G' π hasNext u') 0)]⟩)
    with len0
  · have hpref_u' : layerPrefix H G' π hasNext u' ≤ tot := by
      unfold tot; rw [← layerPrefix_n hG']; exact layerPrefix_mono H G' π hasNext (by omega)
    have hpref_succ : layerPrefix H G' π hasNext (u' + 1) ≤ tot := by
      unfold tot; rw [← layerPrefix_n hG']; exact layerPrefix_mono H G' π hasNext (by omega)
    have hstep_eq : layerPrefix H G' π hasNext (u' + 1) =
        layerPrefix H G' π hasNext u' + G'.outDeg u' +
          if hasNext then H.outDeg (π u') else 0 := layerPrefix_succ H G' π hasNext u'
    have hlenO : ((List.range u').map (fun j => pos0 + layerPrefix H G' π hasNext j) ++
        List.replicate (G'.n - u') 0).length = G'.n := by simp; omega
    have hrem1 : tot - layerPrefix H G' π hasNext u' =
        G'.outDeg u' + (tot - (layerPrefix H G' π hasNext u' + G'.outDeg u')) := by omega
    sep_apply (congrArg (fun k => Assn.list (dstB + layerPrefix H G' π hasNext u')
      (List.replicate k 0)) hrem1)
    sep_apply list_replicate_split_layer (dstB + layerPrefix H G' π hasNext u')
      (G'.outDeg u') (tot - (layerPrefix H G' π hasNext u' + G'.outDeg u'))
    sep_apply (congrArg (fun k => Assn.list (dstW + layerPrefix H G' π hasNext u')
      (List.replicate k 0)) hrem1)
    sep_apply list_replicate_split_layer (dstW + layerPrefix H G' π hasNext u')
      (G'.outDeg u') (tot - (layerPrefix H G' π hasNext u' + G'.outDeg u'))
    have hm'_lt : G'.m < 2 ^ w := by
      have : G'.m ≤ tot := by unfold tot layerTotal; omega
      omega
    sep_step
    sep_step from (G', base, u')
    sep_step
    have hlenB_pre : ((List.range u').flatMap fun j =>
        layerOutAdj H G' π repf base hasNext j).length = layerPrefix H G' π hasNext u' :=
      length_layerOutAdj_flatMap π repf base hasNext u'
    have hlenW_pre : ((List.range u').flatMap fun j =>
        (layerOutWts H G' π repf base hasNext j).map encInt).length =
        layerPrefix H G' π hasNext u' :=
      length_layerOutWts_flatMap π repf base hasNext u'
    sep_step
    · -- hasNext = true
      have hhn : hasNext = true := by cases hasNext <;> simp_all
      subst hhn
      have hu_lt : π u' < H.n := hπlt u' hhi
      have hstep_t : layerPrefix H G' π true (u' + 1) =
          layerPrefix H G' π true u' + G'.outDeg u' + H.outDeg (π u') := by
        simpa using hstep_eq
      have hrem2 : tot - (layerPrefix H G' π true u' + G'.outDeg u') =
          H.outDeg (π u') + (tot - layerPrefix H G' π true (u' + 1)) := by omega
      sep_apply (congrArg (fun k => Assn.list (dstB + layerPrefix H G' π true u' + G'.outDeg u')
        (List.replicate k 0)) hrem2)
      sep_apply list_replicate_split_layer (dstB + layerPrefix H G' π true u' + G'.outDeg u')
        (H.outDeg (π u')) (tot - layerPrefix H G' π true (u' + 1))
      sep_apply (congrArg (fun k => Assn.list (dstW + layerPrefix H G' π true u' + G'.outDeg u')
        (List.replicate k 0)) hrem2)
      sep_apply list_replicate_split_layer (dstW + layerPrefix H G' π true u' + G'.outDeg u')
        (H.outDeg (π u')) (tot - layerPrefix H G' π true (u' + 1))
      have hbase_t : base + G'.n + G'.n < 2 ^ w := by simpa using hbase
      have hdeg_eq : H.outDeg (πs.getD u' 0) = H.outDeg (π u') := rfl
      have hdstB_i : dstB + off + H.outDeg (πs.getD u' 0) < 2 ^ w := by rw [hdeg_eq]; omega
      have hdstW_i : dstW + off + H.outDeg (πs.getD u' 0) < 2 ^ w := by rw [hdeg_eq]; omega
      sep_step from (H, G', πs, reps, base + G'.n, u')
      have hlen_eq : len = H.outDeg (π u') := by rw [hlen]
      have hoff_end : off + len = layerPrefix H G' π true (u' + 1) := by omega
      have hjoinB :
          Assn.list dstB ((List.range u').flatMap fun j => layerOutAdj H G' π repf base true j) *
          Assn.list (dstB + layerPrefix H G' π true u') ((outAdj G' u').map (base + ·)) *
          Assn.list (dstB + layerPrefix H G' π true u' + G'.outDeg u')
            ((outAdj H (π u')).map fun v => base + G'.n + repf v) =
          Assn.list dstB ((List.range (u' + 1)).flatMap fun j =>
            layerOutAdj H G' π repf base true j) := by
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, Assn.list_append,
          hlenB_pre, layerOutAdj_eq]
        simp only [↓reduceIte]
        rw [Assn.list_append, List.length_map, length_outAdj]
        ac_rfl
      have hjoinW :
          Assn.list dstW ((List.range u').flatMap fun j =>
            (layerOutWts H G' π repf base true j).map encInt) *
          Assn.list (dstW + layerPrefix H G' π true u') ((outWts G' u').map encInt) *
          Assn.list (dstW + layerPrefix H G' π true u' + G'.outDeg u')
            ((outWts H (π u')).map encInt) =
          Assn.list dstW ((List.range (u' + 1)).flatMap fun j =>
            (layerOutWts H G' π repf base true j).map encInt) := by
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, Assn.list_append,
          hlenW_pre, layerOutWts_map_encInt]
        simp only [↓reduceIte]
        rw [Assn.list_append, List.length_map, length_outWts]
        ac_rfl
      sep_apply hjoinB
      sep_apply hjoinW
      have hsetO_t := set_map_range_step (fun j => pos0 + layerPrefix H G' π true j) hhi
      sep_apply (congrArg (Assn.list dstO) hsetO_t)
      sep_run
    · -- hasNext = false
      have hhn : hasNext = false := by cases hasNext <;> simp_all
      subst hhn
      have hstep_f : layerPrefix H G' π false (u' + 1) =
          layerPrefix H G' π false u' + G'.outDeg u' := by
        simpa using hstep_eq
      have hjoinB :
          Assn.list dstB ((List.range u').flatMap fun j => layerOutAdj H G' π repf base false j) *
          Assn.list (dstB + layerPrefix H G' π false u') ((outAdj G' u').map (base + ·)) =
          Assn.list dstB ((List.range (u' + 1)).flatMap fun j =>
            layerOutAdj H G' π repf base false j) := by
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, Assn.list_append,
          hlenB_pre, layerOutAdj_eq, ite_eq_right (fun h => absurd h Bool.false_ne_true), List.append_nil]
      have hjoinW :
          Assn.list dstW ((List.range u').flatMap fun j =>
            (layerOutWts H G' π repf base false j).map encInt) *
          Assn.list (dstW + layerPrefix H G' π false u') ((outWts G' u').map encInt) =
          Assn.list dstW ((List.range (u' + 1)).flatMap fun j =>
            (layerOutWts H G' π repf base false j).map encInt) := by
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, Assn.list_append,
          hlenW_pre, layerOutWts_map_encInt, ite_eq_right (fun h => absurd h Bool.false_ne_true), List.append_nil]
      sep_apply hjoinB
      sep_apply hjoinW
      have hsetO_f := set_map_range_step (fun j => pos0 + layerPrefix H G' π false j) hhi
      sep_apply (congrArg (Assn.list dstO) hsetO_f)
      sep_run
  · have hret_lt : pos0 + layerPrefix H G' π hasNext G'.n < 2 ^ w := by
      rw [layerPrefix_n hG']; exact hpos0
    sep_run
    · simp only [Nat.sub_self, List.replicate_zero, List.append_nil]; rfl
    · rw [layerPrefix_n hG']; omega
    · rw [layerPrefix_n hG']

/-! ## Procedure 2: `buildLayeredGraph` -/

/-- Exact space consumed by `buildLayeredGraph`: only the CSR arrays of `G''`. -/
def layeredSpace (n' m'' x : ℕ) : ℕ :=
  x * n' + 2 + 2 * m''

/-- Returns `1` if `i + 1 < x` and `0` otherwise. -/
wram_def isNotLast (i, x) {
  if i + 1 < x {
    return 1
  } else {
    return 0
  }
}

def isNotLastSpec (w : ℕ) : Spec (ℕ × ℕ) where
  pre := fun (i, x) args => ⌜args = [i, x] ∧ i < x ∧ x < 2 ^ w ∧ 1 < 2 ^ w⌝
  post := fun (i, x) args v => ⌜args = [i, x] ∧ v = if decide (i + 1 < x) then 1 else 0⌝

theorem isNotLast_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some isNotLast) :
    Meets w p f ((isNotLastSpec w).withCost fun _ _ => 15) := by
  sep_enter ⟨i, x⟩ with hlt hx hw
  sep_step
  · sep_run
  · sep_run

/-- Builds the layered graph `G'' = layeredGraph H G' π rep s x` in CSR layout, writing
`[G''.m, o'', b'', wt'']` into `hdr[0..3]` and returning `h + layeredSpace G'.n G''.m x`. -/
wram_def buildLayeredGraph (countMetaP isNotLastP fillLayerP fillSrcP : ℕ)
    (o, b, wt, o', b', wt', pi, rep, n', m', s, x, hdr, h) {
  ign := countMetaP(o, pi, n', s, hdr)
  degSum := mem[hdr]
  sCount := mem[hdr + 1]
  mOut := x * m' + (x - 1) * degSum + x * sCount
  oOut := h
  bOut := h + x * n' + 2
  wtOut := h + x * n' + 2 + mOut
  hEnd := h + x * n' + 2 + mOut + mOut
  base := 0
  pos := 0
  for i in 0 .. x {
    hasNext := isNotLastP(i, x)
    pos := fillLayerP(o, b, wt, o', b', wt', pi, rep, base, n', hasNext,
      oOut + base, bOut + pos, wtOut + pos, pos)
    base := base + n'
  }
  mem[oOut + base] := pos
  cnt := fillSrcP(pi, n', s, x, bOut + pos)
  mem[oOut + base + 1] := pos + cnt
  mem[hdr] := mOut
  mem[hdr + 1] := oOut
  mem[hdr + 2] := bOut
  mem[hdr + 3] := wtOut
  return hEnd
}

def buildLayeredGraphSpec (w : ℕ) : Spec (Graph × Graph × List ℕ × List ℕ × ℕ × ℕ × List ℕ) where
  pre := fun (H, G', πs, reps, s, x, hdr0) args =>
      ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (o' : ℕ) (b' : ℕ) (wt' : ℕ) (pi : ℕ) (rep : ℕ)
        (hdr : ℕ) (h : ℕ),
    let π := fun u' => πs.getD u' 0
    let repf := fun u => reps.getD u 0
    let G'' := layeredGraph H G' π repf s x
    ⌜args = [o, b, wt, o', b', wt', pi, rep, G'.n, G'.m, s, x, hdr, h] ∧
      EdgesValid H ∧ EdgesValid G' ∧
      πs.length = G'.n ∧ reps.length = H.n ∧
      (∀ u' < G'.n, π u' < H.n) ∧ (∀ v < H.n, repf v < G'.n) ∧
      2 ≤ x ∧ hdr0.length = 4 ∧
      x < 2 ^ w ∧ s < 2 ^ w ∧ H.m < 2 ^ w ∧ 1 < 2 ^ w ∧
      h + layeredSpace G'.n G''.m x < 2 ^ w⌝ *
      wadj o b wt H * wadj o' b' wt' G' * Assn.list pi πs * Assn.list rep reps *
      Assn.list hdr hdr0 * Assn.free h (layeredSpace G'.n G''.m x)
  post := fun (H, G', πs, reps, s, x, _) args v =>
      ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (o' : ℕ) (b' : ℕ) (wt' : ℕ) (pi : ℕ) (rep : ℕ)
        (hdr : ℕ) (h : ℕ),
    let π := fun u' => πs.getD u' 0
    let repf := fun u => reps.getD u 0
    let G'' := layeredGraph H G' π repf s x
    let oOut := h
    let bOut := h + x * G'.n + 2
    let wtOut := h + x * G'.n + 2 + G''.m
    ⌜args = [o, b, wt, o', b', wt', pi, rep, G'.n, G'.m, s, x, hdr, h] ∧
      v = h + layeredSpace G'.n G''.m x⌝ *
      wadj o b wt H * wadj o' b' wt' G' * Assn.list pi πs * Assn.list rep reps *
      wadj oOut bOut wtOut G'' *
      Assn.list hdr [G''.m, oOut, bOut, wtOut]

private theorem length_offsets_layers {H G' : Graph} (π : ℕ → ℕ) (x i : ℕ) :
    ((List.range i).flatMap fun j =>
      (List.range G'.n).map fun u' =>
        layerStart H G' π x j + layerPrefix H G' π (decide (j + 1 < x)) u').length = i * G'.n := by
  simp [List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul]

private theorem length_targets_layers {H G' : Graph} (hG' : EdgesValid G')
    (π rep : ℕ → ℕ) {x i : ℕ} (hi : i ≤ x) :
    ((List.range i).flatMap fun j =>
      (List.range G'.n).flatMap fun u' =>
        layerOutAdj H G' π rep (j * G'.n) (decide (j + 1 < x)) u').length =
      layerStart H G' π x i := by
  induction i with
  | zero => simp [layerStart_zero]
  | succ i ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
      ih (by omega), length_layerOutAdj_flatMap, layerPrefix_n hG',
      layerStart_succ H G' π (by omega)]

private theorem length_wTargets_layers {H G' : Graph} (hG' : EdgesValid G')
    (π rep : ℕ → ℕ) {x i : ℕ} (hi : i ≤ x) :
    ((List.range i).flatMap fun j =>
      (List.range G'.n).flatMap fun u' =>
        (layerOutWts H G' π rep (j * G'.n) (decide (j + 1 < x)) u').map encInt).length =
      layerStart H G' π x i := by
  induction i with
  | zero => simp [layerStart_zero]
  | succ i ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
      ih (by omega), length_layerOutWts_flatMap, layerPrefix_n hG',
      layerStart_succ H G' π (by omega)]

theorem buildLayeredGraph_meets {w : ℕ} {p : Program} {f countMetaP isNotLastP fillLayerP fillSrcP : ℕ}
    (hp : p.procs[f]? = some (buildLayeredGraph countMetaP isNotLastP fillLayerP fillSrcP))
    (hcnt : Meets w p countMetaP
      ((countLayeredMetaSpec w).withCost fun x _ => 50 * x.2.1.length + 30))
    (hnl : Meets w p isNotLastP ((isNotLastSpec w).withCost fun _ _ => 15))
    (hlay : Meets w p fillLayerP
      ((fillLayeredLayerSpec w).withCost fun x _ =>
        let (H, G', πs, _, _, hasNext, _) := x
        60 * layerTotal H G' (fun u' => πs.getD u' 0) hasNext + 200 * G'.n + 60))
    (hsrc : Meets w p fillSrcP
      ((fillLayeredSrcSpec w).withCost fun x _ => (35 * x.1.length + 60) * x.2.2 + 30)) :
    Meets w p f ((buildLayeredGraphSpec w).withCost fun x _ =>
      let (H, G', πs, reps, s, xk, _) := x
      let G'' := layeredGraph H G' (fun u' => πs.getD u' 0) (fun u => reps.getD u 0) s xk
      400 * (G''.n + G''.m + xk + 1)) := by
  sep_enter ⟨H, G', πs, reps, s, x, hdr0⟩
    with hH hG' hπlen hreplen hπlt hreplt hx2 hhdrLen hxLt hsLt hHm_lt hw hfit
  set π : ℕ → ℕ := fun u' => πs.getD u' 0
  set repf : ℕ → ℕ := fun u => reps.getD u 0
  set G'' := layeredGraph H G' π repf s x
  set degSum := layeredDegSum H π G'.n
  set sCount := layeredSCount π G'.n s
  have hm''_eq : G''.m = x * G'.m + (x - 1) * degSum + x * sCount :=
    layeredGraph_m_eq_meta H G' π repf s x
  have hlayer_x : layerStart H G' π x x = x * G'.m + (x - 1) * degSum := layerStart_x H G' π x
  have hm''_split : G''.m = layerStart H G' π x x + x * sCount := by omega
  have hdeg_lt : degSum < 2 ^ w := by
    have h1 : degSum ≤ (x - 1) * degSum := Nat.le_mul_of_pos_left degSum (by omega)
    unfold layeredSpace at hfit; omega
  have hn'_lt : G'.n < 2 ^ w := by
    have h1 : G'.n ≤ x * G'.n := Nat.le_mul_of_pos_left G'.n (by omega)
    unfold layeredSpace at hfit; omega
  have hsc_lt : sCount < 2 ^ w := by
    have h1 : sCount ≤ x * sCount := Nat.le_mul_of_pos_left sCount (by omega)
    unfold layeredSpace at hfit; omega
  have hhdr_split : hdr0 = hdr0.take 2 ++ hdr0.drop 2 := (List.take_append_drop 2 hdr0).symm
  have hhdr_t2 : (hdr0.take 2).length = 2 := by simp [hhdrLen]
  have hhdr_d2 : (hdr0.drop 2).length = 2 := by simp [hhdrLen]
  sep_apply (congrArg (Assn.list hdr) hhdr_split)
  sep_apply (Assn.list_append hdr (hdr0.take 2) (hdr0.drop 2))
  rw [hhdr_t2]
  have hwadjH : wadj o b wt H =
      Assn.list o (offsets H.n (outAdj H)) * Assn.list b (targets H.n (outAdj H)) *
        Assn.list wt (wTargets H) := rfl
  sep_apply hwadjH
  have hπlt' : ∀ u' < πs.length, πs.getD u' 0 < H.n := by rwa [hπlen]
  have hdeg_lt' : layeredDegSum H (fun u' => πs.getD u' 0) πs.length < 2 ^ w := by rwa [hπlen]
  sep_step from (H, πs, hdr0.take 2)
  sep_apply hwadjH.symm
  have hmeta_eq : [layeredDegSum H (fun u' => πs.getD u' 0) πs.length,
      layeredSCount (fun u' => πs.getD u' 0) πs.length s] = [degSum, sCount] := by
    rw [hπlen]
  sep_apply (congrArg (Assn.list hdr) hmeta_eq)
  have hhdr_rejoin : Assn.list hdr [degSum, sCount] * Assn.list (hdr + 2) (hdr0.drop 2) =
      Assn.list hdr ([degSum, sCount] ++ hdr0.drop 2) := by
    rw [Assn.list_append]; rfl
  sep_apply hhdr_rejoin
  have hsp : layeredSpace G'.n G''.m x = (x * G'.n + 2) + (G''.m + G''.m) := by
    unfold layeredSpace; omega
  sep_apply (congrArg (Assn.free h) hsp)
  have hfree_list : Assn.free h ((x * G'.n + 2) + (G''.m + G''.m)) =
      Assn.list h (List.replicate ((x * G'.n + 2) + (G''.m + G''.m)) 0) := rfl
  sep_apply hfree_list
  sep_apply list_replicate_split_layer h (x * G'.n + 2) (G''.m + G''.m)
  sep_apply list_replicate_split_layer h (x * G'.n) 2
  sep_apply list_replicate_split_layer (h + (x * G'.n + 2)) G''.m G''.m
  sep_apply (congrArg (fun k => Assn.list (h + (x * G'.n + 2)) (List.replicate k 0)) hm''_split)
  sep_apply list_replicate_split_layer (h + (x * G'.n + 2)) (layerStart H G' π x x) (x * sCount)
  sep_apply (congrArg (fun k => Assn.list (h + (x * G'.n + 2) + G''.m) (List.replicate k 0))
    hm''_split)
  sep_apply list_replicate_split_layer (h + (x * G'.n + 2) + G''.m)
    (layerStart H G' π x x) (x * sCount)
  have h0O : Assn.list h (List.replicate (x * G'.n) 0) =
      Assn.list h ((List.range 0).flatMap fun j =>
        (List.range G'.n).map fun u' =>
          layerStart H G' π x j + layerPrefix H G' π (decide (j + 1 < x)) u') *
      Assn.list (h + 0 * G'.n) (List.replicate ((x - 0) * G'.n) 0) := by
    simp [Assn.list_nil]
  have h0B : Assn.list (h + (x * G'.n + 2)) (List.replicate (layerStart H G' π x x) 0) =
      Assn.list (h + x * G'.n + 2) ((List.range 0).flatMap fun j =>
        (List.range G'.n).flatMap fun u' =>
          layerOutAdj H G' π repf (j * G'.n) (decide (j + 1 < x)) u') *
      Assn.list (h + x * G'.n + 2 + layerStart H G' π x 0)
        (List.replicate (layerStart H G' π x x - layerStart H G' π x 0) 0) := by
    have ha : h + (x * G'.n + 2) = h + x * G'.n + 2 := by omega
    rw [ha]; simp [layerStart_zero, Assn.list_nil]
  have h0W : Assn.list (h + (x * G'.n + 2) + G''.m) (List.replicate (layerStart H G' π x x) 0) =
      Assn.list (h + x * G'.n + 2 + G''.m) ((List.range 0).flatMap fun j =>
        (List.range G'.n).flatMap fun u' =>
          (layerOutWts H G' π repf (j * G'.n) (decide (j + 1 < x)) u').map encInt) *
      Assn.list (h + x * G'.n + 2 + G''.m + layerStart H G' π x 0)
        (List.replicate (layerStart H G' π x x - layerStart H G' π x 0) 0) := by
    have ha : h + (x * G'.n + 2) + G''.m = h + x * G'.n + 2 + G''.m := by omega
    rw [ha]; simp [layerStart_zero, Assn.list_nil]
  sep_apply h0O
  sep_apply h0B
  sep_apply h0W
  have hmOut_fit : x * G'.m + (x - 1) * degSum + x * sCount < 2 ^ w := by
    unfold layeredSpace at hfit; omega
  have hmul_fit1 : x * G'.m < 2 ^ w := by omega
  have hmul_fit2 : (x - 1) * degSum < 2 ^ w := by omega
  have hmul_fit3 : x * sCount < 2 ^ w := by omega
  have hsum_fit1 : x * G'.m + (x - 1) * degSum < 2 ^ w := by omega
  have hfit_end : h + x * G'.n + 2 + G''.m + G''.m < 2 ^ w := by unfold layeredSpace at hfit; omega
  have hGn'' : G''.n = x * G'.n + 1 := rfl
  have hn'_le_xn' : G'.n ≤ x * G'.n := Nat.le_mul_of_pos_left G'.n (by omega)
  sep_step
  have hd_eq : degSum_1 = degSum := hdegSum_1
  subst hd_eq
  sep_step
  have hs_eq : sCount_1 = sCount := hsCount_1
  subst hs_eq
  sep_step
  have hmOut_eq : mOut = G''.m := by rw [hmOut, hm''_eq]
  subst hmOut_eq
  sep_step
  sep_step
  subst hbOut
  sep_step
  subst hwtOut
  sep_step
  subst hhEnd
  sep_step
  sep_step
  have hls0 : layerStart H G' π x 0 = 0 := layerStart_zero H G' π x
  sep_for (fun i (hn0 : ℕ) =>
      ⟨[o, b, wt, o', b', wt', pi, rep, G'.n, G'.m, s, x, hdr, h,
        0, degSum, sCount, G''.m, h, h + x * G'.n + 2, h + x * G'.n + 2 + G''.m,
        h + x * G'.n + 2 + G''.m + G''.m, i * G'.n, layerStart H G' π x i, i, hn0, 0],
       i ≤ x,
       60 * (layerStart H G' π x x - layerStart H G' π x i) +
         200 * ((x - i) * G'.n) + 130 * (x - i) + 35 * (x * G'.n) + 60 * x + 120,
       [wadj o b wt H, wadj o' b' wt' G', Assn.list pi πs, Assn.list rep reps,
        Assn.list hdr ([degSum, sCount] ++ hdr0.drop 2),
        Assn.list h ((List.range i).flatMap fun j =>
          (List.range G'.n).map fun u' =>
            layerStart H G' π x j + layerPrefix H G' π (decide (j + 1 < x)) u'),
        Assn.list (h + i * G'.n) (List.replicate ((x - i) * G'.n) 0),
        Assn.list (h + x * G'.n) (List.replicate 2 0),
        Assn.list (h + x * G'.n + 2) ((List.range i).flatMap fun j =>
          (List.range G'.n).flatMap fun u' =>
            layerOutAdj H G' π repf (j * G'.n) (decide (j + 1 < x)) u'),
        Assn.list (h + x * G'.n + 2 + layerStart H G' π x i)
          (List.replicate (layerStart H G' π x x - layerStart H G' π x i) 0),
        Assn.list (h + (x * G'.n + 2) + layerStart H G' π x x) (List.replicate (x * sCount) 0),
        Assn.list (h + x * G'.n + 2 + G''.m) ((List.range i).flatMap fun j =>
          (List.range G'.n).flatMap fun u' =>
            (layerOutWts H G' π repf (j * G'.n) (decide (j + 1 < x)) u').map encInt),
        Assn.list (h + x * G'.n + 2 + G''.m + layerStart H G' π x i)
          (List.replicate (layerStart H G' π x x - layerStart H G' π x i) 0),
        Assn.list (h + (x * G'.n + 2) + G''.m + layerStart H G' π x x)
          (List.replicate (x * sCount) 0)]⟩)
    with hn0
  · have hls_le : layerStart H G' π x i ≤ layerStart H G' π x x :=
      layerStart_mono H G' π (by omega) le_rfl
    have hls1_le : layerStart H G' π x (i + 1) ≤ layerStart H G' π x x :=
      layerStart_mono H G' π (by omega) le_rfl
    have hls_succ : layerStart H G' π x (i + 1) =
        layerStart H G' π x i + layerTotal H G' π (decide (i + 1 < x)) :=
      layerStart_succ H G' π hhi
    have hO_split : (x - i) * G'.n = G'.n + (x - (i + 1)) * G'.n := by
      have : x - i = 1 + (x - (i + 1)) := by omega
      rw [this, Nat.add_mul, Nat.one_mul]
    have hBW_split : layerStart H G' π x x - layerStart H G' π x i =
        layerTotal H G' π (decide (i + 1 < x)) +
          (layerStart H G' π x x - layerStart H G' π x (i + 1)) := by omega
    sep_apply (congrArg (fun k => Assn.list (h + i * G'.n) (List.replicate k 0)) hO_split)
    sep_apply list_replicate_split_layer (h + i * G'.n) G'.n ((x - (i + 1)) * G'.n)
    sep_apply (congrArg (fun k => Assn.list (h + x * G'.n + 2 + layerStart H G' π x i)
      (List.replicate k 0)) hBW_split)
    sep_apply list_replicate_split_layer (h + x * G'.n + 2 + layerStart H G' π x i)
      (layerTotal H G' π (decide (i + 1 < x)))
      (layerStart H G' π x x - layerStart H G' π x (i + 1))
    sep_apply (congrArg (fun k => Assn.list (h + x * G'.n + 2 + G''.m + layerStart H G' π x i)
      (List.replicate k 0)) hBW_split)
    sep_apply list_replicate_split_layer (h + x * G'.n + 2 + G''.m + layerStart H G' π x i)
      (layerTotal H G' π (decide (i + 1 < x)))
      (layerStart H G' π x x - layerStart H G' π x (i + 1))
    have hbase_next : i * G'.n + G'.n + (if decide (i + 1 < x) then G'.n else 0) < 2 ^ w := by
      by_cases hix : i + 1 < x
      · simp only [hix, decide_true, ↓reduceIte]
        have : (i + 2) * G'.n ≤ x * G'.n := Nat.mul_le_mul_right G'.n (by omega)
        have h2 : i * G'.n + G'.n + G'.n = (i + 2) * G'.n := by ring
        omega
      · simp only [hix, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        have : (i + 1) * G'.n ≤ x * G'.n := Nat.mul_le_mul_right G'.n (by omega)
        have h2 : i * G'.n + G'.n = (i + 1) * G'.n := by ring
        omega
    have hO_lt : h + i * G'.n + G'.n < 2 ^ w := by
      have : (i + 1) * G'.n ≤ x * G'.n := Nat.mul_le_mul_right G'.n (by omega)
      have h2 : i * G'.n + G'.n = (i + 1) * G'.n := by ring
      omega
    have hB_lt : h + x * G'.n + 2 + layerStart H G' π x i +
        layerTotal H G' π (decide (i + 1 < x)) < 2 ^ w := by omega
    have hW_lt : h + x * G'.n + 2 + G''.m + layerStart H G' π x i +
        layerTotal H G' π (decide (i + 1 < x)) < 2 ^ w := by omega
    have hpos_lt : layerStart H G' π x i + layerTotal H G' π (decide (i + 1 < x)) < 2 ^ w := by
      omega
    sep_step from (i, x)
    rw [hhasNext]
    sep_step from (H, G', πs, reps, i * G'.n, decide (i + 1 < x), layerStart H G' π x i)
    have hjoinO : Assn.list h ((List.range i).flatMap fun j =>
          (List.range G'.n).map fun u' =>
            layerStart H G' π x j + layerPrefix H G' π (decide (j + 1 < x)) u') *
        Assn.list (h + i * G'.n) ((List.range G'.n).map fun u' =>
          layerStart H G' π x i + layerPrefix H G' π (decide (i + 1 < x)) u') =
        Assn.list h ((List.range (i + 1)).flatMap fun j =>
          (List.range G'.n).map fun u' =>
            layerStart H G' π x j + layerPrefix H G' π (decide (j + 1 < x)) u') := by
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, Assn.list_append,
        length_offsets_layers]
    have hjoinB : Assn.list (h + x * G'.n + 2) ((List.range i).flatMap fun j =>
          (List.range G'.n).flatMap fun u' =>
            layerOutAdj H G' π repf (j * G'.n) (decide (j + 1 < x)) u') *
        Assn.list (h + x * G'.n + 2 + layerStart H G' π x i)
          ((List.range G'.n).flatMap fun u' =>
            layerOutAdj H G' π repf (i * G'.n) (decide (i + 1 < x)) u') =
        Assn.list (h + x * G'.n + 2) ((List.range (i + 1)).flatMap fun j =>
          (List.range G'.n).flatMap fun u' =>
            layerOutAdj H G' π repf (j * G'.n) (decide (j + 1 < x)) u') := by
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, Assn.list_append,
        length_targets_layers hG' π repf (by omega)]
    have hjoinW : Assn.list (h + x * G'.n + 2 + G''.m) ((List.range i).flatMap fun j =>
          (List.range G'.n).flatMap fun u' =>
            (layerOutWts H G' π repf (j * G'.n) (decide (j + 1 < x)) u').map encInt) *
        Assn.list (h + x * G'.n + 2 + G''.m + layerStart H G' π x i)
          ((List.range G'.n).flatMap fun u' =>
            (layerOutWts H G' π repf (i * G'.n) (decide (i + 1 < x)) u').map encInt) =
        Assn.list (h + x * G'.n + 2 + G''.m) ((List.range (i + 1)).flatMap fun j =>
          (List.range G'.n).flatMap fun u' =>
            (layerOutWts H G' π repf (j * G'.n) (decide (j + 1 < x)) u').map encInt) := by
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, Assn.list_append,
        length_wTargets_layers hG' π repf (by omega)]
    sep_apply hjoinO
    sep_apply hjoinB
    sep_apply hjoinW
    sep_run
    · have h1 : h + i * G'.n + G'.n = h + (i + 1) * G'.n := by ring
      rw [h1]
      dsimp only [π] at hls_succ ⊢
      rw [hls_succ]
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      ring_nf
      sep_entail
    · rw [hpos]; exact hls_succ.symm
  · simp only [Nat.sub_self, Nat.zero_mul, List.replicate_zero, Assn.list_nil]
    have hsrcB_addr : h + (x * G'.n + 2) + layerStart H G' π x x =
        h + x * G'.n + 2 + layerStart H G' π x x := by omega
    have hsrcW_addr : h + (x * G'.n + 2) + G''.m + layerStart H G' π x x =
        h + x * G'.n + 2 + G''.m + layerStart H G' π x x := by omega
    have hrep2 : List.replicate 2 0 = [0, 0] := rfl
    sep_apply (congrArg (fun a => Assn.list a (List.replicate (x * sCount) 0)) hsrcB_addr)
    sep_apply (congrArg (fun a => Assn.list a (List.replicate (x * sCount) 0)) hsrcW_addr)
    sep_apply (congrArg (Assn.list (h + x * G'.n)) hrep2)
    have hsc_len : sCount = layeredSCount (fun u' => πs.getD u' 0) πs.length s := by
      rw [hπlen]
    have hsrc_len : x * πs.length < 2 ^ w := by rw [hπlen]; unfold layeredSpace at hfit; omega
    have hsrc_fit : h + x * G'.n + 2 + layerStart H G' π x x +
        x * layeredSCount (fun u' => πs.getD u' 0) πs.length s < 2 ^ w := by
      rw [← hsc_len]; unfold layeredSpace at hfit; omega
    sep_apply (congrArg (fun k => Assn.list (h + x * G'.n + 2 + layerStart H G' π x x)
      (List.replicate (x * k) 0)) hsc_len)
    sep_step
    sep_step from (πs, s, x)
    subst hcnt_1
    rw [← hsc_len] at *
    have hjoinO_fin :
        Assn.list h ((List.range x).flatMap fun j =>
          (List.range G'.n).map fun u' =>
            layerStart H G' π x j + layerPrefix H G' π (decide (j + 1 < x)) u') *
        Assn.list (h + x * G'.n) [layerStart H G' π x x, G''.m] =
        Assn.list h (offsets G''.n (outAdj G'')) := by
      change _ = Assn.list h (offsets (x * G'.n + 1) (outAdj G''))
      rw [offsets_layeredGraph_eq hG' π repf s x, Assn.list_append, length_offsets_layers]
    have hjoinB_fin :
        Assn.list (h + x * G'.n + 2) ((List.range x).flatMap fun j =>
          (List.range G'.n).flatMap fun u' =>
            layerOutAdj H G' π repf (j * G'.n) (decide (j + 1 < x)) u') *
        Assn.list (h + x * G'.n + 2 + layerStart H G' π x x)
          ((List.range x).flatMap fun i =>
            ((List.range G'.n).filter fun u' => π u' == s).map (i * G'.n + ·)) =
        Assn.list (h + x * G'.n + 2) (targets G''.n (outAdj G'')) := by
      change _ = Assn.list (h + x * G'.n + 2) (targets (x * G'.n + 1) (outAdj G''))
      rw [targets_layeredGraph_eq hG' π repf s x, Assn.list_append,
        length_targets_layers hG' π repf le_rfl, outAdj_layeredGraph_src hG']
    have hjoinW_fin :
        Assn.list (h + x * G'.n + 2 + G''.m) ((List.range x).flatMap fun j =>
          (List.range G'.n).flatMap fun u' =>
            (layerOutWts H G' π repf (j * G'.n) (decide (j + 1 < x)) u').map encInt) *
        Assn.list (h + x * G'.n + 2 + G''.m + layerStart H G' π x x)
          (List.replicate (x * sCount) 0) =
        Assn.list (h + x * G'.n + 2 + G''.m) (wTargets G'') := by
      rw [wTargets_layeredGraph_eq hG' π repf s x, Assn.list_append,
        length_wTargets_layers hG' π repf le_rfl]
    have hhdr_final : (((([degSum, sCount] ++ hdr0.drop 2).set 0 G''.m).set 1 h).set 2
        (h + x * G'.n + 2)).set 3 (h + x * G'.n + 2 + G''.m) =
        [G''.m, h, h + x * G'.n + 2, h + x * G'.n + 2 + G''.m] := by
      rcases h0d : hdr0.drop 2 with _ | ⟨a2, _ | ⟨a3, _ | _⟩⟩
      · simp [h0d] at hhdr_d2
      · simp [h0d] at hhdr_d2
      · rfl
      · simp [h0d] at hhdr_d2
    have hsetO : ([0, 0].set 0 (layerStart H G' π x x)).set 1 (layerStart H G' π x x + x * sCount) =
        [layerStart H G' π x x, G''.m] := by rw [← hm''_split]; rfl
    have hsrcB_len :
        ((List.range x).flatMap fun i =>
          ((List.range πs.length).filter fun u' => πs.getD u' 0 == s).map (i * πs.length + ·)) =
        ((List.range x).flatMap fun i =>
          ((List.range G'.n).filter fun u' => π u' == s).map (i * G'.n + ·)) := by
      rw [hπlen]
    sep_apply (congrArg (Assn.list (h + x * G'.n + 2 + layerStart H G' π x x)) hsrcB_len)
    sep_step
    sep_step
    sep_step
    sep_step
    sep_step
    sep_apply (congrArg (Assn.list (h + x * G'.n)) hsetO)
    sep_apply hjoinO_fin
    sep_apply hjoinB_fin
    sep_apply hjoinW_fin
    sep_apply (congrArg (Assn.list hdr) hhdr_final)
    have hwadjG'' : Assn.list h (offsets G''.n (outAdj G'')) *
        Assn.list (h + x * G'.n + 2) (targets G''.n (outAdj G'')) *
        Assn.list (h + x * G'.n + 2 + G''.m) (wTargets G'') =
        wadj h (h + x * G'.n + 2) (h + x * G'.n + 2 + G''.m) G'' := rfl
    sep_apply hwadjG''
    sep_run
    · rw [hπlen]
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      ring_nf; omega
    · unfold layeredSpace; dsimp only [G'', π, repf]; omega

/-- Module for building the layered graph `G''`. Standalone (no external dependencies). -/
def buildLayeredMod : Module String := ⟨[
  ("countLayeredMeta", fun _ => countLayeredMeta),
  ("isNotLast", fun _ => isNotLast),
  ("copyIntraEdges", fun _ => copyIntraEdges),
  ("copyInterEdges", fun _ => copyInterEdges),
  ("copyIntraVertex", fun idx => copyIntraVertex (idx "copyIntraEdges")),
  ("copyInterVertex", fun idx => copyInterVertex (idx "copyInterEdges")),
  ("fillLayeredSrcLayer", fun _ => fillLayeredSrcLayer),
  ("fillLayeredSrc", fun idx => fillLayeredSrc (idx "fillLayeredSrcLayer")),
  ("fillLayeredLayer", fun idx => fillLayeredLayer (idx "copyIntraVertex") (idx "copyInterVertex")),
  ("buildLayeredGraph", fun idx => buildLayeredGraph
    (idx "countLayeredMeta") (idx "isNotLast") (idx "fillLayeredLayer") (idx "fillLayeredSrc"))
]⟩

theorem buildLayeredMod_noRand : buildLayeredMod.NoRand := by wram_no_rand

end NegSSSP.KSSSP
