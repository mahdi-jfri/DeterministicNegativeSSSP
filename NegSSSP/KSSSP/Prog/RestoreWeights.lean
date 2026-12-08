module

public import WordRAM.Sep.Tactic
public import WordRAM.Sep.CostSpec
public import WordRAM.Std.Adjacency
public import WordRAM.Syntax
public import WordRAM.Module
public import NegSSSP.KSSSP.Model
public import NegSSSP.Wram.InputBuild
public import NegSSSP.Wram.Reverse

/-!
# Restoring edge weights on a path cover (`restoreWeights`)

Given `wadj o b wt H` (`H.IsValid`), the unweighted CSR topology `Assn.adj o' b' G'₀.n (outAdj G'₀)`
of a projection `(G'₀, π)` onto `H.posPart`, and the projection array `πs` at `piAddr`, this file
builds `wTargets (restoreWeights H G'₀ π)` in `O(H.n + H.m + G'₀.n + G'₀.m + 1)` time and
`restoreSpace H.n G'₀.m = 4 * G'₀.m + 2 * H.n + 1` cells of tank space:

1. `makeProjPairs` pairs each CSR edge slot `k < G'₀.m` with `π (tail k)` into a pair list.
2. `WordRAM.Std.adjBuild` buckets the edge slots `k` by `u = π (tail k) < H.n`.
3. For each `u < H.n`, `restoreMarkOut` writes `encInt (H.wt u v)` into `val[v]` for all
   out-neighbors `v` of `u` in `H`, and `restoreFillBucket` sets `wt'[k] := val[π (head k)]` for
   every edge slot `k` in bucket `u`.

Since `outAdj (restoreWeights H G'₀ π) = outAdj G'₀`, the resulting array `wt'` at `h` combines
with `(o', b')` directly into `wadj o' b' h (restoreWeights H G'₀ π)`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std
open NegSSSP.Wram

namespace NegSSSP.KSSSP

/-! ## Pure CSR facts for `restoreWeights` and projected edge buckets -/

theorem outEdges_restoreWeights (H G'₀ : Graph) (π : ℕ → ℕ) (u' : ℕ) :
    outEdges (restoreWeights H G'₀ π) u' =
      (outEdges G'₀ u').map fun vw => (vw.1, H.wt (π u') (π vw.1)) := by
  simp only [outEdges, restoreWeights, List.filter_map, List.map_map]
  have h : (G'₀.edges.filter fun e => decide (e.1 = u')).map
      (fun e => (e.2.1, H.wt (π e.1) (π e.2.1))) =
      (G'₀.edges.filter fun e => decide (e.1 = u')).map
        (fun e => (e.2.1, H.wt (π u') (π e.2.1))) := by
    apply List.map_congr_left; intro e he
    have h1 : e.1 = u' := of_decide_eq_true (List.mem_filter.mp he).2
    simp [h1]
  exact h

theorem outAdj_restoreWeights (H G'₀ : Graph) (π : ℕ → ℕ) :
    outAdj (restoreWeights H G'₀ π) = outAdj G'₀ := by
  funext u'
  simp only [outAdj, outEdges_restoreWeights, List.map_map]
  rfl

/-- Projected tail list `(π (tail k), k)` for every CSR edge slot `k < G'₀.m`. -/
def projTails (G'₀ : Graph) (π : ℕ → ℕ) : List ℕ :=
  (csrTails G'₀).map π

@[simp, sep_len] theorem length_projTails (G'₀ : Graph) (π : ℕ → ℕ) :
    (projTails G'₀ π).length = start (outAdj G'₀) G'₀.n := by
  rw [projTails, List.length_map, length_csrTails]

theorem length_projTails_eq {G'₀ : Graph} (hG' : EdgesValid G'₀) (π : ℕ → ℕ) :
    (projTails G'₀ π).length = G'₀.m := by
  rw [length_projTails, start_outAdj_n hG']

private theorem csrTails_getElem_of_range {G : Graph} (hG : EdgesValid G) {u' k : ℕ}
    (hu' : u' < G.n) (hlo : start (outAdj G) u' ≤ k) (hhi : k < start (outAdj G) (u' + 1)) :
    (csrTails G)[k]'(by
      rw [length_csrTails_eq hG]
      have := start_mono (outAdj G) (show u' + 1 ≤ G.n by omega)
      rw [start_outAdj_n hG] at this; omega) = u' := by
  have haux : ∀ (n : ℕ) (hn : u' < n),
      ((List.range n).flatMap fun z => List.replicate (outAdj G z).length z)[k]'(by
        have hlen : ((List.range n).flatMap fun z => List.replicate (outAdj G z).length z).length =
            start (outAdj G) n := by
          clear hlo hhi hu' hn; induction n with
          | zero => rfl
          | succ m ih =>
            rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
              ih, List.length_replicate, start_succ]
        rw [hlen]
        have := start_mono (outAdj G) (show u' + 1 ≤ n by omega); omega) = u' := by
    intro n hn
    induction n with
    | zero => omega
    | succ m ih =>
      have hlen_m : ((List.range m).flatMap fun z => List.replicate (outAdj G z).length z).length =
          start (outAdj G) m := by
        clear hlo hhi hu' hn ih; induction m with
        | zero => rfl
        | succ t iht =>
          rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
            iht, List.length_replicate, start_succ]
      simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hlt | rfl
      · have hkm : k < ((List.range m).flatMap fun z => List.replicate (outAdj G z).length z).length := by
          rw [hlen_m]; have := start_mono (outAdj G) (show u' + 1 ≤ m by omega); omega
        rw [List.getElem_append_left hkm]
        exact ih hlt
      · rw [List.getElem_append_right (by rw [hlen_m]; exact hlo)]
        simp [List.getElem_replicate]
  have heq : csrTails G = (List.range G.n).flatMap fun z => List.replicate (outAdj G z).length z := by
    rw [csrTails, csrEdges_map_fst]
  simp only [heq]
  exact haux G.n hu'

/-- Every CSR edge slot `k < G'₀.m` has tail `u' = (csrTails G'₀)[k]`, head
`v' = (targets G'₀.n (outAdj G'₀))[k]`, `(u', v') ∈ G'₀`, and restored weight
`(wTargets (restoreWeights H G'₀ π))[k] = encInt (H.wt (π u') (π v'))`. -/
theorem csr_slot_restoreWeights {H G'₀ : Graph} {π : ℕ → ℕ}
    (hG' : EdgesValid G'₀) {k : ℕ} (hk : k < G'₀.m) :
    let u' := (csrTails G'₀)[k]'(by rw [length_csrTails_eq hG']; exact hk)
    let v' := (targets G'₀.n (outAdj G'₀))[k]'(by rw [length_targets_outAdj hG']; exact hk)
    u' < G'₀.n ∧ v' < G'₀.n ∧ G'₀.Adj u' v' ∧
      (wTargets (restoreWeights H G'₀ π))[k]'(by
        rw [length_wTargets, restoreWeights_n, outAdj_restoreWeights, start_outAdj_n hG']; exact hk) =
      encInt (H.wt (π u') (π v')) := by
  have hex : ∃ u' < G'₀.n, start (outAdj G'₀) u' ≤ k ∧ k < start (outAdj G'₀) (u' + 1) := by
    have hkn : k < start (outAdj G'₀) G'₀.n := by rw [start_outAdj_n hG']; exact hk
    suffices ∀ n, k < start (outAdj G'₀) n →
        ∃ u' < n, start (outAdj G'₀) u' ≤ k ∧ k < start (outAdj G'₀) (u' + 1) from this G'₀.n hkn
    intro n
    induction n with
    | zero => intro h0; rw [start_zero] at h0; omega
    | succ m ih =>
      intro hsm
      by_cases hlt : k < start (outAdj G'₀) m
      · obtain ⟨u', hu', h1, h2⟩ := ih hlt
        exact ⟨u', by omega, h1, h2⟩
      · exact ⟨m, by omega, by omega, hsm⟩
  obtain ⟨u', hu', hlo, hhi⟩ := hex
  have hu'_eq : (csrTails G'₀)[k]'(by rw [length_csrTails_eq hG']; exact hk) = u' :=
    csrTails_getElem_of_range hG' hu' hlo hhi
  set r := k - start (outAdj G'₀) u'
  have hr : r < (outEdges G'₀ u').length := by
    rw [start_succ, length_outAdj] at hhi; rw [length_outEdges]; omega
  have hkr : start (outAdj G'₀) u' + r = k := by omega
  have hv'_eq : (targets G'₀.n (outAdj G'₀))[k]'(by rw [length_targets_outAdj hG']; exact hk) =
      ((outEdges G'₀ u').getD r (0, 0)).1 := by
    rw [← List.getD_eq_getElem _ 0 (by rw [length_targets_outAdj hG']; exact hk), ← hkr]
    exact targets_outAdj_getD hu' hr
  have hmem : (u', ((outEdges G'₀ u').getD r (0, 0)).1, ((outEdges G'₀ u').getD r (0, 0)).2) ∈
      G'₀.edges := by
    rw [← mem_outEdges_iff, List.getD_eq_getElem _ _ hr]
    exact List.getElem_mem hr
  have hv'_lt : ((outEdges G'₀ u').getD r (0, 0)).1 < G'₀.n := (hG' _ hmem).2
  have hw_eq : (wTargets (restoreWeights H G'₀ π))[k]'(by
      rw [length_wTargets, restoreWeights_n, outAdj_restoreWeights, start_outAdj_n hG']; exact hk) =
      encInt (H.wt (π u') (π ((outEdges G'₀ u').getD r (0, 0)).1)) := by
    rw [← List.getD_eq_getElem _ 0 (by
      rw [length_wTargets, restoreWeights_n, outAdj_restoreWeights, start_outAdj_n hG']; exact hk),
      ← hkr, ← outAdj_restoreWeights H G'₀ π]
    have hr' : r < (outEdges (restoreWeights H G'₀ π) u').length := by
      rw [outEdges_restoreWeights, List.length_map]; exact hr
    rw [wTargets_getD (G := restoreWeights H G'₀ π) hu' hr', outEdges_restoreWeights,
      List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hr), List.getElem_map,
      List.getD_eq_getElem _ _ hr]
  refine ⟨by rw [hu'_eq]; exact hu', by rw [hv'_eq]; exact hv'_lt,
    by rw [hu'_eq, hv'_eq]; exact ⟨_, hmem⟩, by rw [hu'_eq, hv'_eq, hw_eq]⟩

/-! ## Step 1: Build projected `(π u', k)` pairs -/

/-- Inner loop of `makeProjPairs`: write `(piU, k)` at `pairs[2*k], pairs[2*k+1]` for `k ∈ [lo, hi)`. -/
wram_def makeProjPairsVertex (pairs, piU, lo, hi) {
  for k in lo .. hi {
    mem[pairs + k + k] := piU
    mem[pairs + k + k + 1] := k
  }
  return 0
}

def makeProjPairsVertexSpec : Spec (Graph × (ℕ → ℕ) × ℕ) where
  pre := fun (G'₀, π, u') args => ⨆ (pAddr : ℕ),
    ⌜args = [pAddr, π u', start (outAdj G'₀) u', start (outAdj G'₀) (u' + 1)] ∧
      EdgesValid G'₀ ∧ u' < G'₀.n⌝ *
      Assn.list pAddr (edgeCells (indexedTails ((projTails G'₀ π).take (start (outAdj G'₀) u'))) ++
        List.replicate (2 * (G'₀.m - start (outAdj G'₀) u')) 0)
  post := fun (G'₀, π, u') args v => ⨆ (pAddr : ℕ),
    ⌜args = [pAddr, π u', start (outAdj G'₀) u', start (outAdj G'₀) (u' + 1)] ∧ v = 0⌝ *
      Assn.list pAddr
        (edgeCells (indexedTails ((projTails G'₀ π).take (start (outAdj G'₀) (u' + 1)))) ++
          List.replicate (2 * (G'₀.m - start (outAdj G'₀) (u' + 1))) 0)

private theorem edgeCells_indexedTails_step {us : List ℕ} {k v : ℕ}
    (hk : k < us.length) (hv : us[k]'hk = v) :
    ((edgeCells (indexedTails (us.take k)) ++ List.replicate (2 * (us.length - k)) 0).set
        (k + k) v).set (k + k + 1) k =
      edgeCells (indexedTails (us.take (k + 1))) ++ List.replicate (2 * (us.length - (k + 1))) 0 := by
  have hlen1 : (edgeCells (indexedTails (us.take k))).length = k + k := by
    rw [length_edgeCells, length_indexedTails, List.length_take, Nat.min_eq_left hk.le]
  have hrem : 2 * (us.length - k) = 2 + 2 * (us.length - (k + 1)) := by omega
  have htake : indexedTails (us.take (k + 1)) = indexedTails (us.take k) ++ [(v, k)] := by
    simp only [indexedTails, List.length_take, Nat.min_eq_left (Nat.succ_le_of_lt hk),
      Nat.min_eq_left hk.le, List.range_succ, List.map_append, List.map_singleton]
    congr 1
    · apply List.map_congr_left; intro j hj
      have hj' : j < k := List.mem_range.mp hj
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)]
      simp
    · rw [List.getD_eq_getElem _ _ (by simp; omega)]; simp [hv]
  have hec : edgeCells (indexedTails (us.take (k + 1))) =
      edgeCells (indexedTails (us.take k)) ++ [v, k] := by
    rw [htake]; simp [edgeCells]
  rw [hec, hrem, List.replicate_add]
  have hrep2 : List.replicate 2 0 = [0, 0] := rfl
  rw [hrep2, List.set_append_right _ _ (by rw [hlen1]), hlen1, Nat.sub_self]
  simp only [List.cons_append, List.nil_append, List.set_cons_zero]
  rw [List.set_append_right _ _ (by rw [hlen1]; omega), hlen1,
    show k + k + 1 - (k + k) = 1 by omega]
  simp [List.append_assoc]

theorem makeProjPairsVertex_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some makeProjPairsVertex) :
    Meets w p f (makeProjPairsVertexSpec.withCost fun x _ => 35 * x.1.outDeg x.2.2 + 20) := by
  sep_enter ⟨G'₀, π, u'⟩ with hG' hu'
  have hplen : (projTails G'₀ π).length = G'₀.m := length_projTails_eq hG' π
  have hsu1_le : start (outAdj G'₀) (u' + 1) ≤ G'₀.m := by
    have := start_mono (outAdj G'₀) (show u' + 1 ≤ G'₀.n by omega)
    rwa [start_outAdj_n hG'] at this
  have hsu_le : start (outAdj G'₀) u' ≤ start (outAdj G'₀) (u' + 1) := start_mono (outAdj G'₀) (by omega)
  have hdeg : start (outAdj G'₀) (u' + 1) - start (outAdj G'₀) u' = G'₀.outDeg u' := by
    rw [start_succ, length_outAdj]; omega
  sep_for fun k =>
      ⟨[pAddr, π u', start (outAdj G'₀) u', start (outAdj G'₀) (u' + 1), k],
       start (outAdj G'₀) u' ≤ k ∧ k ≤ start (outAdj G'₀) (u' + 1),
       25 * (start (outAdj G'₀) (u' + 1) - k) + 5,
       [Assn.list pAddr (edgeCells (indexedTails ((projTails G'₀ π).take k)) ++
         List.replicate (2 * (G'₀.m - k)) 0)]⟩
  · have hlen1 : (edgeCells (indexedTails ((projTails G'₀ π).take k))).length = k + k := by
      rw [length_edgeCells, length_indexedTails, List.length_take, hplen, Nat.min_eq_left (by omega)]
    have hk_lt : k < (projTails G'₀ π).length := by omega
    have hproj_k : (projTails G'₀ π)[k]'hk_lt = π u' := by
      simp only [projTails, List.getElem_map]
      exact congrArg π (csrTails_getElem_of_range hG' hu' hinv hhi)
    sep_run
    have hstep := edgeCells_indexedTails_step hk_lt hproj_k
    simpa only [hplen] using hstep
  · sep_run

/-- Outer loop building `edgeCells (indexedTails (projTails G'₀ π))`. -/
wram_def makeProjPairs (vP : ℕ) (o', piAddr, pairs, n') {
  for u' in 0 .. n' {
    piU := mem[piAddr + u']
    lo := mem[o' + u']
    hi := mem[o' + u' + 1]
    x := vP(pairs, piU, lo, hi)
  }
  return 0
}

def makeProjPairsSpec : Spec (Graph × List ℕ) where
  pre := fun (G'₀, πs) args => ⨆ (o' : ℕ) (piAddr : ℕ) (pAddr : ℕ),
    ⌜args = [o', piAddr, pAddr, G'₀.n] ∧ EdgesValid G'₀ ∧ πs.length = G'₀.n⌝ *
      Assn.list o' (offsets G'₀.n (outAdj G'₀)) *
      Assn.list piAddr πs *
      Assn.list pAddr (List.replicate (2 * G'₀.m) 0)
  post := fun (G'₀, πs) args v => ⨆ (o' : ℕ) (piAddr : ℕ) (pAddr : ℕ),
    ⌜args = [o', piAddr, pAddr, G'₀.n] ∧ v = 0⌝ *
      Assn.list o' (offsets G'₀.n (outAdj G'₀)) *
      Assn.list piAddr πs *
      Assn.list pAddr (edgeCells (indexedTails (projTails G'₀ fun x => πs.getD x 0)))

theorem makeProjPairs_meets {w : ℕ} {p : Program} {f vP : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some (makeProjPairs vP))
    (hv : Meets w p vP (makeProjPairsVertexSpec.withCost fun x _ => 35 * x.1.outDeg x.2.2 + 20)) :
    Meets w p f (makeProjPairsSpec.withCost fun x _ => 40 * x.1.m + 55 * x.1.n + 30) := by
  sep_enter ⟨G'₀, πs⟩ with hG' hπlen
  let π : ℕ → ℕ := fun x => πs.getD x 0
  have hplen : (projTails G'₀ π).length = G'₀.m := length_projTails_eq hG' π
  have h0 : List.replicate (2 * G'₀.m) 0 =
      edgeCells (indexedTails ((projTails G'₀ π).take (start (outAdj G'₀) 0))) ++
        List.replicate (2 * (G'₀.m - start (outAdj G'₀) 0)) 0 := by
    simp [start_zero, indexedTails, edgeCells]
  sep_apply (congrArg (Assn.list pAddr) h0)
  sep_for (fun u' (t : ℕ × ℕ × ℕ × ℕ) =>
      ⟨[o', piAddr, pAddr, G'₀.n, u', t.1, t.2.1, t.2.2.1, t.2.2.2],
       u' ≤ G'₀.n,
       40 * (G'₀.m - start (outAdj G'₀) u') + 45 * (G'₀.n - u') + 5,
       [Assn.list o' (offsets G'₀.n (outAdj G'₀)),
        Assn.list piAddr πs,
        Assn.list pAddr (edgeCells (indexedTails ((projTails G'₀ π).take (start (outAdj G'₀) u'))) ++
          List.replicate (2 * (G'₀.m - start (outAdj G'₀) u')) 0)]⟩)
    with ⟨piU0, lo0, hi0, x0⟩
  · have hsu_succ : start (outAdj G'₀) (u' + 1) = start (outAdj G'₀) u' + G'₀.outDeg u' := by
      rw [start_succ, length_outAdj]
    have hsu1_le : start (outAdj G'₀) (u' + 1) ≤ G'₀.m := by
      have := start_mono (outAdj G'₀) (show u' + 1 ≤ G'₀.n by omega)
      rwa [start_outAdj_n hG'] at this
    have hpi_get : πs[u']'(by omega) = π u' := (List.getD_eq_getElem _ 0 (by omega)).symm
    have hlo_get : (offsets G'₀.n (outAdj G'₀))[u']'(by simp; omega) = start (outAdj G'₀) u' := by
      simp [offsets]
    have hhi_get : (offsets G'₀.n (outAdj G'₀))[u' + 1]'(by simp; omega) = start (outAdj G'₀) (u' + 1) := by
      simp [offsets]
    sep_step
    sep_step
    have hlo_eq : lo = start (outAdj G'₀) u' := by rw [hlo_1]; exact hlo_get
    subst hlo_eq
    sep_step
    have hhi_eq : hi = start (outAdj G'₀) (u' + 1) := by rw [hhi_1]; exact hhi_get
    subst hhi_eq
    sep_step from (G'₀, π, u')
  · sep_run
    · rw [start_outAdj_n hG', ← hplen, List.take_length, hplen, Nat.sub_self, List.replicate_zero,
        List.append_nil]
    · rw [start_outAdj_n hG']; omega

/-! ## Step 2: Mark out-edge weights of vertex `u` in `H`, and fill bucket `u` -/

/-- Mark `val[v] := encInt (H.wt u v)` for every out-edge `(u, v)` of `u` in `H`. -/
wram_def restoreMarkOut (b, wt, val, lo, hi) {
  for j in lo .. hi {
    v := mem[b + j]
    mem[val + v] := mem[wt + j]
  }
  return 0
}

/-- `vals` holds the zigzag-encoded weights of the first `r` out-edges of `u` in `H`. -/
def MarkedOut (H : Graph) (u r : ℕ) (vals : List ℕ) : Prop :=
  vals.length = H.n ∧
    ∀ t < r, t < (outEdges H u).length →
      vals.getD ((outEdges H u).getD t (0, 0)).1 0 = encInt ((outEdges H u).getD t (0, 0)).2

def restoreMarkOutSpec : Spec (Graph × ℕ × List ℕ) where
  pre := fun (H, u, vals₀) args => ⨆ (b : ℕ) (wt : ℕ) (val : ℕ),
    ⌜args = [b, wt, val, start (outAdj H) u, start (outAdj H) (u + 1)] ∧
      H.IsValid ∧ u < H.n ∧ vals₀.length = H.n⌝ *
      Assn.list b (targets H.n (outAdj H)) *
      Assn.list wt (wTargets H) *
      Assn.list val vals₀
  post := fun (H, u, _) args v => ⨆ (b : ℕ) (wt : ℕ) (val : ℕ) (vals : List ℕ),
    ⌜args = [b, wt, val, start (outAdj H) u, start (outAdj H) (u + 1)] ∧ v = 0 ∧
      vals.length = H.n ∧ ∀ x < H.n, H.Adj u x → vals.getD x 0 = encInt (H.wt u x)⌝ *
      Assn.list b (targets H.n (outAdj H)) *
      Assn.list wt (wTargets H) *
      Assn.list val vals

private theorem outEdges_nodup_fst {H : Graph} (hH : H.IsValid) (u : ℕ) :
    ((outEdges H u).map Prod.fst).Nodup := by
  have hsub : ((H.edges.filter fun e => decide (e.1 = u)).map fun e => (e.1, e.2.1)).Nodup :=
    hH.2.sublist ((List.filter_sublist).map _)
  have hmap : (outEdges H u).map Prod.fst =
      ((H.edges.filter fun e => decide (e.1 = u)).map fun e => (e.1, e.2.1)).map Prod.snd := by
    simp [outEdges, List.map_map, Function.comp_def]
  rw [hmap]
  have hinj : ∀ p ∈ (H.edges.filter fun e => decide (e.1 = u)).map (fun e => (e.1, e.2.1)),
      ∀ q ∈ (H.edges.filter fun e => decide (e.1 = u)).map (fun e => (e.1, e.2.1)),
      p.2 = q.2 → p = q := by
    intro p hp q hq h2
    simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at hp hq
    obtain ⟨ep, ⟨_, hep1⟩, rfl⟩ := hp
    obtain ⟨eq_, ⟨_, heq1⟩, rfl⟩ := hq
    exact Prod.ext (hep1.trans heq1.symm) h2
  generalize ((H.edges.filter fun e => decide (e.1 = u)).map fun e => (e.1, e.2.1)) = l at hsub hinj ⊢
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hsub ⊢
    refine ⟨?_, ih hsub.2 (fun p hp q hq => hinj p (by simp [hp]) q (by simp [hq]))⟩
    intro hmem
    simp only [List.mem_map] at hmem
    obtain ⟨q, hq, h2⟩ := hmem
    exact hsub.1 ((hinj q (by simp [hq]) a (by simp) h2) ▸ hq)

theorem restoreMarkOut_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some restoreMarkOut) :
    Meets w p f (restoreMarkOutSpec.withCost fun x _ => 35 * x.1.outDeg x.2.1 + 20) := by
  sep_enter ⟨H, u, vals₀⟩ with hH hu hlen0
  have hEv : EdgesValid H := hH.1
  have htlen : (targets H.n (outAdj H)).length = H.m := length_targets_outAdj hEv
  have hwlen : (wTargets H).length = H.m := length_wTargets_eq hEv
  have hsu1_le : start (outAdj H) (u + 1) ≤ H.m := by
    have := start_mono (outAdj H) (show u + 1 ≤ H.n by omega)
    rwa [start_outAdj_n hEv] at this
  have hsu_le : start (outAdj H) u ≤ start (outAdj H) (u + 1) := start_mono (outAdj H) (by omega)
  have hdeg : start (outAdj H) (u + 1) - start (outAdj H) u = H.outDeg u := by
    rw [start_succ, length_outAdj]; omega
  have hnd : ((outEdges H u).map Prod.fst).Nodup := outEdges_nodup_fst hH u
  sep_for (fun j (s : ℕ × List ℕ) =>
      ⟨[b, wt, val, start (outAdj H) u, start (outAdj H) (u + 1), j, s.1],
       start (outAdj H) u ≤ j ∧ j ≤ start (outAdj H) (u + 1) ∧
         MarkedOut H u (j - start (outAdj H) u) s.2,
       25 * (start (outAdj H) (u + 1) - j) + 5,
       [Assn.list b (targets H.n (outAdj H)),
        Assn.list wt (wTargets H),
        Assn.list val s.2]⟩)
    with ⟨vreg, vals⟩
  · set r := j - start (outAdj H) u
    have hr : r < (outEdges H u).length := by
      rw [start_succ, length_outAdj] at hhi; rw [length_outEdges]; omega
    have hkr : start (outAdj H) u + r = j := by omega
    set vw := (outEdges H u).getD r (0, 0)
    have hmem : (u, vw.1, vw.2) ∈ H.edges := by
      rw [← mem_outEdges_iff]; simp only [vw, List.getD_eq_getElem _ _ hr]; exact List.getElem_mem hr
    have hv_lt : vw.1 < H.n := (hH.1 _ hmem).2
    have hv_get : (targets H.n (outAdj H))[j]'(by omega) = vw.1 := by
      rw [← List.getD_eq_getElem _ 0 (by omega), ← hkr]; exact targets_outAdj_getD hu hr
    have hw_get : (wTargets H)[j]'(by omega) = encInt vw.2 := by
      rw [← List.getD_eq_getElem _ 0 (by omega), ← hkr]; exact wTargets_getD hu hr
    have hval_len : vals.length = H.n := hinv_2.1
    sep_step
    have hv_eq : v = vw.1 := by rw [hv]; exact hv_get
    subst hv_eq
    sep_run
    refine ⟨by simp [hval_len], fun t ht htl => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp (show t < r + 1 by omega) with htr | rfl
    · have hne : ((outEdges H u).getD t (0, 0)).1 ≠ vw.1 := by
        have hpw := List.pairwise_iff_getElem.mp hnd
        have hlt1 : t < ((outEdges H u).map Prod.fst).length := by rw [List.length_map]; exact htl
        have hlt2 : r < ((outEdges H u).map Prod.fst).length := by rw [List.length_map]; exact hr
        have hne' := hpw t r hlt1 hlt2 htr
        simp only [List.getElem_map] at hne'
        simpa only [vw, List.getD_eq_getElem _ _ htl, List.getD_eq_getElem _ _ hr] using hne'
      have hvt_lt : ((outEdges H u).getD t (0, 0)).1 < H.n := by
        have hm : (u, ((outEdges H u).getD t (0, 0)).1, ((outEdges H u).getD t (0, 0)).2) ∈ H.edges := by
          rw [← mem_outEdges_iff, List.getD_eq_getElem _ _ htl]; exact List.getElem_mem htl
        exact (hH.1 _ hm).2
      rw [List.getD_eq_getElem _ _ (by simp [hval_len]; exact hvt_lt),
        List.getElem_set_ne (Ne.symm hne), ← List.getD_eq_getElem _ 0 (by omega)]
      exact hinv_2.2 t htr htl
    · rw [List.getD_eq_getElem _ _ (by simp [hval_len]; exact hv_lt), List.getElem_set_self, hw_get]
  · sep_run
    · exact hinv_2.1
    · intro x hx hadj
      have hmem : (x, H.wt u x) ∈ outEdges H u := mem_outEdges_iff.mpr (hH.mem_edges_of_adj hadj)
      obtain ⟨t, ht, hteq⟩ := List.getElem_of_mem hmem
      have hm := hinv_2.2 t (by rw [hdeg, ← length_outEdges]; exact ht) ht
      rw [List.getD_eq_getElem _ _ ht, hteq] at hm
      exact hm

/-- Fill `wt'[k] := val[π[b'[k]]]` for every edge slot `k` in bucket `[lo, hi)`. -/
wram_def restoreFillBucket (bBuck, b', piAddr, val, wt', lo, hi) {
  for idx in lo .. hi {
    k := mem[bBuck + idx]
    v' := mem[b' + k]
    v := mem[piAddr + v']
    mem[wt' + k] := mem[val + v]
  }
  return 0
}

/-- `wtCur` has length `G'₀.m` and already holds the exact restored weight at every CSR slot `k`
satisfying `S k`. -/
def WtFilled (H G'₀ : Graph) (π : ℕ → ℕ) (wtCur : List ℕ) (S : ℕ → Prop) : Prop :=
  wtCur.length = G'₀.m ∧
    ∀ k, k < G'₀.m → S k →
      wtCur.getD k 0 = (wTargets (restoreWeights H G'₀ π)).getD k 0

def restoreFillBucketSpec : Spec (Graph × Graph × List ℕ × List ℕ × List ℕ × ℕ) where
  pre := fun (H, G'₀, πs, vals, wt₀, u) args => ⨆ (bBuck : ℕ) (b' : ℕ) (piAddr : ℕ) (val : ℕ) (wt' : ℕ),
    let π := fun x => πs.getD x 0
    let idxAdj := adjOf (indexedTails (projTails G'₀ π))
    ⌜args = [bBuck, b', piAddr, val, wt', start idxAdj u, start idxAdj (u + 1)] ∧
      H.IsValid ∧ G'₀.IsValid ∧ H.posPart.IsProjection G'₀ π ∧
      πs.length = G'₀.n ∧ u < H.n ∧ vals.length = H.n ∧
      (∀ x < H.n, H.Adj u x → vals.getD x 0 = encInt (H.wt u x)) ∧
      WtFilled H G'₀ π wt₀ (fun k => (projTails G'₀ π).getD k 0 < u)⌝ *
      Assn.list bBuck (targets H.n idxAdj) *
      Assn.list b' (targets G'₀.n (outAdj G'₀)) *
      Assn.list piAddr πs *
      Assn.list val vals *
      Assn.list wt' wt₀
  post := fun (H, G'₀, πs, vals, _, u) args v => ⨆ (bBuck : ℕ) (b' : ℕ) (piAddr : ℕ) (val : ℕ) (wt' : ℕ)
      (wt₁ : List ℕ),
    let π := fun x => πs.getD x 0
    let idxAdj := adjOf (indexedTails (projTails G'₀ π))
    ⌜args = [bBuck, b', piAddr, val, wt', start idxAdj u, start idxAdj (u + 1)] ∧ v = 0 ∧
      WtFilled H G'₀ π wt₁ (fun k => (projTails G'₀ π).getD k 0 < u + 1)⌝ *
      Assn.list bBuck (targets H.n idxAdj) *
      Assn.list b' (targets G'₀.n (outAdj G'₀)) *
      Assn.list piAddr πs *
      Assn.list val vals *
      Assn.list wt' wt₁

private theorem adjOf_indexedTails_mem_iff {us : List ℕ} {u k : ℕ} :
    k ∈ adjOf (indexedTails us) u ↔ k < us.length ∧ us.getD k 0 = u := by
  simp only [adjOf, indexedTails, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨p, ⟨⟨i, hi, rfl⟩, h1⟩, rfl⟩
    exact ⟨hi, h1⟩
  · rintro ⟨hk, heq⟩
    exact ⟨(us.getD k 0, k), ⟨⟨k, hk, rfl⟩, heq⟩, rfl⟩

theorem restoreFillBucket_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some restoreFillBucket) :
    Meets w p f (restoreFillBucketSpec.withCost fun x _ =>
      let π := fun z => x.2.2.1.getD z 0
      50 * (adjOf (indexedTails (projTails x.2.1 π)) x.2.2.2.2.2).length + 20) := by
  sep_enter ⟨H, G'₀, πs, vals, wt₀, u⟩ with hH hG' hproj hπlen hu hvalLen hvals hwt₀
  let π : ℕ → ℕ := fun x => πs.getD x 0
  let idxAdj := adjOf (indexedTails (projTails G'₀ π))
  have hplen : (projTails G'₀ π).length = G'₀.m := length_projTails_eq hG'.1 π
  have hpt_lt : ∀ x ∈ projTails G'₀ π, x < H.n := by
    intro x hx
    simp only [projTails, List.mem_map] at hx
    obtain ⟨u', hu', rfl⟩ := hx
    have hu'_lt : u' < G'₀.n := by
      rw [csrTails, csrEdges_map_fst, List.mem_flatMap] at hu'
      obtain ⟨z, hz, hrep⟩ := hu'
      rw [List.mem_replicate] at hrep
      rw [hrep.2]; exact List.mem_range.mp hz
    exact hproj.1 u' hu'_lt
  have hstart_n : start idxAdj H.n = G'₀.m := by
    rw [start_adjOf_eq (indexedTails_fst_lt hpt_lt), length_indexedTails, hplen]
  have hbt_len : (targets H.n idxAdj).length = G'₀.m := by rw [length_targets, hstart_n]
  have hb'_len : (targets G'₀.n (outAdj G'₀)).length = G'₀.m := length_targets_outAdj hG'.1
  have hsu1_le : start idxAdj (u + 1) ≤ G'₀.m := by
    have := start_mono idxAdj (show u + 1 ≤ H.n by omega)
    rwa [hstart_n] at this
  have hsu_le : start idxAdj u ≤ start idxAdj (u + 1) := start_mono idxAdj (by omega)
  have hdeg : start idxAdj (u + 1) - start idxAdj u = (idxAdj u).length := by
    rw [start_succ]; omega
  sep_for (fun idx (s : ℕ × ℕ × ℕ × List ℕ) =>
      ⟨[bBuck, b', piAddr, val, wt', start idxAdj u, start idxAdj (u + 1),
        idx, s.1, s.2.1, s.2.2.1],
       start idxAdj u ≤ idx ∧ idx ≤ start idxAdj (u + 1) ∧
         WtFilled H G'₀ π s.2.2.2
           (fun k => (projTails G'₀ π).getD k 0 < u ∨
             ∃ r < idx - start idxAdj u, (idxAdj u).getD r 0 = k),
       40 * (start idxAdj (u + 1) - idx) + 5,
       [Assn.list bBuck (targets H.n idxAdj),
        Assn.list b' (targets G'₀.n (outAdj G'₀)),
        Assn.list piAddr πs,
        Assn.list val vals,
        Assn.list wt' s.2.2.2]⟩)
    with ⟨kreg, v'reg, vreg, wtCur⟩
  · set r := idx - start idxAdj u
    have hss := start_succ idxAdj u
    have hr : r < (idxAdj u).length := by dsimp only [r, idxAdj, π] at hss hlo hhi ⊢; omega
    have hir : start idxAdj u + r = idx := by dsimp only [r, idxAdj, π] at hlo ⊢; omega
    have hk_get : (targets H.n idxAdj)[idx]'(by dsimp only [idxAdj, π] at hhi hsu1_le hbt_len ⊢; omega) =
        (idxAdj u)[r]'hr := by
      rw [← List.getD_eq_getElem _ 0 (by dsimp only [idxAdj, π] at hhi hsu1_le hbt_len ⊢; omega),
        ← hir, targets_getD hu hr, List.getD_eq_getElem _ _ hr]
    set k := (idxAdj u)[r]'hr
    have hk_mem : k ∈ idxAdj u := List.getElem_mem hr
    obtain ⟨hk_lt', hk_u⟩ := adjOf_indexedTails_mem_iff.1 hk_mem
    have hk_lt : k < G'₀.m := by rw [← hplen]; exact hk_lt'
    have hslot := csr_slot_restoreWeights (H := H) (π := π) hG'.1 hk_lt
    set u' := (csrTails G'₀)[k]'(by rw [length_csrTails_eq hG'.1]; exact hk_lt)
    set v' := (targets G'₀.n (outAdj G'₀))[k]'(by rw [hb'_len]; exact hk_lt)
    have hπu' : π u' = u := by
      have : (projTails G'₀ π).getD k 0 = π u' := by
        rw [List.getD_eq_getElem _ _ hk_lt']
        simp [projTails, u']
      rw [← this, hk_u]
    have hv'_lt : v' < G'₀.n := hslot.2.1
    have hadj_G' : G'₀.Adj u' v' := hslot.2.2.1
    have hadj_H : H.Adj u (π v') := by
      rw [← hπu']
      exact Graph.adj_posPart.1 (hproj.2 _ (hG'.mem_edges_of_adj hadj_G')).1
    have hv_lt : π v' < H.n := hproj.1 v' hv'_lt
    have hwt_len : wtCur.length = G'₀.m := hinv_2.1
    sep_step
    have hk_eq : k_1 = k := by rw [hk_1]; exact hk_get
    subst hk_eq
    sep_step
    have hv'_eq : v'_1 = v' := by rw [hv'_1]
    subst hv'_eq
    sep_step
    have hpi_v' : πs[v']'(by omega) = π v' := (List.getD_eq_getElem _ 0 (by omega)).symm
    sep_run
    refine ⟨by simp [hwt_len], fun k' hk' hS => ?_⟩
    by_cases hkk' : k' = k
    · subst hkk'
      rw [List.getD_eq_getElem _ _ (by simp [hwt_len]; exact hk_lt), List.getElem_set_self,
        ← List.getD_eq_getElem _ 0 (by omega), hpi_v', hvals (π v') hv_lt hadj_H, ← hπu',
        List.getD_eq_getElem _ _ (by
          rw [length_wTargets, restoreWeights_n, outAdj_restoreWeights, start_outAdj_n hG'.1]; exact hk_lt),
        hslot.2.2.2]
    · rw [List.getD_eq_getElem _ _ (by simp [hwt_len]; exact hk'), List.getElem_set_ne (Ne.symm hkk'),
        ← List.getD_eq_getElem _ 0 (by omega)]
      refine hinv_2.2 k' hk' ?_
      rcases hS with hlt | ⟨t, ht, hteq⟩
      · exact Or.inl hlt
      · right
        have ht_ne : t ≠ r := by
          intro heq; subst heq
          rw [List.getD_eq_getElem _ _ hr] at hteq
          exact hkk' hteq.symm
        exact ⟨t, by omega, hteq⟩
  · sep_run
    refine ⟨hinv_2.1, fun k hk hlt => hinv_2.2 k hk ?_⟩
    by_cases hku : (projTails G'₀ π).getD k 0 < u
    · exact Or.inl hku
    · right
      have heq : (projTails G'₀ π).getD k 0 = u := by dsimp only [π] at hku hlt ⊢; omega
      have hmem : k ∈ idxAdj u := adjOf_indexedTails_mem_iff.2 ⟨by rw [hplen]; exact hk, heq⟩
      obtain ⟨r, hr, hreq⟩ := List.getElem_of_mem hmem
      exact ⟨r, by rw [hdeg]; exact hr, by rw [List.getD_eq_getElem _ _ hr]; exact hreq⟩
  · dsimp only [idxAdj, π] at hdeg ⊢; omega
  · exact ⟨hwt₀.1, fun k hk h => hwt₀.2 k hk (by
      rcases h with h | ⟨_, ht, _⟩
      · exact h
      · simp only [idxAdj, π, Nat.sub_self] at ht; omega)⟩

/-! ## Step 3: Outer loop and tank-allocating `buildRestoreWeights` -/

/-- Outer loop over `u = 0 .. n - 1`: mark out-edges of `u` in `H`, then fill bucket `u` of `wt'`. -/
wram_def restoreWeightsLoop (markP fillP : ℕ) (o, b, wt, oBuck, bBuck, b', piAddr, val, wt', n) {
  for u in 0 .. n {
    lo := mem[o + u]
    hi := mem[o + u + 1]
    x := markP(b, wt, val, lo, hi)
    loB := mem[oBuck + u]
    hiB := mem[oBuck + u + 1]
    x := fillP(bBuck, b', piAddr, val, wt', loB, hiB)
  }
  return 0
}

def restoreWeightsLoopSpec : Spec (Graph × Graph × List ℕ) where
  pre := fun (H, G'₀, πs) args => ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (oBuck : ℕ) (bBuck : ℕ)
      (b' : ℕ) (piAddr : ℕ) (val : ℕ) (wt' : ℕ),
    let π := fun x => πs.getD x 0
    let idxAdj := adjOf (indexedTails (projTails G'₀ π))
    ⌜args = [o, b, wt, oBuck, bBuck, b', piAddr, val, wt', H.n] ∧
      H.IsValid ∧ G'₀.IsValid ∧ H.posPart.IsProjection G'₀ π ∧ πs.length = G'₀.n⌝ *
      wadj o b wt H *
      Assn.adj oBuck bBuck H.n idxAdj *
      Assn.list b' (targets G'₀.n (outAdj G'₀)) *
      Assn.list piAddr πs *
      Assn.list val (List.replicate H.n 0) *
      Assn.list wt' (List.replicate G'₀.m 0)
  post := fun (H, G'₀, πs) args v => ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (oBuck : ℕ) (bBuck : ℕ)
      (b' : ℕ) (piAddr : ℕ) (val : ℕ) (wt' : ℕ) (vals : List ℕ),
    let π := fun x => πs.getD x 0
    let idxAdj := adjOf (indexedTails (projTails G'₀ π))
    ⌜args = [o, b, wt, oBuck, bBuck, b', piAddr, val, wt', H.n] ∧ v = 0⌝ *
      wadj o b wt H *
      Assn.adj oBuck bBuck H.n idxAdj *
      Assn.list b' (targets G'₀.n (outAdj G'₀)) *
      Assn.list piAddr πs *
      Assn.list val vals *
      Assn.list wt' (wTargets (restoreWeights H G'₀ π))

theorem restoreWeightsLoop_meets {w : ℕ} {p : Program} {f markP fillP : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some (restoreWeightsLoop markP fillP))
    (hmark : Meets w p markP (restoreMarkOutSpec.withCost fun x _ => 35 * x.1.outDeg x.2.1 + 20))
    (hfill : Meets w p fillP (restoreFillBucketSpec.withCost fun x _ =>
      let π := fun z => x.2.2.1.getD z 0
      50 * (adjOf (indexedTails (projTails x.2.1 π)) x.2.2.2.2.2).length + 20)) :
    Meets w p f (restoreWeightsLoopSpec.withCost fun x _ =>
      40 * x.1.m + 55 * x.2.1.m + 140 * x.1.n + 30) := by
  sep_enter ⟨H, G'₀, πs⟩ with hH hG' hproj hπlen
  let π : ℕ → ℕ := fun x => πs.getD x 0
  let idxAdj := adjOf (indexedTails (projTails G'₀ π))
  have hplen : (projTails G'₀ π).length = G'₀.m := length_projTails_eq hG'.1 π
  have hpt_lt : ∀ x ∈ projTails G'₀ π, x < H.n := by
    intro x hx
    simp only [projTails, List.mem_map] at hx
    obtain ⟨u', hu', rfl⟩ := hx
    have hu'_lt : u' < G'₀.n := by
      rw [csrTails, csrEdges_map_fst, List.mem_flatMap] at hu'
      obtain ⟨z, hz, hrep⟩ := hu'
      rw [List.mem_replicate] at hrep; rw [hrep.2]; exact List.mem_range.mp hz
    exact hproj.1 u' hu'_lt
  have hstart_b : start idxAdj H.n = G'₀.m := by
    rw [start_adjOf_eq (indexedTails_fst_lt hpt_lt), length_indexedTails, hplen]
  have hwadj : wadj o b wt H =
      Assn.list o (offsets H.n (outAdj H)) * Assn.list b (targets H.n (outAdj H)) *
        Assn.list wt (wTargets H) := rfl
  have hadjB : Assn.adj oBuck bBuck H.n idxAdj =
      Assn.list oBuck (offsets H.n idxAdj) * Assn.list bBuck (targets H.n idxAdj) := rfl
  sep_apply hwadj
  sep_apply hadjB
  sep_for (fun u (s : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ) =>
      ⟨[o, b, wt, oBuck, bBuck, b', piAddr, val, wt', H.n, u,
        s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1],
       u ≤ H.n ∧ s.2.2.2.2.2.1.length = H.n ∧
         WtFilled H G'₀ π s.2.2.2.2.2.2 (fun k => (projTails G'₀ π).getD k 0 < u),
       40 * (H.m - start (outAdj H) u) + 55 * (G'₀.m - start idxAdj u) + 130 * (H.n - u) + 5,
       [Assn.list o (offsets H.n (outAdj H)),
        Assn.list b (targets H.n (outAdj H)),
        Assn.list wt (wTargets H),
        Assn.list oBuck (offsets H.n idxAdj),
        Assn.list bBuck (targets H.n idxAdj),
        Assn.list b' (targets G'₀.n (outAdj G'₀)),
        Assn.list piAddr πs,
        Assn.list val s.2.2.2.2.2.1,
        Assn.list wt' s.2.2.2.2.2.2]⟩)
    with ⟨lo, hi, xreg, loB, hiB, vals, wtCur⟩
  · have hsu_succ : start (outAdj H) (u + 1) = start (outAdj H) u + H.outDeg u := by
      rw [start_succ, length_outAdj]
    have hsu1_le : start (outAdj H) (u + 1) ≤ H.m := by
      have := start_mono (outAdj H) (show u + 1 ≤ H.n by omega)
      rwa [start_outAdj_n hH.1] at this
    have hsb_succ : start idxAdj (u + 1) = start idxAdj u + (idxAdj u).length := start_succ idxAdj u
    have hsb1_le : start idxAdj (u + 1) ≤ G'₀.m := by
      have := start_mono idxAdj (show u + 1 ≤ H.n by omega); rwa [hstart_b] at this
    have hoB_len : (offsets H.n idxAdj).length = H.n + 1 := length_offsets H.n idxAdj
    have hlo_get : (offsets H.n (outAdj H))[u]'(by simp; omega) = start (outAdj H) u := by simp [offsets]
    have hhi_get : (offsets H.n (outAdj H))[u + 1]'(by simp; omega) = start (outAdj H) (u + 1) := by simp [offsets]
    have hloB_get : (offsets H.n idxAdj)[u]'(by rw [hoB_len]; omega) = start idxAdj u := by simp [offsets]
    have hhiB_get : (offsets H.n idxAdj)[u + 1]'(by rw [hoB_len]; omega) = start idxAdj (u + 1) := by simp [offsets]
    sep_step
    have hlo_eq : lo_1 = start (outAdj H) u := by rw [hlo_1]; exact hlo_get
    subst hlo_eq
    sep_step
    have hhi_eq : hi_1 = start (outAdj H) (u + 1) := by rw [hhi_1]; exact hhi_get
    subst hhi_eq
    sep_step from (H, u, vals) with hvalsLen hvalsProp
    sep_step
    have hloB_eq : loB_1 = start idxAdj u := by rw [hloB_1]; exact hloB_get
    subst hloB_eq
    sep_step
    have hhiB_eq : hiB_1 = start idxAdj (u + 1) := by rw [hhiB_1]; exact hhiB_get
    subst hhiB_eq
    sep_step from (H, G'₀, πs, vals_1, wtCur, u) with hwtNext
    dsimp only [idxAdj, π] at hsb_succ hsb1_le ⊢
    omega
  · have hwt_eq : wtCur = wTargets (restoreWeights H G'₀ π) := by
      have hlen_w : (wTargets (restoreWeights H G'₀ π)).length = G'₀.m := by
        rw [length_wTargets, restoreWeights_n, outAdj_restoreWeights, start_outAdj_n hG'.1]
      refine List.ext_getElem (by rw [hinv_2.1, hlen_w]) fun k hk1 hk2 => ?_
      have hk_m : k < G'₀.m := by omega
      have hptk : (projTails G'₀ π).getD k 0 < H.n := by
        rw [List.getD_eq_getElem _ _ (by omega)]
        exact hpt_lt _ (List.getElem_mem _)
      have hget := hinv_2.2 k hk_m hptk
      rwa [List.getD_eq_getElem _ _ hk1, List.getD_eq_getElem _ _ hk2] at hget
    subst hwt_eq
    sep_run
    rw [hwadj, hadjB]; sep_entail
    rw [start_outAdj_n hH.1, hstart_b]; omega

private def adjBuildFreeSpec (w : ℕ) : Spec (ℕ × List (ℕ × ℕ)) where
  pre := fun (n, edges) args => ⨆ (e : ℕ) (h : ℕ),
    ⌜args = [e, n, edges.length, h] ∧ (∀ p ∈ edges, p.1 < n) ∧
      h + n + 1 + edges.length < 2 ^ w⌝ *
      Assn.list e (edgeCells edges) * Assn.free h (n + 1 + edges.length)
  post := fun (n, edges) args v => ⨆ (e : ℕ) (h : ℕ),
    ⌜args = [e, n, edges.length, h] ∧ v = h + n + 1 + edges.length⌝ *
      Assn.list e (edgeCells edges) *
      Assn.adj h (h + n + 1) n (adjOf edges)

private theorem adjBuild_free_meets {w : ℕ} {p : Program} {f : ℕ}
    (hadj : Meets w p f ((adjBuildSpec w).withCost fun x _ => adjBuildCost x.1 x.2.1.length)) :
    Meets w p f ((adjBuildFreeSpec w).withCost fun x _ =>
      adjBuildCost x.1 x.2.length + (x.1 + 1 + x.2.length)) := by
  obtain ⟨body, hproc, ht⟩ := hadj
  refine ⟨body, hproc, fun ⟨n, edges⟩ args =>
    ((ht (n, edges, 0) args).mono_pre fun ρ => ?_).mono_post fun o _ => ?_⟩
  · refine Assn.mul_le_mul_of_le le_rfl ?_
    simp only [Spec.withCost, adjBuildFreeSpec, adjBuildSpec]
    rw [Assn.iSup_mul]; refine iSup_le fun e => ?_
    rw [Assn.iSup_mul]; refine iSup_le fun h => ?_
    refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup_of_le e (le_iSup_of_le h le_rfl)) le_rfl)
    have htk : Assn.free h (n + 1 + edges.length) *
        $ ((adjBuildCost n edges.length + (n + 1 + edges.length) : ℕ) : ℤ) =
        Assn.tank h (n + 1 + edges.length + 0) * $ (adjBuildCost n edges.length : ℤ) := by
      rw [Nat.add_zero, Assn.tank, Nat.cast_add, Assn.credits_add]; ac_rfl
    exact le_of_eq (calc ⌜_⌝ * Assn.list e (edgeCells edges) * Assn.free h (n + 1 + edges.length) *
          $ ((adjBuildCost n edges.length + (n + 1 + edges.length) : ℕ) : ℤ)
        = ⌜_⌝ * Assn.list e (edgeCells edges) *
            (Assn.free h (n + 1 + edges.length) *
              $ ((adjBuildCost n edges.length + (n + 1 + edges.length) : ℕ) : ℤ)) := by ac_rfl
      _ = ⌜_⌝ * Assn.list e (edgeCells edges) *
            (Assn.tank h (n + 1 + edges.length + 0) * $ (adjBuildCost n edges.length : ℤ)) := by
          rw [htk]
      _ = _ := by ac_rfl)
  · simp only [Spec.withCost, adjBuildFreeSpec, adjBuildSpec]
    refine iSup_le fun e => iSup_le fun h => ?_
    refine le_trans ?_ (le_iSup_of_le e (le_iSup_of_le h le_rfl))
    rw [Assn.tank, Assn.free_zero, Nat.cast_zero, Assn.credits_zero, mul_one, mul_one]

/-- Space used by `buildRestoreWeights` (output `wt'` at `h` included). -/
def restoreSpace (n m' : ℕ) : ℕ := 4 * m' + 2 * n + 1

/-- Build `wTargets (restoreWeights H G'₀ π)` at `h` using `restoreSpace n m'` cells of free memory
(no credits), returning `h + restoreSpace n m'`. -/
wram_def buildRestoreWeights (pairP adjP loopP : ℕ) (o, b, wt, o', b', piAddr, n, n', m', h) {
  pairs := h + m'
  x := pairP(o', piAddr, pairs, n')
  oBuck := pairs + m' + m'
  val := adjP(pairs, n, m', oBuck)
  x := loopP(o, b, wt, oBuck, oBuck + n + 1, b', piAddr, val, h, n)
  return val + n
}

def buildRestoreWeightsSpec (w : ℕ) : Spec (Graph × Graph × List ℕ) where
  pre := fun (H, G'₀, πs) args => ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (o' : ℕ) (b' : ℕ)
      (piAddr : ℕ) (h : ℕ),
    let π := fun x => πs.getD x 0
    ⌜args = [o, b, wt, o', b', piAddr, H.n, G'₀.n, G'₀.m, h] ∧
      H.IsValid ∧ G'₀.IsValid ∧ H.posPart.IsProjection G'₀ π ∧ πs.length = G'₀.n ∧
      1 < 2 ^ w ∧ h + restoreSpace H.n G'₀.m < 2 ^ w⌝ *
      wadj o b wt H *
      Assn.adj o' b' G'₀.n (outAdj G'₀) *
      Assn.list piAddr πs *
      Assn.free h (restoreSpace H.n G'₀.m)
  post := fun (H, G'₀, πs) args v => ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (o' : ℕ) (b' : ℕ)
      (piAddr : ℕ) (h : ℕ),
    let π := fun x => πs.getD x 0
    ⌜args = [o, b, wt, o', b', piAddr, H.n, G'₀.n, G'₀.m, h] ∧
      v = h + restoreSpace H.n G'₀.m⌝ *
      wadj o b wt H *
      wadj o' b' h (restoreWeights H G'₀ π) *
      Assn.list piAddr πs *
      Assn.gc

theorem buildRestoreWeights_meets {w : ℕ} {p : Program} {f pairP adjP loopP : ℕ}
    (hp : p.procs[f]? = some (buildRestoreWeights pairP adjP loopP))
    (hpair : Meets w p pairP (makeProjPairsSpec.withCost fun x _ => 40 * x.1.m + 55 * x.1.n + 30))
    (hadj : Meets w p adjP ((adjBuildSpec w).withCost fun x _ => adjBuildCost x.1 x.2.1.length))
    (hloop : Meets w p loopP (restoreWeightsLoopSpec.withCost fun x _ =>
      40 * x.1.m + 55 * x.2.1.m + 140 * x.1.n + 30)) :
    Meets w p f ((buildRestoreWeightsSpec w).withCost fun x _ =>
      300 * (x.1.n + x.1.m + x.2.1.n + x.2.1.m + 1)) := by
  have hadjF := adjBuild_free_meets hadj
  clear hadj
  sep_enter ⟨H, G'₀, πs⟩ with hH hG' hproj hπlen hw hfit
  have hEv' : EdgesValid G'₀ := hG'.1
  let π : ℕ → ℕ := fun x => πs.getD x 0
  have hplen : (projTails G'₀ π).length = G'₀.m := length_projTails_eq hG'.1 π
  have hpt_lt : ∀ x ∈ projTails G'₀ π, x < H.n := by
    intro x hx
    simp only [projTails, List.mem_map] at hx
    obtain ⟨u', hu', rfl⟩ := hx
    have hu'_lt : u' < G'₀.n := by
      rw [csrTails, csrEdges_map_fst, List.mem_flatMap] at hu'
      obtain ⟨z, hz, hrep⟩ := hu'
      rw [List.mem_replicate] at hrep; rw [hrep.2]; exact List.mem_range.mp hz
    exact hproj.1 u' hu'_lt
  have hsp : restoreSpace H.n G'₀.m =
      (G'₀.m + 2 * G'₀.m) + ((H.n + 1 + (indexedTails (projTails G'₀ π)).length) + H.n) := by
    unfold restoreSpace; rw [length_indexedTails, hplen]; omega
  sep_apply (congrArg (Assn.free h) hsp)
  sep_apply Assn.free_add h (G'₀.m + 2 * G'₀.m)
    ((H.n + 1 + (indexedTails (projTails G'₀ π)).length) + H.n)
  sep_apply Assn.free_add' (h + (G'₀.m + 2 * G'₀.m))
    (H.n + 1 + (indexedTails (projTails G'₀ π)).length) H.n
  sep_apply list_replicate_split h G'₀.m (2 * G'₀.m)
  have hadj' : Assn.adj o' b' G'₀.n (outAdj G'₀) =
      Assn.list o' (offsets G'₀.n (outAdj G'₀)) * Assn.list b' (targets G'₀.n (outAdj G'₀)) := rfl
  sep_apply hadj'
  sep_step
  subst hpairs
  sep_step from (G'₀, πs)
  sep_step
  subst hoBuck
  have hidx_len : (indexedTails (projTails G'₀ π)).length = G'₀.m := by rw [length_indexedTails, hplen]
  have hidx_lt : ∀ x ∈ indexedTails (projTails G'₀ π), x.1 < H.n := indexedTails_fst_lt hpt_lt
  sep_step from (H.n, indexedTails (projTails G'₀ π))
  subst hval
  have hval_free : Assn.free (h + (G'₀.m + 2 * G'₀.m) + (H.n + 1 + (indexedTails (projTails G'₀ π)).length)) H.n =
      Assn.list (h + (G'₀.m + 2 * G'₀.m) + (H.n + 1 + (indexedTails (projTails G'₀ π)).length))
        (List.replicate H.n 0) := rfl
  sep_apply hval_free
  sep_step from (H, G'₀, πs)
  sep_run
  have hwadj' : wadj o' b' h (restoreWeights H G'₀ π) =
      Assn.list o' (offsets G'₀.n (outAdj G'₀)) * Assn.list b' (targets G'₀.n (outAdj G'₀)) *
        Assn.list h (wTargets (restoreWeights H G'₀ π)) := by
    rw [wadj_eq, restoreWeights_n, outAdj_restoreWeights]
  rw [hwadj']
  dsimp only [π]
  unfold Assn.adj
  sep_entail
  unfold adjBuildCost
  simp only [length_indexedTails, length_projTails_eq hG'.1]
  push_cast; wr_omega

/-- Module for weight restoration (`buildRestoreWeights` and its helpers). Depends on `adjBuild`. -/
def restoreWeightsMod : Module String := ⟨[
  ("makeProjPairsVertex", fun _ => makeProjPairsVertex),
  ("makeProjPairs", fun idx => makeProjPairs (idx "makeProjPairsVertex")),
  ("restoreMarkOut", fun _ => restoreMarkOut),
  ("restoreFillBucket", fun _ => restoreFillBucket),
  ("restoreWeightsLoop", fun idx => restoreWeightsLoop (idx "restoreMarkOut") (idx "restoreFillBucket")),
  ("buildRestoreWeights", fun idx =>
    buildRestoreWeights (idx "makeProjPairs") (idx "adjBuild") (idx "restoreWeightsLoop"))
]⟩

theorem restoreWeightsMod_noRand : restoreWeightsMod.NoRand := by wram_no_rand

end NegSSSP.KSSSP
