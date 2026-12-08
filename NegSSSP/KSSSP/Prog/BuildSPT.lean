module

public import NegSSSP.Spec.Programs
public import NegSSSP.Wram.GraphLayout
public import NegSSSP.KSSSP.Prog.MathHelpers
public import WordRAM.Sep.CostSpec
import WordRAM.Sep.Tactic

/-!
# Extracting a shortest-path tree from exact distances on a restricted graph

Given a valid restricted graph `(H, s)` and its exact distance array `ds` (`IsDistList H s ds`),
`buildSPT` scans all edges `(u, v, w)` of `H` in CSR order and sets `par[v] := u` whenever
`d(u) + w = d(v)`. By `exists_tight_pred_of_restricted` and `isSPT_of_tight_parent`
(`NegSSSP/KSSSP/Prog/MathHelpers.lean`), the resulting array satisfies `IsParList H s par` in
`O(H.n + H.m + 1)` time and zero scratch space.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std NegSSSP.Wram NegSSSP.Spec

namespace NegSSSP.KSSSP

/-! ## Pure loop invariants -/

/-- Every vertex `v < H.n` that has a tight predecessor among vertices `< u` already has a tight
predecessor stored in `par[v]`. -/
def TightOuterInv (H : Graph) (d : ℕ → ℤ) (u : ℕ) (par : List ℕ) : Prop :=
  par.length = H.n ∧
  ∀ v < H.n, (∃ u' < u, H.Adj u' v ∧ d u' + H.wt u' v = d v) →
    par.getD v 0 < H.n ∧ H.Adj (par.getD v 0) v ∧ d (par.getD v 0) + H.wt (par.getD v 0) v = d v

/-- Inner invariant while scanning outgoing edges `start u .. k - 1` of vertex `u`. -/
def TightInnerInv (H : Graph) (d : ℕ → ℤ) (u k : ℕ) (par : List ℕ) : Prop :=
  TightOuterInv H d u par ∧
  ∀ v < H.n, (∃ j < k - start (outAdj H) u,
      ((outEdges H u).getD j (0, 0)).1 = v ∧
      d u + ((outEdges H u).getD j (0, 0)).2 = d v) →
    par.getD v 0 < H.n ∧ H.Adj (par.getD v 0) v ∧ d (par.getD v 0) + H.wt (par.getD v 0) v = d v

private theorem tightInnerInv_set {H : Graph} {d : ℕ → ℤ} {u k : ℕ} {par : List ℕ}
    (hH : H.IsValid) (hu : u < H.n) (hlo : start (outAdj H) u ≤ k)
    (hhi : k < start (outAdj H) (u + 1))
    (hinv : TightInnerInv H d u k par)
    (htight : d u + ((outEdges H u).getD (k - start (outAdj H) u) (0, 0)).2 =
      d ((outEdges H u).getD (k - start (outAdj H) u) (0, 0)).1) :
    let v0 := ((outEdges H u).getD (k - start (outAdj H) u) (0, 0)).1
    TightInnerInv H d u (k + 1) (par.set v0 u) := by
  intro v0
  have hr : k - start (outAdj H) u < (outEdges H u).length := by
    rw [start_succ, length_outAdj] at hhi; rw [length_outEdges]; omega
  have hmem : (outEdges H u).getD (k - start (outAdj H) u) (0, 0) ∈ outEdges H u := by
    rw [List.getD_eq_getElem _ _ hr]; exact List.getElem_mem _
  have hedge : (u, v0, ((outEdges H u).getD (k - start (outAdj H) u) (0, 0)).2) ∈ H.edges :=
    mem_outEdges_iff.1 hmem
  have hv0_lt : v0 < H.n := (hH.1 _ hedge).2
  have hadj0 : H.Adj u v0 := ⟨_, hedge⟩
  have hwt0 : H.wt u v0 = ((outEdges H u).getD (k - start (outAdj H) u) (0, 0)).2 :=
    hH.wt_eq_of_mem hedge
  have hlen : (par.set v0 u).length = H.n := by simp [hinv.1.1]
  have hget : ∀ v < H.n, (par.set v0 u).getD v 0 = if v0 = v then u else par.getD v 0 := by
    intro v hv
    rw [List.getD_eq_getElem _ _ (by omega), List.getElem_set]
    split_ifs with heq
    · rfl
    · exact (List.getD_eq_getElem _ _ (by rw [hinv.1.1]; exact hv)).symm
  refine ⟨⟨hlen, fun v hv hex => ?_⟩, fun v hv hex => ?_⟩
  · rw [hget v hv]
    split_ifs with heq
    · subst heq; exact ⟨hu, hadj0, by rw [hwt0]; exact htight⟩
    · exact hinv.1.2 v hv hex
  · rw [hget v hv]
    split_ifs with heq
    · subst heq; exact ⟨hu, hadj0, by rw [hwt0]; exact htight⟩
    · obtain ⟨j, hj, h1, h2⟩ := hex
      have hj' : j < k - start (outAdj H) u := by
        by_contra hge
        have hjeq : j = k - start (outAdj H) u := by omega
        subst hjeq
        exact heq h1
      exact hinv.2 v hv ⟨j, hj', h1, h2⟩

private theorem tightInnerInv_keep {H : Graph} {d : ℕ → ℤ} {u k : ℕ} {par : List ℕ}
    (hlo : start (outAdj H) u ≤ k)
    (hinv : TightInnerInv H d u k par)
    (hne : d u + ((outEdges H u).getD (k - start (outAdj H) u) (0, 0)).2 ≠
      d ((outEdges H u).getD (k - start (outAdj H) u) (0, 0)).1) :
    TightInnerInv H d u (k + 1) par := by
  refine ⟨hinv.1, fun v hv ⟨j, hj, h1, h2⟩ => ?_⟩
  have hj' : j < k - start (outAdj H) u := by
    by_contra hge
    have hjeq : j = k - start (outAdj H) u := by omega
    subst hjeq
    rw [h1] at hne
    exact hne h2
  exact hinv.2 v hv ⟨j, hj', h1, h2⟩

private theorem tightOuterInv_succ_of_inner {H : Graph} {d : ℕ → ℤ} {u : ℕ} {par : List ℕ}
    (hH : H.IsValid)
    (hinv : TightInnerInv H d u (start (outAdj H) (u + 1)) par) :
    TightOuterInv H d (u + 1) par := by
  refine ⟨hinv.1.1, fun v hv ⟨u', hu', hadj, htight⟩ => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hu' with hlt | rfl
  · exact hinv.1.2 v hv ⟨u', hlt, hadj, htight⟩
  · have hmem : (v, H.wt u' v) ∈ outEdges H u' := mem_outEdges_iff.2 (hH.mem_edges_of_adj hadj)
    obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.1 hmem
    have hdiff : start (outAdj H) (u' + 1) - start (outAdj H) u' = (outEdges H u').length := by
      rw [start_succ, length_outAdj, length_outEdges]; omega
    have hj' : j < start (outAdj H) (u' + 1) - start (outAdj H) u' := by omega
    have hgd : (outEdges H u').getD j (0, 0) = (v, H.wt u' v) := by
      rw [List.getD_eq_getElem _ _ hj, hget]
    exact hinv.2 v hv ⟨j, hj', by rw [hgd], by rw [hgd]; exact htight⟩

/-! ## Word-RAM procedures -/

/-- Inner loop of `buildSPT`: checks all outgoing edges of vertex `u` at CSR slots `lo .. hi - 1`
and records `par[v] := u` for every tight edge `(u, v)`. Safely skips any vertex whose distance
word is `0` (`+∞`), so the procedure terminates on arbitrary bounded distance arrays. -/
wram_def buildSPTVertex (zAddP : ℕ) (b, wt, dsPtr, parPtr, u, lo, hi) {
  rawU := mem[dsPtr + u]
  if 0 < rawU {
    du := rawU - 1
    for k in lo .. hi {
      v := mem[b + k]
      rawV := mem[dsPtr + v]
      if 0 < rawV {
        w0 := mem[wt + k]
        cand := zAddP(du, w0)
        dv := rawV - 1
        if cand == dv {
          mem[parPtr + v] := u
        }
      }
    }
  }
  return 0
}

def buildSPTVertexSpec (w : ℕ) : Spec (Graph × ℕ × List ℕ × ℕ × List ℕ) where
  pre := fun (H, B, ds, u, par0) args => ⨆ (b : ℕ) (wt : ℕ) (dsPtr : ℕ) (parPtr : ℕ),
    ⌜args = [b, wt, dsPtr, parPtr, u, start (outAdj H) u, start (outAdj H) (u + 1)] ∧
      H.IsValid ∧ u < H.n ∧ IsDistBounded B H.n ds ∧
      2 * (B + H.maxWeight) + 1 < 2 ^ w ∧ par0.length = H.n ∧
      (∀ d : ℕ → ℤ, (∀ v < H.n, ds.getD v 0 = encInt (d v) + 1) → TightOuterInv H d u par0) ∧
      2 < 2 ^ w⌝ *
      Assn.list b (targets H.n (outAdj H)) * Assn.list wt (wTargets H) *
      Assn.list dsPtr ds * Assn.list parPtr par0
  post := fun (H, _, ds, u, _) args v => ⨆ (b : ℕ) (wt : ℕ) (dsPtr : ℕ) (parPtr : ℕ)
      (par1 : List ℕ),
    ⌜args = [b, wt, dsPtr, parPtr, u, start (outAdj H) u, start (outAdj H) (u + 1)] ∧
      v = 0 ∧ par1.length = H.n ∧
      (∀ d : ℕ → ℤ, (∀ v < H.n, ds.getD v 0 = encInt (d v) + 1) → TightOuterInv H d (u + 1) par1)⌝ *
      Assn.list b (targets H.n (outAdj H)) * Assn.list wt (wTargets H) *
      Assn.list dsPtr ds * Assn.list parPtr par1

theorem buildSPTVertex_meets {w : ℕ} {p : Program} {f zAddP : ℕ}
    (hp : p.procs[f]? = some (buildSPTVertex zAddP))
    (hadd : Meets w p zAddP ((zAddSpec w).withCost fun _ _ => 35)) :
    Meets w p f ((buildSPTVertexSpec w).withCost fun x _ => 120 * x.1.outDeg x.2.2.2.1 + 45) := by
  sep_enter ⟨H, B, ds, u, par0⟩ with hH hu hdsB hBfit hpar0Len houter hw
  have hEV : EdgesValid H := hH.1
  have hdsLen : ds.length = H.n := hdsB.1
  have hst_succ : start (outAdj H) (u + 1) = start (outAdj H) u + H.outDeg u := by
    rw [start_succ, length_outAdj]
  have hst_le : start (outAdj H) (u + 1) ≤ H.m := by
    rw [← start_outAdj_n hEV]; exact start_mono (outAdj H) (by omega)
  have htLen : (targets H.n (outAdj H)).length = H.m := length_targets_outAdj hEV
  have hwLen : (wTargets H).length = H.m := length_wTargets_eq hEV
  sep_step
  sep_step
  · -- 0 < ds[u]
    have hdu_ne : ds.getD u 0 ≠ 0 := by
      rw [List.getD_eq_getElem _ _ (by omega)]; omega
    obtain ⟨zu, hzu_abs, hzu_enc⟩ : ∃ z : ℤ, z.natAbs ≤ B ∧ ds.getD u 0 = encInt z + 1 := by
      rcases hdsB.2 u hu with h0 | h'
      · exact absurd h0 hdu_ne
      · exact h'
    have hdu_get : ds[u]'(by omega) = encInt zu + 1 := by
      rw [← List.getD_eq_getElem _ 0 (by omega)]; exact hzu_enc
    sep_step
    sep_step
    have hdu_eq : du = encInt zu := by rw [hdu, hdu_get]; omega
    subst hdu_eq
    have hinner0 : ∀ d : ℕ → ℤ, (∀ v < H.n, ds.getD v 0 = encInt (d v) + 1) →
        TightInnerInv H d u (start (outAdj H) u) par0 := fun d hd =>
      ⟨houter d hd, fun _ _ ⟨j, hj, _⟩ => by omega⟩
    sep_for (fun k (t : List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
        ⟨[b, wt, dsPtr, parPtr, u, start (outAdj H) u, start (outAdj H) (u + 1),
          ds[u]'(by omega), encInt zu, k, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2],
         start (outAdj H) u ≤ k ∧ k ≤ start (outAdj H) (u + 1) ∧ t.1.length = H.n ∧
           (∀ d : ℕ → ℤ, (∀ v < H.n, ds.getD v 0 = encInt (d v) + 1) → TightInnerInv H d u k t.1),
         110 * (start (outAdj H) (u + 1) - k) + 15,
         [Assn.list b (targets H.n (outAdj H)), Assn.list wt (wTargets H),
          Assn.list dsPtr ds, Assn.list parPtr t.1]⟩)
      with ⟨par, v0, rawV0, w0_0, cand0, dv0⟩
    · set r := k - start (outAdj H) u
      have hr : r < (outEdges H u).length := by rw [length_outEdges]; omega
      have hkr : start (outAdj H) u + r = k := by omega
      have hmem : (outEdges H u).getD r (0, 0) ∈ outEdges H u := by
        rw [List.getD_eq_getElem _ _ hr]; exact List.getElem_mem _
      have hedge : (u, ((outEdges H u).getD r (0, 0)).1, ((outEdges H u).getD r (0, 0)).2) ∈ H.edges :=
        mem_outEdges_iff.1 hmem
      have hv_lt : ((outEdges H u).getD r (0, 0)).1 < H.n := (hH.1 _ hedge).2
      have hb_get : (targets H.n (outAdj H))[k]'(by omega) = ((outEdges H u).getD r (0, 0)).1 := by
        rw [← List.getD_eq_getElem _ 0 (by omega), ← hkr]
        exact targets_outAdj_getD hu hr
      have hwt_get : (wTargets H)[k]'(by omega) = encInt ((outEdges H u).getD r (0, 0)).2 := by
        rw [← List.getD_eq_getElem _ 0 (by omega), ← hkr]
        exact wTargets_getD hu hr
      have hsum_fit : encInt (zu + ((outEdges H u).getD r (0, 0)).2) < 2 ^ w := by
        have hw_abs : ((outEdges H u).getD r (0, 0)).2.natAbs ≤ H.maxWeight :=
          Graph.natAbs_le_maxWeight hedge
        have h1 : encInt (zu + ((outEdges H u).getD r (0, 0)).2) ≤
            2 * (zu + ((outEdges H u).getD r (0, 0)).2).natAbs :=
          encInt_le_two_mul_natAbs _
        have h2 : (zu + ((outEdges H u).getD r (0, 0)).2).natAbs ≤
            zu.natAbs + ((outEdges H u).getD r (0, 0)).2.natAbs := Int.natAbs_add_le _ _
        omega
      sep_step
      have hv_eq : v = ((outEdges H u).getD r (0, 0)).1 := by rw [hv]; exact hb_get
      subst hv_eq
      sep_step
      sep_step
      · -- 0 < rawV
        have hrv_ne : ds.getD ((outEdges H u).getD r (0, 0)).1 0 ≠ 0 := by
          rw [List.getD_eq_getElem _ _ (by omega)]; omega
        obtain ⟨zv, _, hzv_enc⟩ : ∃ z : ℤ, z.natAbs ≤ B ∧
            ds.getD ((outEdges H u).getD r (0, 0)).1 0 = encInt z + 1 := by
          rcases hdsB.2 _ hv_lt with h0 | h'
          · exact absurd h0 hrv_ne
          · exact h'
        have hdv_get : ds[((outEdges H u).getD r (0, 0)).1]'(by omega) = encInt zv + 1 := by
          rw [← List.getD_eq_getElem _ 0 (by omega)]; exact hzv_enc
        have hrawV_eq : rawV = encInt zv + 1 := by rw [hrawV]; exact hdv_get
        subst hrawV_eq
        sep_step
        have hw0_eq : w0 = encInt ((outEdges H u).getD r (0, 0)).2 := by rw [hw0]; exact hwt_get
        subst hw0_eq
        sep_step from (zu, ((outEdges H u).getD r (0, 0)).2)
        subst hcand
        sep_step
        sep_step
        · -- cand == dv
          have htight_z : zu + ((outEdges H u).getD r (0, 0)).2 = zv := encInt_injective hcond_2
          sep_run
          intro d hd
          have hdu_d : d u = zu := encInt_injective (by have := hd u hu; rw [hzu_enc] at this; omega)
          have hdv_d : d ((outEdges H u).getD r (0, 0)).1 = zv :=
            encInt_injective (by have := hd _ hv_lt; rw [hzv_enc] at this; omega)
          exact tightInnerInv_set hH hu hlo hhi (hinv_3 d hd) (by rw [hdu_d, hdv_d]; exact htight_z)
        · -- cand ≠ dv
          have hne_z : zu + ((outEdges H u).getD r (0, 0)).2 ≠ zv :=
            fun h => hcond_2 (congrArg encInt h)
          sep_run
          intro d hd
          have hdu_d : d u = zu := encInt_injective (by have := hd u hu; rw [hzu_enc] at this; omega)
          have hdv_d : d ((outEdges H u).getD r (0, 0)).1 = zv :=
            encInt_injective (by have := hd _ hv_lt; rw [hzv_enc] at this; omega)
          exact tightInnerInv_keep hlo (hinv_3 d hd) (by rw [hdu_d, hdv_d]; exact hne_z)
      · -- rawV == 0: `∀ v < H.n, ds.getD v 0 = encInt (d v) + 1` is impossible
        sep_run
        intro d hd
        have hpos := hd ((outEdges H u).getD r (0, 0)).1 hv_lt
        rw [List.getD_eq_getElem _ _ (by omega)] at hpos
        omega
    · sep_run
      exact fun d hd => tightOuterInv_succ_of_inner hH (hinv_3 d hd)
  · -- ds[u] == 0: `∀ v < H.n, ds.getD v 0 = encInt (d v) + 1` is impossible
    sep_run
    intro d hd
    have hpos := hd u hu
    rw [List.getD_eq_getElem _ _ (by omega)] at hpos
    omega

/-- Outer loop of `buildSPT`: builds a parent array `par` of length `H.n` from any bounded
distance array `ds` in `O(H.n + H.m + 1)` time; when `(H, s)` is restricted and `ds` holds exact
distances, `par` is a shortest-path tree (`IsParList H s par`). -/
wram_def buildSPT (sptVP : ℕ) (o, b, wt, dsPtr, parPtr, n) {
  for u in 0 .. n {
    lo := mem[o + u]
    hi := mem[o + u + 1]
    ign := sptVP(b, wt, dsPtr, parPtr, u, lo, hi)
  }
  return 0
}

def buildSPTSpec (w : ℕ) : Spec (Graph × ℕ × ℕ × List ℕ) where
  pre := fun (H, _, B, ds) args => ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (dsPtr : ℕ) (parPtr : ℕ),
    ⌜args = [o, b, wt, dsPtr, parPtr, H.n] ∧
      H.IsValid ∧ IsDistBounded B H.n ds ∧
      2 * (B + H.maxWeight) + 1 < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      wadj o b wt H * Assn.list dsPtr ds * Assn.list parPtr (List.replicate H.n 0)
  post := fun (H, s, _, ds) args v => ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (dsPtr : ℕ) (parPtr : ℕ)
      (par : List ℕ),
    ⌜args = [o, b, wt, dsPtr, parPtr, H.n] ∧ v = 0 ∧ par.length = H.n ∧
      (H.IsRestricted s → IsDistList H s ds → IsParList H s par)⌝ *
      wadj o b wt H * Assn.list dsPtr ds * Assn.list parPtr par

theorem buildSPT_meets {w : ℕ} {p : Program} {f sptVP : ℕ}
    (hp : p.procs[f]? = some (buildSPT sptVP))
    (hvp : Meets w p sptVP
      ((buildSPTVertexSpec w).withCost fun x _ => 120 * x.1.outDeg x.2.2.2.1 + 45)) :
    Meets w p f ((buildSPTSpec w).withCost fun x _ => 120 * x.1.m + 95 * x.1.n + 30) := by
  sep_enter ⟨H, s, B, ds⟩ with hH hdsB hBfit hw
  have hEV : EdgesValid H := hH.1
  have hwadj : wadj o b wt H =
      Assn.list o (offsets H.n (outAdj H)) * Assn.list b (targets H.n (outAdj H)) *
        Assn.list wt (wTargets H) := rfl
  sep_apply hwadj
  have hinit : ∀ d : ℕ → ℤ, (∀ v < H.n, ds.getD v 0 = encInt (d v) + 1) →
      TightOuterInv H d 0 (List.replicate H.n 0) := fun _ _ =>
    ⟨by simp, fun _ _ ⟨u', hu', _⟩ => by omega⟩
  sep_for (fun u (t : List ℕ × ℕ × ℕ × ℕ) =>
      ⟨[o, b, wt, dsPtr, parPtr, H.n, u, t.2.1, t.2.2.1, t.2.2.2],
       u ≤ H.n ∧ t.1.length = H.n ∧
         (∀ d : ℕ → ℤ, (∀ v < H.n, ds.getD v 0 = encInt (d v) + 1) → TightOuterInv H d u t.1),
       120 * (H.m - start (outAdj H) u) + 80 * (H.n - u) + 10,
       [Assn.list o (offsets H.n (outAdj H)), Assn.list b (targets H.n (outAdj H)),
        Assn.list wt (wTargets H), Assn.list dsPtr ds, Assn.list parPtr t.1]⟩)
    with ⟨par, lo0, hi0, ign0⟩
  · have hst_succ : start (outAdj H) (u + 1) = start (outAdj H) u + H.outDeg u := by
      rw [start_succ, length_outAdj]
    have hst1_le : start (outAdj H) (u + 1) ≤ H.m := by
      rw [← start_outAdj_n hEV]; exact start_mono (outAdj H) (by omega)
    have ho0 : (offsets H.n (outAdj H))[u]'(by simp; omega) = start (outAdj H) u := by
      simp [offsets]
    have ho1 : (offsets H.n (outAdj H))[u + 1]'(by simp; omega) = start (outAdj H) (u + 1) := by
      simp [offsets]
    sep_step
    have hlo_eq : lo = start (outAdj H) u := by rw [hlo_1]; exact ho0
    subst hlo_eq
    sep_step
    have hhi_eq : hi = start (outAdj H) (u + 1) := by rw [hhi_1]; exact ho1
    subst hhi_eq
    sep_step from (H, B, ds, u, par) with hign hparLen1 houter1
  · sep_apply hwadj.symm
    have hpar_ok : H.IsRestricted s → IsDistList H s ds → IsParList H s par := by
      intro hR hds
      have hfin : ∀ v < H.n, ∃ z : ℤ, H.dist s v = ((z : ℝ) : EReal) := by
        intro v hv
        rcases hds.2 v hv with ⟨htop, _⟩ | ⟨z, hz, _⟩
        · exact absurd (hR.reaches hv) (Graph.dist_eq_top_iff.1 htop)
        · exact ⟨z, hz⟩
      let d : ℕ → ℤ := fun v => erealToInt (H.dist s v)
      have hd : ∀ v < H.n, H.dist s v = ((d v : ℝ) : EReal) := by
        intro v hv
        obtain ⟨z, hz⟩ := hfin v hv
        simp only [d, hz, erealToInt_coe]
      have hdsEnc : ∀ v < H.n, ds.getD v 0 = encInt (d v) + 1 := by
        intro v hv
        have hdw := hds.2 v hv
        rw [hd v hv] at hdw
        exact DistWord.eq_of_int hdw
      have houterN := hinv_2 d hdsEnc
      exact ⟨houterN.1, isSPT_of_tight_parent hR hd fun v hv hvs =>
        houterN.2 v hv (exists_tight_pred_of_restricted hH hR hd hv hvs)⟩
    sep_run
    rw [start_outAdj_n hEV]; omega

/-- Module for shortest-path tree extraction. Depends on `zAdd`. -/
def buildSPTMod : Module String := ⟨[
  ("buildSPTVertex", fun idx => buildSPTVertex (idx "zAdd")),
  ("buildSPT", fun idx => buildSPT (idx "buildSPTVertex"))
]⟩

theorem buildSPTMod_noRand : buildSPTMod.NoRand := by wram_no_rand

end NegSSSP.KSSSP
