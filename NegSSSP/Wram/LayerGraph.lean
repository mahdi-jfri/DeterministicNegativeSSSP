module

public import NegSSSP.Wram.Compact

/-!
# Layered graph construction (`layerGraph`)

This file implements `layerGraph G_intra G_inter x` in `O(x * (n + G_intra.m + G_inter.m) + 1)`
time and `x * n + 1 + 2 * (x * G_intra.m + (x - 1) * G_inter.m)` tank space:

* `copyShiftEdges`: copies a contiguous edge slice `[lo, hi)` from `(b, wt)` into `(bOut, wtOut)`
  starting at `cur`, adding `shift` to each target vertex.
* `layerOneLayer`, `layerCore`, `graphLayer`: builds `x` copies of `G_intra` (layers `0, …, x - 1`,
  vertex `u` in layer `i` numbered `i * n + u`) with inter-layer edges `G_inter` from layer `i` to
  layer `i + 1` for `i + 1 < x`.

This single construction serves both:
* Lemma 5.5's `(k + 1)`-layer graph: `layerGraph (nonnegEdges G) (negEdges G) (k + 1)`, and
* Section 5.1's `G''`: `addSourceSubset (layerGraph G' (liftEdges n' H π rep) x) S`.

All procedures are packaged in `layerGraphMod : Module String`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace NegSSSP.Wram

/-! ### General CSR prefix & slice lemmas -/

private theorem length_flatMap_range (f : ℕ → List ℕ) (k : ℕ) :
    ((List.range k).flatMap f).length = start f k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append, ih,
      start_succ]

private theorem take_flatMap_range (f : ℕ → List ℕ) {u k : ℕ} (huk : u ≤ k) :
    ((List.range k).flatMap f).take (start f u) = (List.range u).flatMap f := by
  induction k with
  | zero =>
    have : u = 0 := by omega
    subst this; rfl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le huk with rfl | hlt
    · rw [List.take_of_length_le (le_of_eq (length_flatMap_range f (k + 1)))]
    · rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      have hle : start f u ≤ ((List.range k).flatMap f).length := by
        rw [length_flatMap_range]; exact start_mono f (by omega)
      rw [List.take_append_of_le_length hle, ih (by omega)]

theorem targets_take_start_succ (G : Graph) {u : ℕ} (hu : u < G.n) :
    (targets G.n (outAdj G)).take (start (outAdj G) (u + 1)) =
      (targets G.n (outAdj G)).take (start (outAdj G) u) ++ outAdj G u := by
  unfold targets
  rw [take_flatMap_range (outAdj G) (show u + 1 ≤ G.n by omega),
    take_flatMap_range (outAdj G) (show u ≤ G.n by omega),
    List.range_succ, List.flatMap_append, List.flatMap_singleton]

theorem targets_slice (G : Graph) {u : ℕ} (hu : u < G.n) :
    ((targets G.n (outAdj G)).drop (start (outAdj G) u)).take
        (start (outAdj G) (u + 1) - start (outAdj G) u) = outAdj G u := by
  have hle : start (outAdj G) u ≤ start (outAdj G) (u + 1) := start_mono (outAdj G) (by omega)
  have h1 : ((targets G.n (outAdj G)).drop (start (outAdj G) u)).take
      (start (outAdj G) (u + 1) - start (outAdj G) u) =
      ((targets G.n (outAdj G)).take (start (outAdj G) (u + 1))).drop (start (outAdj G) u) := by
    rw [List.take_drop, Nat.add_sub_cancel' hle]
  rw [h1, targets_take_start_succ G hu]
  have hlen : ((targets G.n (outAdj G)).take (start (outAdj G) u)).length = start (outAdj G) u := by
    unfold targets
    rw [take_flatMap_range (outAdj G) (show u ≤ G.n by omega), length_flatMap_range]
  rw [List.drop_append, List.drop_eq_nil_of_le (le_of_eq hlen), List.nil_append,
    hlen, Nat.sub_self, List.drop_zero]

private theorem start_outWtsEnc_eq (G : Graph) (k : ℕ) :
    start (fun u => (outWts G u).map encInt) k = start (outAdj G) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [start_succ, start_succ, ih]
    simp [outWts, outAdj]

private theorem wTargets_eq_flatMap (G : Graph) :
    wTargets G = (List.range G.n).flatMap fun u => (outWts G u).map encInt := by
  unfold wTargets; exact List.map_flatMap

theorem wTargets_take_start_succ (G : Graph) {u : ℕ} (hu : u < G.n) :
    (wTargets G).take (start (outAdj G) (u + 1)) =
      (wTargets G).take (start (outAdj G) u) ++ (outWts G u).map encInt := by
  rw [wTargets_eq_flatMap, ← start_outWtsEnc_eq G (u + 1), ← start_outWtsEnc_eq G u,
    take_flatMap_range (fun v => (outWts G v).map encInt) (show u + 1 ≤ G.n by omega),
    take_flatMap_range (fun v => (outWts G v).map encInt) (show u ≤ G.n by omega),
    List.range_succ, List.flatMap_append, List.flatMap_singleton]

theorem wTargets_slice (G : Graph) {u : ℕ} (hu : u < G.n) :
    ((wTargets G).drop (start (outAdj G) u)).take
        (start (outAdj G) (u + 1) - start (outAdj G) u) = (outWts G u).map encInt := by
  have hle : start (outAdj G) u ≤ start (outAdj G) (u + 1) := start_mono (outAdj G) (by omega)
  have h1 : ((wTargets G).drop (start (outAdj G) u)).take
      (start (outAdj G) (u + 1) - start (outAdj G) u) =
      ((wTargets G).take (start (outAdj G) (u + 1))).drop (start (outAdj G) u) := by
    rw [List.take_drop, Nat.add_sub_cancel' hle]
  rw [h1, wTargets_take_start_succ G hu]
  have hlen : ((wTargets G).take (start (outAdj G) u)).length = start (outAdj G) u := by
    rw [wTargets_eq_flatMap, ← start_outWtsEnc_eq G u,
      take_flatMap_range (fun v => (outWts G v).map encInt) (show u ≤ G.n by omega),
      length_flatMap_range, start_outWtsEnc_eq]
  rw [List.drop_append, List.drop_eq_nil_of_le (le_of_eq hlen), List.nil_append,
    hlen, Nat.sub_self, List.drop_zero]

/-! ### CSR identities for `layerGraph` -/

private theorem flatMap_ite_eq {α : Type*} (k i : ℕ) (hi : i < k) (f : ℕ → List α) :
    ((List.range k).flatMap fun j => if j = i then f j else []) = f i := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · rw [ite_eq_right (by omega), List.append_nil, ih hlt]
    · have hnil : ((List.range i).flatMap fun j => if j = i then f j else []) = [] := by
        rw [List.flatMap_eq_nil_iff]
        intro j hj; rw [List.mem_range] at hj
        exact ite_eq_right (by omega)
      rw [hnil, List.nil_append]; simp

theorem outEdges_layerGraph (G1 G2 : Graph) (x : ℕ) {i u : ℕ} (hi : i < x) (hu : u < G1.n) :
    outEdges (layerGraph G1 G2 x) (i * G1.n + u) =
      ((outEdges G1 u).map fun vw => (i * G1.n + vw.1, vw.2)) ++
      (if i + 1 < x then (outEdges G2 u).map fun vw => ((i + 1) * G1.n + vw.1, vw.2) else []) := by
  set n := G1.n
  conv_lhs => unfold outEdges; simp only [layerGraph, List.filter_flatMap]
  have hinner : ∀ j ∈ List.range x, ∀ v ∈ List.range n,
      ((((outEdges G1 v).map fun vw => (j * n + v, j * n + vw.1, vw.2)) ++
        (if j + 1 < x then (outEdges G2 v).map fun vw => (j * n + v, (j + 1) * n + vw.1, vw.2)
         else [])).filter fun e => decide (e.1 = i * n + u)) =
      if j = i ∧ v = u then
        ((outEdges G1 v).map fun vw => (j * n + v, j * n + vw.1, vw.2)) ++
        (if j + 1 < x then (outEdges G2 v).map fun vw => (j * n + v, (j + 1) * n + vw.1, vw.2)
         else [])
      else [] := by
    intro j _ v hv
    rw [List.mem_range] at hv
    have heq_iff : j * n + v = i * n + u ↔ j = i ∧ v = u := by
      constructor
      · intro h
        have hji : j = i := by
          by_contra hne
          rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
          · have : (j + 1) * n ≤ i * n := Nat.mul_le_mul_right n (by omega)
            rw [Nat.add_mul, Nat.one_mul] at this; omega
          · have : (i + 1) * n ≤ j * n := Nat.mul_le_mul_right n (by omega)
            rw [Nat.add_mul, Nat.one_mul] at this; omega
        subst hji; exact ⟨rfl, by omega⟩
      · rintro ⟨rfl, rfl⟩; rfl
    by_cases hpair : j = i ∧ v = u
    · rw [ite_eq_left hpair, List.filter_eq_self]
      intro e he
      simp only [List.mem_append, List.mem_map] at he
      rcases he with ⟨vw, _, rfl⟩ | h2
      · simp [heq_iff.mpr hpair]
      · split_ifs at h2 with hjx
        · simp only [List.mem_map] at h2
          rcases h2 with ⟨vw, _, rfl⟩
          simp [heq_iff.mpr hpair]
        · simp at h2
    · rw [ite_eq_right hpair, List.filter_eq_nil_iff]
      intro e he
      simp only [List.mem_append, List.mem_map] at he
      rcases he with ⟨vw, _, rfl⟩ | h2
      · simp [mt heq_iff.mp hpair]
      · split_ifs at h2 with hjx
        · simp only [List.mem_map] at h2
          rcases h2 with ⟨vw, _, rfl⟩
          simp [mt heq_iff.mp hpair]
        · simp at h2
  have houter : ∀ j ∈ List.range x,
      ((List.range n).flatMap fun v =>
        ((((outEdges G1 v).map fun vw => (j * n + v, j * n + vw.1, vw.2)) ++
          (if j + 1 < x then (outEdges G2 v).map fun vw => (j * n + v, (j + 1) * n + vw.1, vw.2)
           else [])).filter fun e => decide (e.1 = i * n + u))) =
      if j = i then
        ((outEdges G1 u).map fun vw => (i * n + u, i * n + vw.1, vw.2)) ++
        (if i + 1 < x then (outEdges G2 u).map fun vw => (i * n + u, (i + 1) * n + vw.1, vw.2)
         else [])
      else [] := by
    intro j hj
    rw [List.flatMap_congr (hinner j hj)]
    by_cases hji : j = i
    · rw [ite_eq_left hji]; subst hji
      have hc : ∀ v ∈ List.range n,
          (if j = j ∧ v = u then
            ((outEdges G1 v).map fun vw => (j * n + v, j * n + vw.1, vw.2)) ++
            (if j + 1 < x then (outEdges G2 v).map fun vw => (j * n + v, (j + 1) * n + vw.1, vw.2)
             else [])
           else []) =
          if v = u then
            ((outEdges G1 v).map fun vw => (j * n + v, j * n + vw.1, vw.2)) ++
            (if j + 1 < x then (outEdges G2 v).map fun vw => (j * n + v, (j + 1) * n + vw.1, vw.2)
             else [])
          else [] := fun v _ => by simp
      rw [List.flatMap_congr hc]
      exact flatMap_ite_eq n u hu _
    · rw [ite_eq_right hji, List.flatMap_eq_nil_iff]
      intro v _; simp [hji]
  rw [List.flatMap_congr houter, flatMap_ite_eq x i hi _]
  rw [List.map_append, List.map_map]
  congr 1
  split_ifs with hix
  · rw [List.map_map]; rfl
  · rfl

theorem outAdj_layerGraph (G1 G2 : Graph) (x : ℕ) {i u : ℕ} (hi : i < x) (hu : u < G1.n) :
    outAdj (layerGraph G1 G2 x) (i * G1.n + u) =
      (outAdj G1 u).map (· + i * G1.n) ++
      (if i + 1 < x then (outAdj G2 u).map (· + (i + 1) * G1.n) else []) := by
  simp only [outAdj, outEdges_layerGraph G1 G2 x hi hu, List.map_append, List.map_map]
  congr 1
  · apply List.map_congr_left; intro vw _; simp [Nat.add_comm]
  · split_ifs
    · rw [List.map_map]; apply List.map_congr_left; intro vw _; simp [Nat.add_comm]
    · rfl

theorem outWts_layerGraph (G1 G2 : Graph) (x : ℕ) {i u : ℕ} (hi : i < x) (hu : u < G1.n) :
    outWts (layerGraph G1 G2 x) (i * G1.n + u) =
      outWts G1 u ++ (if i + 1 < x then outWts G2 u else []) := by
  simp only [outWts, outEdges_layerGraph G1 G2 x hi hu, List.map_append, List.map_map]
  congr 1
  split_ifs
  · rw [List.map_map]; rfl
  · rfl

/-- Total edge offset at the start of layer `i` (or total edges when `i = x`). -/
def layerOffset (m1 m2 x i : ℕ) : ℕ :=
  if i < x then i * (m1 + m2) else x * m1 + (x - 1) * m2

theorem layerOffset_zero (m1 m2 x : ℕ) : layerOffset m1 m2 x 0 = 0 := by
  unfold layerOffset
  by_cases h : 0 < x
  · rw [ite_eq_left h]; simp
  · rw [ite_eq_right h]
    have hx0 : x = 0 := by omega
    subst hx0; simp

theorem layerOffset_self (m1 m2 x : ℕ) : layerOffset m1 m2 x x = x * m1 + (x - 1) * m2 := by
  unfold layerOffset; simp

theorem layerOffset_succ (m1 m2 x : ℕ) {i : ℕ} (hi : i < x) :
    layerOffset m1 m2 x (i + 1) =
      layerOffset m1 m2 x i + m1 + if i + 1 < x then m2 else 0 := by
  unfold layerOffset
  rw [ite_eq_left hi]
  split_ifs with hix
  · ring
  · have hxe : x = i + 1 := by omega
    subst hxe
    simp only [Nat.add_sub_cancel, Nat.add_zero]
    ring

theorem start_layerGraph_vertex {G1 G2 : Graph} (h1 : EdgesValid G1) (h2 : EdgesValid G2)
    (hn : G2.n = G1.n) (x : ℕ) {i u : ℕ} (hi : i < x) (hu : u ≤ G1.n) :
    start (outAdj (layerGraph G1 G2 x)) (i * G1.n + u) =
      layerOffset G1.m G2.m x i + start (outAdj G1) u +
        (if i + 1 < x then start (outAdj G2) u else 0) := by
  induction i generalizing u with
  | zero =>
    rw [Nat.zero_mul, Nat.zero_add, layerOffset_zero, Nat.zero_add]
    induction u with
    | zero => simp [start_zero]
    | succ u ihu =>
      rw [start_succ, ihu (by omega), start_succ, start_succ]
      have hadj := outAdj_layerGraph G1 G2 x hi (show u < G1.n by omega)
      rw [Nat.zero_mul, Nat.zero_add] at hadj
      rw [hadj, List.length_append, List.length_map]
      by_cases hix : 0 + 1 < x
      · simp [hix]; omega
      · simp [hix]
  | succ i ihi =>
    induction u with
    | zero =>
      have hprev := ihi (by omega) (u := G1.n) le_rfl
      have heq : (i + 1) * G1.n + 0 = i * G1.n + G1.n := by ring
      rw [heq, hprev, start_outAdj_n h1, ← hn, start_outAdj_n h2,
        layerOffset_succ G1.m G2.m x (show i < x by omega)]
      simp [start_zero]
    | succ u ihu =>
      have hsucc : (i + 1) * G1.n + (u + 1) = ((i + 1) * G1.n + u) + 1 := by omega
      rw [hsucc, start_succ, ihu (by omega), start_succ, start_succ]
      have hadj := outAdj_layerGraph G1 G2 x hi (show u < G1.n by omega)
      rw [hadj, List.length_append, List.length_map]
      by_cases hix : i + 1 + 1 < x <;> simp [hix] <;> omega

theorem start_layerGraph_layer {G1 G2 : Graph} (h1 : EdgesValid G1) (h2 : EdgesValid G2)
    (hn : G2.n = G1.n) (x : ℕ) {i : ℕ} (hi : i ≤ x) :
    start (outAdj (layerGraph G1 G2 x)) (i * G1.n) = layerOffset G1.m G2.m x i := by
  rcases Nat.eq_or_lt_of_le hi with rfl | hlt
  · rcases Nat.eq_zero_or_pos i with rfl | hx
    · simp [start_zero, layerOffset_zero]
    · have hprev := start_layerGraph_vertex h1 h2 hn i (i := i - 1) (u := G1.n) (by omega) le_rfl
      have heq : (i - 1) * G1.n + G1.n = i * G1.n := by
        rw [← Nat.succ_mul]; congr 1; omega
      rw [heq] at hprev
      rw [hprev, start_outAdj_n h1, ← hn, start_outAdj_n h2,
        ← layerOffset_succ G1.m G2.m i (show i - 1 < i by omega)]
      congr 1; omega
  · have := start_layerGraph_vertex h1 h2 hn x hlt (u := 0) (Nat.zero_le _)
    simpa [start_zero] using this

theorem m_layerGraph {G1 G2 : Graph} (h1 : EdgesValid G1) (h2 : EdgesValid G2)
    (hn : G2.n = G1.n) (x : ℕ) :
    (layerGraph G1 G2 x).m = x * G1.m + (x - 1) * G2.m := by
  have hG' := edgesValid_layerGraph (x := x) h1 h2 hn
  rw [← start_outAdj_n hG']
  change start (outAdj (layerGraph G1 G2 x)) (x * G1.n) = _
  rw [start_layerGraph_layer h1 h2 hn x le_rfl, layerOffset_self]

/-! ### `copyShiftEdges`: copy a contiguous edge slice with vertex shift -/

/-- Copy `(b[k] + shift, wt[k])` for `k ∈ [lo, hi)` into `(bOut, wtOut)` starting at `cur`,
returning `cur + (hi - lo)`. -/
wram_def copyShiftEdges (b, wt, bOut, wtOut, lo, hi, cur, shift) {
  c := cur
  for k in lo .. hi {
    mem[bOut + c] := mem[b + k] + shift
    mem[wtOut + c] := mem[wt + k]
    c := c + 1
  }
  return c
}

def copyShiftEdgesSpec (w : ℕ) : Spec (List ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (bs, ws, bPref, wPref, M, lo, hi, shift) args =>
    ⨆ (b : ℕ) (wt : ℕ) (bOut : ℕ) (wtOut : ℕ),
      ⌜args = [b, wt, bOut, wtOut, lo, hi, bPref.length, shift] ∧
        ws.length = bs.length ∧ wPref.length = bPref.length ∧
        lo ≤ hi ∧ hi ≤ bs.length ∧ bPref.length + (hi - lo) ≤ M ∧ M < 2 ^ w ∧
        (∀ x ∈ bs, x + shift < 2 ^ w)⌝ *
        Assn.list b bs * Assn.list wt ws *
        Assn.list bOut (bPref ++ List.replicate (M - bPref.length) 0) *
        Assn.list wtOut (wPref ++ List.replicate (M - wPref.length) 0)
  post := fun (bs, ws, bPref, wPref, M, lo, hi, shift) args v =>
    ⨆ (b : ℕ) (wt : ℕ) (bOut : ℕ) (wtOut : ℕ),
      let bNew := bPref ++ ((bs.drop lo).take (hi - lo)).map (· + shift)
      let wNew := wPref ++ (ws.drop lo).take (hi - lo)
      ⌜args = [b, wt, bOut, wtOut, lo, hi, bPref.length, shift] ∧
        v = bPref.length + (hi - lo)⌝ *
        Assn.list b bs * Assn.list wt ws *
        Assn.list bOut (bNew ++ List.replicate (M - bNew.length) 0) *
        Assn.list wtOut (wNew ++ List.replicate (M - wNew.length) 0)

private theorem set_append_slice {xs pref : List ℕ} {M lo k : ℕ} {f : ℕ → ℕ}
    (hlo : lo ≤ k) (hk : k < xs.length) (hM : pref.length + (k + 1 - lo) ≤ M) :
    let cur := pref ++ ((xs.drop lo).take (k - lo)).map f
    (cur ++ List.replicate (M - cur.length) 0).set (pref.length + (k - lo)) (f (xs[k]'hk)) =
      (pref ++ ((xs.drop lo).take (k + 1 - lo)).map f) ++
        List.replicate (M - (pref ++ ((xs.drop lo).take (k + 1 - lo)).map f).length) 0 := by
  intro cur
  have hdrop_len : k - lo < (xs.drop lo).length := by simp; omega
  have hcur_len : cur.length = pref.length + (k - lo) := by
    simp only [cur, List.length_append, List.length_map, List.length_take, List.length_drop]
    omega
  have hnext : ((xs.drop lo).take (k + 1 - lo)).map f =
      ((xs.drop lo).take (k - lo)).map f ++ [f (xs[k]'hk)] := by
    have hk1 : k + 1 - lo = (k - lo) + 1 := by omega
    rw [hk1, List.take_add_one, List.getElem?_eq_getElem hdrop_len, Option.toList_some,
      List.map_append, List.map_singleton, List.getElem_drop]
    have hidx : lo + (k - lo) = k := by omega
    simp only [hidx]
  have hrem : M - cur.length = 1 + (M - (pref.length + (k + 1 - lo))) := by omega
  have hnext_len : (pref ++ ((xs.drop lo).take (k + 1 - lo)).map f).length =
      pref.length + (k + 1 - lo) := by
    rw [hnext, List.length_append, List.length_append, List.length_singleton, List.length_map,
      List.length_take, List.length_drop]; omega
  rw [hnext_len, hrem, List.replicate_add, ← hcur_len, List.set_append_right _ _ le_rfl,
    Nat.sub_self, List.replicate_one, List.singleton_append, List.set_cons_zero]
  simp only [cur, hnext, List.append_assoc, List.singleton_append]

theorem copyShiftEdges_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some copyShiftEdges) :
    Meets w p f ((copyShiftEdgesSpec w).withCost fun x _ =>
      45 * (x.2.2.2.2.2.2.1 - x.2.2.2.2.2.1) + 25) := by
  sep_enter ⟨bs, ws, bPref, wPref, M, lo, hi, shift⟩ with hwl hpl hlohi hhi_le hM hM_fit hshift
  sep_step
  have h0b : bPref ++ List.replicate (M - bPref.length) 0 =
      (bPref ++ ((bs.drop lo).take (lo - lo)).map (· + shift)) ++
        List.replicate (M - (bPref ++ ((bs.drop lo).take (lo - lo)).map (· + shift)).length) 0 := by
    simp
  have h0w : wPref ++ List.replicate (M - wPref.length) 0 =
      (wPref ++ (ws.drop lo).take (lo - lo)) ++
        List.replicate (M - (wPref ++ (ws.drop lo).take (lo - lo)).length) 0 := by
    simp
  sep_apply (congrArg (Assn.list bOut) h0b)
  sep_apply (congrArg (Assn.list wtOut) h0w)
  have h0c : bPref.length = bPref.length + (lo - lo) := by omega
  sep_for (fun k =>
      let bCur := bPref ++ ((bs.drop lo).take (k - lo)).map (· + shift)
      let wCur := wPref ++ (ws.drop lo).take (k - lo)
      ⟨[b, wt, bOut, wtOut, lo, hi, bPref.length, shift, bPref.length + (k - lo), k],
       lo ≤ k ∧ k ≤ hi,
       35 * (hi - k) + 5,
       [Assn.list b bs, Assn.list wt ws,
        Assn.list bOut (bCur ++ List.replicate (M - bCur.length) 0),
        Assn.list wtOut (wCur ++ List.replicate (M - wCur.length) 0)]⟩)
  · have hbk_fit : bs[k]'(by omega) + shift < 2 ^ w := hshift _ (List.getElem_mem (by omega))
    have hcur_blen : (bPref ++ ((bs.drop lo).take (k - lo)).map (· + shift)).length =
        bPref.length + (k - lo) := by simp; omega
    have hcur_wlen : (wPref ++ (ws.drop lo).take (k - lo)).length =
        bPref.length + (k - lo) := by simp [hpl]; omega
    have hblen : bPref.length + (k - lo) <
        ((bPref ++ ((bs.drop lo).take (k - lo)).map (· + shift)) ++
          List.replicate (M - (bPref ++ ((bs.drop lo).take (k - lo)).map (· + shift)).length) 0).length := by
      rw [List.length_append, List.length_replicate, hcur_blen]; omega
    have hwlen : bPref.length + (k - lo) <
        ((wPref ++ (ws.drop lo).take (k - lo)) ++
          List.replicate (M - (wPref ++ (ws.drop lo).take (k - lo)).length) 0).length := by
      rw [List.length_append, List.length_replicate, hcur_wlen]; omega
    sep_run
    · exact set_append_slice (f := (· + shift)) hlo (by omega) (by omega)
    · have h := set_append_slice (xs := ws) (pref := wPref) (M := M) (lo := lo) (k := k)
        (f := id) hlo (by omega) (by omega)
      simp only [List.map_id, id_eq, hpl] at h
      exact h
  · sep_run

/-! ### `layerOneLayer`, `layerCore`, and `graphLayer` -/

/-- Fill layer `i < x` of `layerGraph G1 G2 x` (vertices `i * n .. (i + 1) * n - 1`). -/
wram_def layerOneLayer (copyShiftP : ℕ)
    (o1, b1, wt1, o2, b2, wt2, oOut, bOut, wtOut, n, i, x, cur) {
  c := cur
  base := i * n
  for u in 0 .. n {
    mem[oOut + base + u] := c
    lo1 := mem[o1 + u]
    hi1 := mem[o1 + u + 1]
    c := copyShiftP(b1, wt1, bOut, wtOut, lo1, hi1, c, base)
    if i + 1 < x {
      lo2 := mem[o2 + u]
      hi2 := mem[o2 + u + 1]
      c := copyShiftP(b2, wt2, bOut, wtOut, lo2, hi2, c, base + n)
    }
  }
  return c
}

def layerOneLayerSpec (w : ℕ) : Spec (Graph × Graph × ℕ × ℕ) where
  pre := fun (G1, G2, x, i) args =>
    ⨆ (o1 : ℕ) (b1 : ℕ) (wt1 : ℕ) (o2 : ℕ) (b2 : ℕ) (wt2 : ℕ)
      (oOut : ℕ) (bOut : ℕ) (wtOut : ℕ),
      let G' := layerGraph G1 G2 x
      let base := i * G1.n
      ⌜args = [o1, b1, wt1, o2, b2, wt2, oOut, bOut, wtOut, G1.n, i, x,
          start (outAdj G') base] ∧
        EdgesValid G1 ∧ EdgesValid G2 ∧ G2.n = G1.n ∧ i < x ∧
        x * G1.n < 2 ^ w ∧ G'.m < 2 ^ w⌝ *
        wadj o1 b1 wt1 G1 * wadj o2 b2 wt2 G2 *
        Assn.list oOut ((offsets G'.n (outAdj G')).take base ++
          List.replicate (G'.n + 1 - base) 0) *
        Assn.list bOut ((targets G'.n (outAdj G')).take (start (outAdj G') base) ++
          List.replicate (G'.m - start (outAdj G') base) 0) *
        Assn.list wtOut ((wTargets G').take (start (outAdj G') base) ++
          List.replicate (G'.m - start (outAdj G') base) 0)
  post := fun (G1, G2, x, i) args v =>
    ⨆ (o1 : ℕ) (b1 : ℕ) (wt1 : ℕ) (o2 : ℕ) (b2 : ℕ) (wt2 : ℕ)
      (oOut : ℕ) (bOut : ℕ) (wtOut : ℕ),
      let G' := layerGraph G1 G2 x
      let base := i * G1.n
      let base' := (i + 1) * G1.n
      ⌜args = [o1, b1, wt1, o2, b2, wt2, oOut, bOut, wtOut, G1.n, i, x,
          start (outAdj G') base] ∧
        v = start (outAdj G') base'⌝ *
        wadj o1 b1 wt1 G1 * wadj o2 b2 wt2 G2 *
        Assn.list oOut ((offsets G'.n (outAdj G')).take base' ++
          List.replicate (G'.n + 1 - base') 0) *
        Assn.list bOut ((targets G'.n (outAdj G')).take (start (outAdj G') base') ++
          List.replicate (G'.m - start (outAdj G') base') 0) *
        Assn.list wtOut ((wTargets G').take (start (outAdj G') base') ++
          List.replicate (G'.m - start (outAdj G') base') 0)

theorem layerOneLayer_meets {w : ℕ} {p : Program} {f copyShiftP : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some (layerOneLayer copyShiftP))
    (hcs : Meets w p copyShiftP ((copyShiftEdgesSpec w).withCost fun x _ =>
      45 * (x.2.2.2.2.2.2.1 - x.2.2.2.2.2.1) + 25)) :
    Meets w p f ((layerOneLayerSpec w).withCost fun x _ =>
      50 * (x.1.m + x.2.1.m) + 125 * x.1.n + 40) := by
  sep_enter ⟨G1, G2, x, i⟩ with h1 h2 hn hi hxn_fit hm_fit
  set n := G1.n
  set G' := layerGraph G1 G2 x with hG'_def
  have hG' : EdgesValid G' := edgesValid_layerGraph h1 h2 hn
  have hGn : G'.n = x * n := rfl
  have hwadj1 : wadj o1 b1 wt1 G1 =
      Assn.list o1 (offsets n (outAdj G1)) * Assn.list b1 (targets n (outAdj G1)) *
        Assn.list wt1 (wTargets G1) := rfl
  have hwadj2 : wadj o2 b2 wt2 G2 =
      Assn.list o2 (offsets n (outAdj G2)) * Assn.list b2 (targets n (outAdj G2)) *
        Assn.list wt2 (wTargets G2) := by rw [wadj_eq, hn]
  sep_apply hwadj1
  sep_apply hwadj2
  have ho1len : (offsets n (outAdj G1)).length = n + 1 := length_offsets _ _
  have ho2len : (offsets n (outAdj G2)).length = n + 1 := length_offsets _ _
  have ht1len : (targets n (outAdj G1)).length = G1.m := length_targets_outAdj h1
  have hw1len : (wTargets G1).length = G1.m := length_wTargets_eq h1
  have ht2len : (targets n (outAdj G2)).length = G2.m := by
    rw [← hn]; exact length_targets_outAdj h2
  have hw2len : (wTargets G2).length = G2.m := length_wTargets_eq h2
  have htlen' : (targets G'.n (outAdj G')).length = G'.m := length_targets_outAdj hG'
  have hwlen' : (wTargets G').length = G'.m := length_wTargets_eq hG'
  have hbase_le : (i + 1) * n ≤ x * n := Nat.mul_le_mul_right n hi
  have hbase_fit : i * n < 2 ^ w := by
    have : i * n ≤ (i + 1) * n := Nat.mul_le_mul_right n (by omega)
    omega
  have hshift1 : ∀ v ∈ targets n (outAdj G1), v + i * n < 2 ^ w := by
    intro v hv
    have hv_lt : v < n := by
      simp only [targets, List.mem_flatMap, List.mem_range, outAdj, List.mem_map] at hv
      rcases hv with ⟨_, _, vw, hmem, rfl⟩
      exact (h1 _ (mem_outEdges_iff.mp hmem)).2
    have : (i + 1) * n = i * n + n := by ring
    omega
  sep_step
  sep_step
  sep_for (fun u (t : ℕ × ℕ × ℕ × ℕ) =>
      let vtx := i * n + u
      ⟨[o1, b1, wt1, o2, b2, wt2, oOut, bOut, wtOut, n, i, x,
        start (outAdj G') (i * n), start (outAdj G') vtx, i * n, u,
        t.1, t.2.1, t.2.2.1, t.2.2.2],
       u ≤ n,
       50 * ((G1.m - start (outAdj G1) u) + (G2.m - start (outAdj G2) u)) + 115 * (n - u) + 10,
       [Assn.list o1 (offsets n (outAdj G1)),
        Assn.list b1 (targets n (outAdj G1)),
        Assn.list wt1 (wTargets G1),
        Assn.list o2 (offsets n (outAdj G2)),
        Assn.list b2 (targets n (outAdj G2)),
        Assn.list wt2 (wTargets G2),
        Assn.list oOut ((offsets G'.n (outAdj G')).take vtx ++ List.replicate (G'.n + 1 - vtx) 0),
        Assn.list bOut ((targets G'.n (outAdj G')).take (start (outAdj G') vtx) ++
          List.replicate (G'.m - start (outAdj G') vtx) 0),
        Assn.list wtOut ((wTargets G').take (start (outAdj G') vtx) ++
          List.replicate (G'.m - start (outAdj G') vtx) 0)]⟩)
    with ⟨lo1, hi1, lo2, hi2⟩
  · have hvtx_lt : i * n + u < G'.n := by
      rw [hGn]
      have : (i + 1) * n = i * n + n := by ring
      omega
    have hlo1_get : (offsets n (outAdj G1))[u]'(by rw [ho1len]; omega) = start (outAdj G1) u := by
      simp [offsets]
    have hhi1_get : (offsets n (outAdj G1))[u + 1]'(by rw [ho1len]; omega) = start (outAdj G1) (u + 1) := by
      simp [offsets]
    have hs1_le : start (outAdj G1) u ≤ start (outAdj G1) (u + 1) := start_mono (outAdj G1) (by omega)
    have hs1_m : start (outAdj G1) (u + 1) ≤ G1.m := by
      have := start_mono (outAdj G1) (show u + 1 ≤ n by omega); rwa [start_outAdj_n h1] at this
    have hs1_deg : start (outAdj G1) (u + 1) - start (outAdj G1) u = G1.outDeg u := by
      rw [start_succ, length_outAdj]; omega
    have hs2_le : start (outAdj G2) u ≤ start (outAdj G2) (u + 1) := start_mono (outAdj G2) (by omega)
    have hs2_m : start (outAdj G2) (u + 1) ≤ G2.m := by
      have := start_mono (outAdj G2) (show u + 1 ≤ G2.n by omega); rwa [start_outAdj_n h2] at this
    have hs2_deg : start (outAdj G2) (u + 1) - start (outAdj G2) u = G2.outDeg u := by
      rw [start_succ, length_outAdj]; omega
    have ho_len : i * n + u < ((offsets G'.n (outAdj G')).take (i * n + u) ++
        List.replicate (G'.n + 1 - (i * n + u)) 0).length := by
      simp [length_offsets]; omega
    sep_step
    have hset_o := set_offsets_step (G' := G') (u := i * n + u) (by omega)
    sep_apply (congrArg (Assn.list oOut) hset_o)
    sep_step
    have hlo1_eq : lo1_1 = start (outAdj G1) u := by rw [hlo1_1]; exact hlo1_get
    subst hlo1_eq
    sep_step
    have hhi1_eq : hi1_1 = start (outAdj G1) (u + 1) := by rw [hhi1_1]; exact hhi1_get
    subst hhi1_eq
    have hcur_le : start (outAdj G') (i * n + u) ≤ G'.m := by
      have := start_mono (outAdj G') (show i * n + u ≤ G'.n by omega); rwa [start_outAdj_n hG'] at this
    have hcur1_le : start (outAdj G') (i * n + u) + G1.outDeg u ≤ G'.m := by
      have h1' : start (outAdj G') (i * n + u + 1) ≤ G'.m := by
        have := start_mono (outAdj G') (show i * n + u + 1 ≤ G'.n by omega); rwa [start_outAdj_n hG'] at this
      rw [start_succ, outAdj_layerGraph G1 G2 x hi hhi, List.length_append, List.length_map,
        length_outAdj] at h1'
      omega
    have hpref_blen : ((targets G'.n (outAdj G')).take (start (outAdj G') (i * n + u))).length =
        start (outAdj G') (i * n + u) := by rw [List.length_take, htlen']; exact Nat.min_eq_left hcur_le
    have hpref_wlen : ((wTargets G').take (start (outAdj G') (i * n + u))).length =
        start (outAdj G') (i * n + u) := by rw [List.length_take, hwlen']; exact Nat.min_eq_left hcur_le
    sep_apply (congrArg (fun l => Assn.list bOut ((targets G'.n (outAdj G')).take (start (outAdj G') (i * n + u)) ++
      List.replicate (G'.m - l) 0)) hpref_blen.symm)
    sep_apply (congrArg (fun l => Assn.list wtOut ((wTargets G').take (start (outAdj G') (i * n + u)) ++
      List.replicate (G'.m - l) 0)) hpref_wlen.symm)
    sep_step from (targets n (outAdj G1), wTargets G1,
      (targets G'.n (outAdj G')).take (start (outAdj G') (i * n + u)),
      (wTargets G').take (start (outAdj G') (i * n + u)),
      G'.m, start (outAdj G1) u, start (outAdj G1) (u + 1), i * n)
    have hslice1_b : ((targets n (outAdj G1)).drop (start (outAdj G1) u)).take
        (start (outAdj G1) (u + 1) - start (outAdj G1) u) = outAdj G1 u := targets_slice G1 hhi
    have hslice1_w : ((wTargets G1).drop (start (outAdj G1) u)).take
        (start (outAdj G1) (u + 1) - start (outAdj G1) u) = (outWts G1 u).map encInt := wTargets_slice G1 hhi
    by_cases hix : i + 1 < x
    · have hlo2_get : (offsets n (outAdj G2))[u]'(by rw [ho2len]; omega) = start (outAdj G2) u := by
        simp [offsets]
      have hhi2_get : (offsets n (outAdj G2))[u + 1]'(by rw [ho2len]; omega) = start (outAdj G2) (u + 1) := by
        simp [offsets]
      have hshift2 : ∀ v ∈ targets n (outAdj G2), v + (i * n + n) < 2 ^ w := by
        intro v hv
        have hv_lt : v < n := by
          simp only [targets, List.mem_flatMap, List.mem_range, outAdj, List.mem_map] at hv
          rcases hv with ⟨_, _, vw, hmem, rfl⟩
          exact hn ▸ (h2 _ (mem_outEdges_iff.mp hmem)).2
        have h1' : (i + 2) * n ≤ x * n := Nat.mul_le_mul_right n (by omega)
        have h2' : (i + 2) * n = i * n + n + n := by ring
        omega
      have hnext_start : start (outAdj G') (i * n + u + 1) =
          start (outAdj G') (i * n + u) + G1.outDeg u + G2.outDeg u := by
        rw [start_succ, outAdj_layerGraph G1 G2 x hi hhi, ite_eq_left hix,
          List.length_append, List.length_map, List.length_map, length_outAdj, length_outAdj]
        omega
      have hnext_le : start (outAdj G') (i * n + u + 1) ≤ G'.m := by
        have := start_mono (outAdj G') (show i * n + u + 1 ≤ G'.n by omega); rwa [start_outAdj_n hG'] at this
      have hstep_b : ((targets G'.n (outAdj G')).take (start (outAdj G') (i * n + u)) ++
            (((targets n (outAdj G1)).drop (start (outAdj G1) u)).take
              (start (outAdj G1) (u + 1) - start (outAdj G1) u)).map (· + i * n)) ++
            (((targets n (outAdj G2)).drop (start (outAdj G2) u)).take
              (start (outAdj G2) (u + 1) - start (outAdj G2) u)).map (· + (i * n + n)) =
          (targets G'.n (outAdj G')).take (start (outAdj G') (i * n + u + 1)) := by
        rw [targets_take_start_succ G' hvtx_lt, outAdj_layerGraph G1 G2 x hi hhi, ite_eq_left hix,
          hslice1_b, List.append_assoc]
        have hslice2_b : ((targets n (outAdj G2)).drop (start (outAdj G2) u)).take
            (start (outAdj G2) (u + 1) - start (outAdj G2) u) = outAdj G2 u := by
          rw [← hn]; exact targets_slice G2 (by omega)
        rw [hslice2_b]
        have hmul : i * n + n = (i + 1) * n := by ring
        rw [hmul]
      have hstep_w : ((wTargets G').take (start (outAdj G') (i * n + u)) ++
            ((wTargets G1).drop (start (outAdj G1) u)).take
              (start (outAdj G1) (u + 1) - start (outAdj G1) u)) ++
            ((wTargets G2).drop (start (outAdj G2) u)).take
              (start (outAdj G2) (u + 1) - start (outAdj G2) u) =
          (wTargets G').take (start (outAdj G') (i * n + u + 1)) := by
        rw [wTargets_take_start_succ G' hvtx_lt, outWts_layerGraph G1 G2 x hi hhi, ite_eq_left hix,
          List.map_append, hslice1_w, List.append_assoc]
        have hslice2_w : ((wTargets G2).drop (start (outAdj G2) u)).take
            (start (outAdj G2) (u + 1) - start (outAdj G2) u) = (outWts G2 u).map encInt :=
          wTargets_slice G2 (by omega)
        rw [hslice2_w]
      have hmid_blen : ((targets G'.n (outAdj G')).take (start (outAdj G') (i * n + u)) ++
            (((targets n (outAdj G1)).drop (start (outAdj G1) u)).take
              (start (outAdj G1) (u + 1) - start (outAdj G1) u)).map (· + i * n)).length =
          start (outAdj G') (i * n + u) + (start (outAdj G1) (u + 1) - start (outAdj G1) u) := by
        rw [List.length_append, hpref_blen, List.length_map, hslice1_b, length_outAdj, hs1_deg]
      have hmid_wlen : ((wTargets G').take (start (outAdj G') (i * n + u)) ++
            ((wTargets G1).drop (start (outAdj G1) u)).take
              (start (outAdj G1) (u + 1) - start (outAdj G1) u)).length =
          start (outAdj G') (i * n + u) + (start (outAdj G1) (u + 1) - start (outAdj G1) u) := by
        rw [List.length_append, hpref_wlen, hslice1_w, List.length_map, outWts, List.length_map,
          length_outEdges, hs1_deg]
      have hbn_fit : i * n + n < 2 ^ w := by
        have : i * n + n = (i + 1) * n := by ring
        omega
      sep_step
      sep_step
      have hlo2_eq : lo2_1 = start (outAdj G2) u := by rw [hlo2_1]; exact hlo2_get
      subst hlo2_eq
      sep_step
      have hhi2_eq : hi2_1 = start (outAdj G2) (u + 1) := by rw [hhi2_1]; exact hhi2_get
      subst hhi2_eq
      have hfin_bl : ((targets G'.n (outAdj G')).take (start (outAdj G') (i * n + u + 1))).length =
          start (outAdj G') (i * n + u + 1) := by rw [List.length_take, htlen']; exact Nat.min_eq_left hnext_le
      have hfin_wl : ((wTargets G').take (start (outAdj G') (i * n + u + 1))).length =
          start (outAdj G') (i * n + u + 1) := by rw [List.length_take, hwlen']; exact Nat.min_eq_left hnext_le
      sep_step from (targets n (outAdj G2), wTargets G2,
        (targets G'.n (outAdj G')).take (start (outAdj G') (i * n + u)) ++
          (((targets n (outAdj G1)).drop (start (outAdj G1) u)).take
            (start (outAdj G1) (u + 1) - start (outAdj G1) u)).map (· + i * n),
        (wTargets G').take (start (outAdj G') (i * n + u)) ++
          ((wTargets G1).drop (start (outAdj G1) u)).take
            (start (outAdj G1) (u + 1) - start (outAdj G1) u),
        G'.m, start (outAdj G2) u, start (outAdj G2) (u + 1), i * n + n)
      · rw [hstep_b, hfin_bl, Nat.add_assoc]
      · rw [hstep_w, hfin_wl, Nat.add_assoc]
      · rw [← Nat.add_assoc, hnext_start, h_1, hmid_blen]; omega
    · have hnext_start : start (outAdj G') (i * n + u + 1) =
          start (outAdj G') (i * n + u) + G1.outDeg u := by
        rw [start_succ, outAdj_layerGraph G1 G2 x hi hhi, ite_eq_right hix,
          List.append_nil, List.length_map, length_outAdj]
      have hnext_le : start (outAdj G') (i * n + u + 1) ≤ G'.m := by
        have := start_mono (outAdj G') (show i * n + u + 1 ≤ G'.n by omega); rwa [start_outAdj_n hG'] at this
      have hstep_b : (targets G'.n (outAdj G')).take (start (outAdj G') (i * n + u)) ++
            (((targets n (outAdj G1)).drop (start (outAdj G1) u)).take
              (start (outAdj G1) (u + 1) - start (outAdj G1) u)).map (· + i * n) =
          (targets G'.n (outAdj G')).take (start (outAdj G') (i * n + u + 1)) := by
        rw [targets_take_start_succ G' hvtx_lt, outAdj_layerGraph G1 G2 x hi hhi, ite_eq_right hix,
          List.append_nil, hslice1_b]
      have hstep_w : (wTargets G').take (start (outAdj G') (i * n + u)) ++
            ((wTargets G1).drop (start (outAdj G1) u)).take
              (start (outAdj G1) (u + 1) - start (outAdj G1) u) =
          (wTargets G').take (start (outAdj G') (i * n + u + 1)) := by
        rw [wTargets_take_start_succ G' hvtx_lt, outWts_layerGraph G1 G2 x hi hhi, ite_eq_right hix,
          List.append_nil, hslice1_w]
      sep_apply (congrArg (fun xs => Assn.list bOut (xs ++ List.replicate (G'.m - xs.length) 0)) hstep_b)
      sep_apply (congrArg (fun xs => Assn.list wtOut (xs ++ List.replicate (G'.m - xs.length) 0)) hstep_w)
      have hfin_bl : ((targets G'.n (outAdj G')).take (start (outAdj G') (i * n + u + 1))).length =
          start (outAdj G') (i * n + u + 1) := by rw [List.length_take, htlen']; exact Nat.min_eq_left hnext_le
      have hfin_wl : ((wTargets G').take (start (outAdj G') (i * n + u + 1))).length =
          start (outAdj G') (i * n + u + 1) := by rw [List.length_take, hwlen']; exact Nat.min_eq_left hnext_le
      sep_apply (congrArg (fun l => Assn.list bOut ((targets G'.n (outAdj G')).take (start (outAdj G') (i * n + u + 1)) ++
        List.replicate (G'.m - l) 0)) hfin_bl)
      sep_apply (congrArg (fun l => Assn.list wtOut ((wTargets G').take (start (outAdj G') (i * n + u + 1)) ++
        List.replicate (G'.m - l) 0)) hfin_wl)
      sep_run
      rw [← Nat.add_assoc, hnext_start]
      simp only [hpref_blen, hpref_wlen, hs1_deg] at *
      omega
  · have hmul : i * n + n = (i + 1) * n := by ring
    sep_apply (congrArg (fun p => Assn.list oOut ((offsets G'.n (outAdj G')).take p ++
      List.replicate (G'.n + 1 - p) 0)) hmul)
    sep_apply (congrArg (fun p => Assn.list bOut ((targets G'.n (outAdj G')).take (start (outAdj G') p) ++
      List.replicate (G'.m - start (outAdj G') p) 0)) hmul)
    sep_apply (congrArg (fun p => Assn.list wtOut ((wTargets G').take (start (outAdj G') p) ++
      List.replicate (G'.m - start (outAdj G') p) 0)) hmul)
    sep_run
    · rw [hwadj1, hwadj2]; sep_entail
      rw [start_outAdj_n h1, ← hn, start_outAdj_n h2]; omega
    · rw [hmul]

/-- Core CSR builder for `layerGraph G1 G2 x`. -/
wram_def layerCore (oneLayerP : ℕ) (o1, b1, wt1, o2, b2, wt2, oOut, bOut, wtOut, n, x) {
  cur := 0
  for i in 0 .. x {
    cur := oneLayerP(o1, b1, wt1, o2, b2, wt2, oOut, bOut, wtOut, n, i, x, cur)
  }
  mem[oOut + x * n] := cur
  return cur
}

def layerCoreSpec (w : ℕ) : Spec (Graph × Graph × ℕ) where
  pre := fun (G1, G2, x) args =>
    ⨆ (o1 : ℕ) (b1 : ℕ) (wt1 : ℕ) (o2 : ℕ) (b2 : ℕ) (wt2 : ℕ)
      (oOut : ℕ) (bOut : ℕ) (wtOut : ℕ),
      let G' := layerGraph G1 G2 x
      ⌜args = [o1, b1, wt1, o2, b2, wt2, oOut, bOut, wtOut, G1.n, x] ∧
        EdgesValid G1 ∧ EdgesValid G2 ∧ G2.n = G1.n ∧
        x * G1.n < 2 ^ w ∧ G'.m < 2 ^ w⌝ *
        wadj o1 b1 wt1 G1 * wadj o2 b2 wt2 G2 *
        Assn.list oOut (List.replicate (G'.n + 1) 0) *
        Assn.list bOut (List.replicate G'.m 0) *
        Assn.list wtOut (List.replicate G'.m 0)
  post := fun (G1, G2, x) args v =>
    ⨆ (o1 : ℕ) (b1 : ℕ) (wt1 : ℕ) (o2 : ℕ) (b2 : ℕ) (wt2 : ℕ)
      (oOut : ℕ) (bOut : ℕ) (wtOut : ℕ),
      let G' := layerGraph G1 G2 x
      ⌜args = [o1, b1, wt1, o2, b2, wt2, oOut, bOut, wtOut, G1.n, x] ∧ v = G'.m⌝ *
        wadj o1 b1 wt1 G1 * wadj o2 b2 wt2 G2 *
        wadj oOut bOut wtOut G'

theorem layerCore_meets {w : ℕ} {p : Program} {f oneLayerP : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some (layerCore oneLayerP))
    (hl : Meets w p oneLayerP ((layerOneLayerSpec w).withCost fun x _ =>
      50 * (x.1.m + x.2.1.m) + 125 * x.1.n + 40)) :
    Meets w p f ((layerCoreSpec w).withCost fun x _ =>
      x.2.2 * (50 * (x.1.m + x.2.1.m) + 125 * x.1.n + 80) + 45) := by
  sep_enter ⟨G1, G2, x⟩ with h1 h2 hn hxn_fit hm_fit
  set n := G1.n
  set G' := layerGraph G1 G2 x with hG'_def
  have hG' : EdgesValid G' := edgesValid_layerGraph h1 h2 hn
  have hGn : G'.n = x * n := rfl
  have htlen' : (targets G'.n (outAdj G')).length = G'.m := length_targets_outAdj hG'
  have hwlen' : (wTargets G').length = G'.m := length_wTargets_eq hG'
  have h0o : List.replicate (G'.n + 1) 0 =
      (offsets G'.n (outAdj G')).take (0 * n) ++ List.replicate (G'.n + 1 - 0 * n) 0 := by simp
  have h0b : List.replicate G'.m 0 =
      (targets G'.n (outAdj G')).take (start (outAdj G') (0 * n)) ++
        List.replicate (G'.m - start (outAdj G') (0 * n)) 0 := by simp [start_zero]
  have h0w : List.replicate G'.m 0 =
      (wTargets G').take (start (outAdj G') (0 * n)) ++
        List.replicate (G'.m - start (outAdj G') (0 * n)) 0 := by simp [start_zero]
  sep_apply (congrArg (Assn.list oOut) h0o)
  sep_apply (congrArg (Assn.list bOut) h0b)
  sep_apply (congrArg (Assn.list wtOut) h0w)
  sep_step
  have h0s : start (outAdj G') (0 * n) = 0 := by simp [start_zero]
  set stepCost := 50 * (G1.m + G2.m) + 125 * n + 65
  sep_for fun i =>
      ⟨[o1, b1, wt1, o2, b2, wt2, oOut, bOut, wtOut, n, x, start (outAdj G') (i * n), i],
       i ≤ x,
       (x - i) * stepCost + 15,
       [wadj o1 b1 wt1 G1, wadj o2 b2 wt2 G2,
        Assn.list oOut ((offsets G'.n (outAdj G')).take (i * n) ++
          List.replicate (G'.n + 1 - i * n) 0),
        Assn.list bOut ((targets G'.n (outAdj G')).take (start (outAdj G') (i * n)) ++
          List.replicate (G'.m - start (outAdj G') (i * n)) 0),
        Assn.list wtOut ((wTargets G').take (start (outAdj G') (i * n)) ++
          List.replicate (G'.m - start (outAdj G') (i * n)) 0)]⟩
  · have hstep_eq : (x - i) * stepCost = (x - (i + 1)) * stepCost + stepCost := by
      have : x - i = (x - (i + 1)) + 1 := by omega
      rw [this, Nat.add_mul, Nat.one_mul]
    sep_step from (G1, G2, x, i)
  · have ho_len : G'.n < ((offsets G'.n (outAdj G')).take (x * n) ++
        List.replicate (G'.n + 1 - x * n) 0).length := by
      simp [length_offsets, hGn]
    sep_step
    have hset_o := set_offsets_step (G' := G') (u := G'.n) le_rfl
    have hfin_o : (offsets G'.n (outAdj G')).take (G'.n + 1) ++
        List.replicate (G'.n + 1 - (G'.n + 1)) 0 = offsets G'.n (outAdj G') := by
      have hlen_o : (offsets G'.n (outAdj G')).length = G'.n + 1 := length_offsets _ _
      rw [List.take_of_length_le (le_of_eq hlen_o), Nat.sub_self, List.replicate_zero,
        List.append_nil]
    sep_apply (congrArg (Assn.list oOut) (hset_o.trans hfin_o))
    have hstart' : start (outAdj G') (x * n) = G'.m := start_outAdj_n hG'
    have hfin_b : (targets G'.n (outAdj G')).take (start (outAdj G') (x * n)) ++
          List.replicate (G'.m - start (outAdj G') (x * n)) 0 = targets G'.n (outAdj G') := by
      rw [hstart', List.take_of_length_le (by rw [htlen']), Nat.sub_self, List.replicate_zero,
        List.append_nil]
    have hfin_w : (wTargets G').take (start (outAdj G') (x * n)) ++
          List.replicate (G'.m - start (outAdj G') (x * n)) 0 = wTargets G' := by
      rw [hstart', List.take_of_length_le (by rw [hwlen']), Nat.sub_self, List.replicate_zero,
        List.append_nil]
    sep_apply (congrArg (Assn.list bOut) hfin_b)
    sep_apply (congrArg (Assn.list wtOut) hfin_w)
    sep_run
    rw [wadj_eq]; sep_entail
  · simp only [Nat.sub_zero, Nat.cast_zero, sub_zero]
    have hstep_le : stepCost + 9 ≤ 50 * (G1.m + G2.m) + 125 * n + 80 := by omega
    have hmul_le : x * (stepCost + 9) ≤ x * (50 * (G1.m + G2.m) + 125 * n + 80) :=
      Nat.mul_le_mul_left x hstep_le
    rw [Nat.mul_add] at hmul_le
    have hnat : x * 9 + 8 + (x * stepCost + 15) + 3 ≤
        x * (50 * (G1.m + G2.m) + 125 * n + 80) + 45 := by omega
    have hz : ((x * 9 + 8 + (x * stepCost + 15) + 3 : ℕ) : ℤ) ≤
        ((x * (50 * (G1.m + G2.m) + 125 * n + 80) + 45 : ℕ) : ℤ) := Int.ofNat_le.mpr hnat
    push_cast at hz ⊢; omega

/-- Space consumed by `graphLayer` for `x` layers of `(n, m1, m2)`. -/
def layerSpace (n m1 m2 x : ℕ) : ℕ :=
  x * n + 1 + 2 * (x * m1 + (x - 1) * m2)

/-- Tank-allocating builder for `layerGraph G1 G2 x` in `layerSpace n m1 m2 x` tank cells at `h`:
* `oOut = h` (`x * n + 1` cells),
* `bOut = h + x * n + 1` (`mTot` cells),
* `wtOut = h + x * n + 1 + mTot` (`mTot` cells),
where `mTot = x * m1 + (x - 1) * m2 = (layerGraph G1 G2 x).m`, returning `mTot`. -/
wram_def graphLayer (coreP : ℕ) (o1, b1, wt1, o2, b2, wt2, n, m1, m2, x, h) {
  mTot := x * m1 + (x - 1) * m2
  mOut := coreP(o1, b1, wt1, o2, b2, wt2, h, h + x * n + 1, h + x * n + 1 + mTot, n, x)
  return mOut
}

def graphLayerSpec (w : ℕ) : Spec (Graph × Graph × ℕ × ℕ) where
  pre := fun (G1, G2, x, r) args =>
    ⨆ (o1 : ℕ) (b1 : ℕ) (wt1 : ℕ) (o2 : ℕ) (b2 : ℕ) (wt2 : ℕ) (h : ℕ),
      ⌜args = [o1, b1, wt1, o2, b2, wt2, G1.n, G1.m, G2.m, x, h] ∧
        EdgesValid G1 ∧ EdgesValid G2 ∧ G2.n = G1.n ∧
        h + layerSpace G1.n G1.m G2.m x < 2 ^ w⌝ *
        wadj o1 b1 wt1 G1 * wadj o2 b2 wt2 G2 *
        Assn.tank h (layerSpace G1.n G1.m G2.m x + r)
  post := fun (G1, G2, x, r) args v =>
    ⨆ (o1 : ℕ) (b1 : ℕ) (wt1 : ℕ) (o2 : ℕ) (b2 : ℕ) (wt2 : ℕ) (h : ℕ),
      let G' := layerGraph G1 G2 x
      ⌜args = [o1, b1, wt1, o2, b2, wt2, G1.n, G1.m, G2.m, x, h] ∧ v = G'.m⌝ *
        wadj o1 b1 wt1 G1 * wadj o2 b2 wt2 G2 *
        wadj h (h + x * G1.n + 1) (h + x * G1.n + 1 + G'.m) G' *
        Assn.tank (h + layerSpace G1.n G1.m G2.m x) r

theorem graphLayer_meets {w : ℕ} {p : Program} {f coreP : ℕ}
    (hp : p.procs[f]? = some (graphLayer coreP))
    (hcore : Meets w p coreP ((layerCoreSpec w).withCost fun x _ =>
      x.2.2 * (50 * (x.1.m + x.2.1.m) + 125 * x.1.n + 80) + 45)) :
    Meets w p f ((graphLayerSpec w).withCost fun x _ =>
      x.2.2.1 * (50 * (x.1.m + x.2.1.m) + 125 * x.1.n + 80) + 95) := by
  sep_enter ⟨G1, G2, x, r⟩ with h1 h2 hn hfit
  set G' := layerGraph G1 G2 x
  have hm_eq : G'.m = x * G1.m + (x - 1) * G2.m := m_layerGraph h1 h2 hn x
  have hsp : layerSpace G1.n G1.m G2.m x + r = (G'.n + 1 + (G'.m + G'.m)) + r := by
    unfold layerSpace; change _ = (x * G1.n + 1 + (G'.m + G'.m)) + r; omega
  sep_apply (congrArg (Assn.tank h) hsp)
  sep_apply Assn.tank_take h (G'.n + 1 + (G'.m + G'.m)) r
  sep_apply list_replicate_split h (G'.n + 1) (G'.m + G'.m)
  sep_apply list_replicate_split (h + (G'.n + 1)) G'.m G'.m
  have ha1 : h + (G'.n + 1) = h + x * G1.n + 1 := by change h + (x * G1.n + 1) = _; omega
  sep_apply (congrArg (fun a => Assn.list a (List.replicate G'.m 0)) ha1)
  sep_apply (congrArg (fun a => Assn.list (a + G'.m) (List.replicate G'.m 0)) ha1)
  have hxn_fit : x * G1.n < 2 ^ w := by unfold layerSpace at hfit; omega
  have hm_fit : G'.m < 2 ^ w := by unfold layerSpace at hfit; omega
  have hxm1_fit : x * G1.m < 2 ^ w := by unfold layerSpace at hfit; omega
  have hxm2_fit : (x - 1) * G2.m < 2 ^ w := by unfold layerSpace at hfit; omega
  sep_step
  have hmTot_eq : mTot = G'.m := by rw [hmTot, hm_eq]
  subst hmTot_eq
  sep_step from (G1, G2, x)
  sep_run

/-! ### Module -/

/-- The layered-graph builder module (`graphLayer`, self-contained). -/
def layerGraphMod : Module String := ⟨[
  ("copyShiftEdges", fun _ => copyShiftEdges),
  ("layerOneLayer", fun idx => layerOneLayer (idx "copyShiftEdges")),
  ("layerCore", fun idx => layerCore (idx "layerOneLayer")),
  ("graphLayer", fun idx => graphLayer (idx "layerCore"))
]⟩

theorem layerGraphMod_noRand : layerGraphMod.NoRand := by wram_no_rand

/-- `graphLayer` runs in `O(x * (n + G1.m + G2.m) + 1)` time. -/
theorem layerGraphMod_meets {w : ℕ} {p : Program} {idx : String → ℕ} (hw : 1 < 2 ^ w)
    (hp : layerGraphMod.Placed p idx) :
    MeetsO w p (idx "graphLayer") (graphLayerSpec w)
      (fun x _ => x.2.2.1 * (x.1.n + x.1.m + x.2.1.m + 1) + 1) := by
  have hcs := hp.get (n := "copyShiftEdges") (b := fun _ => copyShiftEdges)
    (by simp [layerGraphMod])
  have hol := hp.get (n := "layerOneLayer")
    (b := fun idx => layerOneLayer (idx "copyShiftEdges")) (by simp [layerGraphMod])
  have hc := hp.get (n := "layerCore")
    (b := fun idx => layerCore (idx "layerOneLayer")) (by simp [layerGraphMod])
  have hg := hp.get (n := "graphLayer")
    (b := fun idx => graphLayer (idx "layerCore")) (by simp [layerGraphMod])
  have hM := graphLayer_meets hg (layerCore_meets hw hc
    (layerOneLayer_meets hw hol (copyShiftEdges_meets hw hcs)))
  refine MeetsO.of_meets hM ⟨125, fun ⟨⟨G1, G2, x, r⟩, _⟩ => ?_⟩
  dsimp only
  nlinarith

end NegSSSP.Wram
