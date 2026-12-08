module

public import NegSSSP.KSSSP.Model
public import NegSSSP.Wram.GraphLayout
public import WordRAM.Sep.CostSpec
import WordRAM.Sep.Tactic
import NegSSSP.KSSSP.Prog.MathHelpers

/-!
# Helpers for building the layered graph `G''` on the word RAM

Pure CSR characterizations of `layeredGraph H G' π rep s x` together with the small single-loop
word-RAM helper procedures called by `buildLayeredGraph` in `NegSSSP/KSSSP/Prog/BuildLayered.lean`:

* `countLayeredMeta`: computes `degSum = ∑_{u' < n'} outDeg_H(π(u'))` and
  `sCount = |{u' < n' | π(u') = s}|` in `O(n' + 1)` time;
* `copyIntraEdges` / `copyInterEdges`: copy and shift one vertex's intra-layer and inter-layer
  edges into the target CSR arrays;
* `fillLayeredSrcLayer` / `fillLayeredSrc`: fill the super-source `s'' = x * n'` adjacency slice.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std NegSSSP.Wram

namespace NegSSSP.KSSSP

/-! ## Pure CSR lemmas for `layeredGraph` -/

/-- Sum of `H`-out-degrees of `π(u')` over `u' < n'`. -/
def layeredDegSum (H : Graph) (π : ℕ → ℕ) (n' : ℕ) : ℕ :=
  ((List.range n').map fun u' => H.outDeg (π u')).sum

/-- Number of vertices `u' < n'` with `π(u') = s`. -/
def layeredSCount (π : ℕ → ℕ) (n' s : ℕ) : ℕ :=
  ((List.range n').filter fun u' => π u' == s).length

/-- Outgoing `(head, weight)` list of vertex `base + u'` in one layer of `G''`. -/
def layerOutEdges (H G' : Graph) (π rep : ℕ → ℕ) (base : ℕ) (hasNext : Bool) (u' : ℕ) :
    List (ℕ × ℤ) :=
  (outEdges G' u').map (fun e => (base + e.1, e.2)) ++
    if hasNext then (outEdges H (π u')).map (fun e => (base + G'.n + rep e.1, e.2)) else []

/-- Outgoing targets of vertex `base + u'` in one layer of `G''`. -/
def layerOutAdj (H G' : Graph) (π rep : ℕ → ℕ) (base : ℕ) (hasNext : Bool) (u' : ℕ) : List ℕ :=
  (layerOutEdges H G' π rep base hasNext u').map Prod.fst

/-- Outgoing weights of vertex `base + u'` in one layer of `G''`. -/
def layerOutWts (H G' : Graph) (π rep : ℕ → ℕ) (base : ℕ) (hasNext : Bool) (u' : ℕ) : List ℤ :=
  (layerOutEdges H G' π rep base hasNext u').map Prod.snd

theorem layerOutAdj_eq (H G' : Graph) (π rep : ℕ → ℕ) (base : ℕ) (hasNext : Bool) (u' : ℕ) :
    layerOutAdj H G' π rep base hasNext u' =
      (outAdj G' u').map (base + ·) ++
        if hasNext then (outAdj H (π u')).map (fun v => base + G'.n + rep v) else [] := by
  cases hasNext <;> simp [layerOutAdj, layerOutEdges, outAdj, List.map_map, Function.comp_def]

theorem layerOutWts_map_encInt (H G' : Graph) (π rep : ℕ → ℕ) (base : ℕ) (hasNext : Bool)
    (u' : ℕ) :
    (layerOutWts H G' π rep base hasNext u').map encInt =
      (outWts G' u').map encInt ++
        if hasNext then (outWts H (π u')).map encInt else [] := by
  cases hasNext <;> simp [layerOutWts, layerOutEdges, outWts, List.map_map, Function.comp_def]

theorem length_layerOutEdges (H G' : Graph) (π rep : ℕ → ℕ) (base : ℕ) (hasNext : Bool) (u' : ℕ) :
    (layerOutEdges H G' π rep base hasNext u').length =
      G'.outDeg u' + if hasNext then H.outDeg (π u') else 0 := by
  cases hasNext <;> simp [layerOutEdges]

private theorem filter_flatMap_eq {α : Type*} (l : List α) (f : α → List (ℕ × ℕ × ℤ))
    (p : (ℕ × ℕ × ℤ) → Bool) :
    (l.flatMap f).filter p = l.flatMap fun a => (f a).filter p := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [List.flatMap_cons, List.filter_append, ih]

private theorem flatMap_range_unique {β : Type*} (n i : ℕ) (hi : i < n) (f : ℕ → List β)
    (hzero : ∀ j < n, j ≠ i → f j = []) :
    (List.range n).flatMap f = f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · rw [ih hlt (fun j hj hne => hzero j (by omega) hne),
        hzero n (by omega) (by omega), List.append_nil]
    · have hempty : (List.range i).flatMap f = [] := by
        rw [List.flatMap_eq_nil_iff]
        intro j hj
        exact hzero j (by have := List.mem_range.1 hj; omega) (by have := List.mem_range.1 hj; omega)
      rw [hempty, List.nil_append]

private theorem flatMap_range_nil {β : Type*} (n : ℕ) (f : ℕ → List β)
    (hzero : ∀ j < n, f j = []) :
    (List.range n).flatMap f = [] := by
  rw [List.flatMap_eq_nil_iff]
  intro j hj
  exact hzero j (List.mem_range.1 hj)

private theorem div_mod_unique_aux {n' i j a b : ℕ} (ha : a < n') (hb : b < n')
    (heq : j * n' + a = i * n' + b) : j = i ∧ a = b := by
  have hn : 0 < n' := by omega
  have h1 : (j * n' + a) / n' = (i * n' + b) / n' := congrArg (· / n') heq
  have h2 : (j * n' + a) % n' = (i * n' + b) % n' := congrArg (· % n') heq
  rw [Nat.mul_comm j n', Nat.mul_comm i n', Nat.mul_add_div hn, Nat.mul_add_div hn,
    Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb] at h1
  rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h2
  exact ⟨by omega, h2⟩

theorem outEdges_layeredGraph_lt {H G' : Graph} (hG' : EdgesValid G')
    (π rep : ℕ → ℕ) (s x i u' : ℕ) (hi : i < x) (hu' : u' < G'.n) :
    outEdges (layeredGraph H G' π rep s x) (i * G'.n + u') =
      layerOutEdges H G' π rep (i * G'.n) (decide (i + 1 < x)) u' := by
  unfold outEdges layeredGraph
  simp only [List.filter_append, List.map_append]
  have hsrc_nil :
      (((List.range x).flatMap fun j =>
        ((List.range G'.n).filter fun v' => π v' == s).map fun v' =>
          (x * G'.n, j * G'.n + v', (0 : ℤ))).filter fun e => decide (e.1 = i * G'.n + u')) = [] := by
    rw [List.filter_eq_nil_iff]
    intro e he
    simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range] at he
    rcases he with ⟨j, _, v', ⟨_, _⟩, rfl⟩
    have hlt : i * G'.n + u' < x * G'.n := by
      have : (i + 1) * G'.n ≤ x * G'.n := Nat.mul_le_mul_right G'.n (by omega)
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    simp; omega
  have hintra :
      (((List.range x).flatMap fun j =>
        G'.edges.map fun e => (j * G'.n + e.1, j * G'.n + e.2.1, e.2.2)).filter
          fun e => decide (e.1 = i * G'.n + u')).map (fun e => (e.2.1, e.2.2)) =
      (outEdges G' u').map (fun e => (i * G'.n + e.1, e.2)) := by
    rw [filter_flatMap_eq, flatMap_range_unique x i hi]
    · simp only [outEdges, List.filter_map, List.map_map, Function.comp_def]
      congr 1
      apply List.filter_congr
      intro e he
      have hlt : e.1 < G'.n := (hG' e he).1
      simp only [decide_eq_decide]
      omega
    · intro j hj hne
      rw [List.filter_eq_nil_iff]
      intro e he
      simp only [List.mem_map] at he
      rcases he with ⟨e0, he0, rfl⟩
      simp only [decide_eq_true_eq]
      intro hEq
      exact hne (div_mod_unique_aux (hG' e0 he0).1 hu' hEq).1
  have hinter :
      (((List.range (x - 1)).flatMap fun j =>
        (List.range G'.n).flatMap fun v' =>
          (H.edges.filter fun e => e.1 == π v').map fun e =>
            (j * G'.n + v', (j + 1) * G'.n + rep e.2.1, e.2.2)).filter
          fun e => decide (e.1 = i * G'.n + u')).map (fun e => (e.2.1, e.2.2)) =
      if decide (i + 1 < x) then
        (outEdges H (π u')).map (fun e => (i * G'.n + G'.n + rep e.1, e.2))
      else [] := by
    rw [filter_flatMap_eq]
    by_cases hix : i + 1 < x
    · simp only [hix, decide_true, ↓reduceIte]
      rw [flatMap_range_unique (x - 1) i (by omega)]
      · rw [filter_flatMap_eq, flatMap_range_unique G'.n u' hu']
        · simp only [outEdges, List.filter_map, List.map_map, Function.comp_def, decide_true,
            List.filter_true]
          have hbe : (fun e : ℕ × ℕ × ℤ => e.1 == π u') = (fun e => decide (e.1 = π u')) := rfl
          rw [hbe]
          congr 1; funext e; congr 1
          rw [Nat.add_mul, Nat.one_mul]
        · intro v' hv' hne
          rw [List.filter_eq_nil_iff]
          intro e he
          simp only [List.mem_map] at he
          rcases he with ⟨e0, _, rfl⟩
          simp; omega
      · intro j hj hne
        rw [List.filter_eq_nil_iff]
        intro e he
        simp only [List.mem_flatMap, List.mem_map, List.mem_range] at he
        rcases he with ⟨v', hv', e0, _, rfl⟩
        simp only [decide_eq_true_eq]
        intro hEq
        exact hne (div_mod_unique_aux hv' hu' hEq).1
    · simp only [hix, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [flatMap_range_nil (x - 1)]
      · rfl
      · intro j hj
        rw [List.filter_eq_nil_iff]
        intro e he
        simp only [List.mem_flatMap, List.mem_map, List.mem_range] at he
        rcases he with ⟨v', hv', e0, _, rfl⟩
        simp only [decide_eq_true_eq]
        intro hEq
        have := (div_mod_unique_aux hv' hu' hEq).1
        omega
  rw [hsrc_nil, List.map_nil, List.append_nil, hintra, hinter]
  rfl

theorem outEdges_layeredGraph_src {H G' : Graph} (hG' : EdgesValid G')
    (π rep : ℕ → ℕ) (s x : ℕ) :
    outEdges (layeredGraph H G' π rep s x) (x * G'.n) =
      (List.range x).flatMap fun i =>
        ((List.range G'.n).filter fun u' => π u' == s).map fun u' =>
          (i * G'.n + u', (0 : ℤ)) := by
  unfold outEdges layeredGraph
  simp only [List.filter_append, List.map_append]
  have hintra : (((List.range x).flatMap fun j =>
      G'.edges.map fun e => (j * G'.n + e.1, j * G'.n + e.2.1, e.2.2)).filter
        fun e => decide (e.1 = x * G'.n)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro e he
    simp only [List.mem_flatMap, List.mem_map, List.mem_range] at he
    rcases he with ⟨j, hj, e0, he0, rfl⟩
    have he1 := (hG' e0 he0).1
    have hlt : j * G'.n + e0.1 < x * G'.n := by
      have : (j + 1) * G'.n ≤ x * G'.n := Nat.mul_le_mul_right G'.n (by omega)
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    simp; omega
  have hinter : (((List.range (x - 1)).flatMap fun j =>
      (List.range G'.n).flatMap fun v' =>
        (H.edges.filter fun e => e.1 == π v').map fun e =>
          (j * G'.n + v', (j + 1) * G'.n + rep e.2.1, e.2.2)).filter
        fun e => decide (e.1 = x * G'.n)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro e he
    simp only [List.mem_flatMap, List.mem_map, List.mem_range] at he
    rcases he with ⟨j, hj, v', hv', e0, _, rfl⟩
    have hlt : j * G'.n + v' < x * G'.n := by
      have : (j + 1) * G'.n ≤ x * G'.n := Nat.mul_le_mul_right G'.n (by omega)
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    simp; omega
  have hsrc : (((List.range x).flatMap fun i =>
      ((List.range G'.n).filter fun u' => π u' == s).map fun u' =>
        (x * G'.n, i * G'.n + u', (0 : ℤ))).filter fun e => decide (e.1 = x * G'.n)) =
      (List.range x).flatMap fun i =>
        ((List.range G'.n).filter fun u' => π u' == s).map fun u' =>
          (x * G'.n, i * G'.n + u', (0 : ℤ)) := by
    rw [List.filter_eq_self]
    intro e he
    simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range] at he
    rcases he with ⟨i, _, u', _, rfl⟩
    simp
  rw [hintra, hinter, hsrc]
  simp only [List.map_nil, List.nil_append, List.map_flatMap, List.map_map, Function.comp_def]

theorem outAdj_layeredGraph_src {H G' : Graph} (hG' : EdgesValid G')
    (π rep : ℕ → ℕ) (s x : ℕ) :
    outAdj (layeredGraph H G' π rep s x) (x * G'.n) =
      (List.range x).flatMap fun i =>
        ((List.range G'.n).filter fun u' => π u' == s).map fun u' => i * G'.n + u' := by
  simp only [outAdj, outEdges_layeredGraph_src hG', List.map_flatMap, List.map_map, Function.comp_def]

theorem outWts_layeredGraph_src_enc {H G' : Graph} (hG' : EdgesValid G')
    (π rep : ℕ → ℕ) (s x : ℕ) :
    (outWts (layeredGraph H G' π rep s x) (x * G'.n)).map encInt =
      List.replicate (x * layeredSCount π G'.n s) 0 := by
  apply List.ext_getElem
  · simp [outWts, outEdges_layeredGraph_src hG', layeredSCount, List.length_flatMap,
      List.map_const', List.sum_replicate, smul_eq_mul]
  · intro idx h1 h2
    have h1' : idx < (outWts (layeredGraph H G' π rep s x) (x * G'.n)).length := by simpa using h1
    simp only [List.getElem_replicate, List.getElem_map]
    have hmem : (outWts (layeredGraph H G' π rep s x) (x * G'.n))[idx]'h1' ∈
        outWts (layeredGraph H G' π rep s x) (x * G'.n) := List.getElem_mem _
    simp only [outWts, outEdges_layeredGraph_src hG', List.mem_map, List.mem_flatMap] at hmem
    rcases hmem with ⟨p, ⟨i, _, u', _, rfl⟩, hp⟩
    simp only [outWts, outEdges_layeredGraph_src hG']
    rw [← hp]; rfl

theorem layeredGraph_m_eq_meta (H G' : Graph) (π rep : ℕ → ℕ) (s x : ℕ) :
    (layeredGraph H G' π rep s x).m =
      x * G'.m + (x - 1) * layeredDegSum H π G'.n + x * layeredSCount π G'.n s := by
  unfold Graph.m layeredGraph layeredDegSum layeredSCount
  simp only [List.length_append, List.length_flatMap, List.length_map,
    List.map_const', List.sum_replicate, smul_eq_mul, List.length_range]
  have hbe : ∀ u', (H.edges.filter fun e => e.1 == π u').length = H.outDeg (π u') := by
    intro u'; rfl
  simp only [hbe]

theorem edgesValid_layeredGraph {H G' : Graph} (hH : EdgesValid H) (hG' : EdgesValid G')
    {π rep : ℕ → ℕ} {s x : ℕ} (hrep : ∀ v < H.n, rep v < G'.n) :
    EdgesValid (layeredGraph H G' π rep s x) := by
  intro e he
  dsimp only [layeredGraph] at he ⊢
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter,
    List.mem_range] at he
  rcases he with (⟨i, hi, e0, he0, rfl⟩ | ⟨i, hi, u', hu', e0, ⟨he0, _⟩, rfl⟩) |
      ⟨i, hi, u', ⟨hu', _⟩, rfl⟩
  · have h1 := (hG' e0 he0).1
    have h2 := (hG' e0 he0).2
    have hmul : (i + 1) * G'.n ≤ x * G'.n := Nat.mul_le_mul_right G'.n (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hmul
    dsimp only; exact ⟨by omega, by omega⟩
  · have h2 : rep e0.2.1 < G'.n := hrep e0.2.1 (hH e0 he0).2
    have hmul1 : (i + 1) * G'.n ≤ x * G'.n := Nat.mul_le_mul_right G'.n (by omega)
    have hmul2 : (i + 2) * G'.n ≤ x * G'.n := Nat.mul_le_mul_right G'.n (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hmul1
    have : (i + 1) * G'.n + G'.n = (i + 2) * G'.n := by ring
    dsimp only; exact ⟨by omega, by omega⟩
  · have hmul : (i + 1) * G'.n ≤ x * G'.n := Nat.mul_le_mul_right G'.n (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hmul
    dsimp only; exact ⟨by omega, by omega⟩

theorem take_drop_targets_eq_outAdj {G : Graph} {u : ℕ} (hu : u < G.n) :
    ((targets G.n (outAdj G)).drop (start (outAdj G) u)).take (G.outDeg u) =
      outAdj G u := by
  have hst_le : start (outAdj G) (u + 1) ≤ (targets G.n (outAdj G)).length := by
    rw [length_targets]
    exact start_mono (outAdj G) (by omega)
  have hst_succ : start (outAdj G) (u + 1) = start (outAdj G) u + G.outDeg u := by
    rw [start_succ, length_outAdj]
  apply List.ext_getElem
  · simp [List.length_take, List.length_drop]; omega
  · intro j h1 h2
    rw [List.getElem_take, List.getElem_drop]
    rw [length_outAdj] at h2
    have hlt : start (outAdj G) u + j < (targets G.n (outAdj G)).length := by omega
    have hj' : j < (outEdges G u).length := by rw [length_outEdges]; exact h2
    have hget := targets_outAdj_getD hu hj'
    rw [List.getD_eq_getElem _ _ hlt] at hget
    rw [hget, List.getD_eq_getElem _ _ hj']
    simp [outAdj]

theorem take_drop_wTargets_eq_outWts {G : Graph} {u : ℕ} (hu : u < G.n) :
    ((wTargets G).drop (start (outAdj G) u)).take (G.outDeg u) =
      (outWts G u).map encInt := by
  have hst_le : start (outAdj G) (u + 1) ≤ (wTargets G).length := by
    rw [length_wTargets]
    exact start_mono (outAdj G) (by omega)
  have hst_succ : start (outAdj G) (u + 1) = start (outAdj G) u + G.outDeg u := by
    rw [start_succ, length_outAdj]
  apply List.ext_getElem
  · rw [length_wTargets] at hst_le
    simp [List.length_take, List.length_drop]; omega
  · intro j h1 h2
    rw [List.getElem_take, List.getElem_drop]
    have hj' : j < (outEdges G u).length := by simpa [outWts] using h2
    have hlt : start (outAdj G) u + j < (wTargets G).length := by
      rw [length_outEdges] at hj'; omega
    have hget := wTargets_getD hu hj'
    rw [List.getD_eq_getElem _ _ hlt] at hget
    rw [hget, List.getD_eq_getElem _ _ hj']
    simp [outWts]

/-! ## Helper 1: `countLayeredMeta` -/

/-- Computes `degSum = ∑_{u' < n'} outDeg_H(π(u'))` and `sCount = |{u' < n' | π(u') = s}|`,
storing `[degSum, sCount]` in `outPtr[0..1]`. -/
wram_def countLayeredMeta (o, pi, n', s, outPtr) {
  degSum := 0
  sCount := 0
  for u' in 0 .. n' {
    u := mem[pi + u']
    d := mem[o + u + 1] - mem[o + u]
    degSum := degSum + d
    if u == s {
      sCount := sCount + 1
    }
  }
  mem[outPtr] := degSum
  mem[outPtr + 1] := sCount
  return 0
}

def countLayeredMetaSpec (w : ℕ) : Spec (Graph × List ℕ × List ℕ) where
  pre := fun (H, πs, out0) args => ⨆ (o : ℕ) (pi : ℕ) (s : ℕ) (outPtr : ℕ),
    let π := fun u' => πs.getD u' 0
    ⌜args = [o, pi, πs.length, s, outPtr] ∧ EdgesValid H ∧ out0.length = 2 ∧
      (∀ u' < πs.length, π u' < H.n) ∧
      layeredDegSum H π πs.length < 2 ^ w ∧
      πs.length < 2 ^ w ∧ s < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list o (offsets H.n (outAdj H)) * Assn.list pi πs * Assn.list outPtr out0
  post := fun (H, πs, _) args v => ⨆ (o : ℕ) (pi : ℕ) (s : ℕ) (outPtr : ℕ),
    let π := fun u' => πs.getD u' 0
    ⌜args = [o, pi, πs.length, s, outPtr] ∧ v = 0⌝ *
      Assn.list o (offsets H.n (outAdj H)) * Assn.list pi πs *
      Assn.list outPtr [layeredDegSum H π πs.length, layeredSCount π πs.length s]

private theorem layeredDegSum_succ (H : Graph) (π : ℕ → ℕ) (k : ℕ) :
    layeredDegSum H π (k + 1) = layeredDegSum H π k + H.outDeg (π k) := by
  simp [layeredDegSum, List.range_succ]

private theorem layeredDegSum_mono (H : Graph) (π : ℕ → ℕ) {a b : ℕ} (h : a ≤ b) :
    layeredDegSum H π a ≤ layeredDegSum H π b := by
  induction b with
  | zero => rcases Nat.le_zero.mp h with rfl; exact le_rfl
  | succ b ih =>
    rcases Nat.le_succ_iff.mp h with hle | rfl
    · exact le_trans (ih hle) (by rw [layeredDegSum_succ]; omega)
    · exact le_rfl

private theorem layeredSCount_succ (π : ℕ → ℕ) (k s : ℕ) :
    layeredSCount π (k + 1) s = layeredSCount π k s + if π k == s then 1 else 0 := by
  unfold layeredSCount
  rw [List.range_succ, List.filter_append, List.length_append]
  cases h : (π k == s) <;> simp [h]

private theorem layeredSCount_le (π : ℕ → ℕ) (k s : ℕ) : layeredSCount π k s ≤ k := by
  unfold layeredSCount
  exact le_trans (List.length_filter_le _ _) (by simp)

theorem countLayeredMeta_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some countLayeredMeta) :
    Meets w p f ((countLayeredMetaSpec w).withCost fun x _ => 50 * x.2.1.length + 30) := by
  sep_enter ⟨H, πs, out0⟩ with hH houtLen hpiLt hdegLt hn'Lt hsLt hw
  sep_step
  sep_step
  sep_for (fun u' (t : ℕ × ℕ) =>
      ⟨[o, pi, πs.length, s, outPtr,
        layeredDegSum H (fun j => πs.getD j 0) u',
        layeredSCount (fun j => πs.getD j 0) u' s, u', t.1, t.2],
       u' ≤ πs.length,
       40 * (πs.length - u') + 15,
       [Assn.list o (offsets H.n (outAdj H)), Assn.list pi πs, Assn.list outPtr out0]⟩)
    with ⟨u0, d0⟩
  · have huLt : πs[u'] < H.n := by
      have := hpiLt u' hhi; rwa [List.getD_eq_getElem _ _ hhi] at this
    have ho0 : (offsets H.n (outAdj H))[πs[u']]'(by simp; omega) = start (outAdj H) πs[u'] := by
      simp [offsets]
    have ho1 : (offsets H.n (outAdj H))[πs[u'] + 1]'(by simp; omega) =
        start (outAdj H) (πs[u'] + 1) := by
      simp [offsets]
    have hdiff : start (outAdj H) (πs[u'] + 1) - start (outAdj H) πs[u'] = H.outDeg πs[u'] := by
      rw [start_succ, length_outAdj]; omega
    have hdeg_step : layeredDegSum H (fun j => πs.getD j 0) u' + H.outDeg πs[u'] =
        layeredDegSum H (fun j => πs.getD j 0) (u' + 1) := by
      rw [layeredDegSum_succ, List.getD_eq_getElem _ _ hhi]
    have hdeg_lt' : layeredDegSum H (fun j => πs.getD j 0) (u' + 1) < 2 ^ w :=
      lt_of_le_of_lt (layeredDegSum_mono H _ (by omega)) hdegLt
    have hsc_le : layeredSCount (fun j => πs.getD j 0) u' s ≤ u' := layeredSCount_le _ u' s
    sep_step
    sep_step
    sep_step
    sep_step
    sep_step
    · -- πs[u'] == s
      have hpi_eq : πs.getD u' 0 = s := by rw [List.getD_eq_getElem _ _ hhi]; exact hcond
      rw [layeredSCount_succ]; simp only [hpi_eq, beq_self_eq_true, ↓reduceIte]
    · -- πs[u'] != s
      have hpi_ne : πs.getD u' 0 ≠ s := by rw [List.getD_eq_getElem _ _ hhi]; exact hcond
      sep_run
      rw [layeredSCount_succ]; simp only [beq_iff_eq, hpi_ne, ↓reduceIte]; omega
  · have hset2 : (out0.set 0 (layeredDegSum H (fun u' => πs.getD u' 0) πs.length)).set 1
        (layeredSCount (fun u' => πs.getD u' 0) πs.length s) =
        [layeredDegSum H (fun u' => πs.getD u' 0) πs.length,
         layeredSCount (fun u' => πs.getD u' 0) πs.length s] := by
      rcases out0 with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp at houtLen; rfl
    sep_run

/-! ## Helper 2: `copyIntraEdges` -/

/-- Copies `len` edges from `b'[k0..k0+len]` (shifted by `+ base`) and `wt'[k0..k0+len]`
into `dstB[0..len]` and `dstW[0..len]`. -/
wram_def copyIntraEdges (b', wt', k0, len, base, dstB, dstW) {
  for j in 0 .. len {
    mem[dstB + j] := base + mem[b' + k0 + j]
    mem[dstW + j] := mem[wt' + k0 + j]
  }
  return 0
}

def copyIntraEdgesSpec (w : ℕ) : Spec (List ℕ × List ℕ × ℕ × ℕ) where
  pre := fun (bs', ws', k0, len) args => ⨆ (b' : ℕ) (wt' : ℕ) (base : ℕ) (dstB : ℕ) (dstW : ℕ),
    ⌜args = [b', wt', k0, len, base, dstB, dstW] ∧
      k0 + len ≤ bs'.length ∧ k0 + len ≤ ws'.length ∧
      (∀ j < len, base + bs'.getD (k0 + j) 0 < 2 ^ w) ∧
      base < 2 ^ w ∧ k0 + len < 2 ^ w ∧
      dstB + len < 2 ^ w ∧ dstW + len < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list b' bs' * Assn.list wt' ws' *
      Assn.list dstB (List.replicate len 0) * Assn.list dstW (List.replicate len 0)
  post := fun (bs', ws', k0, len) args v => ⨆ (b' : ℕ) (wt' : ℕ) (base : ℕ) (dstB : ℕ) (dstW : ℕ),
    ⌜args = [b', wt', k0, len, base, dstB, dstW] ∧ v = 0⌝ *
      Assn.list b' bs' * Assn.list wt' ws' *
      Assn.list dstB (((bs'.drop k0).take len).map (base + ·)) *
      Assn.list dstW ((ws'.drop k0).take len)

private theorem set_take_drop_map_step {l : List ℕ} {k0 len j : ℕ} (f : ℕ → ℕ)
    (hj : j < len) (hlen : k0 + len ≤ l.length) :
    (((l.drop k0).take j).map f ++ List.replicate (len - j) 0).set j (f l[k0 + j]) =
      ((l.drop k0).take (j + 1)).map f ++ List.replicate (len - (j + 1)) 0 := by
  have hlen1 : (((l.drop k0).take j).map f).length = j := by
    simp [List.length_take, List.length_drop]; omega
  apply List.ext_getElem
  · simp [List.length_take, List.length_drop]; omega
  · intro idx h1 h2
    simp only [List.getElem_set]
    by_cases hlt : idx < j
    · have hne : j ≠ idx := by omega
      simp only [hne, ↓reduceIte]
      rw [List.getElem_append_left (by omega),
        List.getElem_append_left (by simp [List.length_take, List.length_drop]; omega)]
      simp [List.getElem_take, List.getElem_drop]
    · by_cases heq : idx = j
      · subst heq
        simp only [↓reduceIte]
        rw [List.getElem_append_left (by simp [List.length_take, List.length_drop]; omega)]
        simp [List.getElem_take, List.getElem_drop]
      · have hne : j ≠ idx := by omega
        simp only [hne, ↓reduceIte]
        rw [List.getElem_append_right (by omega),
          List.getElem_append_right (by simp [List.length_take, List.length_drop]; omega)]
        simp

theorem copyIntraEdges_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some copyIntraEdges) :
    Meets w p f ((copyIntraEdgesSpec w).withCost fun x _ => 40 * x.2.2.2 + 25) := by
  sep_enter ⟨bs', ws', k0, len⟩ with hkb hkw hval hbase hklen hdb hdw hw
  have h0b : List.replicate len 0 =
      ((bs'.drop k0).take 0).map (base + ·) ++ List.replicate (len - 0) 0 := by simp
  have h0w : List.replicate len 0 =
      ((ws'.drop k0).take 0).map id ++ List.replicate (len - 0) 0 := by simp
  sep_apply (congrArg (Assn.list dstB) h0b)
  sep_apply (congrArg (Assn.list dstW) h0w)
  sep_for fun j =>
      ⟨[b', wt', k0, len, base, dstB, dstW, j],
       j ≤ len,
       30 * (len - j) + 8,
       [Assn.list b' bs', Assn.list wt' ws',
        Assn.list dstB (((bs'.drop k0).take j).map (base + ·) ++ List.replicate (len - j) 0),
        Assn.list dstW (((ws'.drop k0).take j).map id ++ List.replicate (len - j) 0)]⟩
  · have hvalj : base + bs'[k0 + j] < 2 ^ w := by
      have := hval j hhi; rwa [List.getD_eq_getElem _ _ (by omega)] at this
    have hlb : (((bs'.drop k0).take j).map (base + ·) ++ List.replicate (len - j) 0).length = len := by
      simp [List.length_take, List.length_drop]; omega
    have hlw : (((ws'.drop k0).take j).map id ++ List.replicate (len - j) 0).length = len := by
      simp [List.length_take, List.length_drop]; omega
    sep_run
    · exact set_take_drop_map_step (base + ·) hhi hkb
    · exact set_take_drop_map_step id hhi hkw
  · sep_run

/-! ## Helper 3: `copyInterEdges` -/

/-- Copies `len` inter-layer edges from `b[k0..k0+len]` (mapped through `v ↦ nextBase + rep[v]`)
and `wt[k0..k0+len]` into `dstB[0..len]` and `dstW[0..len]`. -/
wram_def copyInterEdges (b, wt, rep, k0, len, nextBase, dstB, dstW) {
  for j in 0 .. len {
    v := mem[b + k0 + j]
    mem[dstB + j] := nextBase + mem[rep + v]
    mem[dstW + j] := mem[wt + k0 + j]
  }
  return 0
}

def copyInterEdgesSpec (w : ℕ) : Spec (List ℕ × List ℕ × List ℕ × ℕ × ℕ) where
  pre := fun (bs, ws, reps, k0, len) args =>
      ⨆ (b : ℕ) (wt : ℕ) (rep : ℕ) (nextBase : ℕ) (dstB : ℕ) (dstW : ℕ),
    ⌜args = [b, wt, rep, k0, len, nextBase, dstB, dstW] ∧
      k0 + len ≤ bs.length ∧ k0 + len ≤ ws.length ∧
      (∀ j < len, bs.getD (k0 + j) 0 < reps.length ∧
        nextBase + reps.getD (bs.getD (k0 + j) 0) 0 < 2 ^ w) ∧
      nextBase < 2 ^ w ∧ k0 + len < 2 ^ w ∧
      dstB + len < 2 ^ w ∧ dstW + len < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list b bs * Assn.list wt ws * Assn.list rep reps *
      Assn.list dstB (List.replicate len 0) * Assn.list dstW (List.replicate len 0)
  post := fun (bs, ws, reps, k0, len) args v =>
      ⨆ (b : ℕ) (wt : ℕ) (rep : ℕ) (nextBase : ℕ) (dstB : ℕ) (dstW : ℕ),
    ⌜args = [b, wt, rep, k0, len, nextBase, dstB, dstW] ∧ v = 0⌝ *
      Assn.list b bs * Assn.list wt ws * Assn.list rep reps *
      Assn.list dstB (((bs.drop k0).take len).map fun u => nextBase + reps.getD u 0) *
      Assn.list dstW ((ws.drop k0).take len)

theorem copyInterEdges_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some copyInterEdges) :
    Meets w p f ((copyInterEdgesSpec w).withCost fun x _ => 50 * x.2.2.2.2 + 25) := by
  sep_enter ⟨bs, ws, reps, k0, len⟩ with hkb hkw hval hnb hklen hdb hdw hw
  have h0b : List.replicate len 0 =
      ((bs.drop k0).take 0).map (fun u => nextBase + reps.getD u 0) ++
        List.replicate (len - 0) 0 := by simp
  have h0w : List.replicate len 0 =
      ((ws.drop k0).take 0).map id ++ List.replicate (len - 0) 0 := by simp
  sep_apply (congrArg (Assn.list dstB) h0b)
  sep_apply (congrArg (Assn.list dstW) h0w)
  sep_for (fun j (v0 : ℕ) =>
      ⟨[b, wt, rep, k0, len, nextBase, dstB, dstW, j, v0],
       j ≤ len,
       40 * (len - j) + 8,
       [Assn.list b bs, Assn.list wt ws, Assn.list rep reps,
        Assn.list dstB (((bs.drop k0).take j).map (fun u => nextBase + reps.getD u 0) ++
          List.replicate (len - j) 0),
        Assn.list dstW (((ws.drop k0).take j).map id ++ List.replicate (len - j) 0)]⟩)
    with v0
  · have hbj : bs[k0 + j] < reps.length := by
      have := (hval j hhi).1; rwa [List.getD_eq_getElem _ _ (by omega)] at this
    have hvalj : nextBase + reps[bs[k0 + j]] < 2 ^ w := by
      have h2 := (hval j hhi).2
      have h1 : bs.getD (k0 + j) 0 = bs[k0 + j] := List.getD_eq_getElem _ _ (by omega)
      rw [h1, List.getD_eq_getElem _ _ hbj] at h2
      exact h2
    have hlb : (((bs.drop k0).take j).map (fun u => nextBase + reps.getD u 0) ++
        List.replicate (len - j) 0).length = len := by simp [List.length_take, List.length_drop]; omega
    have hlw : (((ws.drop k0).take j).map id ++ List.replicate (len - j) 0).length = len := by
      simp [List.length_take, List.length_drop]; omega
    sep_step
    subst hv
    sep_run
    · have hst := set_take_drop_map_step (fun u => nextBase + reps.getD u 0) hhi hkb
      rwa [List.getD_eq_getElem _ _ hbj] at hst
    · exact set_take_drop_map_step id hhi hkw
  · sep_run

/-! ## Helper 4: `fillLayeredSrcLayer` and `fillLayeredSrc` -/

/-- Writes `base + u'` for every `u' < n'` with `π[u'] = s` into `dstB`, returning the count. -/
wram_def fillLayeredSrcLayer (pi, n', s, base, dstB) {
  pos := 0
  for u' in 0 .. n' {
    if mem[pi + u'] == s {
      mem[dstB + pos] := base + u'
      pos := pos + 1
    }
  }
  return pos
}

def fillLayeredSrcLayerSpec (w : ℕ) : Spec (List ℕ × ℕ) where
  pre := fun (πs, s) args => ⨆ (pi : ℕ) (base : ℕ) (dstB : ℕ),
    let π := fun u' => πs.getD u' 0
    ⌜args = [pi, πs.length, s, base, dstB] ∧
      base + πs.length < 2 ^ w ∧
      dstB + layeredSCount π πs.length s < 2 ^ w ∧ s < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pi πs * Assn.list dstB (List.replicate (layeredSCount π πs.length s) 0)
  post := fun (πs, s) args v => ⨆ (pi : ℕ) (base : ℕ) (dstB : ℕ),
    let π := fun u' => πs.getD u' 0
    ⌜args = [pi, πs.length, s, base, dstB] ∧ v = layeredSCount π πs.length s⌝ *
      Assn.list pi πs *
      Assn.list dstB (((List.range πs.length).filter fun u' => π u' == s).map (base + ·))

private theorem filter_range_succ_eq (π : ℕ → ℕ) (u' s : ℕ) :
    (List.range (u' + 1)).filter (fun j => π j == s) =
      (List.range u').filter (fun j => π j == s) ++ if π u' == s then [u'] else [] := by
  rw [List.range_succ, List.filter_append]
  cases h : (π u' == s) <;> simp [h]

private theorem set_filter_step {π : ℕ → ℕ} {n' u' s base : ℕ} (hu' : u' < n')
    (heq : π u' = s) :
    ((((List.range u').filter fun j => π j == s).map (base + ·) ++
        List.replicate (layeredSCount π n' s - layeredSCount π u' s) 0).set
      (layeredSCount π u' s) (base + u')) =
      (((List.range (u' + 1)).filter fun j => π j == s).map (base + ·) ++
        List.replicate (layeredSCount π n' s - layeredSCount π (u' + 1) s) 0) := by
  have hsc_succ : layeredSCount π (u' + 1) s = layeredSCount π u' s + 1 := by
    rw [layeredSCount_succ]; simp [heq]
  have hsc_mono : layeredSCount π (u' + 1) s ≤ layeredSCount π n' s := by
    have : ∀ a b, a ≤ b → layeredSCount π a s ≤ layeredSCount π b s := by
      intro a b hab
      induction b with
      | zero => rcases Nat.le_zero.mp hab with rfl; exact le_rfl
      | succ b ih =>
        rcases Nat.le_succ_iff.mp hab with hle | rfl
        · exact le_trans (ih hle) (by rw [layeredSCount_succ]; omega)
        · exact le_rfl
    exact this (u' + 1) n' (by omega)
  have hlen1 : (((List.range u').filter fun j => π j == s).map (base + ·)).length =
      layeredSCount π u' s := by simp [layeredSCount]
  rw [filter_range_succ_eq]
  simp only [heq, beq_self_eq_true, ↓reduceIte, List.map_append, List.map_singleton, hsc_succ]
  apply List.ext_getElem
  · simp [hlen1]; omega
  · intro idx h1 h2
    simp only [List.getElem_set]
    by_cases hlt : idx < layeredSCount π u' s
    · have hne : layeredSCount π u' s ≠ idx := by omega
      simp only [hne, ↓reduceIte]
      rw [List.getElem_append_left (by omega),
        List.getElem_append_left (by simp [hlen1]; omega),
        List.getElem_append_left (by omega)]
    · by_cases heqi : idx = layeredSCount π u' s
      · subst heqi
        simp only [↓reduceIte]
        rw [List.getElem_append_left (by simp [hlen1]),
          List.getElem_append_right (by omega)]
        simp [hlen1]
      · have hne : layeredSCount π u' s ≠ idx := by omega
        simp only [hne, ↓reduceIte]
        rw [List.getElem_append_right (by omega),
          List.getElem_append_right (by simp [hlen1]; omega)]
        simp

theorem fillLayeredSrcLayer_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some fillLayeredSrcLayer) :
    Meets w p f ((fillLayeredSrcLayerSpec w).withCost fun x _ => 35 * x.1.length + 25) := by
  sep_enter ⟨πs, s⟩ with hbase hdst hs hw
  have h0 : List.replicate (layeredSCount (fun u' => πs.getD u' 0) πs.length s) 0 =
      ((List.range 0).filter fun j => (fun u' => πs.getD u' 0) j == s).map (base + ·) ++
        List.replicate (layeredSCount (fun u' => πs.getD u' 0) πs.length s -
          layeredSCount (fun u' => πs.getD u' 0) 0 s) 0 := by simp [layeredSCount]
  sep_apply (congrArg (Assn.list dstB) h0)
  sep_step
  sep_for fun u' =>
      ⟨[pi, πs.length, s, base, dstB, layeredSCount (fun j => πs.getD j 0) u' s, u'],
       u' ≤ πs.length,
       25 * (πs.length - u') + 10,
       [Assn.list pi πs,
        Assn.list dstB (((List.range u').filter fun j => (fun k => πs.getD k 0) j == s).map
            (base + ·) ++
          List.replicate (layeredSCount (fun k => πs.getD k 0) πs.length s -
            layeredSCount (fun k => πs.getD k 0) u' s) 0)]⟩
  · have hsc_mono : ∀ a b, a ≤ b →
        layeredSCount (fun k => πs.getD k 0) a s ≤ layeredSCount (fun k => πs.getD k 0) b s := by
      intro a b hab
      induction b with
      | zero => rcases Nat.le_zero.mp hab with rfl; exact le_rfl
      | succ b ih =>
        rcases Nat.le_succ_iff.mp hab with hle | rfl
        · exact le_trans (ih hle) (by rw [layeredSCount_succ]; omega)
        · exact le_rfl
    have hsc_u' : layeredSCount (fun k => πs.getD k 0) u' s ≤
        layeredSCount (fun k => πs.getD k 0) πs.length s := hsc_mono u' πs.length (by omega)
    have hlen_dst : (((List.range u').filter fun j => (fun k => πs.getD k 0) j == s).map
          (base + ·) ++
        List.replicate (layeredSCount (fun k => πs.getD k 0) πs.length s -
          layeredSCount (fun k => πs.getD k 0) u' s) 0).length =
        layeredSCount (fun k => πs.getD k 0) πs.length s := by
      simp only [List.length_append, List.length_map, List.length_replicate]
      change layeredSCount (fun k => πs.getD k 0) u' s +
          (layeredSCount (fun k => πs.getD k 0) πs.length s -
            layeredSCount (fun k => πs.getD k 0) u' s) = _
      omega
    sep_step
    · -- πs[u'] = s
      have hsc_u'1 : layeredSCount (fun k => πs.getD k 0) (u' + 1) s ≤
          layeredSCount (fun k => πs.getD k 0) πs.length s := hsc_mono (u' + 1) πs.length (by omega)
      have hpi_eq : πs.getD u' 0 = s := by rw [List.getD_eq_getElem _ _ hhi]; exact hcond
      have hsc_succ : layeredSCount (fun k => πs.getD k 0) (u' + 1) s =
          layeredSCount (fun k => πs.getD k 0) u' s + 1 := by
        rw [layeredSCount_succ]; simp only [hpi_eq, beq_self_eq_true, ↓reduceIte]
      sep_run
      exact set_filter_step hhi hpi_eq
    · -- πs[u'] ≠ s
      have hpi_ne : πs.getD u' 0 ≠ s := by rw [List.getD_eq_getElem _ _ hhi]; exact hcond
      have hsc_succ : layeredSCount (fun k => πs.getD k 0) (u' + 1) s =
          layeredSCount (fun k => πs.getD k 0) u' s := by
        rw [layeredSCount_succ]; simp only [beq_iff_eq, hpi_ne, ↓reduceIte]; omega
      sep_run
      rw [filter_range_succ_eq]
      simp only [beq_iff_eq, hpi_ne, ↓reduceIte, List.append_nil, hsc_succ]
  · sep_run

/-- Fills all `x * sCount` targets of the super-source `s'' = x * n'` into `dstB`. -/
wram_def fillLayeredSrc (srcLayerP : ℕ) (pi, n', s, x, dstB) {
  base := 0
  pos := 0
  for i in 0 .. x {
    cnt := srcLayerP(pi, n', s, base, dstB + pos)
    pos := pos + cnt
    base := base + n'
  }
  return pos
}

def fillLayeredSrcSpec (w : ℕ) : Spec (List ℕ × ℕ × ℕ) where
  pre := fun (πs, s, x) args => ⨆ (pi : ℕ) (dstB : ℕ),
    let π := fun u' => πs.getD u' 0
    ⌜args = [pi, πs.length, s, x, dstB] ∧
      x * πs.length < 2 ^ w ∧ x < 2 ^ w ∧
      dstB + x * layeredSCount π πs.length s < 2 ^ w ∧ s < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pi πs * Assn.list dstB (List.replicate (x * layeredSCount π πs.length s) 0)
  post := fun (πs, s, x) args v => ⨆ (pi : ℕ) (dstB : ℕ),
    let π := fun u' => πs.getD u' 0
    ⌜args = [pi, πs.length, s, x, dstB] ∧ v = x * layeredSCount π πs.length s⌝ *
      Assn.list pi πs *
      Assn.list dstB ((List.range x).flatMap fun i =>
        ((List.range πs.length).filter fun u' => π u' == s).map (i * πs.length + ·))

private theorem list_replicate_split_aux (a m k : ℕ) :
    Assn.list a (List.replicate (m + k) 0) =
      Assn.list a (List.replicate m 0) * Assn.list (a + m) (List.replicate k 0) := by
  rw [List.replicate_add, Assn.list_append, List.length_replicate]

theorem fillLayeredSrc_meets {w : ℕ} {p : Program} {f srcLayerP : ℕ}
    (hp : p.procs[f]? = some (fillLayeredSrc srcLayerP))
    (hsrc : Meets w p srcLayerP
      ((fillLayeredSrcLayerSpec w).withCost fun x _ => 35 * x.1.length + 25)) :
    Meets w p f ((fillLayeredSrcSpec w).withCost fun x _ =>
      (35 * x.1.length + 60) * x.2.2 + 30) := by
  sep_enter ⟨πs, s, x⟩ with hxn hx hdst hs hw
  set sc := layeredSCount (fun u' => πs.getD u' 0) πs.length s
  have h0 : Assn.list dstB (List.replicate (x * sc) 0) =
      Assn.list dstB ((List.range 0).flatMap fun j =>
          ((List.range πs.length).filter fun u' => (fun k => πs.getD k 0) u' == s).map
            (j * πs.length + ·)) *
      Assn.list (dstB + 0 * sc) (List.replicate ((x - 0) * sc) 0) := by
    simp [Assn.list_nil]
  sep_apply h0
  sep_step
  sep_step
  sep_for (fun i (cnt0 : ℕ) =>
      ⟨[pi, πs.length, s, x, dstB, i * πs.length, i * sc, i, cnt0],
       i ≤ x,
       (35 * πs.length + 50) * (x - i) + 12,
       [Assn.list pi πs,
        Assn.list dstB ((List.range i).flatMap fun j =>
          ((List.range πs.length).filter fun u' => (fun k => πs.getD k 0) u' == s).map
            (j * πs.length + ·)),
        Assn.list (dstB + i * sc) (List.replicate ((x - i) * sc) 0)]⟩)
    with cnt0
  · have hmul_step : (x - i) * sc = sc + (x - (i + 1)) * sc := by
      have : x - i = 1 + (x - (i + 1)) := by omega
      rw [this, Nat.add_mul, Nat.one_mul]
    sep_apply (congrArg (fun k => Assn.list (dstB + i * sc) (List.replicate k 0)) hmul_step)
    sep_apply list_replicate_split_aux (dstB + i * sc) sc ((x - (i + 1)) * sc)
    have hbase_lt : i * πs.length + πs.length < 2 ^ w := by
      have : (i + 1) * πs.length ≤ x * πs.length := Nat.mul_le_mul_right πs.length (by omega)
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    have hdst_lt : dstB + i * sc + sc < 2 ^ w := by
      have : (i + 1) * sc ≤ x * sc := Nat.mul_le_mul_right sc (by omega)
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    sep_step from (πs, s)
    subst hcnt
    have hlen_pre : ((List.range i).flatMap fun j =>
        ((List.range πs.length).filter fun u' => (fun k => πs.getD k 0) u' == s).map
          (j * πs.length + ·)).length = i * sc := by
      simp [sc, layeredSCount, List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul]
    have hjoin : Assn.list dstB ((List.range i).flatMap fun j =>
          ((List.range πs.length).filter fun u' => (fun k => πs.getD k 0) u' == s).map
            (j * πs.length + ·)) *
        Assn.list (dstB + i * sc) (((List.range πs.length).filter fun u' =>
          (fun k => πs.getD k 0) u' == s).map (i * πs.length + ·)) =
        Assn.list dstB ((List.range (i + 1)).flatMap fun j =>
          ((List.range πs.length).filter fun u' => (fun k => πs.getD k 0) u' == s).map
            (j * πs.length + ·)) := by
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, Assn.list_append, hlen_pre]
    sep_apply hjoin
    sep_run
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    ring_nf
    sep_entail
  · sep_run

end NegSSSP.KSSSP
