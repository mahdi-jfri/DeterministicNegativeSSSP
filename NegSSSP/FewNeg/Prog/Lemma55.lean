module

public import WordRAM.Sep.Tactic
public import WordRAM.Sep.CostSpec
public import WordRAM.Std.Array
public import WordRAM.Syntax
public import WordRAM.Module
public import NegSSSP.Wram.SignedInt
public import NegSSSP.Wram.GraphLayout
public import NegSSSP.Wram.SCC
public import NegSSSP.Wram.WeightOps
public import NegSSSP.FewNeg.Layered
public import NegSSSP.FewNeg.Lemma55
public import NegSSSP.FewNeg.Prog.SpaceHelpers
public import NegSSSP.FewNeg.Prog.Lemma54Parts
public import NegSSSP.FewNeg.Prog.Lemma54
public import NegSSSP.FewNeg.Prog.BuildLayered
public import NegSSSP.FewNeg.Prog.CheckScc
public import NegSSSP.Spec.Programs

/-!
# Word-RAM program for Lemma 5.5

This file implements the deterministic word-RAM program for Lemma 5.5 (Section 5.1, Appendix A of
B. Haeupler, Y. Jiang and T. Saranurak, *Deterministic Negative-Weight Shortest Paths in Nearly
Linear Time via Path Covers*, arXiv:2511.08551v1) and proves that it meets `lemma55Spec` with cost
`lemma55Cost` (`O((k + 1) (n + m + 1) ⌈log₂ (n + 2)⌉)`), taking Dijkstra's algorithm
(`nonnegSSSPSpec`) as a hypothesis.

Departure from the paper: as recorded in `corrections/paper.md`, entry 9 and `NegSSSP/FewNeg/Lemma55.lean`,
Appendix A runs plain Dijkstra on the `(k + 1)`-layer graph `G'`,
which fails on negative interlayer edges; instead, every SCC of `G'` lies inside a single layer
whose edges are nonnegative (`layeredGraph_scc_edges_nonneg`), so the program calls the Lemma 5.4
procedure on `G'` from `s_1 = s` and takes `min_{0 ≤ i ≤ k} dist_{G'}(s_1, u_i)` (`minLayerDists`).
With `k ≤ n`, `⌈log₂ ((k + 1) n + 2)⌉ ≤ 2 ⌈log₂ (n + 2)⌉`, preserving the `O(k (n + m) log n)`
cost bound.

All procedures are packaged in `lemma55Mod : Module String`, which links with `lemma54Mod`,
`sccMod`, `sccRunnerMod`, `arrayMod`, `weightOpsMod`, `signedIntMod`, and `"nonnegSSSP"`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std
open NegSSSP.Wram NegSSSP.Spec

namespace NegSSSP.FewNeg

/-! ### Arithmetic and cost bounds for the `(k + 1)`-layer graph -/

/-- `WordFits lemma55Fit G w` (`12`) implies `WordFits lemma54Fit (csrLayeredGraph G k) w` (`6`)
when `k ≤ G.n`. -/
theorem lemma55_wordFits_layered {G : Graph} (hG : G.IsValid) {k w : ℕ}
    (hk : k ≤ G.n) (hfit : WordFits lemma55Fit G w) :
    WordFits lemma54Fit (csrLayeredGraph G k) w := by
  unfold WordFits lemma54Fit
  unfold WordFits lemma55Fit at hfit
  have hsame := sameGraph_csrLayeredGraph hG k
  have hmw : (csrLayeredGraph G k).maxWeight ≤ G.maxWeight := by
    rw [hsame.maxWeight]; exact layeredGraph_maxWeight_le G k
  have hn_le : (csrLayeredGraph G k).n + 2 ≤ (G.n + 2) ^ 2 := by
    change (k + 1) * G.n + 2 ≤ (G.n + 2) ^ 2
    have h1 : (k + 1) * G.n ≤ (G.n + 1) * G.n := Nat.mul_le_mul_right G.n (by omega)
    have h2 : (G.n + 2) ^ 2 = (G.n + 1) * G.n + 3 * G.n + 4 := by ring
    omega
  have hn_pow : ((csrLayeredGraph G k).n + 2) ^ 6 ≤ (G.n + 2) ^ 12 := by
    calc ((csrLayeredGraph G k).n + 2) ^ 6
        ≤ ((G.n + 2) ^ 2) ^ 6 := Nat.pow_le_pow_left hn_le 6
      _ = (G.n + 2) ^ 12 := by ring
  have hw_pow : ((csrLayeredGraph G k).maxWeight + 2) ^ 6 ≤ (G.maxWeight + 2) ^ 12 := by
    calc ((csrLayeredGraph G k).maxWeight + 2) ^ 6
        ≤ (G.maxWeight + 2) ^ 6 := Nat.pow_le_pow_left (by omega) 6
      _ ≤ (G.maxWeight + 2) ^ 12 := Nat.pow_le_pow_right (by omega) (by omega)
  exact lt_of_le_of_lt (Nat.mul_le_mul hn_pow hw_pow) hfit

/-- For `k ≤ n`, `⌈log₂ ((k + 1) n + 2)⌉ ≤ 2 ⌈log₂ (n + 2)⌉`. -/
theorem lg_layered_le {n k : ℕ} (hk : k ≤ n) : lg ((k + 1) * n) ≤ 2 * lg n := by
  unfold lg
  rw [Nat.clog_le_iff_le_pow (by norm_num)]
  have h1 : (k + 1) * n + 2 ≤ (n + 2) ^ 2 := by
    have hkn : (k + 1) * n ≤ (n + 1) * n := Nat.mul_le_mul_right n (by omega)
    have hexp : (n + 2) ^ 2 = (n + 1) * n + 3 * n + 4 := by ring
    omega
  have h2 : n + 2 ≤ 2 ^ Nat.clog 2 (n + 2) := Nat.le_pow_clog (by norm_num) (n + 2)
  calc (k + 1) * n + 2 ≤ (n + 2) ^ 2 := h1
    _ ≤ (2 ^ Nat.clog 2 (n + 2)) ^ 2 := Nat.pow_le_pow_left h2 2
    _ = 2 ^ (2 * Nat.clog 2 (n + 2)) := by rw [← Nat.pow_mul, Nat.mul_comm]

/-- `nonnegSSSPCost (csrLayeredGraph G k) ≤ 2 * lemma55Cost G k` when `k ≤ G.n`. -/
theorem nonnegSSSPCost_layered_le {G : Graph} (hG : G.IsValid) {k : ℕ} (hk : k ≤ G.n) :
    nonnegSSSPCost (csrLayeredGraph G k) ≤ 2 * lemma55Cost G k := by
  unfold nonnegSSSPCost lemma55Cost
  have hsame := sameGraph_csrLayeredGraph hG k
  have hm_le : (csrLayeredGraph G k).m ≤ (k + 1) * G.m := by
    rw [hsame.m]; exact layeredGraph_m_le G k
  have hnm_le : (csrLayeredGraph G k).n + (csrLayeredGraph G k).m + 1 ≤
      (k + 1) * (G.n + G.m + 1) := by
    change (k + 1) * G.n + (csrLayeredGraph G k).m + 1 ≤ (k + 1) * (G.n + G.m + 1)
    have hexp : (k + 1) * (G.n + G.m + 1) = (k + 1) * G.n + (k + 1) * G.m + (k + 1) := by ring
    omega
  have hlg : lg (csrLayeredGraph G k).n ≤ 2 * lg G.n := lg_layered_le hk
  calc ((csrLayeredGraph G k).n + (csrLayeredGraph G k).m + 1) * lg (csrLayeredGraph G k).n
      ≤ ((k + 1) * (G.n + G.m + 1)) * (2 * lg G.n) := Nat.mul_le_mul hnm_le hlg
    _ = 2 * ((k + 1) * (G.n + G.m + 1) * lg G.n) := by ring

/-! ### `DistWord` minimum and layer-minimum reduction -/

/-- Minimum of two `DistWord`s: `0` stands for `+∞`, and `encInt z + 1` stands for `z : ℤ`. -/
def minDistWordVal (a b : ℕ) : ℕ :=
  if a = 0 then b
  else if b = 0 then a
  else if decInt (a - 1) < decInt (b - 1) then a else b

theorem distWord_minDistWordVal {x y : EReal} {a b : ℕ}
    (hx : DistWord x a) (hy : DistWord y b) :
    DistWord (min x y) (minDistWordVal a b) := by
  rcases hx with ⟨rfl, rfl⟩ | ⟨zx, rfl, rfl⟩
  · simp only [min_top_left, minDistWordVal, ↓reduceIte]; exact hy
  · rcases hy with ⟨rfl, rfl⟩ | ⟨zy, rfl, rfl⟩
    · simp only [min_top_right, minDistWordVal, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        ↓reduceIte]
      exact Or.inr ⟨zx, rfl, rfl⟩
    · simp only [minDistWordVal, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, decInt_encInt]
      by_cases hlt : zx < zy
      · simp only [hlt, ↓reduceIte]
        have hle : ((zx : ℝ) : EReal) ≤ ((zy : ℝ) : EReal) :=
          EReal.coe_le_coe_iff.mpr (by exact_mod_cast le_of_lt hlt)
        rw [min_eq_left hle]
        exact Or.inr ⟨zx, rfl, rfl⟩
      · simp only [hlt, ↓reduceIte]
        have hle : ((zy : ℝ) : EReal) ≤ ((zx : ℝ) : EReal) :=
          EReal.coe_le_coe_iff.mpr (by exact_mod_cast (show zy ≤ zx by omega))
        rw [min_eq_right hle]
        exact Or.inr ⟨zy, rfl, rfl⟩

/-- Layer-minimum `DistWord` list after folding layers `0, …, t - 1` of `ds'`. -/
def layerMinList (n : ℕ) (ds' : List ℕ) : ℕ → List ℕ
  | 0 => List.replicate n 0
  | t + 1 => (List.range n).map fun u =>
      minDistWordVal ((layerMinList n ds' t).getD u 0) (ds'.getD (t * n + u) 0)

@[simp, sep_len] theorem length_layerMinList (n : ℕ) (ds' : List ℕ) (t : ℕ) :
    (layerMinList n ds' t).length = n := by
  cases t <;> simp [layerMinList]

private theorem foldr_min_append_singleton (l : List EReal) (x : EReal) :
    (l ++ [x]).foldr min ⊤ = min (l.foldr min ⊤) x := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.cons_append, List.foldr_cons, ih, min_assoc]

theorem distWord_layerMinList {n : ℕ} {d' : ℕ → EReal} {ds' : List ℕ} (t : ℕ)
    (hds : ∀ i < t, ∀ u < n, DistWord (d' (layerVertex n i u)) (ds'.getD (i * n + u) 0)) :
    ∀ u < n, DistWord (((List.range t).map fun i => d' (layerVertex n i u)).foldr min ⊤)
      ((layerMinList n ds' t).getD u 0) := by
  induction t with
  | zero =>
    intro u hu
    simp only [List.range_zero, List.map_nil, List.foldr_nil, layerMinList]
    rw [List.getD_eq_getElem _ _ (by simp; exact hu), List.getElem_replicate]
    exact Or.inl ⟨rfl, rfl⟩
  | succ t ih =>
    intro u hu
    have hprev := ih (fun i hi => hds i (Nat.lt_succ_of_lt hi)) u hu
    have hcur := hds t (Nat.lt_succ_self t) u hu
    rw [List.range_succ, List.map_append, List.map_singleton, foldr_min_append_singleton]
    have hget : (layerMinList n ds' (t + 1)).getD u 0 =
        minDistWordVal ((layerMinList n ds' t).getD u 0) (ds'.getD (t * n + u) 0) := by
      rw [List.getD_eq_getElem _ _ (by simp; exact hu)]
      simp [layerMinList]
    rw [hget]
    exact distWord_minDistWordVal hprev hcur

/-- Correctness of `layerMinList G.n ds' (k + 1)` via `layeredGraph_min_dist_eq` (Lemma 5.5). -/
theorem isDistList_layerMinList {G : Graph} (hG : G.IsValid)
    (hno : ∀ c, ¬ G.IsNegCycle c) {s k : ℕ} (hs : s < G.n)
    (hneg : ∀ v p, G.IsShortestPath s v p → G.negCount p ≤ k)
    {ds' : List ℕ} (hds' : IsDistList (csrLayeredGraph G k) s ds') :
    IsDistList G s (layerMinList G.n ds' (k + 1)) := by
  have hsame := sameGraph_csrLayeredGraph hG k
  have hG'valid : (csrLayeredGraph G k).IsValid := hsame.isValid.mpr (layeredGraph_isValid hG k)
  refine ⟨length_layerMinList G.n ds' (k + 1), fun u hu => ?_⟩
  have hmin := distWord_layerMinList (n := G.n)
    (d' := (layeredGraph G k).dist (layerVertex G.n 0 s)) (ds' := ds') (k + 1) ?_ u hu
  · change DistWord (lemma55MinDist G k ((layeredGraph G k).dist (layerVertex G.n 0 s)) u) _ at hmin
    rw [layeredGraph_min_dist_eq hG hno hs hu (hneg u)] at hmin
    exact hmin
  · intro i hi v hv
    have hlt : i * G.n + v < (csrLayeredGraph G k).n := layerVertex_lt hi hv
    have hdv := hds'.2 (i * G.n + v) hlt
    have hdist_eq : (csrLayeredGraph G k).dist s (i * G.n + v) =
        (layeredGraph G k).dist (layerVertex G.n 0 s) (layerVertex G.n i v) := by
      rw [hsame.dist hG'valid]
      simp [layerVertex]
    rwa [hdist_eq] at hdv

private theorem minDistWordVal_mem (a b : ℕ) :
    minDistWordVal a b = a ∨ minDistWordVal a b = b := by
  unfold minDistWordVal
  split_ifs <;> simp

/-- Regardless of whether `G` has negative cycles or shortest paths with `> k` negative edges,
`layerMinList G.n ds' (k + 1)` always satisfies `IsDistShape G` whenever `ds'` holds the
distances from `s` in `csrLayeredGraph G k` (for `k ≤ G.n`). -/
theorem isDistShape_layerMinList {G : Graph} (hG : G.IsValid) {s k : ℕ} (hk : k ≤ G.n)
    {ds' : List ℕ} (hds' : IsDistList (csrLayeredGraph G k) s ds') :
    IsDistShape G (layerMinList G.n ds' (k + 1)) := by
  have hsame := sameGraph_csrLayeredGraph hG k
  have hG'valid : (csrLayeredGraph G k).IsValid := hsame.isValid.mpr (layeredGraph_isValid hG k)
  have haux : ∀ t ≤ k + 1, ∀ u < G.n,
      (layerMinList G.n ds' t).getD u 0 = 0 ∨
      ∃ z : ℤ, z.natAbs ≤ (G.n + 1) ^ 2 * (G.maxWeight + 1) ∧
        (layerMinList G.n ds' t).getD u 0 = encInt z + 1 := by
    intro t ht
    induction t with
    | zero =>
      intro u hu
      left
      simp only [layerMinList]
      rw [List.getD_eq_getElem _ _ (by simp; exact hu), List.getElem_replicate]
    | succ t ih =>
      intro u hu
      have hget : (layerMinList G.n ds' (t + 1)).getD u 0 =
          minDistWordVal ((layerMinList G.n ds' t).getD u 0) (ds'.getD (t * G.n + u) 0) := by
        rw [List.getD_eq_getElem _ _ (by simp; exact hu)]
        simp [layerMinList]
      rw [hget]
      rcases minDistWordVal_mem ((layerMinList G.n ds' t).getD u 0) (ds'.getD (t * G.n + u) 0)
        with h1 | h2
      · rw [h1]; exact ih (by omega) u hu
      · rw [h2]
        have hlt : t * G.n + u < (csrLayeredGraph G k).n := layerVertex_lt (by omega) hu
        have hdv := hds'.2 (t * G.n + u) hlt
        have hdist_eq : (csrLayeredGraph G k).dist s (t * G.n + u) =
            (layeredGraph G k).dist (layerVertex G.n 0 s) (layerVertex G.n t u) := by
          rw [hsame.dist hG'valid]
          simp [layerVertex]
        rw [hdist_eq] at hdv
        exact distWord_layered_shape hG hk hdv
  exact ⟨length_layerMinList G.n ds' (k + 1), haux (k + 1) le_rfl⟩

/-! ### Procedures for layer minimums -/

/-- Minimum of two `DistWord`s using `zLt`. -/
wram_def minDistWord (zLtP : ℕ) (a, b) {
  if a == 0 {
    return b
  } else {
    if b == 0 {
      return a
    } else {
      lt := zLtP(a - 1, b - 1)
      if lt {
        return a
      } else {
        return b
      }
    }
  }
}

def minDistWordSpec (w : ℕ) : Spec (ℕ × ℕ) where
  pre := fun (a, b) args => ⌜args = [a, b] ∧ 2 < 2 ^ w⌝
  post := fun (a, b) args v => ⌜args = [a, b] ∧ v = minDistWordVal a b⌝

theorem minDistWord_meets {w : ℕ} {p : Program} {f zLtP : ℕ}
    (hp : p.procs[f]? = some (minDistWord zLtP))
    (hlt : Meets w p zLtP ((zLtSpec w).withCost fun _ _ => 30)) :
    Meets w p f ((minDistWordSpec w).withCost fun _ _ => 65) := by
  sep_enter ⟨a, b⟩ with hw
  sep_step
  · sep_run
    simp [minDistWordVal, hcond]
  · sep_step
    · sep_run
      simp [minDistWordVal, hcond, hcond_1]
    · have ha_enc : a - 1 = encInt (decInt (a - 1)) := (encInt_decInt _).symm
      have hb_enc : b - 1 = encInt (decInt (b - 1)) := (encInt_decInt _).symm
      sep_step from (decInt (a - 1), decInt (b - 1))
      sep_run
      · unfold minDistWordVal
        simp only [hcond, hcond_1, ↓reduceIte]
        have hlt' : decInt (a - 1) < decInt (b - 1) := by
          rw [hlt_1] at hcond_2; split_ifs at hcond_2 with h <;> omega
        simp only [hlt', ↓reduceIte]
      · unfold minDistWordVal
        simp only [hcond, hcond_1, ↓reduceIte]
        have hlt' : ¬ decInt (a - 1) < decInt (b - 1) := by
          rw [hlt_1] at hcond_2; split_ifs at hcond_2 with h; omega
        simp only [hlt', ↓reduceIte]

/-- One pass over vertices `0 .. n - 1`: fold layer `t` (`base = t * n`) into `dsOut`. -/
wram_def minLayerPass (minP : ℕ) (dsLayerAddr, dsOutAddr, n, base) {
  for u in 0 .. n {
    cur := mem[dsOutAddr + u]
    cand := mem[dsLayerAddr + base + u]
    m := minP(cur, cand)
    mem[dsOutAddr + u] := m
  }
  return 0
}

def minLayerPassSpec (w : ℕ) : Spec (ℕ × List ℕ × ℕ) where
  pre := fun (n, ds', t) args => ⨆ (lAddr : ℕ) (oAddr : ℕ),
    ⌜args = [lAddr, oAddr, n, t * n] ∧ (t + 1) * n ≤ ds'.length ∧ 2 < 2 ^ w⌝ *
      Assn.list lAddr ds' * Assn.list oAddr (layerMinList n ds' t)
  post := fun (n, ds', t) args v => ⨆ (lAddr : ℕ) (oAddr : ℕ),
    ⌜args = [lAddr, oAddr, n, t * n] ∧ v = 0⌝ *
      Assn.list lAddr ds' * Assn.list oAddr (layerMinList n ds' (t + 1))

theorem minLayerPass_meets {w : ℕ} {p : Program} {f minP : ℕ}
    (hp : p.procs[f]? = some (minLayerPass minP))
    (hmin : Meets w p minP ((minDistWordSpec w).withCost fun _ _ => 65)) :
    Meets w p f ((minLayerPassSpec w).withCost fun x _ => 115 * x.1 + 25) := by
  sep_enter ⟨n, ds', t⟩ with hds_len hw
  have hinit : layerMinList n ds' t =
      (layerMinList n ds' (t + 1)).take 0 ++ (layerMinList n ds' t).drop 0 := by simp
  sep_apply (congrArg (Assn.list oAddr) hinit)
  sep_for (fun u (tmp : ℕ × ℕ × ℕ) =>
      ⟨[lAddr, oAddr, n, t * n, u, tmp.1, tmp.2.1, tmp.2.2],
       u ≤ n, 105 * (n - u) + 5,
       [Assn.list lAddr ds',
        Assn.list oAddr ((layerMinList n ds' (t + 1)).take u ++ (layerMinList n ds' t).drop u)]⟩)
    with ⟨cur, cand, m⟩
  · have hidx_l : t * n + u < ds'.length := by
      have h1 : (t + 1) * n = t * n + n := by ring
      omega
    have hcur_get : ((layerMinList n ds' (t + 1)).take u ++
          (layerMinList n ds' t).drop u)[u]'(by simp; omega) =
        (layerMinList n ds' t).getD u 0 := by
      rw [getElem_take_append_drop (by simp; omega) (by simp),
        List.getD_eq_getElem _ _ (by simp; exact hhi)]
    have hcand_get : ds'[t * n + u]'hidx_l = ds'.getD (t * n + u) 0 :=
      (List.getD_eq_getElem _ _ hidx_l).symm
    sep_step
    have hcur_eq : cur_1 = (layerMinList n ds' t).getD u 0 := by rw [hcur_1]; exact hcur_get
    subst hcur_eq
    sep_step
    have hcand_eq : cand_1 = ds'.getD (t * n + u) 0 := by rw [hcand_1]; exact hcand_get
    subst hcand_eq
    sep_step from ((layerMinList n ds' t).getD u 0, ds'.getD (t * n + u) 0)
    sep_run
    rw [hm_1]
    have hval : (layerMinList n ds' (t + 1))[u]'(by simp; exact hhi) =
        minDistWordVal ((layerMinList n ds' t).getD u 0) (ds'.getD (t * n + u) 0) := by
      simp [layerMinList]
    rw [← hval]
    exact set_take_append_drop (by simp; exact hhi) (by simp) (by simp)
  · sep_run
    rw [List.take_of_length_le (by simp), List.drop_of_length_le (by simp), List.append_nil]

/-- Compute `layerMinList n ds' (k + 1)` into `dsOutAddr` (initially zeroed). -/
wram_def minLayerDists (passP : ℕ) (dsLayerAddr, dsOutAddr, n, k) {
  base := 0
  for t in 0 .. k + 1 {
    x := passP(dsLayerAddr, dsOutAddr, n, base)
    base := base + n
  }
  return 0
}

def minLayerDistsSpec (w : ℕ) : Spec (ℕ × List ℕ × ℕ) where
  pre := fun (n, ds', k) args => ⨆ (lAddr : ℕ) (oAddr : ℕ),
    ⌜args = [lAddr, oAddr, n, k] ∧ (k + 1) * n = ds'.length ∧
      2 < 2 ^ w ∧ (k + 1) * n < 2 ^ w ∧ k + 1 < 2 ^ w⌝ *
      Assn.list lAddr ds' * Assn.list oAddr (List.replicate n 0)
  post := fun (n, ds', k) args v => ⨆ (lAddr : ℕ) (oAddr : ℕ),
    ⌜args = [lAddr, oAddr, n, k] ∧ v = 0⌝ *
      Assn.list lAddr ds' * Assn.list oAddr (layerMinList n ds' (k + 1))

theorem minLayerDists_meets {w : ℕ} {p : Program} {f passP : ℕ}
    (hp : p.procs[f]? = some (minLayerDists passP))
    (hpass : Meets w p passP ((minLayerPassSpec w).withCost fun x _ => 115 * x.1 + 25)) :
    Meets w p f ((minLayerDistsSpec w).withCost fun x _ => 120 * (x.2.2 + 1) * (x.1 + 1) + 30) := by
  sep_enter ⟨n, ds', k⟩ with hds_len hw hn' hk1
  have h0 : List.replicate n 0 = layerMinList n ds' 0 := rfl
  sep_apply (congrArg (Assn.list oAddr) h0)
  sep_step
  sep_for (fun t (x : ℕ) =>
      ⟨[lAddr, oAddr, n, k, t * n, t, x],
       t ≤ k + 1, (115 * n + 60) * (k + 1 - t) + 10,
       [Assn.list lAddr ds', Assn.list oAddr (layerMinList n ds' t)]⟩) with x
  · have htle : (t + 1) * n ≤ ds'.length := by
      rw [← hds_len]; exact Nat.mul_le_mul_right n hhi
    have hnext_eq : t * n + n = (t + 1) * n := by ring
    have hnext_lt : (t + 1) * n < 2 ^ w := lt_of_le_of_lt (Nat.mul_le_mul_right n hhi) hn'
    sep_step from (n, ds', t)
    sep_run
  · sep_run

/-! ### Main procedure: `lemma55` -/

/-- **Lemma 5.5** (Section 5.1, Appendix A, with the Lemma 5.4 fix): builds `csrLayeredGraph G k`,
runs Lemma 5.4 from `s_1 = s`, takes `min_{0 ≤ i ≤ k}` across layers into `h`, and returns
`h + lemma55Space G.n G.m k`. -/
wram_def lemma55 (buildP f54P minP sp55P : ℕ) (o, b, wt, n, m, s, k, h) {
  k1 := k + 1
  n1 := k1 * n
  m1 := k1 * m
  oOut := h + n
  bOut := oOut + n1 + 1
  wtOut := bOut + m1
  h54 := wtOut + m1
  mPrime := buildP(o, b, wt, oOut, bOut, wtOut, n, k)
  x := f54P(oOut, bOut, wtOut, n1, mPrime, s, h54)
  x := minP(h54, h, n, k)
  v := sp55P(h, n, m, k)
  return v
}

/-- Split `Assn.free h (lemma55Space n m k)` into the regions used by `lemma55`. -/
private theorem lemma55_free_split (h n m k m' : ℕ) (hm' : m' ≤ (k + 1) * m) :
    Assn.free h (lemma55Space n m k) ≤
      Assn.list h (List.replicate n 0) *
      Assn.list (h + n) (List.replicate ((k + 1) * n + 1) 0) *
      Assn.list (h + n + (k + 1) * n + 1) (List.replicate ((k + 1) * m) 0) *
      Assn.list (h + n + (k + 1) * n + 1 + (k + 1) * m) (List.replicate ((k + 1) * m) 0) *
      Assn.free (h + n + (k + 1) * n + 1 + 2 * ((k + 1) * m))
        (lemma54Space ((k + 1) * n) m') * Assn.gc := by
  set L1 := n + ((k + 1) * n + 1) + (k + 1) * m + (k + 1) * m
  have hL1_le : L1 ≤ 128 * (k + 1) * (n + m + 1) := by
    have hn_le : n ≤ (k + 1) * n := Nat.le_mul_of_pos_left n (by omega)
    have hexp : 128 * (k + 1) * (n + m + 1) =
        128 * ((k + 1) * n) + 128 * ((k + 1) * m) + 128 * (k + 1) := by ring
    dsimp only [L1]; omega
  have hsp54_le : lemma54Space ((k + 1) * n) m' ≤ lemma54Space ((k + 1) * n) ((k + 1) * m) :=
    lemma54Space_mono le_rfl hm'
  have htot_le : L1 + lemma54Space ((k + 1) * n) m' ≤ lemma55Space n m k := by
    unfold lemma55Space; omega
  set pad := lemma55Space n m k - (L1 + lemma54Space ((k + 1) * n) m')
  have htot : lemma55Space n m k = L1 + lemma54Space ((k + 1) * n) m' + pad := by omega
  rw [htot, Assn.free_add', Assn.free_add']
  have h1 : Assn.free h L1 =
      Assn.list h (List.replicate n 0) *
      Assn.list (h + n) (List.replicate ((k + 1) * n + 1) 0) *
      Assn.list (h + n + (k + 1) * n + 1) (List.replicate ((k + 1) * m) 0) *
      Assn.list (h + n + (k + 1) * n + 1 + (k + 1) * m) (List.replicate ((k + 1) * m) 0) := by
    unfold Assn.free
    have hL1_eq : L1 = n + (((k + 1) * n + 1) + ((k + 1) * m + (k + 1) * m)) := by
      dsimp only [L1]; omega
    rw [hL1_eq, list_replicate_split h n _,
      list_replicate_split (h + n) ((k + 1) * n + 1) _,
      list_replicate_split (h + n + ((k + 1) * n + 1)) ((k + 1) * m) ((k + 1) * m)]
    have ha1 : h + n + ((k + 1) * n + 1) = h + n + (k + 1) * n + 1 := by omega
    rw [ha1]
    simp only [mul_assoc]
  have h2 : h + L1 = h + n + (k + 1) * n + 1 + 2 * ((k + 1) * m) := by dsimp only [L1]; omega
  rw [h1, h2]
  sep_entail

/-- Explicit-constant version of `lemma55_meetsO` (uniform in the word size `w`). -/
theorem lemma55_meets {w : ℕ} {p : Program} {f buildP f54P minP sp55P K54 : ℕ}
    (hp : p.procs[f]? = some (lemma55 buildP f54P minP sp55P))
    (hbuild : Meets w p buildP ((buildLayeredGraphSpec w).withCost fun x _ =>
      100 * (x.2 + 1) * (x.1.n + x.1.m + 1) + 50))
    (h54M : Meets w p f54P ((lemma54Spec w).withCost fun x _ => K54 * nonnegSSSPCost x.1))
    (hmin : Meets w p minP ((minLayerDistsSpec w).withCost fun x _ =>
      120 * (x.2.2 + 1) * (x.1 + 1) + 30))
    (hsp55 : Meets w p sp55P ((addLemma55SpaceSpec w).withCost fun _ _ =>
      25 * sccWordConst + 110)) :
    Meets w p f ((lemma55Spec w).withCost fun x _ =>
      (2 * K54 + 25 * sccWordConst + 700) * lemma55Cost x.1 x.2.2.1) := by
  sep_enter ⟨G, s, k, r⟩ with hG hs hk hfit hsp
  set G' := csrLayeredGraph G k
  have hsame := sameGraph_csrLayeredGraph hG k
  have hG'valid : G'.IsValid := hsame.isValid.mpr (layeredGraph_isValid hG k)
  have hm'_le : G'.m ≤ (k + 1) * G.m := by rw [hsame.m]; exact layeredGraph_m_le G k
  have hG'n : G'.n = (k + 1) * G.n := rfl
  have hG'scc : ∀ e ∈ G'.edges, e.2.1 ∈ G'.scc e.1 → 0 ≤ e.2.2 := by
    intro e he hscc_e
    rw [hsame.scc] at hscc_e
    exact layeredGraph_scc_edges_nonneg hG k e (hsame.2.mem_iff.mp he) hscc_e
  have hs' : s < G'.n := by
    have : G.n ≤ (k + 1) * G.n := Nat.le_mul_of_pos_left G.n (by omega)
    omega
  have hG'fit : WordFits lemma54Fit G' w := lemma55_wordFits_layered hG hk hfit
  have hw2 : 2 < 2 ^ w := wordFits_two_lt (by unfold lemma55Fit; omega) hfit
  have hk1_lt : k + 1 < 2 ^ w := by
    have : k + 1 ≤ 128 * (k + 1) * (G.n + G.m + 1) := by
      calc k + 1 = 1 * (k + 1) * 1 := by ring
        _ ≤ 128 * (k + 1) * (G.n + G.m + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (by omega)
    unfold lemma55Space at hsp; omega
  have hn1_lt : (k + 1) * G.n < 2 ^ w := by
    have : (k + 1) * G.n ≤ 128 * (k + 1) * (G.n + G.m + 1) := by
      calc (k + 1) * G.n = 1 * (k + 1) * G.n := by ring
        _ ≤ 128 * (k + 1) * (G.n + G.m + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (by omega)
    unfold lemma55Space at hsp; omega
  have hm1_lt : (k + 1) * G.m < 2 ^ w := by
    have : (k + 1) * G.m ≤ 128 * (k + 1) * (G.n + G.m + 1) := by
      calc (k + 1) * G.m = 1 * (k + 1) * G.m := by ring
        _ ≤ 128 * (k + 1) * (G.n + G.m + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (by omega)
    unfold lemma55Space at hsp; omega
  have hsp_54 : h + G.n + (k + 1) * G.n + 1 + (k + 1) * G.m + (k + 1) * G.m +
      lemma54Space G'.n G'.m < 2 ^ w := by
    have hsp54_le : lemma54Space G'.n G'.m ≤ lemma54Space ((k + 1) * G.n) ((k + 1) * G.m) :=
      lemma54Space_mono le_rfl hm'_le
    have hn_le : G.n ≤ (k + 1) * G.n := Nat.le_mul_of_pos_left G.n (by omega)
    have hexp : 128 * (k + 1) * (G.n + G.m + 1) =
        128 * ((k + 1) * G.n) + 128 * ((k + 1) * G.m) + 128 * (k + 1) := by ring
    unfold lemma55Space at hsp; omega
  sep_apply lemma55_free_split h G.n G.m k G'.m hm'_le
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  subst hn1; subst hm1; subst hbOut; subst hh54
  sep_step from (G, k)
  have hfree_54 : Assn.free (h + G.n + (k + 1) * G.n + 1 + 2 * ((k + 1) * G.m))
        (lemma54Space ((k + 1) * G.n) G'.m) =
      Assn.free (h + G.n + (k + 1) * G.n + 1 + (k + 1) * G.m + (k + 1) * G.m)
        (lemma54Space G'.n G'.m) *
      Assn.tank (h + G.n + (k + 1) * G.n + 1 + (k + 1) * G.m + (k + 1) * G.m +
        lemma54Space G'.n G'.m) 0 := by
    rw [hG'n, show h + G.n + (k + 1) * G.n + 1 + 2 * ((k + 1) * G.m) =
        h + G.n + (k + 1) * G.n + 1 + (k + 1) * G.m + (k + 1) * G.m by omega]
    rw [Assn.tank, Assn.free_zero, Nat.cast_zero, Assn.credits_zero, one_mul, mul_one]
  sep_apply hfree_54
  sep_step from (G', s, 0) with _ _ hds'_shape hds'_imp
  have hds' : IsDistList G' s ds := hds'_imp hG'scc
  have hds'_len : (k + 1) * G.n = ds.length := hds'.1.symm
  sep_step from (G.n, ds, k)
  sep_step from (h, G.n, G.m, k)
  sep_run
  · have hlg : 1 ≤ lg G.n := one_le_lg G.n
    have h54_cost : nonnegSSSPCost G' ≤ 2 * lemma55Cost G k := nonnegSSSPCost_layered_le hG hk
    have hbase_le : (k + 1) * (G.n + G.m + 1) ≤ lemma55Cost G k := by
      unfold lemma55Cost; exact Nat.le_mul_of_pos_right _ (by omega)
    have hkn_le : (k + 1) * (G.n + 1) ≤ lemma55Cost G k := by
      have : (k + 1) * (G.n + 1) ≤ (k + 1) * (G.n + G.m + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    have h1_le : 1 ≤ lemma55Cost G k := by
      have : 1 ≤ (k + 1) * (G.n + G.m + 1) :=
        Nat.mul_pos (by omega) (by omega)
      omega
    have htot :
        (100 * (k + 1) * (G.n + G.m + 1) + 50) + K54 * nonnegSSSPCost G' +
          (120 * (k + 1) * (G.n + 1) + 30) + (25 * sccWordConst + 110) + 200 ≤
        (2 * K54 + 25 * sccWordConst + 700) * lemma55Cost G k := by
      have hk54 : K54 * nonnegSSSPCost G' ≤ (2 * K54) * lemma55Cost G k := by
        calc K54 * nonnegSSSPCost G'
            ≤ K54 * (2 * lemma55Cost G k) := Nat.mul_le_mul_left K54 h54_cost
          _ = (2 * K54) * lemma55Cost G k := by ring
      have hsc : 25 * sccWordConst ≤ 25 * sccWordConst * lemma55Cost G k :=
        Nat.le_mul_of_pos_right _ (by omega)
      have hb1 : 100 * (k + 1) * (G.n + G.m + 1) ≤ 100 * lemma55Cost G k := by
        rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 100 hbase_le
      have hb2 : 120 * (k + 1) * (G.n + 1) ≤ 120 * lemma55Cost G k := by
        rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 120 hkn_le
      have hexp : (2 * K54 + 25 * sccWordConst + 700) * lemma55Cost G k =
          (2 * K54) * lemma55Cost G k + 25 * sccWordConst * lemma55Cost G k +
          700 * lemma55Cost G k := by ring
      omega
    have hz := Int.ofNat_le.mpr htot
    push_cast at hz ⊢
    wr_linarith
  · exact isDistShape_layerMinList hG hk hds'
  · intro hno hneg; exact isDistList_layerMinList hG hno hs hneg hds'

/-- **Lemma 5.5** (Section 5.1, Appendix A): `lemma55` meets `lemma55Spec` with cost `lemma55Cost`,
given a procedure meeting `lemma54Spec` with cost `nonnegSSSPCost`. -/
theorem lemma55_meetsO {w : ℕ} {p : Program} {f buildP f54P minP sp55P : ℕ}
    (hp : p.procs[f]? = some (lemma55 buildP f54P minP sp55P))
    (hbuild : Meets w p buildP ((buildLayeredGraphSpec w).withCost fun x _ =>
      100 * (x.2 + 1) * (x.1.n + x.1.m + 1) + 50))
    (h54 : MeetsO w p f54P (lemma54Spec w) fun x _ => nonnegSSSPCost x.1)
    (hmin : Meets w p minP ((minLayerDistsSpec w).withCost fun x _ =>
      120 * (x.2.2 + 1) * (x.1 + 1) + 30))
    (hsp55 : Meets w p sp55P ((addLemma55SpaceSpec w).withCost fun _ _ =>
      25 * sccWordConst + 110)) :
    MeetsO w p f (lemma55Spec w) fun x _ => lemma55Cost x.1 x.2.2.1 := by
  obtain ⟨K54, h54M⟩ := h54
  exact ⟨_, lemma55_meets hp hbuild h54M hmin hsp55⟩

/-! ### Module -/

/-- The Lemma 5.5 module. Depends on `lemma54Mod` (`"lemma54"`, `"addLemma54Space"`) and
`signedIntMod` (`"zLt"`). -/
def lemma55Mod : Module String := ⟨[
  ("addLemma55Space", fun idx => addLemma55Space (idx "addLemma54Space")),
  ("buildLayerVertex", fun _ => buildLayerVertex),
  ("buildLayer", fun idx => buildLayer (idx "buildLayerVertex")),
  ("fewNegBuildLayeredGraph", fun idx => buildLayeredGraph (idx "buildLayer")),
  ("minDistWord", fun idx => minDistWord (idx "zLt")),
  ("minLayerPass", fun idx => minLayerPass (idx "minDistWord")),
  ("minLayerDists", fun idx => minLayerDists (idx "minLayerPass")),
  ("lemma55", fun idx =>
    lemma55 (idx "fewNegBuildLayeredGraph") (idx "lemma54")
      (idx "minLayerDists") (idx "addLemma55Space"))
]⟩

theorem lemma55Mod_noRand : lemma55Mod.NoRand := by wram_no_rand

/-- Explicit-constant version of `lemma55Mod_meets` (uniform in the word size `w`). -/
theorem lemma55Mod_meets_const {w : ℕ} {p : Program} {idx : String → ℕ} {Kdij : ℕ}
    (h55 : lemma55Mod.Placed p idx)
    (h54 : lemma54Mod.Placed p idx)
    (hscc : sccMod.Placed p idx)
    (hrun : p.HasAt (idx "sccRunner") (runner sccWramProg sccWordConst (idx "sccRunner")))
    (ha : arrayMod.Placed p idx)
    (hwo : weightOpsMod.Placed p idx)
    (hs : signedIntMod.Placed p idx)
    (hdij : Meets w p (idx "dijNonnegSSSP")
      ((nonnegSSSPSpec w).withCost fun x _ => Kdij * nonnegSSSPCost x.1)) :
    Meets w p (idx "lemma55") ((lemma55Spec w).withCost fun x _ =>
      (2 * (lemma54PrepConst + Kdij + 25 * sccWordConst + 300) + 25 * sccWordConst + 700) *
        lemma55Cost x.1 x.2.2.1) := by
  have h54M := lemma54Mod_meets_const h54 hscc hrun ha hwo hs hdij
  have hpow := h54.get (n := "powSccConst") (b := fun _ => powConst sccWordConst)
    (by simp [lemma54Mod])
  have hsp54 := h54.get (n := "addLemma54Space")
    (b := fun idx => addLemma54Space (idx "powSccConst")) (by simp [lemma54Mod])
  have hsp55 := h55.get (n := "addLemma55Space")
    (b := fun idx => addLemma55Space (idx "addLemma54Space")) (by simp [lemma55Mod])
  have hbv := h55.get (n := "buildLayerVertex") (b := fun _ => buildLayerVertex)
    (by simp [lemma55Mod])
  have hbl := h55.get (n := "buildLayer")
    (b := fun idx => buildLayer (idx "buildLayerVertex")) (by simp [lemma55Mod])
  have hbg := h55.get (n := "fewNegBuildLayeredGraph")
    (b := fun idx => buildLayeredGraph (idx "buildLayer")) (by simp [lemma55Mod])
  have hmw := h55.get (n := "minDistWord")
    (b := fun idx => minDistWord (idx "zLt")) (by simp [lemma55Mod])
  have hmp := h55.get (n := "minLayerPass")
    (b := fun idx => minLayerPass (idx "minDistWord")) (by simp [lemma55Mod])
  have hmd := h55.get (n := "minLayerDists")
    (b := fun idx => minLayerDists (idx "minLayerPass")) (by simp [lemma55Mod])
  have hl55 := h55.get (n := "lemma55")
    (b := fun idx => lemma55 (idx "fewNegBuildLayeredGraph") (idx "lemma54")
      (idx "minLayerDists") (idx "addLemma55Space")) (by simp [lemma55Mod])
  have hzLt := hs.get (n := "zLt") (b := fun _ => zLt) (by simp [signedIntMod])
  exact lemma55_meets hl55
    (buildLayeredGraph_meets hbg (buildLayer_meets hbl (buildLayerVertex_meets hbv)))
    h54M
    (minLayerDists_meets hmd (minLayerPass_meets hmp (minDistWord_meets hmw (zLt_meets hzLt))))
    (addLemma55Space_meets hsp55 (addLemma54Space_meets hsp54 (powConst_meets hpow)))

/-- In every program placing `lemma55Mod`, `lemma54Mod`, `sccMod`, `sccRunnerMod` (as `HasAt`),
`arrayMod`, `weightOpsMod`, `signedIntMod`, and a Dijkstra procedure meeting `nonnegSSSPSpec` at
`idx "dijNonnegSSSP"`, `"lemma55"` meets `lemma55Spec` with cost `lemma55Cost`. -/
theorem lemma55Mod_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (h55 : lemma55Mod.Placed p idx)
    (h54 : lemma54Mod.Placed p idx)
    (hscc : sccMod.Placed p idx)
    (hrun : p.HasAt (idx "sccRunner") (runner sccWramProg sccWordConst (idx "sccRunner")))
    (ha : arrayMod.Placed p idx)
    (hwo : weightOpsMod.Placed p idx)
    (hs : signedIntMod.Placed p idx)
    (hdij : MeetsO w p (idx "dijNonnegSSSP") (nonnegSSSPSpec w) fun x _ => nonnegSSSPCost x.1) :
    MeetsO w p (idx "lemma55") (lemma55Spec w) fun x _ => lemma55Cost x.1 x.2.2.1 := by
  obtain ⟨Kdij, hdijM⟩ := hdij
  exact ⟨_, lemma55Mod_meets_const h55 h54 hscc hrun ha hwo hs hdijM⟩

end NegSSSP.FewNeg
