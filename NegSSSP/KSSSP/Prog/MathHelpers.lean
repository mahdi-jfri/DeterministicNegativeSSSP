module

public import NegSSSP.KSSSP.Recurrence
public import NegSSSP.Spec.Programs
public import NegSSSP.Wram.SCC
import NegSSSP.Graph.Potential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Mathematical helpers for the word-RAM `kSSSP` program

This file proves the pure graph, weight, distance, and arithmetic facts used to verify the
word-RAM procedures of `NegSSSP/KSSSP/Prog/`:

* Maximum-weight bounds for restricted graphs, `posPart`, `restoreWeights`, `layeredGraph`, and
  `adjust`.
* `DistWord` inversion lemmas connecting `NegSSSP.Spec.DistWord` to `encInt`.
* `exists_sccTool_of_isTopoSCC` and `sccGraph_eq_addSource_delInterSCC`, bridging `Wram.IsTopoSCC`
  and `Wram.addSource (Wram.delInterSCC …)` to the model's `SCCTool` and `sccGraph`.
* `pathCover_precond_of_log_le_const`: per-call version of `pathCover_precond_of_log_le` using
  the explicit path-cover constant `c` and slack constant `lamC`.
* `layeredGraph_no_negCycle`: absence of negative cycles in `G''`.
* `exists_tight_pred_of_restricted` and `isSPT_of_tight_parent`: justifying any tight-edge parent
  array as a shortest-path tree of a restricted graph.
-/

@[expose] public section

namespace NegSSSP.KSSSP

open Graph NegSSSP.Spec NegSSSP.Wram

/-! ## `DistWord` helpers -/

theorem DistWord.eq_of_int {z : ℤ} {d : ℕ} (h : DistWord ((z : ℝ) : EReal) d) :
    d = encInt z + 1 := by
  rcases h with ⟨htop, _⟩ | ⟨z', hz', hd⟩
  · exact absurd htop (EReal.coe_ne_top _)
  · have hzz : z = z' := by exact_mod_cast (EReal.coe_eq_coe_iff.1 hz')
    subst hzz; exact hd

theorem DistWord.of_ne_zero {x : EReal} {d : ℕ} (h : DistWord x d) (hne : d ≠ 0) :
    ∃ z : ℤ, x = ((z : ℝ) : EReal) ∧ d = encInt z + 1 := by
  rcases h with ⟨_, h0⟩ | h'
  · exact absurd h0 hne
  · exact h'

theorem DistWord.eq_top_of_zero {x : EReal} (h : DistWord x 0) : x = ⊤ := by
  rcases h with ⟨htop, _⟩ | ⟨_, _, h0⟩
  · exact htop
  · omega

theorem DistWord.zero_of_top {d : ℕ} (h : DistWord ⊤ d) : d = 0 := by
  rcases h with ⟨_, h0⟩ | ⟨_, htop, _⟩
  · exact h0
  · exact absurd htop.symm (EReal.coe_ne_top _)

/-! ## Maximum-weight bounds -/

theorem isRestricted_maxWeight_le {G : Graph} {s : ℕ} (hR : G.IsRestricted s) :
    G.maxWeight ≤ G.n := by
  have hs : 1 ≤ G.n := by have := hR.source_lt; omega
  refine Graph.maxWeight_le fun e he => ?_
  have hb := hR.1 e he
  omega

theorem maxWeight_restoreWeights_le {H G'₀ : Graph} {π : ℕ → ℕ} (hH : H.IsValid)
    (hproj : H.posPart.IsProjection G'₀ π) :
    (restoreWeights H G'₀ π).maxWeight ≤ H.maxWeight := by
  refine Graph.maxWeight_le fun e he => ?_
  simp only [restoreWeights, List.mem_map] at he
  obtain ⟨e', he', rfl⟩ := he
  have hadj : H.Adj (π e'.1) (π e'.2.1) := adj_posPart.1 (hproj.2 e' he').1
  exact Graph.natAbs_le_maxWeight (e := (π e'.1, π e'.2.1, H.wt (π e'.1) (π e'.2.1)))
    (hH.mem_edges_of_adj hadj)

theorem maxWeight_layeredGraph_le {H G'₀ : Graph} {π rep : ℕ → ℕ} {s x : ℕ}
    (hH : H.IsValid) (hproj : H.posPart.IsProjection G'₀ π) :
    (layeredGraph H (restoreWeights H G'₀ π) π rep s x).maxWeight ≤ H.maxWeight := by
  refine Graph.maxWeight_le fun e he => ?_
  rcases (layeredGraph_mem_edges_iff H (restoreWeights H G'₀ π) π rep s x e).1 he with
    ⟨_, _, e', he', rfl⟩ | ⟨_, _, _, _, eh, heh, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩
  · exact le_trans (Graph.natAbs_le_maxWeight (e := e') he') (maxWeight_restoreWeights_le hH hproj)
  · exact Graph.natAbs_le_maxWeight (e := eh) heh
  · simp

theorem maxWeight_adjust_le {G : Graph} (hG : EdgesValid G) {φ : ℕ → ℤ} {B : ℕ}
    (hφ : ∀ v < G.n, (φ v).natAbs ≤ B) :
    (G.adjust φ).maxWeight ≤ G.maxWeight + 2 * B := by
  refine Graph.maxWeight_le fun e he => ?_
  simp only [Graph.adjust, List.mem_map] at he
  obtain ⟨e₀, he₀, rfl⟩ := he
  have hw := Graph.natAbs_le_maxWeight he₀
  have h1 := hφ e₀.1 (hG e₀ he₀).1
  have h2 := hφ e₀.2.1 (hG e₀ he₀).2
  dsimp only
  omega

/-! ## Bridging `Wram.IsTopoSCC` to `SCCTool` and `sccGraph` -/

/-- Construct a `SCCTool` whose numbering on `G` equals `fun u => comp.getD u 0`, given
`IsTopoSCC G comp`. -/
theorem exists_sccTool_of_isTopoSCC {G : Graph} (hG : G.IsValid) {comp : List ℕ}
    (hcomp : IsTopoSCC G comp) :
    ∃ scc : SCCTool, scc.comp G = fun u => comp.getD u 0 := by
  classical
  obtain ⟨scc₀⟩ := sccTool_exists
  refine ⟨⟨fun G' => if G' = G then (fun u => comp.getD u 0) else scc₀.comp G', ?_, ?_⟩, by simp⟩
  · intro G' hG' u hu v hv
    by_cases hEq : G' = G
    · subst hEq; simp only [↓reduceIte]; exact hcomp.2.2.1 u hu v hv
    · simp only [hEq, ↓reduceIte]; exact scc₀.same_scc G' hG' u hu v hv
  · intro G' hG' e he hne
    by_cases hEq : G' = G
    · subst hEq
      simp only [↓reduceIte] at hne ⊢
      have hu := (hG.1 e he).1
      have hv := (hG.1 e he).2
      have hnscc : e.2.1 ∉ G'.scc e.1 := fun hs => hne ((hcomp.2.2.1 e.1 hu e.2.1 hv).2 hs)
      exact hcomp.2.2.2 e.1 hu e.2.1 hv ⟨e.2.2, he⟩ hnscc
    · simp only [hEq, ↓reduceIte] at hne ⊢
      exact scc₀.topo G' hG' e he hne

/-- `KSSSP.sccGraph` coincides identically with `Wram.addSource (Wram.delInterSCC …)`. -/
theorem sccGraph_eq_addSource_delInterSCC (G' : Graph) (comp : ℕ → ℕ) :
    sccGraph G' comp = addSource (delInterSCC G' comp) := by
  unfold sccGraph addSource delInterSCC filterEdges
  rfl

/-! ## Per-call path-cover slack and blowup preconditions -/

/-- Per-call version of `pathCover_precond_of_log_le` for `pathCoverSpec` (where `c_lam = 10000`)
and an explicit slack constant `lamC`. -/
theorem pathCover_precond_of_log_le_const {c : ℝ} (hc : 0 ≤ c) {lamC : ℕ}
    (hlam1 : 10000 * 10 ^ 4 ≤ lamC) (hlam2 : (c * 100) ^ 2 ≤ (lamC : ℝ))
    (N : ℕ) {H : Graph}
    (hlog : Real.logb 2 ((H.n : ℝ) + 2) ≤ 10 * (lg N : ℝ)) :
    10000 * (Real.logb 2 ((H.n : ℝ) + 2)) ^ 4 ≤ ((lamC * lg N ^ 6 : ℕ) : ℝ) ∧
    c * (Real.logb 2 ((H.n : ℝ) + 2)) ^ 2 / Real.sqrt ((lamC * lg N ^ 6 : ℕ) : ℝ) ≤
      1 / (lg N : ℝ) := by
  set L : ℕ := lg N
  have hL_pos_nat : 1 ≤ L := clog2_add_two_pos N
  have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_pos_nat
  have hL_pos : (0 : ℝ) < (L : ℝ) := by linarith
  have hlog_nn : 0 ≤ Real.logb 2 ((H.n : ℝ) + 2) :=
    le_trans (by norm_num) (logb_add_two_ge_one H.n)
  have hC_lam : (10000 : ℝ) * (10 : ℝ) ^ 4 ≤ (lamC : ℝ) := by exact_mod_cast hlam1
  have hlam_eq : ((lamC * L ^ 6 : ℕ) : ℝ) = (lamC : ℝ) * (L : ℝ) ^ 6 := by push_cast; rfl
  constructor
  · have hpow4 : (Real.logb 2 ((H.n : ℝ) + 2)) ^ 4 ≤ (10 : ℝ) ^ 4 * (L : ℝ) ^ 4 := by
      calc (Real.logb 2 ((H.n : ℝ) + 2)) ^ 4 ≤ (10 * (L : ℝ)) ^ 4 :=
            pow_le_pow_left₀ hlog_nn hlog 4
        _ = (10 : ℝ) ^ 4 * (L : ℝ) ^ 4 := by ring
    have hL46 : (L : ℝ) ^ 4 ≤ (L : ℝ) ^ 6 := pow_le_pow_right₀ hL_ge1 (by omega)
    rw [hlam_eq]
    calc (10000 : ℝ) * (Real.logb 2 ((H.n : ℝ) + 2)) ^ 4
        ≤ (10000 : ℝ) * ((10 : ℝ) ^ 4 * (L : ℝ) ^ 4) :=
          mul_le_mul_of_nonneg_left hpow4 (by norm_num)
      _ = ((10000 : ℝ) * (10 : ℝ) ^ 4) * (L : ℝ) ^ 4 := by ring
      _ ≤ (lamC : ℝ) * (L : ℝ) ^ 6 :=
          mul_le_mul hC_lam hL46 (by positivity) (by positivity)
  · have hsqrt_C : c * 100 ≤ Real.sqrt (lamC : ℝ) := by
      calc c * 100 = Real.sqrt ((c * 100) ^ 2) := (Real.sqrt_sq (mul_nonneg hc (by norm_num))).symm
        _ ≤ Real.sqrt (lamC : ℝ) := Real.sqrt_le_sqrt hlam2
    have hsqrt_lam : Real.sqrt ((lamC * L ^ 6 : ℕ) : ℝ) = Real.sqrt (lamC : ℝ) * (L : ℝ) ^ 3 := by
      rw [hlam_eq, Real.sqrt_mul (Nat.cast_nonneg _)]
      congr 1
      have : (L : ℝ) ^ 6 = ((L : ℝ) ^ 3) ^ 2 := by ring
      rw [this, Real.sqrt_sq (by positivity)]
    have hlam_pos : (0 : ℝ) < ((lamC * L ^ 6 : ℕ) : ℝ) := by
      have : 1 ≤ lamC * L ^ 6 := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
      exact_mod_cast this
    have hsqrt_pos : 0 < Real.sqrt ((lamC * L ^ 6 : ℕ) : ℝ) := Real.sqrt_pos.2 hlam_pos
    have hpow2 : (Real.logb 2 ((H.n : ℝ) + 2)) ^ 2 ≤ 100 * (L : ℝ) ^ 2 := by
      calc (Real.logb 2 ((H.n : ℝ) + 2)) ^ 2 ≤ (10 * (L : ℝ)) ^ 2 :=
            pow_le_pow_left₀ hlog_nn hlog 2
        _ = 100 * (L : ℝ) ^ 2 := by ring
    rw [div_le_div_iff₀ hsqrt_pos hL_pos, one_mul, hsqrt_lam]
    calc c * (Real.logb 2 ((H.n : ℝ) + 2)) ^ 2 * (L : ℝ)
        ≤ c * (100 * (L : ℝ) ^ 2) * (L : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow2 hc) (le_of_lt hL_pos)
      _ = (c * 100) * (L : ℝ) ^ 3 := by ring
      _ ≤ Real.sqrt (lamC : ℝ) * (L : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_right hsqrt_C (by positivity)

/-! ## No negative cycles in `G''` and finite distance magnitude bounds -/

/-- Every cycle in `G''` projects to a cycle in `H` of the same weight, so `G''` has no negative
cycle when `(H, s)` is restricted. -/
theorem layeredGraph_no_negCycle {H G'₀ : Graph} {π rep : ℕ → ℕ} {s x : ℕ} {d lam : ℝ}
    (hH : H.IsValid) (hR : H.IsRestricted s)
    (hG'₀ : G'₀.IsValid) (hcov : H.posPart.IsRepPathCover G'₀ π rep d lam) :
    ∀ c, ¬ (layeredGraph H (restoreWeights H G'₀ π) π rep s x).IsNegCycle c := by
  let G' := restoreWeights H G'₀ π
  let G'' := layeredGraph H G' π rep s x
  have hG' : G'.IsValid := restoreWeights_isValid hG'₀
  have hproj : H.IsProjection G' π := restoreWeights_isProjection hcov.1.1
  have hG'' : G''.IsValid := layeredGraph_isValid hH hG' hcov.2.1
  intro c hnc
  obtain ⟨hc, _, hneg⟩ := isNegCycle_iff.1 hnc
  obtain ⟨v, hhd, hp⟩ := isCycle_iff.1 hc
  -- No vertex on `c ++ [v]` can be `s'' = x * G'.n`, since `s''` has no incoming edge.
  have hno_src : ∀ u ∈ c ++ [v], u < x * G'.n := by
    have hnot_s'' : ∀ u ∈ c ++ [v], u ≠ x * G'.n := by
      have hne_c : c ≠ [] := hc.1
      have htail_ne : ∀ (a : ℕ) (rest : List ℕ), G''.IsPath (a :: rest) → x * G'.n ∉ rest := by
        intro a rest
        induction rest generalizing a with
        | nil => intro _; simp
        | cons b bs ih =>
          intro hpa hmem
          obtain ⟨_, hab, hrest⟩ := isPath_cons_cons.1 hpa
          obtain ⟨w, hw⟩ := hab
          have hb_ne : b ≠ x * G'.n := layeredGraph_no_inEdge_src hH hG' hcov.2.1 hw
          rcases List.mem_cons.1 hmem with rfl | hmem'
          · exact hb_ne rfl
          · exact ih b hrest hmem'
      rcases List.exists_cons_of_ne_nil hne_c with ⟨a, as, rfl⟩
      have ha : a = v := by simpa using hhd
      subst ha
      have hnot_rest : x * G'.n ∉ as ++ [a] := htail_ne a (as ++ [a]) hp
      intro u hu heq
      subst heq
      rcases List.mem_cons.1 hu with h1 | h2
      · exact hnot_rest (by simp [h1])
      · exact hnot_rest h2
    intro u hu
    have hlt := hp.2.1 u hu
    have hne := hnot_s'' u hu
    change u < x * G'.n + 1 at hlt
    omega
  -- Project path `c ++ [v]` via `u ↦ π (u % G'.n)` to a path in `H` of the same weight.
  have hproj_path : ∀ p, G''.IsPath p → (∀ u ∈ p, u < x * G'.n) →
      H.IsPath (p.map fun u => π (u % G'.n)) ∧
        H.weight (p.map fun u => π (u % G'.n)) = G''.weight p := by
    intro p
    induction p with
    | nil => intro hp'; exact absurd rfl hp'.1
    | cons a rest ih =>
      intro hp' hno
      cases rest with
      | nil =>
        have ha := hno a (by simp)
        have hn : 0 < G'.n := by
          by_contra h0; push Not at h0
          have : G'.n = 0 := by omega
          rw [this, mul_zero] at ha; omega
        exact ⟨isPath_singleton (hproj.1 _ (Nat.mod_lt a hn)), rfl⟩
      | cons b bs =>
        obtain ⟨_, hab, hrest⟩ := isPath_cons_cons.1 hp'
        have ha := hno a (by simp)
        have hn : 0 < G'.n := by
          by_contra h0; push Not at h0
          have : G'.n = 0 := by omega
          rw [this, mul_zero] at ha; omega
        have hm := hG''.mem_edges_of_adj hab
        have hpr := layeredGraph_proj_edge hH hG' hproj hcov.2.1 hm (by dsimp only; omega)
        dsimp only at hpr
        obtain ⟨hp_r, hw_r⟩ := ih hrest (fun u hu => hno u (List.mem_cons_of_mem a hu))
        simp only [List.map_cons] at hp_r hw_r ⊢
        rw [weight_cons_cons, weight_cons_cons]
        exact ⟨isPath_cons_cons.2 ⟨hproj.1 _ (Nat.mod_lt a hn), hpr.1, hp_r⟩, by omega⟩
  obtain ⟨hpH, hwH⟩ := hproj_path (c ++ [v]) hp hno_src
  have hcH : H.IsCycle (c.map fun u => π (u % G'.n)) := by
    refine isCycle_iff.2 ⟨π (v % G'.n), by simp [List.head?_map, hhd], ?_⟩
    simpa [List.map_append] using hpH
  have hpos := hR.cycleWeight_pos hcH
  rw [cycleWeight_eq (v := π (v % G'.n)) (by simp [List.head?_map, hhd])] at hpos
  rw [cycleWeight_eq hhd] at hneg
  have heq_w : H.weight ((c.map fun u => π (u % G'.n)) ++ [π (v % G'.n)]) = G''.weight (c ++ [v]) := by
    simpa [List.map_append] using hwH
  change G''.weight (c ++ [v]) < 0 at hneg
  omega

/-! ## Shortest-path tree from any tight parent function on a restricted graph -/

/-- In a valid restricted graph `(G, s)` with integer distances `d`, every vertex `v ≠ s` has an
incoming tight edge `(u, v)` with `d u + G.wt u v = d v`. -/
theorem exists_tight_pred_of_restricted {G : Graph} (hG : G.IsValid) {s : ℕ} (hR : G.IsRestricted s)
    {d : ℕ → ℤ} (hd : ∀ v < G.n, G.dist s v = ((d v : ℝ) : EReal))
    {v : ℕ} (hv : v < G.n) (hvs : v ≠ s) :
    ∃ u < G.n, G.Adj u v ∧ d u + G.wt u v = d v := by
  obtain ⟨p, hp, _, hwt⟩ := exists_simple_shortest_of_no_negCycle hR.no_negCycle (hR.reaches hv)
  have hlen : 2 ≤ p.length := by
    match p with
    | [] => exact absurd rfl hp.1.1
    | [x] =>
      have h1 : x = s := Option.some.inj hp.2.1
      have h2 : x = v := Option.some.inj hp.2.2
      exact absurd (h2.symm.trans h1) hvs
    | _ :: _ :: _ => simp
  let pre := p.dropLast
  have hpre_ne : pre ≠ [] := List.ne_nil_of_length_pos (by simp [pre]; omega)
  have hp_last : p.getLast hp.1.1 = v := by
    have := hp.2.2; rw [List.getLast?_eq_some_getLast hp.1.1] at this; exact Option.some.inj this
  have hp_eq : p = pre ++ [v] := by rw [← hp_last]; exact (List.dropLast_append_getLast hp.1.1).symm
  have hpre_path : G.IsPath pre := hp.1.of_prefix ⟨[v], hp_eq.symm⟩ hpre_ne
  have hpre_head : pre.head? = some s := by
    have h1 := hp.2.1; rw [hp_eq, List.head?_append_of_ne_nil _ hpre_ne] at h1; exact h1
  let u := pre.getLast hpre_ne
  have hu_lt : u < G.n := hpre_path.2.1 u (List.getLast_mem hpre_ne)
  have hpre_last : pre.getLast? = some u := List.getLast?_eq_some_getLast hpre_ne
  have huv : G.Adj u v := by
    have hch := hp.1.2.2; rw [hp_eq] at hch
    have hpre_pos : 0 < pre.length := List.length_pos_of_ne_nil hpre_ne
    have hb : pre.length - 1 + 1 < (pre ++ [v]).length := by simp; omega
    have hstep := hch.getElem (pre.length - 1) hb
    have h1 : (pre ++ [v])[pre.length - 1]'(by omega) = u := by
      rw [List.getElem_append_left (by omega)]; exact (List.getLast_eq_getElem hpre_ne).symm
    have h2 : (pre ++ [v])[pre.length - 1 + 1]'hb = v := by
      have heq : pre.length - 1 + 1 = pre.length := by omega
      simp [heq]
    rwa [h1, h2] at hstep
  have htight : d u + G.wt u v = d v := by
    have htri := hG.dist_le_dist_add_wt huv (s := s)
    rw [hd u hu_lt, hd v hv, ← EReal.coe_add, EReal.coe_le_coe_iff] at htri
    have htri_z : d v ≤ d u + G.wt u v := by exact_mod_cast htri
    have hpre_le := dist_le_weight ⟨hpre_path, hpre_head, hpre_last⟩
    rw [hd u hu_lt, EReal.coe_le_coe_iff] at hpre_le
    have hdu_le : d u ≤ G.weight pre := by exact_mod_cast hpre_le
    have hwp : G.weight p = G.weight pre + G.wt u v := by
      rw [hp_eq, weight_append_singleton hpre_last]
    have hdv : G.weight p = d v := by
      rw [hd v hv, EReal.coe_eq_coe_iff] at hwt; exact_mod_cast hwt
    omega
  exact ⟨u, hu_lt, huv, htight⟩

/-- Any parent function assigning every non-source vertex `v < G.n` a tight predecessor in a valid
restricted graph `(G, s)` is a shortest-path tree (`Graph.IsSPT`). -/
theorem isSPT_of_tight_parent {G : Graph} {s : ℕ} (hR : G.IsRestricted s)
    {d : ℕ → ℤ} (hd : ∀ v < G.n, G.dist s v = ((d v : ℝ) : EReal))
    {par : ℕ → ℕ}
    (hpar : ∀ v < G.n, v ≠ s → par v < G.n ∧ G.Adj (par v) v ∧ d (par v) + G.wt (par v) v = d v) :
    G.IsSPT s par := by
  refine isSPT_of_dist_eq hR.no_negCycle ?_ ?_ ?_
  · intro v hr hne
    exact (hpar v hr.right_lt hne).2.1
  · intro v hr hne
    obtain ⟨hpu, _, htight⟩ := hpar v hr.right_lt hne
    rw [hd v hr.right_lt, hd _ hpu, ← EReal.coe_add]
    exact congrArg (fun r : ℝ => (r : EReal)) (by exact_mod_cast htight.symm)
  · intro v hr
    by_contra hnever
    push Not at hnever
    have hlt_iter : ∀ k, par^[k] v < G.n := by
      intro k
      induction k with
      | zero => exact hr.right_lt
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact (hpar _ ih (hnever k)).1
    have hcoll : ∃ i j, i < j ∧ par^[i] v = par^[j] v := by
      by_contra hno
      push Not at hno
      have hinj : Set.InjOn (fun k => par^[k] v) (Finset.range (G.n + 1) : Set ℕ) := by
        intro a _ b _ heq
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hno a b hlt heq
        · exact hno b a hgt heq.symm
      have hsub : (Finset.range (G.n + 1)).image (fun k => par^[k] v) ⊆ Finset.range G.n := by
        intro x hx; rcases Finset.mem_image.1 hx with ⟨k, _, rfl⟩
        exact Finset.mem_range.2 (hlt_iter k)
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_image_of_injOn hinj, Finset.card_range, Finset.card_range] at hcard
      omega
    obtain ⟨i, j, hij, heq⟩ := hcoll
    let u₀ := par^[i] v
    let m := j - i
    have hm_pos : 1 ≤ m := by omega
    have hu₀_eq : par^[m] u₀ = u₀ := by
      dsimp only [u₀, m]
      rw [← Function.iterate_add_apply, show j - i + i = j by omega]
      exact heq.symm
    have hbuild : ∀ k, ∀ x < G.n, (∀ t < k, par^[t] x ≠ s) →
        G.IsPathFromTo (par^[k] x) x (parentPath par x k) ∧
          G.weight (parentPath par x k) = d x - d (par^[k] x) := by
      intro k
      induction k with
      | zero =>
        intro x hx _
        exact ⟨isPathFromTo_singleton hx, by simp [parentPath]⟩
      | succ k ih =>
        intro x hx hne
        have hx0 : x ≠ s := hne 0 (by omega)
        obtain ⟨hpx_lt, hpx_adj, hpx_tight⟩ := hpar x hx hx0
        have hne' : ∀ t < k, par^[t] (par x) ≠ s := fun t ht => by
          rw [← Function.iterate_succ_apply]; exact hne (t + 1) (by omega)
        obtain ⟨hp_par, hw_par⟩ := ih (par x) hpx_lt hne'
        rw [← Function.iterate_succ_apply] at hp_par hw_par
        refine ⟨⟨isPath_append_singleton hp_par.1 (parentPath_getLast? par (par x) k) hx hpx_adj,
          by simp only [parentPath]
             rw [List.head?_append_of_ne_nil _ (parentPath_ne_nil par (par x) k)]; exact hp_par.2.1,
          by simp [parentPath]⟩, ?_⟩
        simp only [parentPath]
        rw [weight_append_singleton (parentPath_getLast? par (par x) k), hw_par]
        simp only [Nat.succ_eq_add_one]
        omega
    have hne_u₀ : ∀ t < m, par^[t] u₀ ≠ s := fun t _ => by
      dsimp only [u₀]; rw [← Function.iterate_add_apply]; exact hnever (t + i)
    obtain ⟨hpm_ft, hpm_wt⟩ := hbuild m u₀ (hlt_iter i) hne_u₀
    rw [hu₀_eq] at hpm_ft hpm_wt
    let c := (parentPath par u₀ m).dropLast
    have hc_ne : c ≠ [] := List.ne_nil_of_length_pos (by simp [c, parentPath_length]; omega)
    have hgl : (parentPath par u₀ m).getLast (parentPath_ne_nil par u₀ m) = u₀ := by
      have := hpm_ft.2.2
      rw [List.getLast?_eq_some_getLast (parentPath_ne_nil par u₀ m)] at this
      exact Option.some.inj this
    have hc_ext : c ++ [u₀] = parentPath par u₀ m := by
      have h1 := List.dropLast_append_getLast (parentPath_ne_nil par u₀ m)
      rwa [hgl] at h1
    have hc_head : c.head? = some u₀ := by
      have h1 := hpm_ft.2.1
      rw [← hc_ext, List.head?_append_of_ne_nil _ hc_ne] at h1
      exact h1
    have hc_is : G.IsCycle c := isCycle_iff.2 ⟨u₀, hc_head, by rw [hc_ext]; exact hpm_ft.1⟩
    have hcw : G.cycleWeight c = 0 := by
      rw [cycleWeight_eq hc_head, hc_ext, hpm_wt, sub_self]
    have hpos := hR.cycleWeight_pos hc_is
    omega

/-! ## Total-spec helpers: `IsPreRestricted`, `IsDistBounded`, `clampPhiInt`, and `Assn.tank _ 0` -/

theorem isPreRestricted_of_isRestricted {H : Graph} {s : ℕ} (hR : H.IsRestricted s) :
    IsPreRestricted H s :=
  ⟨hR.1, hR.2.2.1, hR.2.2.2⟩

theorem isPreRestricted_maxWeight_le {H : Graph} {s : ℕ} (hPR : IsPreRestricted H s) :
    H.maxWeight ≤ H.n := by
  have hs : 1 ≤ H.n := by have := hPR.2.1; omega
  refine Graph.maxWeight_le fun e he => ?_
  have hb := hPR.1 e he
  omega

theorem isPreRestricted_n_le_m_add_one {H : Graph} {s : ℕ} (hPR : IsPreRestricted H s) :
    H.n ≤ H.m + 1 := by
  have hsub : (Finset.range H.n \ {s}).image (fun v => (s, v, (0 : ℤ))) ⊆ H.edges.toFinset := by
    intro e he
    rcases Finset.mem_image.1 he with ⟨v, hv, rfl⟩
    rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton] at hv
    exact List.mem_toFinset.2 (hPR.2.2 v hv.1 hv.2)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn (fun a _ b _ h => (Prod.mk.inj (Prod.mk.inj h).2).1)] at hcard
  have hs_mem : s ∈ Finset.range H.n := Finset.mem_range.2 hPR.2.1
  have hsdiff : (Finset.range H.n \ {s}).card = H.n - 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.2 hs_mem), Finset.card_range,
      Finset.card_singleton]
  have hto : H.edges.toFinset.card ≤ H.m := List.toFinset_card_le H.edges
  have hs_pos : 1 ≤ H.n := by have := hPR.2.1; omega
  omega

/-- `sccGraph (restoreWeights H G'₀ π) comp` satisfies `IsPreRestricted` whenever `H` does and
`(G'₀, π, rep)` is a representative path cover of `H.posPart` (without needing any cycle condition). -/
theorem isPreRestricted_sccGraph {H G'₀ : Graph} {π rep comp : ℕ → ℕ} {s : ℕ} {d lam : ℝ}
    (hH : H.IsValid) (hPR : IsPreRestricted H s)
    (hcov : H.posPart.IsRepPathCover G'₀ π rep d lam) :
    let G' := restoreWeights H G'₀ π
    IsPreRestricted (sccGraph G' comp) G'.n := by
  intro G'
  have hproj : H.IsProjection G' π := restoreWeights_isProjection hcov.1.1
  have hn_le : H.n ≤ G'.n := n_le_of_hasReps hcov.2.1
  refine ⟨fun e he => ?_, by change G'.n < G'.n + 1; omega, fun v hv hne => ?_⟩
  · simp only [sccGraph, List.mem_append, List.mem_filter, List.mem_map, List.mem_range] at he
    rcases he with ⟨he', _⟩ | ⟨u, _, rfl⟩
    · have hadj : H.Adj (π e.1) (π e.2.1) := (hproj.2 e he').1
      have hwt : e.2.2 = H.wt (π e.1) (π e.2.1) := (hproj.2 e he').2
      have hmemH : (π e.1, π e.2.1, e.2.2) ∈ H.edges := by
        rw [hwt]; exact hH.mem_edges_of_adj hadj
      have hb := hPR.1 _ hmemH
      dsimp only at hb
      change -1 ≤ e.2.2 ∧ e.2.2 ≤ ((G'.n + 1 : ℕ) : ℤ)
      omega
    · change -1 ≤ (0 : ℤ) ∧ (0 : ℤ) ≤ ((G'.n + 1 : ℕ) : ℤ)
      omega
  · simp only [sccGraph, List.mem_append, List.mem_map, List.mem_range]
    right
    exact ⟨v, by change v < G'.n + 1 at hv; omega, rfl⟩

/-- `IsDistBounded B n ds`: `ds` has length `n` and every nonzero entry encodes an integer `z`
with `|z| ≤ B`. -/
def IsDistBounded (B n : ℕ) (ds : List ℕ) : Prop :=
  ds.length = n ∧ ∀ v < n, ds.getD v 0 = 0 ∨
    ∃ z : ℤ, z.natAbs ≤ B ∧ ds.getD v 0 = encInt z + 1

theorem isDistBounded_of_isDistShape {G : Graph} {ds : List ℕ} (h : IsDistShape G ds) :
    IsDistBounded ((G.n + 1) ^ 2 * (G.maxWeight + 1)) G.n ds := h

theorem IsDistBounded.mono {B₁ B₂ n : ℕ} {ds : List ℕ}
    (hle : B₁ ≤ B₂) (h : IsDistBounded B₁ n ds) : IsDistBounded B₂ n ds :=
  ⟨h.1, fun v hv => (h.2 v hv).imp_right fun ⟨z, hz, heq⟩ => ⟨z, le_trans hz hle, heq⟩⟩

/-- Decode a `DistWord`-shaped word to `EReal`: `0 ↦ ⊤`, `k + 1 ↦ decInt k`. -/
noncomputable def decDistEReal (x : ℕ) : EReal :=
  if x = 0 then ⊤ else ((decInt (x - 1) : ℝ) : EReal)

theorem distWord_decDistEReal (x : ℕ) : DistWord (decDistEReal x) x := by
  unfold decDistEReal
  split_ifs with h0
  · exact Or.inl ⟨rfl, h0⟩
  · refine Or.inr ⟨decInt (x - 1), rfl, ?_⟩
    rw [encInt_decInt]; omega

theorem decDistEReal_natAbs_le {B n : ℕ} {ds : List ℕ} (h : IsDistBounded B n ds)
    {v : ℕ} (hv : v < n) {z : ℤ} (hz : decDistEReal (ds.getD v 0) = ((z : ℝ) : EReal)) :
    z.natAbs ≤ B := by
  rcases h.2 v hv with h0 | ⟨z', hz', heq⟩
  · unfold decDistEReal at hz
    rw [h0] at hz
    simp only [↓reduceIte] at hz
    exact absurd hz (EReal.top_ne_coe _)
  · unfold decDistEReal at hz
    rw [heq] at hz
    have hne : encInt z' + 1 ≠ 0 := by omega
    simp only [hne, ↓reduceIte, Nat.add_sub_cancel, decInt_encInt, EReal.coe_eq_coe_iff] at hz
    have hzz : z' = z := by exact_mod_cast hz
    subst hzz; exact hz'

theorem decDistEReal_eq_of_isDistList {G : Graph} {s : ℕ} {ds : List ℕ}
    (h : IsDistList G s ds) {v : ℕ} (hv : v < G.n) :
    decDistEReal (ds.getD v 0) = G.dist s v := by
  rcases h.2 v hv with ⟨htop, h0⟩ | ⟨z, hz, heq⟩
  · rw [htop, h0]; simp [decDistEReal]
  · rw [hz, heq]
    unfold decDistEReal
    have hne : encInt z + 1 ≠ 0 := by omega
    simp only [hne, ↓reduceIte, Nat.add_sub_cancel, decInt_encInt]

/-- Clamped integer potential extracted from a `DistWord`-encoded entry `w`:
keeps `decInt (w - 1)` when `0 < w` and `w - 1 < 2 * n' + 1` (i.e., `|decInt (w - 1)| ≤ n'`),
and otherwise returns `0`. -/
def clampPhiInt (n' w : ℕ) : ℤ :=
  if 0 < w ∧ w - 1 < 2 * n' + 1 then decInt (w - 1) else 0

theorem encInt_clampPhiInt (n' w : ℕ) :
    encInt (clampPhiInt n' w) = if 0 < w ∧ w - 1 < 2 * n' + 1 then w - 1 else 0 := by
  unfold clampPhiInt
  split_ifs with h
  · exact encInt_decInt (w - 1)
  · rfl

theorem natAbs_le_of_encInt_le {z : ℤ} {n' : ℕ} (h : encInt z ≤ 2 * n') : z.natAbs ≤ n' := by
  by_cases hz : 0 ≤ z
  · have := encInt_nonneg_div_two hz; omega
  · have h1 := encInt_neg_div_two (show z < 0 by omega)
    have h2 := (encInt_mod_two_eq_one_iff z).2 (show z < 0 by omega)
    omega

theorem clampPhiInt_natAbs_le (n' w : ℕ) : (clampPhiInt n' w).natAbs ≤ n' := by
  unfold clampPhiInt
  split_ifs with h
  · refine natAbs_le_of_encInt_le ?_
    rw [encInt_decInt]; omega
  · simp

/-- In any valid restricted graph `(G, s)`, every distance `G.dist s v = z` satisfies
`-(G.n - 1) ≤ z ≤ 0`, hence `z.natAbs ≤ G.n - 1`. -/
theorem dist_natAbs_le_sub_one_of_restricted {G : Graph} {s : ℕ}
    (hG : G.IsValid) (hR : G.IsRestricted s) {v : ℕ} (hv : v < G.n)
    {z : ℤ} (hd : G.dist s v = ((z : ℝ) : EReal)) :
    z.natAbs ≤ G.n - 1 := by
  have hz_le0 : z ≤ 0 := by
    by_cases hvs : v = s
    · subst hvs
      have h0 := dist_self_le_zero hR.source_lt
      rw [hd] at h0
      have : (z : ℝ) ≤ 0 := by exact_mod_cast h0
      exact_mod_cast this
    · have hadj : G.Adj s v := ⟨0, hR.2.2.2 v hv hvs⟩
      have hwt0 : G.wt s v = 0 := hG.wt_eq_of_mem (hR.2.2.2 v hv hvs)
      have hp : G.IsPathFromTo s v [s, v] :=
        ⟨isPath_cons_cons.2 ⟨hR.source_lt, hadj, isPath_singleton hv⟩, rfl, rfl⟩
      have hle := dist_le_weight hp
      rw [hd, weight_cons_cons, weight_singleton, hwt0, add_zero] at hle
      have : (z : ℝ) ≤ 0 := by exact_mod_cast hle
      exact_mod_cast this
  obtain ⟨p, hp, hnd, hwp⟩ := exists_simple_shortest_of_no_negCycle hR.no_negCycle (hR.reaches hv)
  have hlen : p.length ≤ G.n := hp.1.length_le_of_nodup hnd
  have hwt_lb : ∀ q : List ℕ, G.IsPath q → -((q.length - 1 : ℕ) : ℤ) ≤ G.weight q := by
    intro q
    induction q with
    | nil => intro hq; exact absurd rfl hq.1
    | cons a rest ih =>
      intro hq
      cases rest with
      | nil => simp
      | cons b bs =>
        obtain ⟨_, hab, hrest⟩ := isPath_cons_cons.1 hq
        have hw : -1 ≤ G.wt a b := (hR.1 _ (hG.mem_edges_of_adj hab)).1
        have hih := ih hrest
        rw [weight_cons_cons]
        simp only [List.length_cons, Nat.add_sub_cancel] at hih ⊢
        omega
  have hz_ge : -((p.length - 1 : ℕ) : ℤ) ≤ z := by
    have h1 := hwt_lb p hp.1
    have h2 : G.weight p = z := by
      rw [hd, EReal.coe_eq_coe_iff] at hwp
      exact_mod_cast hwp
    omega
  omega

/-- On a restricted `G^C` (`GC.n = G'.n + 1`) with exact distance array `ds'`, clamping is a no-op:
`clampPhiInt G'.n (ds'.getD u' 0) = erealToInt (GC.dist G'.n u')` for all `u' < G'.n`. -/
theorem clampPhiInt_eq_of_restricted {G' GC : Graph} {ds' : List ℕ}
    (hGC : GC.IsValid) (hGCR : GC.IsRestricted G'.n) (hGCn : GC.n = G'.n + 1)
    (hds' : IsDistList GC G'.n ds') {u' : ℕ} (hu' : u' < G'.n) :
    clampPhiInt G'.n (ds'.getD u' 0) = erealToInt (GC.dist G'.n u') := by
  have hu'_GC : u' < GC.n := by omega
  obtain ⟨p, _, _, hwp⟩ := exists_simple_shortest_of_no_negCycle hGCR.no_negCycle (hGCR.reaches hu'_GC)
  set z : ℤ := GC.weight p
  have hz : GC.dist G'.n u' = ((z : ℝ) : EReal) := hwp.symm
  have hdw := hds'.2 u' hu'_GC
  rw [hz] at hdw
  have hd_eq : ds'.getD u' 0 = encInt z + 1 := DistWord.eq_of_int hdw
  have hz_abs : z.natAbs ≤ G'.n := by
    have := dist_natAbs_le_sub_one_of_restricted hGC hGCR hu'_GC hz
    omega
  have henc_le : encInt z ≤ 2 * G'.n :=
    le_trans (encInt_le_two_mul_natAbs z) (by omega)
  rw [hd_eq, hz, erealToInt_coe]
  unfold clampPhiInt
  rw [ite_eq_left_iff.2 (fun h => absurd ⟨by omega, by omega⟩ h), Nat.add_sub_cancel, decInt_encInt]

/-- Clamped layered potential built from any distance array `ds'` of `G^C`. -/
noncomputable def clampedLayeredPotential (G' : Graph) (x : ℕ) (ds' : List ℕ) : ℕ → ℤ :=
  layeredPotential G' x fun u' => ((clampPhiInt G'.n (ds'.getD u' 0) : ℝ) : EReal)

theorem clampedLayeredPotential_natAbs_le (G' : Graph) (x : ℕ) (ds' : List ℕ) (v : ℕ) :
    (clampedLayeredPotential G' x ds' v).natAbs ≤ G'.n := by
  unfold clampedLayeredPotential layeredPotential
  split_ifs
  · rw [erealToInt_coe]; exact clampPhiInt_natAbs_le G'.n _
  · simp

theorem clampedLayeredPotential_eq_of_restricted {G' GC : Graph} {ds' : List ℕ} {x : ℕ}
    (hGC : GC.IsValid) (hGCR : GC.IsRestricted G'.n) (hGCn : GC.n = G'.n + 1)
    (hds' : IsDistList GC G'.n ds') :
    clampedLayeredPotential G' x ds' = layeredPotential G' x (GC.dist G'.n) := by
  funext v
  unfold clampedLayeredPotential layeredPotential
  split_ifs with hv
  · have hpos : 0 < G'.n := by
      by_contra h0; push Not at h0
      have : G'.n = 0 := by omega
      rw [this, mul_zero] at hv; omega
    have hmod : v % G'.n < G'.n := Nat.mod_lt v hpos
    rw [erealToInt_coe]
    exact clampPhiInt_eq_of_restricted hGC hGCR hGCn hds' hmod
  · rfl

/-- If every finite entry of `f'' v + φ v` has magnitude at most `B` (and no entry is `⊥`), then
any `DistWord`-encoded list for `combineDists G' π x f'' φ` satisfies `IsDistBounded B nH`. -/
theorem combineDists_isDistBounded {G' : Graph} {π : ℕ → ℕ} {x nH B : ℕ}
    {f'' : ℕ → EReal} {φ : ℕ → ℤ} {outD : List ℕ}
    (hf''_not_bot : ∀ v < x * G'.n, f'' v = ⊤ ∨ ∃ z : ℤ, f'' v = ((z : ℝ) : EReal))
    (hbound : ∀ v < x * G'.n, ∀ z : ℤ, f'' v = ((z : ℝ) : EReal) →
      z.natAbs + (φ v).natAbs ≤ B)
    (hlen : outD.length = nH)
    (hdist : ∀ u < nH, DistWord (combineDists G' π x f'' φ u) (outD.getD u 0)) :
    IsDistBounded B nH outD := by
  refine ⟨hlen, fun u hu => ?_⟩
  rcases hdist u hu with ⟨_, h0⟩ | ⟨z, hz, heq⟩
  · exact Or.inl h0
  · refine Or.inr ⟨z, ?_, heq⟩
    -- Lower bound `-B ≤ z`: every term in `combineDists` is `≥ -B`.
    have hlb : ((- (B : ℤ) : ℝ) : EReal) ≤ combineDists G' π x f'' φ u := by
      refine le_iInf fun i => le_iInf fun hi => le_iInf fun u' => le_iInf fun hu' =>
        le_iInf fun _ => ?_
      have hv : i * G'.n + u' < x * G'.n := by
        have h1 : (i + 1) * G'.n ≤ x * G'.n := Nat.mul_le_mul_right G'.n (by omega)
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
      rcases hf''_not_bot _ hv with htop | ⟨zf, hzf⟩
      · rw [htop, EReal.top_add_coe]; exact le_top
      · rw [hzf, ← EReal.coe_add, EReal.coe_le_coe_iff]
        have hb := hbound _ hv zf hzf
        exact_mod_cast (show -(B : ℤ) ≤ zf + φ (i * G'.n + u') by omega)
    -- Upper bound `z ≤ B`: since `combineDists = z ≠ ⊤`, some term must be finite (hence `≤ B`).
    have hub : combineDists G' π x f'' φ u ≤ ((B : ℤ) : ℝ) := by
      by_contra hgt
      have htop : combineDists G' π x f'' φ u = ⊤ := by
        refine top_unique (le_iInf fun i => le_iInf fun hi => le_iInf fun u' =>
          le_iInf fun hu' => le_iInf fun hπ => ?_)
        have hv : i * G'.n + u' < x * G'.n := by
          have h1 : (i + 1) * G'.n ≤ x * G'.n := Nat.mul_le_mul_right G'.n (by omega)
          rw [Nat.add_mul, Nat.one_mul] at h1; omega
        rcases hf''_not_bot _ hv with htop | ⟨zf, hzf⟩
        · rw [htop, EReal.top_add_coe]
        · exfalso
          apply hgt
          have hle_term : combineDists G' π x f'' φ u ≤
              f'' (i * G'.n + u') + ((φ (i * G'.n + u') : ℝ) : EReal) :=
            iInf_le_of_le i (iInf_le_of_le hi (iInf_le_of_le u'
              (iInf_le_of_le hu' (iInf_le_of_le hπ le_rfl))))
          refine le_trans hle_term ?_
          rw [hzf, ← EReal.coe_add, EReal.coe_le_coe_iff]
          have hb := hbound _ hv zf hzf
          exact_mod_cast (show zf + φ (i * G'.n + u') ≤ (B : ℤ) by omega)
      rw [htop] at hz
      exact EReal.top_ne_coe _ hz
    rw [hz, EReal.coe_le_coe_iff] at hlb hub
    have h1 : -(B : ℤ) ≤ z := by exact_mod_cast hlb
    have h2 : z ≤ (B : ℤ) := by exact_mod_cast hub
    omega

theorem tank_zero_eq_one (a : ℕ) : WordRAM.Assn.tank a 0 = 1 := by
  rw [WordRAM.Assn.tank, WordRAM.Assn.free_zero, Nat.cast_zero,
    WordRAM.Assn.credits_zero, mul_one]

theorem free_eq_free_mul_tank_zero (a n : ℕ) :
    WordRAM.Assn.free a n = WordRAM.Assn.free a n * WordRAM.Assn.tank (a + n) 0 := by
  rw [tank_zero_eq_one, mul_one]

end NegSSSP.KSSSP
