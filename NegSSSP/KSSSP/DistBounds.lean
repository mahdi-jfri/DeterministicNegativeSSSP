module

public import NegSSSP.KSSSP.Correctness
import NegSSSP.Graph.Potential
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Correctness of `kSSSP`: returned distances (Section 5.2, Lemmas 5.10, 5.11 and 5.6)

This file formalizes the second half of Section 5.2 of arXiv:2511.08551v1 ("Correctness of the
returned distances"), following the paper's proofs step by step:

* `lemma_5_10`: `d_s(u) ≥ dist_H(s, u)` for every `u ∈ V(H)`.
* `greedy_posPart_partition`: greedy decomposition of any path `p` in `H` into contiguous
  subpaths `p_1, …, p_r` with `w_{≥0}(p_i) ≤ d_cov` and `(r - 1) · (d_cov + 1) ≤ w_{≥0}(p)`.
* `lemma_5_11`: `d_s(u) ≤ dist_H(s, u)` for every `u ∈ V(H)`, using `IsRepPathCover` so that
  each lift `p'_i` starts at `rep(Start(p_i))`.
* `lemma_5_6_of_cover`: induction on `k` proving that `kSSSP` computes `dist_H(s, ·)` when the
  path cover satisfies `IsRepPathCover` on every valid nonnegative graph at slack `lam ≥ 1`.
-/

@[expose] public section

namespace NegSSSP.KSSSP

open Graph

/-! ## Lemma 5.10: `d_s(u) ≥ dist_H(s, u)` -/

/-- For any potential `φ` with `φ s'' = 0`, `dist_{G''_φ}(s'', v) + φ(v) = dist_{G''}(s'', v)`. -/
private theorem adjust_dist_add_pot {G'' : Graph} {φ : ℕ → ℤ}
    {s'' : ℕ} (hφs : φ s'' = 0) (v : ℕ) :
    (G''.adjust φ).dist s'' v + ((φ v : ℝ) : EReal) = G''.dist s'' v := by
  rw [dist_adjust_add G'' φ s'' v, hφs, zero_sub]
  induction G''.dist s'' v using EReal.rec with
  | bot => simp
  | top => simp
  | coe r =>
    change (((r : ℝ) : EReal) + (((-φ v : ℤ) : ℝ) : EReal)) + ((φ v : ℝ) : EReal) = (r : EReal)
    rw [← EReal.coe_add, ← EReal.coe_add]
    exact congrArg (fun x : ℝ => (x : EReal)) (by push_cast; ring)

/-- Projecting a non-source path in `G''` via `v ↦ π (v % G'.n)` yields a path in `H` of the
same weight. -/
private theorem layeredGraph_proj_path {H G' : Graph} {π rep : ℕ → ℕ} {s x : ℕ}
    (hH : H.IsValid) (hG' : G'.IsValid) (hproj : H.IsProjection G' π)
    (hreps : HasReps G' π rep {v | v < H.n})
    {p : List ℕ} (hp : (layeredGraph H G' π rep s x).IsPath p)
    (hno : ∀ v ∈ p, v < x * G'.n) :
    H.IsPath (p.map fun v => π (v % G'.n)) ∧
      H.weight (p.map fun v => π (v % G'.n)) = (layeredGraph H G' π rep s x).weight p := by
  match p with
  | [] => exact absurd rfl hp.1
  | [a] =>
    have ha : a < x * G'.n := hno a (by simp)
    have hn : 0 < G'.n := by
      by_contra h0; push Not at h0
      have : G'.n = 0 := by omega
      rw [this, mul_zero] at ha; omega
    exact ⟨isPath_singleton (hproj.1 _ (Nat.mod_lt a hn)), rfl⟩
  | a :: b :: rest =>
    obtain ⟨_, hab, hrest⟩ := isPath_cons_cons.1 hp
    have ha : a < x * G'.n := hno a (by simp)
    have hn : 0 < G'.n := by
      by_contra h0; push Not at h0
      have : G'.n = 0 := by omega
      rw [this, mul_zero] at ha; omega
    have hG''_val : (layeredGraph H G' π rep s x).IsValid :=
      layeredGraph_isValid hH hG' hreps
    have hm := hG''_val.mem_edges_of_adj hab
    have hpr := layeredGraph_proj_edge hH hG' hproj hreps hm (by dsimp only; omega)
    dsimp only at hpr
    obtain ⟨hp_r, hwt_r⟩ := layeredGraph_proj_path hH hG' hproj hreps hrest
      (fun v hv => hno v (List.mem_cons_of_mem a hv))
    simp only [List.map_cons] at hp_r hwt_r ⊢
    rw [weight_cons_cons, weight_cons_cons]
    exact ⟨isPath_cons_cons.2 ⟨hproj.1 _ (Nat.mod_lt a hn), hpr.1, hp_r⟩, by omega⟩

/-- **Lemma 5.10** (Section 5.2): `d_s(u) ≥ dist_H(s, u)` for every `u ∈ V(H)`. -/
theorem lemma_5_10 {H : Graph} (hH : H.IsValid) {s : ℕ}
    {out : PathCoverOut} {d lam : ℝ} {x : ℕ}
    (hG'₀_val : out.G'.IsValid)
    (hcov : H.posPart.IsRepPathCover out.G' out.π out.rep d lam)
    (d_s' : ℕ → EReal) {u : ℕ} :
    let G' := restoreWeights H out.G' out.π
    let G'' := layeredGraph H G' out.π out.rep s x
    let s'' := layeredSource G' x
    let φ := layeredPotential G' x d_s'
    H.dist s u ≤ combineDists G' out.π x (fun v => (G''.adjust φ).dist s'' v) φ u := by
  intro G' G'' s'' φ
  have hG'_val : G'.IsValid := restoreWeights_isValid hG'₀_val
  have hproj : H.IsProjection G' out.π := restoreWeights_isProjection hcov.1.1
  have hG''_val : G''.IsValid := layeredGraph_isValid hH hG'_val hcov.2.1
  have hφs : φ s'' = 0 := by simp [φ, layeredPotential, s'', layeredSource]
  unfold combineDists
  refine le_iInf fun i => le_iInf fun hi => le_iInf fun u' => le_iInf fun hu' => le_iInf fun hπu => ?_
  rw [adjust_dist_add_pot hφs]
  refine le_iInf₂ fun p'' hp'' => ?_
  have hdst_lt : i * G'.n + u' < x * G'.n := layeredVertex_lt hi hu'
  rcases List.exists_cons_of_ne_nil hp''.1.1 with ⟨a, rest, rfl⟩
  have ha : a = x * G'.n := by simpa [s'', layeredSource] using hp''.2.1
  subst ha
  cases rest with
  | nil =>
    have : x * G'.n = i * G'.n + u' := by simpa using hp''.2.2
    omega
  | cons b bs =>
    obtain ⟨_, hsb, hrest⟩ := isPath_cons_cons.1 hp''.1
    obtain ⟨c, hc⟩ := hsb
    have hsrc_e : b < x * G'.n ∧ out.π (b % G'.n) = s ∧ c = 0 := by
      rcases (layeredGraph_mem_edges_iff H G' out.π out.rep s x (x * G'.n, b, c)).1 hc with
        ⟨i₁, hi₁, e', he', heq⟩ | ⟨i₁, hi₁, u₁, hu₁, _, _, _, heq⟩ | ⟨i₁, hi₁, u₁, hu₁, hπs, heq⟩
      · have hlt := layeredVertex_lt hi₁ (hG'_val.1 e' he').1
        have : x * G'.n = i₁ * G'.n + e'.1 := (Prod.mk.inj heq).1
        omega
      · have hlt := layeredVertex_lt (by omega : i₁ < x) hu₁
        have : x * G'.n = i₁ * G'.n + u₁ := (Prod.mk.inj heq).1
        omega
      · simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨_, rfl, rfl⟩
        refine ⟨layeredVertex_lt hi₁ hu₁, ?_, rfl⟩
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hu₁]
        exact hπs
    have hlast_r : (b :: bs).getLast? = some (i * G'.n + u') := by
      simpa [List.getLast?_cons_cons] using hp''.2.2
    have hno : ∀ v ∈ b :: bs, v < x * G'.n :=
      (layeredGraph_path_layer_mono hH hG'_val hcov.2.1 ⟨hrest, rfl, hlast_r⟩ (by omega)).1
    obtain ⟨hpH, hwtH⟩ := layeredGraph_proj_path hH hG'_val hproj hcov.2.1 hrest hno
    have hftH : H.IsPathFromTo s u ((b :: bs).map fun v => out.π (v % G'.n)) := by
      refine ⟨hpH, ?_, ?_⟩
      · simp [hsrc_e.2.1]
      · simp only [List.getLast?_map, hlast_r, Option.map_some]
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hu', hπu]
    have hwt0 : G''.wt (x * G'.n) b = 0 := by
      rw [hG''_val.wt_eq_of_mem hc, hsrc_e.2.2]
    have hwt_eq : G''.weight (x * G'.n :: b :: bs) = H.weight ((b :: bs).map fun v => out.π (v % G'.n)) := by
      rw [weight_cons_cons, hwt0, zero_add, hwtH]
    rw [hwt_eq]
    exact dist_le_weight hftH

/-! ## Greedy path partitioning and Lemma 5.11 (`d_s(u) ≤ dist_H(s, u)`) -/

/-- Greedy partition of any path `p` in `H` into nonempty contiguous subpaths `ps` with
`ps.flatten = p`, each satisfying `H.posPart.weight q ≤ d_cov`, and
`(ps.length - 1) * (d_cov + 1) ≤ H.posPart.weight p`. -/
theorem greedy_posPart_partition {H : Graph} (d_cov : ℕ) :
    ∀ (p : List ℕ), H.IsPath p →
      ∃ ps : List (List ℕ), ps ≠ [] ∧ ps.flatten = p ∧
        (∀ q ∈ ps, q ≠ [] ∧ H.posPart.weight q ≤ (d_cov : ℤ)) ∧
        ((ps.length - 1 : ℕ) : ℤ) * ((d_cov : ℤ) + 1) ≤ H.posPart.weight p := by
  classical
  intro p
  induction hn : p.length using Nat.strong_induction_on generalizing p with
  | ind n ih =>
    intro hp
    by_cases hle : H.posPart.weight p ≤ (d_cov : ℤ)
    · refine ⟨[p], List.cons_ne_nil _ _, by simp, ?_, ?_⟩
      · intro q hq; simp at hq; subst hq; exact ⟨hp.1, hle⟩
      · have hnn : 0 ≤ H.posPart.weight p := by
          clear hle ih hn hp
          induction p with
          | nil => simp
          | cons a rest ihr =>
            cases rest with
            | nil => simp
            | cons b bs =>
              rw [weight_cons_cons, wt_posPart]
              have : 0 ≤ max 0 (H.wt a b) := le_max_left 0 _
              omega
        simp [hnn]
    · have hex : ∃ j, (d_cov : ℤ) < H.posPart.weight (p.take j) :=
        ⟨p.length, by simpa using not_le.1 hle⟩
      let j := Nat.find hex
      have hj_gt : (d_cov : ℤ) < H.posPart.weight (p.take j) := Nat.find_spec hex
      have hj_le_len : j ≤ p.length := Nat.find_min' hex (by simpa using not_le.1 hle)
      have hj_ge2 : 2 ≤ j := by
        by_contra hlt
        have h01 : j = 0 ∨ j = 1 := by omega
        rcases h01 with h0 | h1
        · rw [h0, List.take_zero, weight_nil] at hj_gt; omega
        · rcases List.exists_cons_of_ne_nil hp.1 with ⟨a, as, rfl⟩
          rw [h1] at hj_gt
          simp [weight_singleton] at hj_gt
          omega
      let j₀ := j - 1
      have hj₀_pos : 1 ≤ j₀ := by omega
      have hj₀_lt : j₀ < p.length := by omega
      have hj_eq : j = j₀ + 1 := by omega
      have hj₀_le : H.posPart.weight (p.take j₀) ≤ (d_cov : ℤ) := by
        by_contra hgt
        exact Nat.find_min hex (show j₀ < j by omega) (not_le.1 hgt)
      let q₁ := p.take j₀
      let rest := p.drop j₀
      have hq₁_ne : q₁ ≠ [] := List.ne_nil_of_length_pos (by simp [q₁]; omega)
      have hrest_ne : rest ≠ [] := List.ne_nil_of_length_pos (by simp [rest]; omega)
      have hrest_path : H.IsPath rest := hp.of_suffix ⟨q₁, List.take_append_drop j₀ p⟩ hrest_ne
      have hrest_len : rest.length < n := by simp [rest]; omega
      obtain ⟨ps', hps'_ne, hps'_flat, hps'_all, hps'_wt⟩ := ih rest.length hrest_len rest rfl hrest_path
      have hq₁_last : q₁.getLast? = some (p[j₀ - 1]'(by omega)) := by
        rw [List.getLast?_eq_getElem?]
        have hlen1 : q₁.length = j₀ := by simp [q₁]; omega
        rw [hlen1, List.getElem?_eq_getElem (by omega)]
        simp [q₁]
      have hrest_head : rest.head? = some (p[j₀]'hj₀_lt) := by
        rw [List.head?_eq_getElem?, List.getElem?_drop, add_zero, List.getElem?_eq_getElem hj₀_lt]
      have hsplit_eq : q₁ ++ rest = p := List.take_append_drop j₀ p
      have htake_j : p.take (j₀ + 1) = q₁ ++ [p[j₀]'hj₀_lt] :=
        List.take_succ_eq_append_getElem hj₀_lt
      have hwt_j : H.posPart.weight (p.take j) =
          H.posPart.weight q₁ + H.posPart.wt (p[j₀ - 1]'(by omega)) (p[j₀]'hj₀_lt) := by
        rw [hj_eq, htake_j, weight_append_singleton hq₁_last]
      have hwt_p : H.posPart.weight p =
          H.posPart.weight q₁ + H.posPart.wt (p[j₀ - 1]'(by omega)) (p[j₀]'hj₀_lt) +
            H.posPart.weight rest := by
        have h := weight_append (G := H.posPart) hq₁_last hrest_head
        rwa [hsplit_eq] at h
      refine ⟨q₁ :: ps', List.cons_ne_nil _ _, ?_, ?_, ?_⟩
      · simp [hps'_flat, hsplit_eq]
      · intro q hq
        rcases List.mem_cons.1 hq with rfl | hq'
        · exact ⟨hq₁_ne, hj₀_le⟩
        · exact hps'_all q hq'
      · have hps'_pos : 1 ≤ ps'.length := List.length_pos_of_ne_nil hps'_ne
        have hmul : (((q₁ :: ps').length - 1 : ℕ) : ℤ) * ((d_cov : ℤ) + 1) =
            ((d_cov : ℤ) + 1) + ((ps'.length - 1 : ℕ) : ℤ) * ((d_cov : ℤ) + 1) := by
          simp only [List.length_cons, Nat.add_sub_cancel]
          have : (ps'.length : ℤ) = 1 + ((ps'.length - 1 : ℕ) : ℤ) := by omega
          rw [this]; ring
        omega

/-- Lifting a partition `ps` of a simple path `p` into layers `i, i + 1, …, i + ps.length - 1`
of `G''`, starting at layer `i` and ending at layer `i + ps.length - 1`. -/
private theorem lift_partition_layered {H : Graph} (hH : H.IsValid)
    {out : PathCoverOut} {d_cov lam : ℕ} {s x : ℕ}
    (hG'₀_val : out.G'.IsValid)
    (hcov : H.posPart.IsRepPathCover out.G' out.π out.rep (d_cov : ℝ) (lam : ℝ)) :
    let G' := restoreWeights H out.G' out.π
    let G'' := layeredGraph H G' out.π out.rep s x
    ∀ (ps : List (List ℕ)) (i : ℕ),
      ps ≠ [] → i + ps.length ≤ x →
      H.IsSimplePath ps.flatten →
      (∀ q ∈ ps, q ≠ [] ∧ H.posPart.weight q ≤ (d_cov : ℤ)) →
      ∃ (p'' : List ℕ) (startV endV : ℕ),
        ps.flatten.head? = some startV ∧ ps.flatten.getLast? = some endV ∧
        ∃ end' < G'.n, out.π end' = endV ∧
        G''.IsPathFromTo (i * G'.n + out.rep startV)
          ((i + ps.length - 1) * G'.n + end') p'' ∧
        G''.weight p'' = H.weight ps.flatten := by
  intro G' G''
  have hG'_val : G'.IsValid := restoreWeights_isValid hG'₀_val
  have hG''_val : G''.IsValid := layeredGraph_isValid hH hG'_val hcov.2.1
  have hproj : H.IsProjection G' out.π := restoreWeights_isProjection hcov.1.1
  have hembed : ∀ (j : ℕ) (hj : j < x) (q' : List ℕ), G'.IsPath q' →
      G''.IsPath (q'.map fun v => j * G'.n + v) ∧
        G''.weight (q'.map fun v => j * G'.n + v) = G'.weight q' := by
    intro j hj q' hq'
    induction q' with
    | nil => exact absurd rfl hq'.1
    | cons a rest ih =>
      match rest with
      | [] =>
        have ha : a < G'.n := hq'.2.1 a (by simp)
        have hlt := layeredVertex_lt hj ha
        exact ⟨isPath_singleton (by simp [G'', layeredGraph_n]; omega), rfl⟩
      | b :: bs =>
        obtain ⟨ha, hab, hrest⟩ := isPath_cons_cons.1 hq'
        obtain ⟨hp_r, hwt_r⟩ := ih hrest
        have hm := hG'_val.mem_edges_of_adj hab
        have hm'' : (j * G'.n + a, j * G'.n + b, G'.wt a b) ∈ G''.edges :=
          (layeredGraph_mem_edges_iff H G' out.π out.rep s x _).2 (Or.inl ⟨j, hj, _, hm, rfl⟩)
        have hwt'' : G''.wt (j * G'.n + a) (j * G'.n + b) = G'.wt a b := hG''_val.wt_eq_of_mem hm''
        have hlt := layeredVertex_lt hj ha
        simp only [List.map_cons] at hp_r hwt_r ⊢
        rw [weight_cons_cons, weight_cons_cons, hwt'']
        exact ⟨isPath_cons_cons.2 ⟨by simp [G'', layeredGraph_n]; omega, ⟨_, hm''⟩, hp_r⟩,
          by omega⟩
  intro ps
  induction ps with
  | nil => intro _ hne; exact absurd rfl hne
  | cons q qs ih =>
    intro i _ hix hsimp hall
    have hq_ne : q ≠ [] := (hall q (by simp)).1
    have hq_wt : H.posPart.weight q ≤ (d_cov : ℤ) := (hall q (by simp)).2
    have hq_path : H.IsPath q := hsimp.1.of_prefix ⟨qs.flatten, rfl⟩ hq_ne
    have hq_nd : q.Nodup := (List.nodup_append.1 hsimp.2).1
    have hq_simp_pos : H.posPart.IsSimplePath q := ⟨isPath_posPart.2 hq_path, hq_nd⟩
    obtain ⟨q', hq'_path₀, hq'_map, hq'_head⟩ :=
      hcov.2.2 q hq_simp_pos (by exact_mod_cast hq_wt)
    have hq'_path : G'.IsPath q' := (restoreWeights_isPath_iff H out.G' out.π q').2 hq'_path₀
    have hq'_wt_eq : G'.weight q' = H.weight q := by
      have h := (isProjection_map_path hH hG'_val hproj hq'_path).2
      rw [hq'_map] at h; exact h.symm
    rcases List.exists_cons_of_ne_nil hq_ne with ⟨startV, _, hq_cons⟩
    have hq_head : q.head? = some startV := by rw [hq_cons]; rfl
    have hq'_head_eq : q'.head? = some (out.rep startV) := by rw [hq'_head, hq_head]; rfl
    have hq'_ne : q' ≠ [] := hq'_path.1
    let end' := q'.getLast hq'_ne
    have hend'_lt : end' < G'.n := hq'_path.2.1 end' (List.getLast_mem hq'_ne)
    have hq'_last : q'.getLast? = some end' := List.getLast?_eq_some_getLast hq'_ne
    have hq_last : q.getLast? = some (out.π end') := by
      rw [← hq'_map, List.getLast?_map, hq'_last]; rfl
    have hi_lt : i < x := by simp at hix; omega
    obtain ⟨hq''_path, hq''_wt⟩ := hembed i hi_lt q' hq'_path
    let q'' := q'.map fun v => i * G'.n + v
    have hq''_head : q''.head? = some (i * G'.n + out.rep startV) := by
      simp [q'', List.head?_map, hq'_head_eq]
    have hq''_last : q''.getLast? = some (i * G'.n + end') := by
      simp [q'', List.getLast?_map, hq'_last]
    cases qs with
    | nil =>
      refine ⟨q'', startV, out.π end', by simpa using hq_head, by simpa using hq_last,
        end', hend'_lt, rfl, ?_, ?_⟩
      · simp only [List.length_singleton, Nat.add_sub_cancel]
        exact ⟨hq''_path, hq''_head, hq''_last⟩
      · simp [q'', hq''_wt, hq'_wt_eq]
    | cons q₂ qs₂ =>
      have hqs_ne : (q₂ :: qs₂) ≠ [] := List.cons_ne_nil _ _
      have hflat_qs_ne : (q₂ :: qs₂).flatten ≠ [] := by
        intro h
        have h1 : q₂ = [] := (List.append_eq_nil_iff.1 h).1
        exact (hall q₂ (by simp)).1 h1
      have hqs_simp : H.IsSimplePath (q₂ :: qs₂).flatten := by
        refine ⟨hsimp.1.of_suffix ⟨q, rfl⟩ hflat_qs_ne, (List.nodup_append.1 hsimp.2).2.1⟩
      obtain ⟨r'', midV, endV, hmid_head, hend_last, end_r', hend_r'_lt, hend_r'_π, hr''_ft, hr''_wt⟩ :=
        ih (i + 1) hqs_ne (by simp at hix ⊢; omega) hqs_simp (fun x hx => hall x (by simp [hx]))
      have hadj_H : H.Adj (out.π end') midV := by
        have hch := hsimp.1.2.2
        rw [List.flatten_cons] at hch
        have hq_pos : 0 < q.length := List.length_pos_of_ne_nil hq_ne
        have hfl_pos : 0 < (q₂ :: qs₂).flatten.length := List.length_pos_of_ne_nil hflat_qs_ne
        have hidx : q.length - 1 + 1 < (q ++ (q₂ :: qs₂).flatten).length := by
          rw [List.length_append]; omega
        have hstep := hch.getElem (q.length - 1) hidx
        have h1 : (q ++ (q₂ :: qs₂).flatten)[q.length - 1]'(by omega) = out.π end' := by
          rw [List.getElem_append_left (by omega)]
          have hgl : q.getLast hq_ne = out.π end' := by
            rw [List.getLast?_eq_some_getLast hq_ne] at hq_last; exact Option.some.inj hq_last
          rw [← hgl]; exact (List.getLast_eq_getElem hq_ne).symm
        have h2 : (q ++ (q₂ :: qs₂).flatten)[q.length - 1 + 1]'hidx = midV := by
          have heq : q.length - 1 + 1 = q.length := by omega
          have h2a : (q ++ (q₂ :: qs₂).flatten)[q.length - 1 + 1]'hidx =
              (q₂ :: qs₂).flatten[0]'hfl_pos := by
            simp [heq]
          rw [h2a]
          rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hfl_pos] at hmid_head
          exact Option.some.inj hmid_head
        rwa [h1, h2] at hstep
      have hm_inter : (i * G'.n + end', (i + 1) * G'.n + out.rep midV, H.wt (out.π end') midV) ∈ G''.edges :=
        (layeredGraph_mem_edges_iff H G' out.π out.rep s x _).2
          (Or.inr (Or.inl ⟨i, by simp at hix; omega, end', hend'_lt,
            (out.π end', midV, H.wt (out.π end') midV), hH.mem_edges_of_adj hadj_H, rfl, rfl⟩))
      have hwt_inter : G''.wt (i * G'.n + end') ((i + 1) * G'.n + out.rep midV) =
          H.wt (out.π end') midV := hG''_val.wt_eq_of_mem hm_inter
      have hp''_path : G''.IsPath (q'' ++ r'') :=
        isPath_append hq''_path hr''_ft.1 hq''_last hr''_ft.2.1 ⟨_, hm_inter⟩
      have hq''_ne : q'' ≠ [] := by simp [q'', hq'_ne]
      refine ⟨q'' ++ r'', startV, endV, ?_, ?_, end_r', hend_r'_lt, hend_r'_π, ?_, ?_⟩
      · rw [List.flatten_cons, List.head?_append_of_ne_nil _ hq_ne]; exact hq_head
      · rw [List.flatten_cons, List.getLast?_append_of_ne_nil _ hflat_qs_ne]; exact hend_last
      · refine ⟨hp''_path, ?_, ?_⟩
        · rw [List.head?_append_of_ne_nil _ hq''_ne]; exact hq''_head
        · rw [List.getLast?_append_of_ne_nil _ hr''_ft.1.1]
          have hidx_eq : i + (q :: q₂ :: qs₂).length - 1 = i + 1 + (q₂ :: qs₂).length - 1 := by
            simp; omega
          rw [hidx_eq]
          exact hr''_ft.2.2
      · rw [List.flatten_cons]
        rw [weight_append hq''_last hr''_ft.2.1,
          weight_append hq_last hmid_head, hwt_inter, hq''_wt, hq'_wt_eq, hr''_wt]

/-- **Lemma 5.11** (Section 5.2): `d_s(u) ≤ dist_H(s, u)` for every `u ∈ V(H)`. -/
theorem lemma_5_11 {H : Graph} (hH : H.IsValid) {s : ℕ} (hR : H.IsRestricted s)
    {out : PathCoverOut} {d_cov lam k : ℕ}
    (hlam : 1 ≤ lam)
    (hG'₀_val : out.G'.IsValid)
    (hcov : H.posPart.IsRepPathCover out.G' out.π out.rep (d_cov : ℝ) (lam : ℝ))
    (hk_part : k < (2 * lam) * (d_cov + 1))
    (hneg : ∀ v p, H.IsShortestPath s v p → H.negCount p ≤ k)
    (d_s' : ℕ → EReal) {u : ℕ} (hu : u < H.n) :
    let G' := restoreWeights H out.G' out.π
    let x := 2 * lam
    let G'' := layeredGraph H G' out.π out.rep s x
    let s'' := layeredSource G' x
    let φ := layeredPotential G' x d_s'
    combineDists G' out.π x (fun v => (G''.adjust φ).dist s'' v) φ u ≤ H.dist s u := by
  intro G' x G'' s'' φ
  have hG'_val : G'.IsValid := restoreWeights_isValid hG'₀_val
  have hG''_val : G''.IsValid := layeredGraph_isValid hH hG'_val hcov.2.1
  have hφs : φ s'' = 0 := by simp [φ, layeredPotential, s'', layeredSource]
  obtain ⟨p, hp_ft, hp_nd, hp_wt⟩ :=
    exists_simple_shortest_of_no_negCycle hR.no_negCycle (hR.reaches hu)
  have hp_sp : H.IsShortestPath s u p := ⟨hp_ft, hp_wt⟩
  have hwp_le0 : H.weight p ≤ 0 := by
    have h1 := hR.dist_le_zero hH hu
    rw [← hp_sp.2] at h1
    have h1' : (H.weight p : ℝ) ≤ 0 := EReal.coe_le_coe_iff.1 h1
    exact_mod_cast h1'
  have hpos_le : H.posPart.weight p ≤ (k : ℤ) := by
    have hweq := weight_eq_posPart_sub_negCount hH (fun e he => (hR.1 e he).1) hp_sp.1.1
    have hnc := hneg u p hp_sp
    omega
  obtain ⟨ps, hps_ne, hps_flat, hps_all, hps_wt⟩ := greedy_posPart_partition d_cov p hp_sp.1.1
  have hps_len_le : ps.length ≤ x := by
    have h1 : ((ps.length - 1 : ℕ) : ℤ) * ((d_cov : ℤ) + 1) < (x : ℤ) * ((d_cov : ℤ) + 1) := by
      have hk_z : (k : ℤ) < (x : ℤ) * ((d_cov : ℤ) + 1) := by exact_mod_cast hk_part
      omega
    have hpos_d : (0 : ℤ) < (d_cov : ℤ) + 1 := by omega
    have h2 : ((ps.length - 1 : ℕ) : ℤ) < (x : ℤ) := lt_of_mul_lt_mul_right h1 (le_of_lt hpos_d)
    have h3 : ps.length - 1 < x := by exact_mod_cast h2
    omega
  have hsimp_flat : H.IsSimplePath ps.flatten := by rw [hps_flat]; exact ⟨hp_sp.1.1, hp_nd⟩
  obtain ⟨p'', startV, endV, hstart, hend, end', hend'_lt, hend'_π, hp''_ft, hp''_wt⟩ :=
    lift_partition_layered (s := s) (x := x) hH hG'₀_val hcov ps 0 hps_ne (by omega) hsimp_flat hps_all
  have hstart_eq : startV = s := by
    rw [hps_flat] at hstart; exact Option.some.inj (hstart.symm.trans hp_sp.1.2.1)
  have hend_eq : endV = u := by
    rw [hps_flat] at hend; exact Option.some.inj (hend.symm.trans hp_sp.1.2.2)
  rw [hstart_eq] at hp''_ft
  rw [hend_eq] at hend'_π
  have hrep_s := hcov.2.1 s hR.2.2.1
  have hsrc_e : (s'', 0 * G'.n + out.rep s, 0) ∈ G''.edges :=
    (layeredGraph_mem_edges_iff H G' out.π out.rep s x _).2
      (Or.inr (Or.inr ⟨0, by omega, out.rep s, hrep_s.1, hrep_s.2, rfl⟩))
  have hfull_path : G''.IsPathFromTo s'' ((0 + ps.length - 1) * G'.n + end') (s'' :: p'') := by
    rcases List.exists_cons_of_ne_nil hp''_ft.1.1 with ⟨a, rest, hpa⟩
    rw [hpa] at hp''_ft ⊢
    have ha : a = 0 * G'.n + out.rep s := by simpa using hp''_ft.2.1
    subst ha
    refine ⟨isPath_cons_cons.2 ⟨by simp [s'', layeredSource, G'', layeredGraph_n],
      ⟨_, hsrc_e⟩, hp''_ft.1⟩, rfl, ?_⟩
    simpa [List.getLast?_cons_cons] using hp''_ft.2.2
  have hfull_wt : G''.weight (s'' :: p'') = H.weight p := by
    rcases List.exists_cons_of_ne_nil hp''_ft.1.1 with ⟨a, rest, hpa⟩
    rw [hpa] at hp''_ft hp''_wt ⊢
    have ha : a = 0 * G'.n + out.rep s := by simpa using hp''_ft.2.1
    subst ha
    rw [weight_cons_cons, hG''_val.wt_eq_of_mem hsrc_e, zero_add, hp''_wt, hps_flat]
  let i := ps.length - 1
  have hi_lt : i < x := by
    have hpos := List.length_pos_of_ne_nil hps_ne
    omega
  have hi_eq : 0 + ps.length - 1 = i := by omega
  rw [hi_eq] at hfull_path
  unfold combineDists
  refine (iInf_le _ i).trans ((iInf_le _ hi_lt).trans ((iInf_le _ end').trans
    ((iInf_le _ hend'_lt).trans ((iInf_le _ hend'_π).trans ?_))))
  rw [adjust_dist_add_pot hφs, ← hp_sp.2, ← hfull_wt]
  exact dist_le_weight hfull_path

/-! ## Lemma 5.6 (given a path cover valid on every call) -/

/-- When `d_s'` agrees with `GC.dist G'.n` on all vertices `< G'.n`, `layeredPotential G' x d_s'`
equals `layeredPotential G' x (GC.dist G'.n)` everywhere, so Lemma 5.9 validates the Lemma 5.4
call on `G''_φ`. -/
theorem layeredPotential_congr {G' : Graph} {x : ℕ} {d₁ d₂ : ℕ → EReal}
    (h : ∀ v' < G'.n, d₁ v' = d₂ v') :
    layeredPotential G' x d₁ = layeredPotential G' x d₂ := by
  funext v
  unfold layeredPotential
  split_ifs with hv
  · have hn : 0 < G'.n := by
      by_contra h0; push Not at h0
      have : G'.n = 0 := by omega
      rw [this, mul_zero] at hv; omega
    rw [h _ (Nat.mod_lt v hn)]
  · rfl

/-- **Lemma 5.6** (Section 5.2, given a path cover function valid on every valid nonnegative
graph at slack `lam ≥ 1`): `kSSSP` computes `H.dist s u` for every `u < H.n`, and every call to
Lemma 5.4 inside the recursion satisfies Lemma 5.9.
See `Recurrence.lean` for `lemma_5_6` instantiated directly on `PathCoverTool`. -/
theorem lemma_5_6_of_cover (pc : Graph → ℕ → ℕ → PathCoverOut) (lam : ℕ) (hlam : 1 ≤ lam)
    (hpc : ∀ H d, H.IsValid → H.IsNonneg → 1 ≤ d →
      (pc H d lam).G'.IsValid ∧
        H.IsRepPathCover (pc H d lam).G' (pc H d lam).π (pc H d lam).rep (d : ℝ) (lam : ℝ))
    (scc : SCCTool) :
    ∀ k H s, H.IsValid → H.IsRestricted s →
      (∀ v p, H.IsShortestPath s v p → H.negCount p ≤ k) →
      ∀ u < H.n, kSSSP pc lam scc H s k u = H.dist s u := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro H s hH hR hneg u hu
    rw [kSSSP]
    split_ifs with hk
    · rfl
    · have hge : 2 * lam ≤ k := by omega
      let d_cov := k / (2 * lam)
      have hd_pos : 1 ≤ d_cov := Nat.div_pos hge (by omega)
      have hlam_d : lam * d_cov ≤ k / 2 := by
        have h1 : (2 * lam) * d_cov ≤ k := Nat.mul_div_le k (2 * lam)
        have h2 : 2 * (lam * d_cov) = (2 * lam) * d_cov := by ring
        omega
      have hk_part : k < (2 * lam) * (d_cov + 1) := by
        have h1 := Nat.lt_mul_div_succ k (show 0 < 2 * lam by omega)
        simpa [d_cov, Nat.mul_comm] using h1
      obtain ⟨hG'₀_val, hcov⟩ := hpc H.posPart d_cov hH.posPart (isNonneg_posPart H) hd_pos
      let out := pc H.posPart d_cov lam
      let G' := restoreWeights H out.G' out.π
      let GC := sccGraph G' (scc.comp G')
      have ⟨hGC_val, hGC_R⟩ := lemma_5_7 hH hR hG'₀_val hcov scc
      have hGC_neg : ∀ v' p, GC.IsShortestPath G'.n v' p → GC.negCount p ≤ k / 2 :=
        fun _ _ hp => lemma_5_8 hH hR hG'₀_val hcov scc hlam_d hp
      -- By IH, the recursive call computes `GC.dist G'.n`, validating Lemma 5.4 via Lemma 5.9.
      have hrec : ∀ v' < G'.n, kSSSP pc lam scc GC G'.n (k / 2) v' = GC.dist G'.n v' :=
        fun v' hv' => ih (k / 2) (by omega) GC G'.n hGC_val hGC_R hGC_neg v'
          (by change v' < G'.n + 1; omega)
      have hφ_eq : layeredPotential G' (2 * lam) (kSSSP pc lam scc GC G'.n (k / 2)) =
          layeredPotential G' (2 * lam) (GC.dist G'.n) :=
        layeredPotential_congr hrec
      have _hDAG_valid := lemma_5_9 (x := 2 * lam) hH hR hG'₀_val hcov scc
      apply le_antisymm
      · exact lemma_5_11 hH hR hlam hG'₀_val hcov hk_part hneg _ hu
      · exact lemma_5_10 hH hG'₀_val hcov _

end NegSSSP.KSSSP
