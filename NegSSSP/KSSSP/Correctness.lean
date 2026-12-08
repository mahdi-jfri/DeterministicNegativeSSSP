module

public import NegSSSP.KSSSP.Model
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

/-!
# Correctness of `kSSSP`: validity of oracle calls (Section 5.2, Lemmas 5.7–5.9)

This file formalizes the first half of Section 5.2 of arXiv:2511.08551v1 ("Validity of oracle
calls"), following the paper's proofs step by step:

* `lemma_5_7`: `(G^C, s')` is a valid restricted SSSP instance.
* `lemma_5_8`: every shortest path from `s'` in `G^C` uses at most `k / 2` negative edges.
* `lemma_5_9`: every edge `(u'', v'')` of `G''_φ` with endpoints in the same SCC of `G''_φ` has
  nonnegative weight (the premise of Lemma 5.4).
-/

@[expose] public section

namespace NegSSSP.KSSSP

open Graph

/-! ## Helper facts for `G^C` and `G''` -/

/-- `HasReps G' π rep {v | v < H.n}` implies `H.n ≤ G'.n`, because `rep` is injective on
`{0, …, H.n - 1}`. -/
theorem n_le_of_hasReps {H G' : Graph} {π rep : ℕ → ℕ}
    (hreps : HasReps G' π rep {v | v < H.n}) : H.n ≤ G'.n := by
  have hinj : Set.InjOn rep (Finset.range H.n : Set ℕ) := by
    intro a ha b hb heq
    have ha' : a < H.n := Finset.mem_range.1 ha
    have hb' : b < H.n := Finset.mem_range.1 hb
    have h1 := (hreps a ha').2
    have h2 := (hreps b hb').2
    rw [← h1, heq, h2]
  have hsub : (Finset.range H.n).image rep ⊆ Finset.range G'.n := by
    intro x hx
    rcases Finset.mem_image.1 hx with ⟨v, hv, rfl⟩
    exact Finset.mem_range.2 (hreps v (Finset.mem_range.1 hv)).1
  calc H.n = (Finset.range H.n).card := (Finset.card_range H.n).symm
    _ = ((Finset.range H.n).image rep).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range G'.n).card := Finset.card_le_card hsub
    _ = G'.n := Finset.card_range G'.n

/-- A path in `G^C` that avoids `s' = G'.n` is a path in `G'` with the same weight, and all its
vertices lie in the same SCC of `G'`. -/
theorem sccGraph_path_avoiding_src {G' : Graph} (hG' : G'.IsValid) (scc : SCCTool)
    {p : List ℕ} (hp : (sccGraph G' (scc.comp G')).IsPath p) (hno : G'.n ∉ p) :
    G'.IsPath p ∧ (sccGraph G' (scc.comp G')).weight p = G'.weight p ∧
      ∀ u ∈ p, ∀ v ∈ p, v ∈ G'.scc u := by
  match p with
  | [] => exact absurd rfl hp.1
  | [a] =>
    have ha_lt : a < G'.n + 1 := hp.2.1 a (by simp)
    have ha_ne : a ≠ G'.n := fun h => hno (by simp [h])
    have ha : a < G'.n := by omega
    refine ⟨isPath_singleton ha, rfl, fun u hu v hv => ?_⟩
    simp only [List.mem_singleton] at hu hv
    subst hu; subst hv
    exact mem_scc_self ha
  | a :: b :: rest =>
    obtain ⟨ha_lt, hab, hrest⟩ := isPath_cons_cons.1 hp
    have ha_lt' : a < G'.n + 1 := ha_lt
    have ha_ne : a ≠ G'.n := fun h => hno (by simp [h])
    have ha : a < G'.n := by omega
    have hno_rest : G'.n ∉ b :: rest := fun h => hno (List.mem_cons_of_mem a h)
    obtain ⟨hpath_r, hwt_r, hscc_r⟩ := sccGraph_path_avoiding_src hG' scc hrest hno_rest
    obtain ⟨c, hc⟩ := hab
    have hmem_e : (a, b, c) ∈ G'.edges ∧ scc.comp G' a = scc.comp G' b := by
      rcases (sccGraph_mem_edges_iff G' (scc.comp G') (a, b, c)).1 hc with h | ⟨h1, _, _⟩
      · exact h
      · exact absurd h1 ha_ne
    have hab' : G'.Adj a b := ⟨_, hmem_e.1⟩
    have hb : b < G'.n := (hG'.1 _ hmem_e.1).2
    have hab_scc : b ∈ G'.scc a := (scc.same_scc G' hG' a ha b hb).1 hmem_e.2
    have hwt_ab : (sccGraph G' (scc.comp G')).wt a b = G'.wt a b :=
      sccGraph_wt_intra hG' (scc.comp G') hab' hmem_e.2
    refine ⟨isPath_cons_cons.2 ⟨ha, hab', hpath_r⟩, ?_, ?_⟩
    · rw [weight_cons_cons, weight_cons_cons, hwt_ab, hwt_r]
    · intro u hu v hv
      rcases List.mem_cons.1 hu with rfl | hu'
      · rcases List.mem_cons.1 hv with rfl | hv'
        · exact mem_scc_self ha
        · exact mem_scc_trans hab_scc (hscc_r b (by simp) v hv')
      · rcases List.mem_cons.1 hv with rfl | hv'
        · exact mem_scc_symm (mem_scc_trans hab_scc (hscc_r b (by simp) u hu'))
        · exact hscc_r u hu' v hv'

/-- Any path in `G^C` whose vertices include `s' = G'.n` can only have `s'` as its first vertex. -/
theorem sccGraph_src_not_mem_tail {G' : Graph} (hG' : G'.IsValid) (comp : ℕ → ℕ)
    {a : ℕ} {rest : List ℕ} (hp : (sccGraph G' comp).IsPath (a :: rest)) : G'.n ∉ rest := by
  induction rest generalizing a with
  | nil => simp
  | cons b bs ih =>
    obtain ⟨_, hab, hrest⟩ := isPath_cons_cons.1 hp
    obtain ⟨c, hc⟩ := hab
    have hb_ne : b ≠ G'.n := sccGraph_no_inEdge_src hG' comp hc
    intro hmem
    rcases List.mem_cons.1 hmem with rfl | hmem'
    · exact hb_ne rfl
    · exact ih hrest hmem'

/-- Any path in `G''` that starts at a non-source vertex avoids `s''` and has monotonically
non-decreasing layer index `v / G'.n`. -/
theorem layeredGraph_path_layer_mono {H G' : Graph} {π rep : ℕ → ℕ} {s x : ℕ}
    (hH : H.IsValid) (hG' : G'.IsValid) (hreps : HasReps G' π rep {v | v < H.n})
    {a b : ℕ} {p : List ℕ}
    (hp : (layeredGraph H G' π rep s x).IsPathFromTo a b p) (ha : a ≠ x * G'.n) :
    (∀ v ∈ p, v < x * G'.n) ∧ a / G'.n ≤ b / G'.n := by
  induction p generalizing a with
  | nil => exact absurd rfl hp.1.1
  | cons u rest ih =>
    have hu : u = a := by simpa using hp.2.1
    subst hu
    match rest with
    | [] =>
      have hb : u = b := by simpa using hp.2.2
      subst hb
      have hu_lt : u < x * G'.n + 1 := hp.1.2.1 u (by simp)
      exact ⟨fun v hv => by simp at hv; subst hv; omega, le_refl _⟩
    | v :: vs =>
      obtain ⟨_, huv, hrest⟩ := isPath_cons_cons.1 hp.1
      obtain ⟨c, hc⟩ := huv
      have hmono := layeredGraph_layer_mono hH hG' hreps hc ha
      have hlast : (v :: vs).getLast? = some b := by
        simpa [List.getLast?_cons_cons] using hp.2.2
      have hih := ih ⟨hrest, rfl, hlast⟩ (by dsimp only at hmono; omega)
      refine ⟨fun z hz => ?_, by dsimp only at hmono; omega⟩
      rcases List.mem_cons.1 hz with rfl | hz'
      · exact hmono.2.1
      · exact hih.1 z hz'

/-! ## Lemma 5.7: `(G^C, s')` is a restricted SSSP instance -/

/-- **Lemma 5.7** (Section 5.2): `(G^C, s')` is a valid restricted SSSP instance. -/
theorem lemma_5_7 {H : Graph} (hH : H.IsValid) {s : ℕ} (hR : H.IsRestricted s)
    {out : PathCoverOut} {d lam : ℝ}
    (hG'₀_val : out.G'.IsValid)
    (hcov : H.posPart.IsRepPathCover out.G' out.π out.rep d lam)
    (scc : SCCTool) :
    let G' := restoreWeights H out.G' out.π
    let GC := sccGraph G' (scc.comp G')
    GC.IsValid ∧ GC.IsRestricted G'.n := by
  intro G' GC
  have hG'_val : G'.IsValid := restoreWeights_isValid hG'₀_val
  have hproj : H.IsProjection G' out.π := restoreWeights_isProjection hcov.1.1
  have hn_le : H.n ≤ G'.n := n_le_of_hasReps hcov.2.1
  refine ⟨sccGraph_isValid hG'_val _, ?_, ?_, ?_, ?_⟩
  · -- Bullet 1: edge weights lie in `{-1, 0, 1, …, GC.n}`.
    intro e he
    rcases (sccGraph_mem_edges_iff G' (scc.comp G') e).1 he with ⟨hm, _⟩ | ⟨_, _, h0⟩
    · have hpr := hproj.2 e hm
      have hmemH := hH.mem_edges_of_adj hpr.1
      have hbd := hR.1 _ hmemH
      dsimp only at hbd
      rw [hpr.2]
      change -1 ≤ H.wt (out.π e.1) (out.π e.2.1) ∧ H.wt (out.π e.1) (out.π e.2.1) ≤ ((G'.n + 1 : ℕ) : ℤ)
      omega
    · rw [h0]; omega
  · -- Bullet 2: every cycle `c` in `GC` satisfies `c.length ≤ GC.cycleWeight c`.
    intro c hc
    have hno : G'.n ∉ c := by
      intro hmem
      have hpath := hc.2
      rcases List.exists_cons_of_ne_nil hc.1 with ⟨a, as, rfl⟩
      have htake : (a :: as) ++ (a :: as).take 1 = a :: (as ++ [a]) := by simp
      rw [htake] at hpath
      have hnot := sccGraph_src_not_mem_tail hG'_val (scc.comp G') hpath
      rcases List.mem_cons.1 hmem with rfl | hmem'
      · exact hnot (by simp)
      · exact hnot (List.mem_append_left [a] hmem')
    have hno_ext : G'.n ∉ c ++ c.take 1 := by
      intro hmem
      rcases List.mem_append.1 hmem with h1 | h2
      · exact hno h1
      · exact hno (List.mem_of_mem_take h2)
    obtain ⟨hG'_path, hG'_wt, _⟩ := sccGraph_path_avoiding_src hG'_val scc hc.2 hno_ext
    obtain ⟨hH_path, hH_wt⟩ := isProjection_map_path hH hG'_val hproj hG'_path
    have hcycH : H.IsCycle (c.map out.π) := by
      refine ⟨by simpa using hc.1, ?_⟩
      rwa [List.map_append, List.map_take] at hH_path
    have hbd := hR.2.1 (c.map out.π) hcycH
    unfold Graph.cycleWeight at hbd ⊢
    rw [← List.map_take, ← List.map_append, hH_wt, ← hG'_wt] at hbd
    rw [List.length_map] at hbd
    exact hbd
  · -- Bullet 3a: `s' < GC.n`.
    change G'.n < G'.n + 1; omega
  · -- Bullet 3b: `(s', v', 0) ∈ GC.edges` for all `v' < GC.n` with `v' ≠ s'`.
    intro v' hv' hne
    change v' < G'.n + 1 at hv'
    rw [sccGraph_mem_edges_iff]
    exact Or.inr ⟨rfl, by dsimp only; omega, rfl⟩

/-! ## Lemma 5.8: shortest paths from `s'` in `G^C` use at most `k / 2` negative edges -/

/-- **Lemma 5.8** (Section 5.2): when `lam * d_cov ≤ k / 2`, every shortest path from `s'` in
`G^C` uses at most `k / 2` negative edges. -/
theorem lemma_5_8 {H : Graph} (hH : H.IsValid) {s : ℕ} (hR : H.IsRestricted s)
    {out : PathCoverOut} {d_cov lam k : ℕ}
    (hG'₀_val : out.G'.IsValid)
    (hcov : H.posPart.IsRepPathCover out.G' out.π out.rep (d_cov : ℝ) (lam : ℝ))
    (scc : SCCTool)
    (hlam_d : lam * d_cov ≤ k / 2)
    {v' : ℕ} {p : List ℕ}
    (hp : (sccGraph (restoreWeights H out.G' out.π) (scc.comp (restoreWeights H out.G' out.π))).IsShortestPath
      (restoreWeights H out.G' out.π).n v' p) :
    (sccGraph (restoreWeights H out.G' out.π) (scc.comp (restoreWeights H out.G' out.π))).negCount p ≤
      k / 2 := by
  let G' := restoreWeights H out.G' out.π
  let GC := sccGraph G' (scc.comp G')
  have hG'_val : G'.IsValid := restoreWeights_isValid hG'₀_val
  have hproj₀ : H.posPart.IsProjection out.G' out.π := hcov.1.1
  have hproj : H.IsProjection G' out.π := restoreWeights_isProjection hproj₀
  have hG'₀_nn : out.G'.IsNonneg := by
    intro e he
    have hpr := hproj₀.2 e he
    rw [hpr.2]
    exact isNonneg_posPart H _ (hH.posPart.mem_edges_of_adj hpr.1)
  have ⟨hGC_val, hGC_R⟩ := lemma_5_7 hH hR hG'₀_val hcov scc
  rcases List.exists_cons_of_ne_nil hp.1.1.1 with ⟨a, rest, rfl⟩
  have ha : a = G'.n := by simpa using hp.1.2.1
  subst ha
  cases rest with
  | nil => simp [Graph.negCount]
  | cons u' p'tail =>
    let p' := u' :: p'tail
    have hno : G'.n ∉ p' := sccGraph_src_not_mem_tail hG'_val (scc.comp G') hp.1.1
    obtain ⟨_, hsu', hp'_GC⟩ := isPath_cons_cons.1 hp.1.1
    obtain ⟨hp'_G', hwt_p', hscc_p'⟩ := sccGraph_path_avoiding_src hG'_val scc hp'_GC hno
    have hu'_lt : u' < G'.n := hp'_G'.2.1 u' (by simp)
    have hv'_last : p'.getLast? = some v' := by
      simpa [p', List.getLast?_cons_cons] using hp.1.2.2
    have hv'_mem : v' ∈ p' := List.mem_of_getLast? hv'_last
    have hv'_lt : v' < G'.n := hp'_G'.2.1 v' hv'_mem
    have hwt0 : GC.wt G'.n u' = 0 := sccGraph_wt_src hG'_val (scc.comp G') hu'_lt
    have hneg_eq : GC.negCount (G'.n :: p') = GC.negCount p' := by
      change GC.negCount (G'.n :: u' :: p'tail) = GC.negCount (u' :: p'tail)
      rw [negCount_cons_cons, hwt0]
      simp
    have hwt_le_zero : GC.weight p' ≤ 0 := by
      have hv'_GC : v' < GC.n := by change v' < G'.n + 1; omega
      have hdist_le : GC.dist G'.n v' ≤ ((0 : ℝ) : EReal) :=
        hGC_R.dist_le_zero hGC_val hv'_GC
      have hwp : ((GC.weight (G'.n :: p') : ℝ) : EReal) ≤ ((0 : ℝ) : EReal) := by
        rw [hp.2]; exact hdist_le
      have hwp' : GC.weight (G'.n :: p') ≤ 0 := by
        exact_mod_cast (EReal.coe_le_coe_iff.1 hwp)
      change GC.weight (G'.n :: u' :: p'tail) ≤ 0 at hwp'
      rw [weight_cons_cons, hwt0, zero_add] at hwp'
      exact hwp'
    change GC.negCount (G'.n :: p') ≤ k / 2
    rw [hneg_eq]
    by_cases hlen : p'.length ≤ 1
    · have h1 := negCount_le_length_sub_one GC p'
      omega
    have hv'_scc : v' ∈ out.G'.scc u' := by
      have h := hscc_p' u' (by simp) v' hv'_mem
      rwa [restoreWeights_scc_eq] at h
    have hu'_scc : u' ∈ out.G'.scc u' := mem_scc_self hu'_lt
    have hdistIn : out.G'.distIn (out.G'.scc u') v' u' ≤ (((lam : ℝ) * (d_cov : ℝ)) : EReal) :=
      hcov.1.2.2 u' v' hv'_scc u' hu'_scc
    obtain ⟨q, hq_ft, _, hq_wt⟩ :=
      exists_path_in_le_of_distIn hG'₀_val hG'₀_nn hdistIn
    obtain ⟨hp_H, hp_H_wt⟩ := isProjection_map_path hH hG'_val hproj hp'_G'
    obtain ⟨hq_Hpos, hq_Hpos_wt⟩ := isProjection_map_path hH.posPart hG'₀_val hproj₀ hq_ft.1
    have hq_H : H.IsPath (q.map out.π) := isPath_posPart.1 hq_Hpos
    have hq_H_wt_le : H.weight (q.map out.π) ≤ (lam : ℤ) * (d_cov : ℤ) := by
      have h1 : H.weight (q.map out.π) ≤ H.posPart.weight (q.map out.π) :=
        weight_le_posPart H (q.map out.π)
      have h2 : out.G'.weight q ≤ (lam : ℤ) * (d_cov : ℤ) := by
        exact_mod_cast hq_wt
      omega
    let P := p'.map out.π
    let Q := q.map out.π
    have hP_head : P.head? = some (out.π u') := by simp [P, p']
    have hP_last : P.getLast? = some (out.π v') := by
      simp [P, List.getLast?_map, hv'_last]
    have hQ_head : Q.head? = some (out.π v') := by
      simp [Q, List.head?_map, hq_ft.2.1]
    have hQ_last : Q.getLast? = some (out.π u') := by
      simp [Q, List.getLast?_map, hq_ft.2.2]
    let c := P.dropLast ++ Q.dropLast
    have hP_dl_ne : P.dropLast ≠ [] := by
      intro h; have := congrArg List.length h; simp [P] at this; omega
    have hc_ne : c ≠ [] := by
      intro h; exact hP_dl_ne (List.append_eq_nil_iff.1 h).1
    have hc_take1 : c.take 1 = [out.π u'] := by
      have h1 : c.head? = some (out.π u') := by
        rw [show c = P.dropLast ++ Q.dropLast from rfl, List.head?_append_of_ne_nil _ hP_dl_ne]
        have hP_eq : P = P.dropLast ++ [out.π v'] := by
          have hneP : P ≠ [] := by simp [P, p']
          have hlastP : P.getLast hneP = out.π v' := by
            rw [List.getLast?_eq_some_getLast hneP] at hP_last; exact Option.some.inj hP_last
          rw [← hlastP]; exact (List.dropLast_append_getLast hneP).symm
        have := hP_head
        rw [hP_eq, List.head?_append_of_ne_nil _ hP_dl_ne] at this
        exact this
      rcases List.exists_cons_of_ne_nil hc_ne with ⟨x, xs, hx⟩
      rw [hx] at h1 ⊢
      simp only [List.head?_cons, Option.some.injEq] at h1
      subst h1; rfl
    have hQ_eq : Q.dropLast ++ [out.π u'] = Q := by
      have hneQ : Q ≠ [] := hq_H.1
      have hlastQ : Q.getLast hneQ = out.π u' := by
        rw [List.getLast?_eq_some_getLast hneQ] at hQ_last; exact Option.some.inj hQ_last
      rw [← hlastQ]; exact List.dropLast_append_getLast hneQ
    have hc_ext : c ++ c.take 1 = P.dropLast ++ Q := by
      rw [hc_take1]
      dsimp only [c]
      rw [List.append_assoc, hQ_eq]
    have hc_is : H.IsCycle c := by
      refine ⟨hc_ne, ?_⟩
      rw [hc_ext]
      exact isPath_dropLast_append hp_H hq_H hP_last hQ_head
    have hcw : H.cycleWeight c = H.weight P + H.weight Q := by
      unfold Graph.cycleWeight
      rw [hc_ext]
      exact weight_dropLast_append H hP_last hQ_head
    have hbd := hR.2.1 c hc_is
    have hclen : c.length = (p'.length - 1) + (q.length - 1) := by
      simp [c, P, Q]
    have hneg_le : GC.negCount p' ≤ p'.length - 1 := negCount_le_length_sub_one GC p'
    have hP_wt_le : H.weight P ≤ 0 := by
      change H.weight (List.map out.π (u' :: p'tail)) ≤ 0
      rw [hp_H_wt, ← hwt_p']
      exact hwt_le_zero
    have hQ_wt_le : H.weight Q ≤ (lam : ℤ) * (d_cov : ℤ) := hq_H_wt_le
    have hlam_d_z : (lam : ℤ) * (d_cov : ℤ) ≤ ((k / 2 : ℕ) : ℤ) := by exact_mod_cast hlam_d
    omega

/-! ## Lemma 5.9: edges inside an SCC of `G''_φ` are nonnegative -/

/-- A path in `G''` between two vertices in the same layer `i` stays entirely in layer `i` and
maps via `v ↦ v % G'.n` to a path in `G'`. -/
private theorem layeredGraph_same_layer_path {H G' : Graph} {π rep : ℕ → ℕ} {s x : ℕ}
    (hH : H.IsValid) (hG' : G'.IsValid) (hreps : HasReps G' π rep {v | v < H.n})
    {a b : ℕ} {p : List ℕ}
    (hp : (layeredGraph H G' π rep s x).IsPathFromTo a b p)
    (ha : a ≠ x * G'.n) (hlayer : a / G'.n = b / G'.n) :
    G'.IsPathFromTo (a % G'.n) (b % G'.n) (p.map (· % G'.n)) := by
  induction p generalizing a with
  | nil => exact absurd rfl hp.1.1
  | cons u rest ih =>
    have hu : u = a := by simpa using hp.2.1
    subst hu
    match rest with
    | [] =>
      have hb : u = b := by simpa using hp.2.2
      subst hb
      have hu_lt : u < x * G'.n := (layeredGraph_path_layer_mono hH hG' hreps hp ha).1 u (by simp)
      have hn_pos : 0 < G'.n := by
        by_contra h0; push Not at h0
        have : G'.n = 0 := by omega
        rw [this, mul_zero] at hu_lt; omega
      exact isPathFromTo_singleton (Nat.mod_lt u hn_pos)
    | v :: vs =>
      obtain ⟨_, huv, hrest⟩ := isPath_cons_cons.1 hp.1
      obtain ⟨c, hc⟩ := huv
      have hmono := layeredGraph_layer_mono hH hG' hreps hc ha
      have hlast : (v :: vs).getLast? = some b := by
        simpa [List.getLast?_cons_cons] using hp.2.2
      have hmono_rest := layeredGraph_path_layer_mono hH hG' hreps ⟨hrest, rfl, hlast⟩
        (by dsimp only at hmono; omega)
      have hv_layer : v / G'.n = b / G'.n := by dsimp only at hmono; omega
      have huv_layer : u / G'.n = v / G'.n := by omega
      have huv_G' : G'.Adj (u % G'.n) (v % G'.n) := by
        rcases (layeredGraph_mem_edges_iff H G' π rep s x (u, v, c)).1 hc with
          ⟨i, _, e', he', heq⟩ | ⟨i, _, u', hu', eh, heh, _, heq⟩ | ⟨_, _, _, _, _, heq⟩
        · simp only [Prod.mk.injEq] at heq
          rcases heq with ⟨rfl, rfl, _⟩
          have h1 := (hG'.1 e' he').1
          have h2 := (hG'.1 e' he').2
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h1,
            Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h2]
          exact ⟨_, he'⟩
        · simp only [Prod.mk.injEq] at heq
          rcases heq with ⟨rfl, rfl, _⟩
          have h2 := (hreps eh.2.1 (hH.1 eh heh).2).1
          have hn : 0 < G'.n := by omega
          have hd1 : (i * G'.n + u') / G'.n = i := by
            rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt hu', add_zero]
          have hd2 : ((i + 1) * G'.n + rep eh.2.1) / G'.n = i + 1 := by
            rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt h2, add_zero]
          omega
        · simp only [Prod.mk.injEq] at heq
          exact absurd heq.1 ha
      have hih := ih ⟨hrest, rfl, hlast⟩ (by dsimp only at hmono; omega) hv_layer
      have hn_pos : 0 < G'.n := by
        have hlt := hmono.2.1
        by_contra h0; push Not at h0
        have : G'.n = 0 := by omega
        rw [this, mul_zero] at hlt; omega
      refine ⟨?_, by simp, ?_⟩
      · simp only [List.map_cons]
        exact isPath_cons_cons.2 ⟨Nat.mod_lt u hn_pos, huv_G', hih.1⟩
      · simpa [List.getLast?_cons_cons] using hih.2.2

/-- **Lemma 5.9** (Section 5.2): for every edge `(u'', v'') ∈ E(G''_φ)` with `u'', v''` in the
same SCC of `G''_φ`, we have `w_{G''_φ}(u'', v'') ≥ 0`. -/
theorem lemma_5_9 {H : Graph} (hH : H.IsValid) {s : ℕ} (hR : H.IsRestricted s)
    {out : PathCoverOut} {d lam : ℝ} {x : ℕ}
    (hG'₀_val : out.G'.IsValid)
    (hcov : H.posPart.IsRepPathCover out.G' out.π out.rep d lam)
    (scc : SCCTool) :
    let G' := restoreWeights H out.G' out.π
    let GC := sccGraph G' (scc.comp G')
    let G'' := layeredGraph H G' out.π out.rep s x
    let φ := layeredPotential G' x (GC.dist G'.n)
    ∀ e ∈ (G''.adjust φ).edges, e.2.1 ∈ (G''.adjust φ).scc e.1 → 0 ≤ e.2.2 := by
  intro G' GC G'' φ e he hscc
  have hG'_val : G'.IsValid := restoreWeights_isValid hG'₀_val
  have ⟨hGC_val, hGC_R⟩ := lemma_5_7 hH hR hG'₀_val hcov scc
  simp only [Graph.adjust, List.mem_map] at he
  obtain ⟨e₀, he₀, rfl⟩ := he
  dsimp only at hscc ⊢
  rw [scc_adjust] at hscc
  have hv_ne : e₀.2.1 ≠ x * G'.n := layeredGraph_no_inEdge_src hH hG'_val hcov.2.1 he₀
  have hu_ne : e₀.1 ≠ x * G'.n := by
    intro heq
    obtain ⟨p, hp⟩ := hscc.2
    rw [heq] at hp
    rcases List.exists_cons_of_ne_nil hp.1.1 with ⟨a, rest, hpa⟩
    rw [hpa] at hp
    have ha : a = e₀.2.1 := by simpa using hp.2.1
    subst ha
    cases rest with
    | nil =>
      have : e₀.2.1 = x * G'.n := by simpa using hp.2.2
      exact hv_ne this
    | cons b bs =>
      have hlast_mem : x * G'.n ∈ b :: bs :=
        List.mem_of_getLast? (by simpa [List.getLast?_cons_cons] using hp.2.2)
      have hlt := (layeredGraph_path_layer_mono hH hG'_val hcov.2.1 hp hv_ne).1
        (x * G'.n) (List.mem_cons_of_mem _ hlast_mem)
      omega
  obtain ⟨p₁, hp₁⟩ := hscc.1
  obtain ⟨p₂, hp₂⟩ := hscc.2
  have hm1 := layeredGraph_path_layer_mono hH hG'_val hcov.2.1 hp₁ hu_ne
  have hm2 := layeredGraph_path_layer_mono hH hG'_val hcov.2.1 hp₂ hv_ne
  have hlayer : e₀.1 / G'.n = e₀.2.1 / G'.n := by omega
  have hr₁ : G'.Reaches (e₀.1 % G'.n) (e₀.2.1 % G'.n) :=
    ⟨_, layeredGraph_same_layer_path hH hG'_val hcov.2.1 hp₁ hu_ne hlayer⟩
  have hr₂ : G'.Reaches (e₀.2.1 % G'.n) (e₀.1 % G'.n) :=
    ⟨_, layeredGraph_same_layer_path hH hG'_val hcov.2.1 hp₂ hv_ne hlayer.symm⟩
  have he_G' : (e₀.1 % G'.n, e₀.2.1 % G'.n, e₀.2.2) ∈ G'.edges := by
    rcases (layeredGraph_mem_edges_iff H G' out.π out.rep s x e₀).1 he₀ with
      ⟨i, _, e', he', rfl⟩ | ⟨i, _, u', hu', eh, heh, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩
    · have h1 := (hG'_val.1 e' he').1
      have h2 := (hG'_val.1 e' he').2
      change ((i * G'.n + e'.1) % G'.n, (i * G'.n + e'.2.1) % G'.n, e'.2.2) ∈ G'.edges
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h1,
        Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h2]
      exact he'
    · have h2 : out.rep eh.2.1 < G'.n := (hcov.2.1 eh.2.1 (hH.1 eh heh).2).1
      have hn : 0 < G'.n := by omega
      have hd1 : (i * G'.n + u') / G'.n = i := by
        rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt hu', add_zero]
      have hd2 : ((i + 1) * G'.n + out.rep eh.2.1) / G'.n = i + 1 := by
        rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt h2, add_zero]
      dsimp only at hlayer
      omega
    · exact absurd rfl hu_ne
  let u' := e₀.1 % G'.n
  let v' := e₀.2.1 % G'.n
  have hu'_lt : u' < G'.n := (hG'_val.1 _ he_G').1
  have hv'_lt : v' < G'.n := (hG'_val.1 _ he_G').2
  have hcomp : scc.comp G' u' = scc.comp G' v' :=
    (scc.same_scc G' hG'_val u' hu'_lt v' hv'_lt).2 ⟨hr₁, hr₂⟩
  have he_GC : (u', v', e₀.2.2) ∈ GC.edges :=
    (sccGraph_mem_edges_iff G' (scc.comp G') _).2 (Or.inl ⟨he_G', hcomp⟩)
  have hwt_GC : GC.wt u' v' = e₀.2.2 := hGC_val.wt_eq_of_mem he_GC
  have htri := hGC_val.dist_le_dist_add_wt ⟨_, he_GC⟩ (s := G'.n)
  have hu'_GC : u' < GC.n := by change u' < G'.n + 1; omega
  have hv'_GC : v' < GC.n := by change v' < G'.n + 1; omega
  obtain ⟨zu, hzu⟩ := hGC_R.exists_int_dist hu'_GC
  obtain ⟨zv, hzv⟩ := hGC_R.exists_int_dist hv'_GC
  have hφu : φ e₀.1 = zu := by
    simp only [φ, layeredPotential, hm1.1 e₀.1 (List.mem_of_head? hp₁.2.1), ↓reduceIte]
    change erealToInt (GC.dist G'.n u') = zu
    rw [hzu, erealToInt_coe]
  have hφv : φ e₀.2.1 = zv := by
    simp only [φ, layeredPotential, hm2.1 e₀.2.1 (List.mem_of_head? hp₂.2.1), ↓reduceIte]
    change erealToInt (GC.dist G'.n v') = zv
    rw [hzv, erealToInt_coe]
  rw [hzu, hzv, hwt_GC, ← EReal.coe_add, EReal.coe_le_coe_iff] at htri
  have htri_z : zv ≤ zu + e₀.2.2 := by exact_mod_cast htri
  omega

end NegSSSP.KSSSP
