module

public import NegSSSP.KSSSP.DistBounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 5.3: Graph sizes, recursion depth, and the inductive size invariant

This file formalizes the size analysis of Section 5.3 of arXiv:2511.08551v1:

* `pathCover_n_le`: from Theorem 4.5's degree-sum bound and `IsRestricted`,
  `|V(G')| ≤ |V(H)| + 2 ε |E(H)|` and `|V(G')| ≤ (1 + ε) · 2 |E(H)|`.
* `sccGraph_m_le_general` and `sccGraph_m_le_of_inDeg_zero`: edge bounds on `G^C`.
* `sccGraph_exceeds_paper_bound`: concrete counterexample showing `|E(G^C)|` can exceed
  `(1 + 1 / log n) |E(H)|` when `s` has incoming edges (see `corrections/paper.md`, entry 8).
* `layeredGraph_n_le` and `layeredGraph_m_le`: vertex and edge bounds on `G''`.
* `kSSSPDepth` and `kSSSPDepth_lt_clog2`: the recursion depth is strictly less than
  `⌈log₂(k + 2)⌉`.
* `levelBudget`, `logb_n_le_ten_mul_L`, `pathCover_precond_of_budget`, and the step lemmas
  closing the inductive size invariant across all recursion levels.

Departure from the paper: Section 5.3 writes `T((1 + 1/log n) m, k/2)`, which omits the `|V(G')|`
edges added from `s'` in `G^C` and the growth of `|V(H_t)|` across recursion levels. As shown by
`sccGraph_exceeds_paper_bound`, on a valid restricted graph where `s` has incoming edges, `G^C`
can have `m + n ≈ (3/2) m` edges. However, at level `0` this multiplies `m` by at most a constant
factor once (`(2 + 3ε) m + 1`), and at every recursive level `t ≥ 1` the source `s'` of `G^C` has
in-degree `0`, so all `≥ n - 1` edges out of `rep(s)` leave its singleton SCC and are deleted,
giving `|E(G^C)| ≤ (1 + 3ε) m + 1`. Fixing `N = |V(H_0)|` and `λ = lamConst · ⌈log₂(N + 2)⌉⁶`
keeps `log₂(|V(H_t)| + 2) ≤ 10 · ⌈log₂(N + 2)⌉` and `ε_t ≤ 1 / ⌈log₂(N + 2)⌉` at all levels,
preserving the `O(m log⁸ n)` bound of Lemma 5.3. See `corrections/paper.md`, entry 8.
-/

@[expose] public section

namespace NegSSSP.KSSSP

open Graph

/-! ## Vertex count of `G'` -/

/-- From `IsRepPathCover` and `2 ≤ H.n` (so every vertex of `H` has degree `≥ 1`), the degree
sum `∑_{v ∈ V(G')} deg_H(π(v))` is at least `2 |E(H)| + (|V(G')| - |V(H)|)`. -/
theorem two_mul_m_add_extra_le_deg_sum {H : Graph} (hH : H.IsValid) {s : ℕ}
    (hR : H.IsRestricted s) (hn : 2 ≤ H.n)
    {G' : Graph} {π rep : ℕ → ℕ}
    (hproj : H.posPart.IsProjection G' π) (hreps : HasReps G' π rep {v | v < H.n}) :
    2 * H.m + (G'.n - H.n) ≤ ∑ v ∈ Finset.range G'.n, H.deg (π v) := by
  let R := (Finset.range H.n).image rep
  have hR_sub : R ⊆ Finset.range G'.n := by
    intro x hx
    rcases Finset.mem_image.1 hx with ⟨v, hv, rfl⟩
    exact Finset.mem_range.2 (hreps v (Finset.mem_range.1 hv)).1
  have hinj : Set.InjOn rep (Finset.range H.n : Set ℕ) := by
    intro a ha b hb heq
    have h1 := (hreps a (Finset.mem_range.1 ha)).2
    have h2 := (hreps b (Finset.mem_range.1 hb)).2
    rw [← h1, heq, h2]
  have hR_card : R.card = H.n := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hsum_R : ∑ v ∈ R, H.deg (π v) = 2 * H.m := by
    rw [Finset.sum_image hinj]
    have hcongr : ∑ u ∈ Finset.range H.n, H.deg (π (rep u)) = ∑ u ∈ Finset.range H.n, H.deg u :=
      Finset.sum_congr rfl fun u hu => by rw [(hreps u (Finset.mem_range.1 hu)).2]
    rw [hcongr, hH.sum_deg_eq_two_mul_m]
  have hsum_sdiff : G'.n - H.n ≤ ∑ v ∈ Finset.range G'.n \ R, H.deg (π v) := by
    have h1 : (Finset.range G'.n \ R).card ≤ ∑ v ∈ Finset.range G'.n \ R, H.deg (π v) := by
      calc (Finset.range G'.n \ R).card = ∑ _v ∈ Finset.range G'.n \ R, 1 := by simp
        _ ≤ ∑ v ∈ Finset.range G'.n \ R, H.deg (π v) := by
          refine Finset.sum_le_sum fun v hv => ?_
          have hv_lt : v < G'.n := Finset.mem_range.1 (Finset.mem_sdiff.1 hv).1
          exact hR.deg_pos hn (hproj.1 v hv_lt)
    rw [Finset.card_sdiff_of_subset hR_sub, Finset.card_range, hR_card] at h1
    exact h1
  have hsplit : ∑ v ∈ Finset.range G'.n, H.deg (π v) =
      ∑ v ∈ R, H.deg (π v) + ∑ v ∈ Finset.range G'.n \ R, H.deg (π v) := by
    rw [add_comm, Finset.sum_sdiff hR_sub]
  omega

/-- Vertex count bound for `G'`: `|V(G')| ≤ |V(H)| + 2 ε |E(H)|`. -/
theorem pathCover_n_le {H : Graph} (hH : H.IsValid) {s : ℕ} (hR : H.IsRestricted s)
    (hn : 2 ≤ H.n) {G' : Graph} {π rep : ℕ → ℕ} {ε : ℝ}
    (hproj : H.posPart.IsProjection G' π) (hreps : HasReps G' π rep {v | v < H.n})
    (hdeg : ((∑ v ∈ Finset.range G'.n, H.deg (π v) : ℕ) : ℝ) ≤ (1 + ε) * (2 * (H.m : ℝ))) :
    (G'.n : ℝ) ≤ (H.n : ℝ) + 2 * ε * (H.m : ℝ) := by
  have h1 := two_mul_m_add_extra_le_deg_sum hH hR hn hproj hreps
  have hle : H.n ≤ G'.n := n_le_of_hasReps hreps
  have h1r : (2 * (H.m : ℝ)) + ((G'.n : ℝ) - (H.n : ℝ)) ≤
      ((∑ v ∈ Finset.range G'.n, H.deg (π v) : ℕ) : ℝ) := by
    have hnat : 2 * H.m + (G'.n - H.n) ≤ ∑ v ∈ Finset.range G'.n, H.deg (π v) := h1
    have hr : ((2 * H.m + (G'.n - H.n) : ℕ) : ℝ) ≤
        ((∑ v ∈ Finset.range G'.n, H.deg (π v) : ℕ) : ℝ) := by exact_mod_cast hnat
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hle] at hr
    exact hr
  linarith

/-- Coarser vertex count bound: `|V(G')| ≤ (1 + ε) · 2 |E(H)|` when `2 ≤ H.n`. -/
theorem pathCover_n_le_deg_sum {H : Graph} {s : ℕ} (hR : H.IsRestricted s)
    (hn : 2 ≤ H.n) {G' : Graph} {π : ℕ → ℕ} (hproj : H.posPart.IsProjection G' π) :
    G'.n ≤ ∑ v ∈ Finset.range G'.n, H.deg (π v) := by
  calc G'.n = ∑ _v ∈ Finset.range G'.n, 1 := by simp
    _ ≤ ∑ v ∈ Finset.range G'.n, H.deg (π v) :=
      Finset.sum_le_sum fun v hv => hR.deg_pos hn (hproj.1 v (Finset.mem_range.1 hv))

/-! ## Edge count of `G^C` -/

/-- General upper bound on `|E(G^C)|` (including the top-level call where `inDeg_H(s)` may be
positive): `|E(G^C)| ≤ (2 + 3ε) |E(H)| + 1`. -/
theorem sccGraph_m_le_general {H : Graph} (hH : H.IsValid) {s : ℕ} (hR : H.IsRestricted s)
    (hn : 2 ≤ H.n) {out : PathCoverOut} {ε : ℝ}
    (hproj : H.posPart.IsProjection out.G' out.π)
    (hreps : HasReps out.G' out.π out.rep {v | v < H.n})
    (hedge : (out.G'.m : ℝ) ≤ (1 + ε) * (H.m : ℝ))
    (hdeg : ((∑ v ∈ Finset.range out.G'.n, H.deg (out.π v) : ℕ) : ℝ) ≤
      (1 + ε) * (2 * (H.m : ℝ)))
    (comp : ℕ → ℕ) :
    ((sccGraph (restoreWeights H out.G' out.π) comp).m : ℝ) ≤ (2 + 3 * ε) * (H.m : ℝ) + 1 := by
  let G' := restoreWeights H out.G' out.π
  have hm_le : (sccGraph G' comp).m ≤ G'.m + G'.n := by
    simp only [sccGraph, Graph.m, List.length_append, List.length_map, List.length_range]
    have h1 := List.length_filter_le (fun e : ℕ × ℕ × ℤ => comp e.1 == comp e.2.1) G'.edges
    omega
  have hm_G' : G'.m = out.G'.m := restoreWeights_m H out.G' out.π
  have hn_G' : (G'.n : ℝ) ≤ (H.n : ℝ) + 2 * ε * (H.m : ℝ) := by
    change (out.G'.n : ℝ) ≤ _
    exact pathCover_n_le hH hR hn hproj hreps hdeg
  have hn_H : (H.n : ℝ) ≤ (H.m : ℝ) + 1 := by exact_mod_cast isRestricted_n_le_m_add_one hR
  have hm_r : ((sccGraph G' comp).m : ℝ) ≤ (G'.m : ℝ) + (G'.n : ℝ) := by exact_mod_cast hm_le
  rw [hm_G'] at hm_r
  linarith

/-- Refined upper bound on `|E(G^C)|` when `H.inDeg s = 0` (which holds at every recursive level
`t ≥ 1` since `sccGraph_inDeg_src` gives `inDeg = 0` for the super-source `s'`): all `≥ H.n - 1`
edges out of `rep(s)` leave its singleton SCC and are deleted, giving
`|E(G^C)| ≤ (1 + 3ε) |E(H)| + 1`. -/
theorem sccGraph_m_le_of_inDeg_zero {H : Graph} (hH : H.IsValid) {s : ℕ} (hR : H.IsRestricted s)
    (hn : 2 ≤ H.n) (hin0 : H.inDeg s = 0)
    {out : PathCoverOut} {d lam : ℝ} {ε : ℝ}
    (hd_nn : 0 ≤ d)
    (hG'₀_val : out.G'.IsValid)
    (hcov : H.posPart.IsRepPathCover out.G' out.π out.rep d lam)
    (hedge : (out.G'.m : ℝ) ≤ (1 + ε) * (H.m : ℝ))
    (hdeg : ((∑ v ∈ Finset.range out.G'.n, H.deg (out.π v) : ℕ) : ℝ) ≤
      (1 + ε) * (2 * (H.m : ℝ)))
    (scc : SCCTool) :
    ((sccGraph (restoreWeights H out.G' out.π) (scc.comp (restoreWeights H out.G' out.π))).m : ℝ) ≤
      (1 + 3 * ε) * (H.m : ℝ) + 1 := by
  let G' := restoreWeights H out.G' out.π
  have hG'_val : G'.IsValid := restoreWeights_isValid hG'₀_val
  have hproj : H.IsProjection G' out.π := restoreWeights_isProjection hcov.1.1
  let us := out.rep s
  have hus_lt : us < G'.n := (hcov.2.1 s hR.2.2.1).1
  have hus_π : out.π us = s := (hcov.2.1 s hR.2.2.1).2
  -- No edge in `G'` enters `us`, because `H.inDeg s = 0`.
  have hno_in_us : ∀ e ∈ G'.edges, e.2.1 ≠ us := by
    intro e he hhead
    have hpr := hproj.2 e he
    have hmH := hH.mem_edges_of_adj hpr.1
    rw [hhead, hus_π] at hmH
    have hmem_f : (out.π e.1, s, H.wt (out.π e.1) s) ∈ H.edges.filter fun x => x.2.1 = s :=
      List.mem_filter.2 ⟨hmH, by simp⟩
    have hpos : 0 < H.inDeg s := List.length_pos_of_mem hmem_f
    omega
  -- Hence no vertex `v' ≠ us` reaches `us` in `G'`, so any edge `(us, v')` with `v' ≠ us` leaves `us`'s SCC.
  have hnot_scc_us : ∀ v' < G'.n, v' ≠ us → scc.comp G' us ≠ scc.comp G' v' := by
    intro v' hv' hne hcomp
    have hscc : v' ∈ G'.scc us := (scc.same_scc G' hG'_val us hus_lt v' hv').1 hcomp
    obtain ⟨p, hp⟩ := hscc.2
    rcases List.exists_cons_of_ne_nil hp.1.1 with ⟨a, rest, hpa⟩
    rw [hpa] at hp
    have ha : a = v' := by simpa using hp.2.1
    rw [ha] at hp
    cases rest with
    | nil =>
      have : v' = us := by simpa using hp.2.2
      exact hne this
    | cons b bs =>
      have hlast_mem : us ∈ b :: bs :=
        List.mem_of_getLast? (by simpa [List.getLast?_cons_cons] using hp.2.2)
      suffices ∀ (x : ℕ) (ys : List ℕ), G'.IsPath (x :: ys) → us ∈ ys → False from
        this v' (b :: bs) hp.1 hlast_mem
      intro x ys
      induction ys generalizing x with
      | nil => intro _ h; simp at h
      | cons y ys' ih =>
        intro hpy hmem
        obtain ⟨_, hxy, hrest⟩ := isPath_cons_cons.1 hpy
        rcases List.mem_cons.1 hmem with rfl | hmem'
        · exact hno_in_us _ (hG'_val.mem_edges_of_adj hxy) rfl
        · exact ih y hrest hmem'
  -- For every `v < H.n` with `v ≠ s`, `[s, v]` is a simple `0`-weight path in `H.posPart`,
  -- so `IsRepPathCover` gives an edge `(us, v')` in `G'` with `out.π v' = v`.
  have hdropped_ge : H.n - 1 ≤
      (G'.edges.filter fun e => !(scc.comp G' e.1 == scc.comp G' e.2.1)).length := by
    let dropped := G'.edges.filter fun e => !(scc.comp G' e.1 == scc.comp G' e.2.1)
    let img := dropped.map fun e => out.π e.2.1
    have hsub : (Finset.range H.n).erase s ⊆ img.toFinset := by
      intro v hv
      rw [Finset.mem_erase, Finset.mem_range] at hv
      have hmH : (s, v, 0) ∈ H.edges := hR.2.2.2 v hv.2 hv.1
      have hsimp : H.posPart.IsSimplePath [s, v] := by
        refine ⟨isPath_posPart.2 (isPath_pair hR.2.2.1 hv.2 ⟨_, hmH⟩), ?_⟩
        simp [hv.1.symm]
      have hwt0 : H.posPart.weight [s, v] = 0 := by
        rw [weight_cons_cons, weight_singleton, wt_posPart, hH.wt_eq_of_mem hmH]
        simp
      obtain ⟨p', hp'₀, hp'_map, hp'_head⟩ := hcov.2.2 [s, v] hsimp (by rw [hwt0]; simpa using hd_nn)
      have hp'_len : p'.length = 2 := by
        have := congrArg List.length hp'_map; simpa using this
      rcases p' with _ | ⟨a, _ | ⟨v', _ | ⟨_, _⟩⟩⟩ <;> simp at hp'_len
      have ha : a = us := by simpa [us] using hp'_head
      subst ha
      have hv'_π : out.π v' = v := by simp at hp'_map; exact hp'_map.2
      have hp'_G' : G'.IsPath [us, v'] := (restoreWeights_isPath_iff H out.G' out.π _).2 hp'₀
      obtain ⟨_, huv', hv'_rest⟩ := isPath_cons_cons.1 hp'_G'
      have hv'_lt : v' < G'.n := hv'_rest.2.1 v' (by simp)
      have hv'_ne : v' ≠ us := fun h => hv.1 (by rw [← hv'_π, h, hus_π])
      have hcomp_ne : scc.comp G' us ≠ scc.comp G' v' := hnot_scc_us v' hv'_lt hv'_ne
      have hmem_d : (us, v', G'.wt us v') ∈ dropped := by
        refine List.mem_filter.2 ⟨hG'_val.mem_edges_of_adj huv', ?_⟩
        simp [hcomp_ne]
      rw [List.mem_toFinset]
      exact List.mem_map.2 ⟨(us, v', G'.wt us v'), hmem_d, hv'_π⟩
    have hcard : ((Finset.range H.n).erase s).card = H.n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_range.2 hR.2.2.1), Finset.card_range]
    calc H.n - 1 = ((Finset.range H.n).erase s).card := hcard.symm
      _ ≤ img.toFinset.card := Finset.card_le_card hsub
      _ ≤ img.length := List.toFinset_card_le _
      _ = dropped.length := List.length_map _
  -- Partition `G'.edges` into kept and dropped edges.
  have hpart : (G'.edges.filter fun e => scc.comp G' e.1 == scc.comp G' e.2.1).length +
      (G'.edges.filter fun e => !(scc.comp G' e.1 == scc.comp G' e.2.1)).length = G'.m := by
    unfold Graph.m
    induction G'.edges with
    | nil => simp
    | cons e rest ih =>
      simp only [List.filter_cons, List.length_cons]
      cases (scc.comp G' e.1 == scc.comp G' e.2.1) <;> simp <;> omega
  have hm_eq : (sccGraph G' (scc.comp G')).m =
      (G'.edges.filter fun e => scc.comp G' e.1 == scc.comp G' e.2.1).length + G'.n := by
    simp [sccGraph, Graph.m]
  have hm_G' : G'.m = out.G'.m := restoreWeights_m H out.G' out.π
  have hn_G' : (G'.n : ℝ) ≤ (H.n : ℝ) + 2 * ε * (H.m : ℝ) := by
    change (out.G'.n : ℝ) ≤ _
    exact pathCover_n_le hH hR hn hcov.1.1 hcov.2.1 hdeg
  have hsum_nat : (sccGraph G' (scc.comp G')).m + (H.n - 1) ≤ out.G'.m + G'.n := by omega
  have hsum_r : ((sccGraph G' (scc.comp G')).m : ℝ) + ((H.n : ℝ) - 1) ≤
      (out.G'.m : ℝ) + (G'.n : ℝ) := by
    have hr : (((sccGraph G' (scc.comp G')).m + (H.n - 1) : ℕ) : ℝ) ≤
        ((out.G'.m + G'.n : ℕ) : ℝ) := by exact_mod_cast hsum_nat
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ H.n), Nat.cast_one] at hr
    exact hr
  linarith

/-! ## Counterexample to the `(1 + 1 / log n) m` edge bound on `G^C` -/

/-- Counterexample graph for Section 5.3 (`corrections/paper.md`, entry 8):
on `n` vertices with source `0`, edges `(0, v, 0)` and `(v, 0, 2)` for all `1 ≤ v < n`. -/
def counterexampleGraph (n : ℕ) : Graph :=
  let fwd := (List.range (n - 1)).map fun i => (0, i + 1, (0 : ℤ))
  let bwd := (List.range (n - 1)).map fun i => (i + 1, 0, (2 : ℤ))
  ⟨n, fwd ++ bwd⟩

/-- On `counterexampleGraph n` (`n ≥ 2`), `(H, 0)` is a valid restricted graph with `2(n - 1)`
edges whose entire vertex set is one SCC of diameter `≤ 2`; so `G' = H` is a valid path cover for
any `d ≥ 1, lam ≥ 2`, yet `G^C` keeps all `2(n - 1)` edges of `G'` and adds `n` edges from `s'`,
giving `|E(G^C)| = |E(H)| + n = 3n - 2` (exceeding `(1 + 1 / log n) |E(H)|` for all `n ≥ 16`). -/
theorem sccGraph_exceeds_paper_bound (n : ℕ) (hn : 2 ≤ n) (scc : SCCTool) :
    let H := counterexampleGraph n
    let G' := restoreWeights H H.posPart id
    let GC := sccGraph G' (scc.comp G')
    H.IsValid ∧ H.IsRestricted 0 ∧ H.m = 2 * (n - 1) ∧
    (∀ d lam : ℝ, 2 ≤ lam * d → H.posPart.IsRepPathCover H.posPart id id d lam) ∧
    GC.m = H.m + n := by
  intro H G' GC
  have hmem : ∀ e, e ∈ H.edges ↔
      (∃ v, 1 ≤ v ∧ v < n ∧ e = (0, v, 0)) ∨ (∃ v, 1 ≤ v ∧ v < n ∧ e = (v, 0, 2)) := by
    intro e
    simp only [H, counterexampleGraph, List.mem_append, List.mem_map, List.mem_range]
    constructor
    · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
      · exact Or.inl ⟨i + 1, by omega, by omega, rfl⟩
      · exact Or.inr ⟨i + 1, by omega, by omega, rfl⟩
    · rintro (⟨v, h1, h2, rfl⟩ | ⟨v, h1, h2, rfl⟩)
      · exact Or.inl ⟨v - 1, by omega, by simp; omega⟩
      · exact Or.inr ⟨v - 1, by omega, by simp; omega⟩
  have hH_val : H.IsValid := by
    refine ⟨?_, ?_⟩
    · intro e he
      rcases (hmem e).1 he with ⟨v, _, hv, rfl⟩ | ⟨v, _, hv, rfl⟩ <;>
        exact ⟨by dsimp only [H, counterexampleGraph]; omega,
          by dsimp only [H, counterexampleGraph]; omega⟩
    · simp only [H, counterexampleGraph, List.map_append, List.nodup_append]
      refine ⟨?_, ?_, ?_⟩
      · rw [List.map_map]; exact List.nodup_range.map (fun a b h => by simp at h; omega)
      · rw [List.map_map]; exact List.nodup_range.map (fun a b h => by simp at h; omega)
      · intro p hp1 q hp2 hpq; subst hpq
        simp only [List.mem_map, List.mem_range] at hp1 hp2
        obtain ⟨_, ⟨i, _, rfl⟩, rfl⟩ := hp1
        obtain ⟨_, ⟨j, _, rfl⟩, heq⟩ := hp2
        have : j + 1 = 0 := (Prod.mk.inj heq).1
        omega
  have hH_m : H.m = 2 * (n - 1) := by
    simp [H, counterexampleGraph, Graph.m]; omega
  -- Every edge alternates between `0` and `> 0`, so every cycle has average weight `1`.
  have h_wt_alt : ∀ u v, H.Adj u v →
      (u = 0 ∧ 1 ≤ v ∧ v < n ∧ H.wt u v = 0) ∨ (1 ≤ u ∧ u < n ∧ v = 0 ∧ H.wt u v = 2) := by
    intro u v huv
    have hm := hH_val.mem_edges_of_adj huv
    rcases (hmem _).1 hm with ⟨w, h1, h2, heq⟩ | ⟨w, h1, h2, heq⟩
    · simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, h0⟩
      exact Or.inl ⟨rfl, h1, h2, h0⟩
    · simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, h2w⟩
      exact Or.inr ⟨h1, h2, rfl, h2w⟩
  -- For any path `p` in `H` starting at `a` and ending at `b`,
  -- `H.weight p = (p.length - 1) + (if a = 0 then 0 else 1) - (if b = 0 then 0 else 1)`.
  have h_path_wt : ∀ p a b, H.IsPathFromTo a b p →
      H.weight p + (if b = 0 then 0 else 1) =
        ((p.length - 1 : ℕ) : ℤ) + (if a = 0 then 0 else 1) := by
    intro p
    induction p with
    | nil => intro _ _ hp; exact absurd rfl hp.1.1
    | cons x rest ih =>
      intro a b hp
      have hx : x = a := by simpa using hp.2.1
      subst hx
      cases rest with
      | nil =>
        have hb : x = b := by simpa using hp.2.2
        subst hb; simp [weight_singleton]
      | cons y ys =>
        obtain ⟨_, hxy, hrest⟩ := isPath_cons_cons.1 hp.1
        have hlast : (y :: ys).getLast? = some b := by
          simpa [List.getLast?_cons_cons] using hp.2.2
        have hih := ih y b ⟨hrest, rfl, hlast⟩
        rw [weight_cons_cons]
        rcases h_wt_alt x y hxy with ⟨rfl, hy1, _, hw0⟩ | ⟨hx1, _, rfl, hw2⟩
        · simp only [List.length_cons, Nat.add_sub_cancel] at hih ⊢
          have hyne : y ≠ 0 := by omega
          simp only [↓reduceIte, hyne] at hih ⊢
          omega
        · simp only [List.length_cons, Nat.add_sub_cancel] at hih ⊢
          have hxne : x ≠ 0 := by omega
          simp only [↓reduceIte, hxne] at hih ⊢
          omega
  have hH_R : H.IsRestricted 0 := by
    refine ⟨?_, ?_, by change 0 < n; omega, ?_⟩
    · intro e he
      rcases (hmem e).1 he with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;>
        (dsimp only [H, counterexampleGraph]; omega)
    · intro c hc
      rcases List.exists_cons_of_ne_nil hc.1 with ⟨a, as, rfl⟩
      have htake : (a :: as) ++ (a :: as).take 1 = a :: (as ++ [a]) := by simp
      have hft : H.IsPathFromTo a a ((a :: as) ++ (a :: as).take 1) := by
        refine ⟨hc.2, by rw [htake]; rfl, ?_⟩
        rw [show (a :: as) ++ (a :: as).take 1 = (a :: as) ++ [a] from rfl, List.getLast?_concat]
      have hw := h_path_wt _ a a hft
      unfold Graph.cycleWeight
      rw [htake] at hw ⊢
      simp only [List.length_cons, List.length_append, Nat.add_sub_cancel] at hw ⊢
      omega
    · intro v hv hne
      change v < n at hv
      exact (hmem _).2 (Or.inl ⟨v, by omega, hv, rfl⟩)
  -- Every vertex `u, v < n` are mutually reachable in `H` with `H.posPart.distIn (scc) u v ≤ 2`.
  have hreach_all : ∀ u < n, ∀ v < n, H.Reaches u v := by
    intro u hu v hv
    have hu0 : H.Reaches u 0 := by
      by_cases h0 : u = 0
      · subst h0; exact reaches_refl hu
      · exact ⟨[u, 0], isPathFromTo_pair (by change u < n; omega) (by change 0 < n; omega)
          ⟨_, (hmem _).2 (Or.inr ⟨u, by omega, hu, rfl⟩)⟩⟩
    have h0v : H.Reaches 0 v := hH_R.reaches (by change v < n; omega)
    exact hu0.trans h0v
  have hcov : ∀ d lam : ℝ, 2 ≤ lam * d → H.posPart.IsRepPathCover H.posPart id id d lam := by
    intro d lam h2
    refine ⟨⟨⟨fun _ hx => hx, fun e he => ⟨⟨_, he⟩, (hH_val.posPart.wt_eq_of_mem he).symm⟩⟩,
      fun p hp _ => ⟨p, hp.1, List.map_id p⟩, ?_⟩,
      fun v hv => ⟨hv, rfl⟩,
      fun p hp _ => ⟨p, hp.1, List.map_id p, by simp⟩⟩
    intro u a ha b hb
    have ha_lt : a < n := by obtain ⟨p, hp⟩ := ha.2; exact hp.1.2.1 a (List.mem_of_head? hp.2.1)
    have hb_lt : b < n := by obtain ⟨p, hp⟩ := hb.2; exact hp.1.2.1 b (List.mem_of_head? hp.2.1)
    have hu_lt : u < n := by obtain ⟨p, hp⟩ := ha.1; exact hp.1.2.1 u (List.mem_of_head? hp.2.1)
    have hmem_scc : ∀ z < n, z ∈ H.posPart.scc u := fun z hz => by
      rw [scc_posPart]; exact ⟨hreach_all u hu_lt z hz, hreach_all z hz u hu_lt⟩
    have h0_lt : 0 < H.n := by change 0 < n; omega
    have h0_lt_pos : 0 < H.posPart.n := h0_lt
    by_cases ha0 : a = 0
    · subst ha0
      by_cases hb0 : b = 0
      · subst hb0
        have hle : H.posPart.distIn (H.posPart.scc u) 0 0 ≤ ((H.posPart.weight [0] : ℝ) : EReal) :=
          iInf₂_le [0] ⟨isPathFromTo_singleton h0_lt_pos, by simpa using hmem_scc 0 (by omega)⟩
        exact hle.trans (by rw [weight_singleton]; exact_mod_cast (by linarith : (0 : ℝ) ≤ lam * d))
      · have hm0b : (0, b, 0) ∈ H.edges := (hmem _).2 (Or.inl ⟨b, by omega, hb_lt, rfl⟩)
        have hp0b : H.posPart.IsPathFromTo 0 b [0, b] :=
          isPathFromTo_posPart.2 (isPathFromTo_pair h0_lt hb_lt ⟨_, hm0b⟩)
        have hle : H.posPart.distIn (H.posPart.scc u) 0 b ≤ ((H.posPart.weight [0, b] : ℝ) : EReal) :=
          iInf₂_le [0, b] ⟨hp0b, fun z hz => by simp at hz; rcases hz with rfl | rfl <;> exact hmem_scc _ (by omega)⟩
        have hw : H.posPart.weight [0, b] = 0 := by
          rw [weight_cons_cons, weight_singleton, wt_posPart, hH_val.wt_eq_of_mem hm0b]; simp
        exact hle.trans (by rw [hw]; exact_mod_cast (by linarith : (0 : ℝ) ≤ lam * d))
    · by_cases hb0 : b = 0
      · subst hb0
        have hma0 : (a, 0, 2) ∈ H.edges := (hmem _).2 (Or.inr ⟨a, by omega, ha_lt, rfl⟩)
        have hpa0 : H.posPart.IsPathFromTo a 0 [a, 0] :=
          isPathFromTo_posPart.2 (isPathFromTo_pair ha_lt h0_lt ⟨_, hma0⟩)
        have hle : H.posPart.distIn (H.posPart.scc u) a 0 ≤ ((H.posPart.weight [a, 0] : ℝ) : EReal) :=
          iInf₂_le [a, 0] ⟨hpa0, fun z hz => by simp at hz; rcases hz with rfl | rfl <;> exact hmem_scc _ (by omega)⟩
        have hw : H.posPart.weight [a, 0] = 2 := by
          rw [weight_cons_cons, weight_singleton, wt_posPart, hH_val.wt_eq_of_mem hma0]; simp
        exact hle.trans (by rw [hw]; exact_mod_cast h2)
      · have hma0 : (a, 0, 2) ∈ H.edges := (hmem _).2 (Or.inr ⟨a, by omega, ha_lt, rfl⟩)
        have hm0b : (0, b, 0) ∈ H.edges := (hmem _).2 (Or.inl ⟨b, by omega, hb_lt, rfl⟩)
        have hpab : H.posPart.IsPathFromTo a b [a, 0, b] := by
          rw [isPathFromTo_posPart]
          exact ⟨isPath_cons_cons.2 ⟨ha_lt, ⟨_, hma0⟩,
            isPath_pair h0_lt hb_lt ⟨_, hm0b⟩⟩, rfl, rfl⟩
        have hle : H.posPart.distIn (H.posPart.scc u) a b ≤ ((H.posPart.weight [a, 0, b] : ℝ) : EReal) :=
          iInf₂_le [a, 0, b] ⟨hpab, fun z hz => by
            simp at hz; rcases hz with rfl | rfl | rfl <;> exact hmem_scc _ (by omega)⟩
        have hw : H.posPart.weight [a, 0, b] = 2 := by
          rw [weight_cons_cons, weight_cons_cons, weight_singleton,
            wt_posPart, hH_val.wt_eq_of_mem hma0,
            wt_posPart, hH_val.wt_eq_of_mem hm0b]
          simp
        exact hle.trans (by rw [hw]; exact_mod_cast h2)
  have hG'_val : G'.IsValid := restoreWeights_isValid hH_val.posPart
  have hall_kept : ∀ e ∈ G'.edges, (scc.comp G' e.1 == scc.comp G' e.2.1) = true := by
    intro e he
    have h1 : e.1 < G'.n := (hG'_val.1 e he).1
    have h2 : e.2.1 < G'.n := (hG'_val.1 e he).2
    have hscc_G' : e.2.1 ∈ G'.scc e.1 := by
      dsimp only [G']
      rw [restoreWeights_scc_eq, scc_posPart]
      exact ⟨hreach_all e.1 h1 e.2.1 h2, hreach_all e.2.1 h2 e.1 h1⟩
    simp [(scc.same_scc G' hG'_val e.1 h1 e.2.1 h2).2 hscc_G']
  have hGC_m : GC.m = H.m + n := by
    change (sccGraph G' (scc.comp G')).edges.length = H.m + n
    dsimp only [sccGraph]
    rw [List.length_append, List.filter_eq_self.2 hall_kept, List.length_map, List.length_range]
    have hm1 : G'.edges.length = H.m := by simp [G', restoreWeights, Graph.posPart, Graph.m]
    have hn1 : G'.n = n := rfl
    omega
  exact ⟨hH_val, hH_R, hH_m, hcov, hGC_m⟩

/-! ## Vertex and edge counts of `G''` -/

theorem layeredGraph_m_eq (H G' : Graph) (π rep : ℕ → ℕ) (s x : ℕ) :
    (layeredGraph H G' π rep s x).m =
      x * G'.m + (x - 1) * (∑ u' ∈ Finset.range G'.n, H.outDeg (π u')) +
        x * ((List.range G'.n).filter fun u' => π u' == s).length := by
  have hflat_const : ∀ (m c : ℕ) (f : ℕ → List (ℕ × ℕ × ℤ)),
      (∀ i < m, (f i).length = c) → ((List.range m).flatMap f).length = m * c := by
    intro m c f hf
    rw [List.length_flatMap]
    have hmap : ((List.range m).map fun i => (f i).length) = List.replicate m c := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
        exact hf i (by simpa using h1)
    rw [hmap, List.sum_replicate, smul_eq_mul]
  have hinter_u : ∀ (i : ℕ),
      ((List.range G'.n).flatMap fun u' =>
        (H.edges.filter fun e => e.1 == π u').map fun e =>
          (i * G'.n + u', (i + 1) * G'.n + rep e.2.1, e.2.2)).length =
      ∑ u' ∈ Finset.range G'.n, H.outDeg (π u') := by
    intro i
    rw [List.length_flatMap]
    have hsum : ∀ k, ((List.range k).map fun u' =>
        ((H.edges.filter fun e => e.1 == π u').map fun e =>
          (i * G'.n + u', (i + 1) * G'.n + rep e.2.1, e.2.2)).length).sum =
        ∑ u' ∈ Finset.range k, H.outDeg (π u') := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
        simp only [List.map_singleton, List.sum_singleton, List.length_map, Graph.outDeg]
        rfl
    exact hsum G'.n
  simp only [layeredGraph, Graph.m, List.length_append]
  rw [hflat_const x G'.m _ (fun _ _ => by simp [Graph.m]),
    hflat_const (x - 1) (∑ u' ∈ Finset.range G'.n, H.outDeg (π u')) _ (fun i _ => hinter_u i),
    hflat_const x ((List.range G'.n).filter fun u' => π u' == s).length _ (fun _ _ => by simp)]
  rfl

/-- Edge count bound for `G''`: `|E(G'')| ≤ 5 x (1 + ε) |E(H)|`. -/
theorem layeredGraph_m_le {H : Graph} {s : ℕ} (hR : H.IsRestricted s) (hn : 2 ≤ H.n)
    {out : PathCoverOut} {ε : ℝ} {x : ℕ}
    (hproj : H.posPart.IsProjection out.G' out.π)
    (hedge : (out.G'.m : ℝ) ≤ (1 + ε) * (H.m : ℝ))
    (hdeg : ((∑ v ∈ Finset.range out.G'.n, H.deg (out.π v) : ℕ) : ℝ) ≤
      (1 + ε) * (2 * (H.m : ℝ))) :
    let G' := restoreWeights H out.G' out.π
    ((layeredGraph H G' out.π out.rep s x).m : ℝ) ≤ 5 * (x : ℝ) * (1 + ε) * (H.m : ℝ) := by
  intro G'
  have h1 : ∑ u' ∈ Finset.range G'.n, H.outDeg (out.π u') ≤
      ∑ u' ∈ Finset.range G'.n, H.deg (out.π u') :=
    Finset.sum_le_sum fun u' _ => by unfold Graph.deg; omega
  have h2 : ((List.range G'.n).filter fun u' => out.π u' == s).length ≤
      ∑ u' ∈ Finset.range G'.n, H.deg (out.π u') := by
    have ha : ((List.range G'.n).filter fun u' => out.π u' == s).length ≤ G'.n := by
      simpa using List.length_filter_le (fun u' => out.π u' == s) (List.range G'.n)
    have hb : out.G'.n ≤ ∑ u' ∈ Finset.range out.G'.n, H.deg (out.π u') :=
      pathCover_n_le_deg_sum hR hn hproj
    exact le_trans ha hb
  have h3 : (layeredGraph H G' out.π out.rep s x).m ≤
      x * out.G'.m + 2 * x * (∑ u' ∈ Finset.range out.G'.n, H.deg (out.π u')) := by
    rw [layeredGraph_m_eq, restoreWeights_m]
    have hxm : x - 1 ≤ x := Nat.sub_le x 1
    have ha := Nat.mul_le_mul hxm h1
    have hb := Nat.mul_le_mul_left x h2
    have hsum_eq : ∑ u' ∈ Finset.range G'.n, H.deg (out.π u') =
        ∑ u' ∈ Finset.range out.G'.n, H.deg (out.π u') := rfl
    have hsum_out_eq : ∑ u' ∈ Finset.range G'.n, H.outDeg (out.π u') =
        ∑ u' ∈ Finset.range out.G'.n, H.outDeg (out.π u') := rfl
    rw [hsum_eq] at ha hb
    rw [hsum_out_eq] at ha
    change x * out.G'.m + (x - 1) * (∑ u' ∈ Finset.range out.G'.n, H.outDeg (out.π u')) +
      x * ((List.range G'.n).filter fun u' => out.π u' == s).length ≤ _
    nlinarith
  have h3r : ((layeredGraph H G' out.π out.rep s x).m : ℝ) ≤
      (x : ℝ) * (out.G'.m : ℝ) +
        2 * (x : ℝ) * ((∑ u' ∈ Finset.range out.G'.n, H.deg (out.π u') : ℕ) : ℝ) := by
    exact_mod_cast h3
  have hx_nn : (0 : ℝ) ≤ (x : ℝ) := Nat.cast_nonneg x
  nlinarith

/-- Vertex count bound for `G''`: `|V(G'')| ≤ 2 x (1 + ε) |E(H)| + 1`. -/
theorem layeredGraph_n_le {H : Graph} {s : ℕ} (hR : H.IsRestricted s) (hn : 2 ≤ H.n)
    {out : PathCoverOut} {ε : ℝ} {x : ℕ}
    (hproj : H.posPart.IsProjection out.G' out.π)
    (hdeg : ((∑ v ∈ Finset.range out.G'.n, H.deg (out.π v) : ℕ) : ℝ) ≤
      (1 + ε) * (2 * (H.m : ℝ))) :
    let G' := restoreWeights H out.G' out.π
    ((layeredGraph H G' out.π out.rep s x).n : ℝ) ≤ 2 * (x : ℝ) * (1 + ε) * (H.m : ℝ) + 1 := by
  intro G'
  have h1 : (G'.n : ℝ) ≤ (1 + ε) * (2 * (H.m : ℝ)) :=
    le_trans (by exact_mod_cast pathCover_n_le_deg_sum hR hn hproj) hdeg
  have h2 : ((layeredGraph H G' out.π out.rep s x).n : ℝ) = (x : ℝ) * (G'.n : ℝ) + 1 := by
    simp [layeredGraph_n]
  have hx_nn : (0 : ℝ) ≤ (x : ℝ) := Nat.cast_nonneg x
  nlinarith

/-! ## Recursion depth -/

/-- Number of recursive calls of `kSSSP` starting from parameter `k` with slack `lam`. -/
def kSSSPDepth (lam k : ℕ) : ℕ :=
  if hk : k < 2 * lam ∨ lam = 0 then 0
  else 1 + kSSSPDepth lam (k / 2)
termination_by k
decreasing_by
  have _ : ¬ (k < 2 * lam) := fun h => hk (Or.inl h)
  have _ : lam ≠ 0 := fun h => hk (Or.inr h)
  omega

theorem two_pow_kSSSPDepth_le (lam k : ℕ) : 2 ^ kSSSPDepth lam k ≤ max 1 k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rw [kSSSPDepth]
    split_ifs with hk
    · simp
    · have hge : 2 * lam ≤ k := by omega
      have hlam : 1 ≤ lam := by omega
      have hk2_pos : 1 ≤ k / 2 := by omega
      have hih := ih (k / 2) (by omega)
      have hmax : max 1 (k / 2) = k / 2 := max_eq_right hk2_pos
      rw [hmax] at hih
      rw [Nat.add_comm 1, pow_succ']
      have : 2 * (k / 2) ≤ k := Nat.mul_div_le k 2
      have : k ≤ max 1 k := le_max_right 1 k
      omega

theorem kSSSPDepth_lt_clog2 (lam k : ℕ) : kSSSPDepth lam k < Nat.clog 2 (k + 2) := by
  have h1 : 2 ^ kSSSPDepth lam k < 2 ^ Nat.clog 2 (k + 2) := by
    have ha := two_pow_kSSSPDepth_le lam k
    have hb : k + 2 ≤ 2 ^ Nat.clog 2 (k + 2) := Nat.le_pow_clog (by omega) (k + 2)
    omega
  exact (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).1 h1

theorem kSSSPDepth_le_clog2_of_le (lam : ℕ) {k N : ℕ} (hk : k ≤ N) :
    kSSSPDepth lam k ≤ Nat.clog 2 (N + 2) := by
  have h1 := kSSSPDepth_lt_clog2 lam k
  have h2 : Nat.clog 2 (k + 2) ≤ Nat.clog 2 (N + 2) := Nat.clog_mono_right 2 (by omega)
  omega

/-! ## Inductive size invariant across recursion levels -/

/-- Inductive upper bound on `H_t.m + L` at remaining recursion depth `r ≤ L`, for a top-level
graph of `N` vertices and `M` edges (`L = Nat.clog 2 (N + 2)`). -/
noncomputable def levelBudget (N M r : ℕ) : ℝ :=
  5 * (1 + 3 / (Nat.clog 2 (N + 2) : ℝ)) ^ (Nat.clog 2 (N + 2) - r) *
    ((M : ℝ) + (Nat.clog 2 (N + 2) : ℝ))

theorem levelBudget_le (N M r : ℕ) :
    levelBudget N M r ≤ 135 * ((M : ℝ) + (Nat.clog 2 (N + 2) : ℝ)) := by
  unfold levelBudget
  set L : ℕ := Nat.clog 2 (N + 2)
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast clog2_add_two_pos N
  have hbase_ge1 : (1 : ℝ) ≤ 1 + 3 / (L : ℝ) := by
    linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 3) (le_of_lt hL_pos)]
  have hpow_le : (1 + 3 / (L : ℝ)) ^ (L - r) ≤ (1 + 3 / (L : ℝ)) ^ L :=
    pow_le_pow_right₀ hbase_ge1 (Nat.sub_le L r)
  have hexp1 : (1 + 3 / (L : ℝ)) ^ L ≤ Real.exp 3 := by
    calc (1 + 3 / (L : ℝ)) ^ L ≤ (Real.exp (3 / (L : ℝ))) ^ L :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (3 / (L : ℝ))]) L
      _ = Real.exp ((L : ℝ) * (3 / (L : ℝ))) := (Real.exp_nat_mul _ L).symm
      _ = Real.exp 3 := by congr 1; field_simp
  have hexp3_lt : Real.exp 3 ≤ 27 := by
    have he1 : Real.exp 1 ≤ 3 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
    calc Real.exp 3 = Real.exp ((3 : ℕ) * (1 : ℝ)) := by norm_num
      _ = (Real.exp 1) ^ 3 := Real.exp_nat_mul 1 3
      _ ≤ 3 ^ 3 := pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) he1 3
      _ = 27 := by norm_num
  have hML_nn : (0 : ℝ) ≤ (M : ℝ) + (L : ℝ) := by positivity
  nlinarith

theorem clog2_add_two_le (N : ℕ) : Nat.clog 2 (N + 2) ≤ N + 1 := by
  refine (Nat.clog_le_iff_le_pow (by omega)).2 ?_
  induction N with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ']
    omega

theorem logb_add_two_ge_one (N : ℕ) : (1 : ℝ) ≤ Real.logb 2 ((N : ℝ) + 2) := by
  have h2 : (2 : ℝ) ≤ (N : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) N]
  calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
    _ ≤ Real.logb 2 ((N : ℝ) + 2) := Real.logb_le_logb_of_le (by norm_num) (by norm_num) h2

theorem logb_le_clog2 (N : ℕ) : Real.logb 2 ((N : ℝ) + 2) ≤ (Nat.clog 2 (N + 2) : ℝ) := by
  have hpow : ((N : ℝ) + 2) ≤ (2 : ℝ) ^ (Nat.clog 2 (N + 2)) := by
    exact_mod_cast Nat.le_pow_clog (by omega : 1 < 2) (N + 2)
  calc Real.logb 2 ((N : ℝ) + 2) ≤ Real.logb 2 ((2 : ℝ) ^ (Nat.clog 2 (N + 2))) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) hpow
    _ = (Nat.clog 2 (N + 2) : ℝ) := by
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

theorem clog2_le_two_mul_logb (N : ℕ) : (Nat.clog 2 (N + 2) : ℝ) ≤ 2 * Real.logb 2 ((N : ℝ) + 2) := by
  have h1 := logb_add_two_ge_one N
  set L := Nat.clog 2 (N + 2)
  have hL_pos : 1 ≤ L := clog2_add_two_pos N
  have hlt : 2 ^ (L - 1) < N + 2 := by
    have hnot : ¬ (N + 2 ≤ 2 ^ (L - 1)) := by
      intro hle
      have : L ≤ L - 1 := (Nat.clog_le_iff_le_pow (by omega)).2 hle
      omega
    omega
  have hltr : (2 : ℝ) ^ (L - 1) ≤ (N : ℝ) + 2 := by exact_mod_cast le_of_lt hlt
  have hlog : ((L - 1 : ℕ) : ℝ) ≤ Real.logb 2 ((N : ℝ) + 2) := by
    calc ((L - 1 : ℕ) : ℝ) = Real.logb 2 ((2 : ℝ) ^ (L - 1)) := by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
      _ ≤ Real.logb 2 ((N : ℝ) + 2) := Real.logb_le_logb_of_le (by norm_num) (by positivity) hltr
  rw [Nat.cast_sub hL_pos, Nat.cast_one] at hlog
  linarith

/-- Whenever `H` is restricted and `H.m + L ≤ levelBudget N M r` (with `M ≤ N²`), its vertex
count satisfies `log₂(|V(H)| + 2) ≤ 10 · ⌈log₂(N + 2)⌉`. -/
theorem logb_n_le_ten_mul_L {N M r : ℕ} (hM : M ≤ N * N)
    {H : Graph} {s : ℕ} (hR : H.IsRestricted s)
    (hbud : (H.m : ℝ) + (Nat.clog 2 (N + 2) : ℝ) ≤ levelBudget N M r) :
    Real.logb 2 ((H.n : ℝ) + 2) ≤ 10 * (Nat.clog 2 (N + 2) : ℝ) := by
  set L : ℕ := Nat.clog 2 (N + 2)
  have hL_le : (L : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast clog2_add_two_le N
  have hM_le : (M : ℝ) ≤ (N : ℝ) * (N : ℝ) := by exact_mod_cast hM
  have hML : (M : ℝ) + (L : ℝ) ≤ ((N : ℝ) + 2) ^ 2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  have hbud_le : (H.m : ℝ) + (L : ℝ) ≤ 135 * ((N : ℝ) + 2) ^ 2 :=
    le_trans hbud (le_trans (levelBudget_le N M r) (by nlinarith))
  have hn_le_m : (H.n : ℝ) ≤ (H.m : ℝ) + 1 := by exact_mod_cast isRestricted_n_le_m_add_one hR
  have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast clog2_add_two_pos N
  have hN2_ge2 : (2 : ℝ) ≤ (N : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have hn_bound : (H.n : ℝ) + 2 ≤ (2 : ℝ) ^ (8 : ℕ) * ((N : ℝ) + 2) ^ 2 := by
    have hsq : (4 : ℝ) ≤ ((N : ℝ) + 2) ^ 2 := by nlinarith
    nlinarith
  have hlog_le : Real.logb 2 ((H.n : ℝ) + 2) ≤ 8 + 2 * Real.logb 2 ((N : ℝ) + 2) := by
    calc Real.logb 2 ((H.n : ℝ) + 2)
        ≤ Real.logb 2 ((2 : ℝ) ^ (8 : ℕ) * ((N : ℝ) + 2) ^ 2) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) hn_bound
      _ = Real.logb 2 ((2 : ℝ) ^ (8 : ℕ)) + Real.logb 2 (((N : ℝ) + 2) ^ 2) :=
          Real.logb_mul (by positivity) (by positivity)
      _ = 8 + 2 * Real.logb 2 ((N : ℝ) + 2) := by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, Real.logb_pow]
          norm_num
  have h1 := logb_add_two_ge_one N
  have h2 := logb_le_clog2 N
  linarith

/-- From `log₂(|V(H)| + 2) ≤ 10 · L`, `λ = pc.lamOf N` satisfies both the Theorem 4.5 slack
precondition and the `1 / L` blowup bound. -/
theorem pathCover_precond_of_log_le (pc : PathCoverTool) (N : ℕ) {H : Graph}
    (hlog : Real.logb 2 ((H.n : ℝ) + 2) ≤ 10 * (Nat.clog 2 (N + 2) : ℝ)) :
    pc.c_lam * (Real.logb 2 ((H.n : ℝ) + 2)) ^ 4 ≤ (pc.lamOf N : ℝ) ∧
    pc.c_pc * (Real.logb 2 ((H.n : ℝ) + 2)) ^ 2 / Real.sqrt (pc.lamOf N : ℝ) ≤
      1 / (Nat.clog 2 (N + 2) : ℝ) := by
  set L : ℕ := Nat.clog 2 (N + 2)
  have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast clog2_add_two_pos N
  have hL_pos : (0 : ℝ) < (L : ℝ) := by linarith
  have hlog_nn : 0 ≤ Real.logb 2 ((H.n : ℝ) + 2) :=
    le_trans (by norm_num) (logb_add_two_ge_one H.n)
  have hC_lam : pc.c_lam * (10 : ℝ) ^ 4 ≤ (pc.lamConst : ℝ) := by
    have h1 : ⌈pc.c_lam * 10 ^ 4⌉₊ ≤ pc.lamConst :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
  have hC_pc : (pc.c_pc * (10 : ℝ) ^ 2) ^ 2 ≤ (pc.lamConst : ℝ) := by
    have h1 : ⌈(pc.c_pc * 10 ^ 2) ^ 2⌉₊ ≤ pc.lamConst :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
  have hlam_eq : (pc.lamOf N : ℝ) = (pc.lamConst : ℝ) * (L : ℝ) ^ 6 := by
    unfold PathCoverTool.lamOf; push_cast; rfl
  constructor
  · have hpow4 : (Real.logb 2 ((H.n : ℝ) + 2)) ^ 4 ≤ (10 : ℝ) ^ 4 * (L : ℝ) ^ 4 := by
      calc (Real.logb 2 ((H.n : ℝ) + 2)) ^ 4 ≤ (10 * (L : ℝ)) ^ 4 :=
            pow_le_pow_left₀ hlog_nn hlog 4
        _ = (10 : ℝ) ^ 4 * (L : ℝ) ^ 4 := by ring
    have hL46 : (L : ℝ) ^ 4 ≤ (L : ℝ) ^ 6 := pow_le_pow_right₀ hL_ge1 (by omega)
    rw [hlam_eq]
    calc pc.c_lam * (Real.logb 2 ((H.n : ℝ) + 2)) ^ 4
        ≤ pc.c_lam * ((10 : ℝ) ^ 4 * (L : ℝ) ^ 4) :=
          mul_le_mul_of_nonneg_left hpow4 pc.hc_lam
      _ = (pc.c_lam * (10 : ℝ) ^ 4) * (L : ℝ) ^ 4 := by ring
      _ ≤ (pc.lamConst : ℝ) * (L : ℝ) ^ 6 :=
          mul_le_mul hC_lam hL46 (by positivity) (by positivity)
  · have hsqrt_C : pc.c_pc * (10 : ℝ) ^ 2 ≤ Real.sqrt (pc.lamConst : ℝ) := by
      calc pc.c_pc * (10 : ℝ) ^ 2 = Real.sqrt ((pc.c_pc * (10 : ℝ) ^ 2) ^ 2) :=
            (Real.sqrt_sq (mul_nonneg pc.hc_pc (by norm_num))).symm
        _ ≤ Real.sqrt (pc.lamConst : ℝ) := Real.sqrt_le_sqrt hC_pc
    have hsqrt_lam : Real.sqrt (pc.lamOf N : ℝ) = Real.sqrt (pc.lamConst : ℝ) * (L : ℝ) ^ 3 := by
      rw [hlam_eq, Real.sqrt_mul (Nat.cast_nonneg _)]
      congr 1
      have : (L : ℝ) ^ 6 = ((L : ℝ) ^ 3) ^ 2 := by ring
      rw [this, Real.sqrt_sq (by positivity)]
    have hsqrt_pos : 0 < Real.sqrt (pc.lamOf N : ℝ) := by
      have hpos : (0 : ℝ) < (pc.lamOf N : ℝ) := by exact_mod_cast pc.lamOf_pos N
      exact Real.sqrt_pos.2 hpos
    have hpow2 : (Real.logb 2 ((H.n : ℝ) + 2)) ^ 2 ≤ (10 : ℝ) ^ 2 * (L : ℝ) ^ 2 := by
      calc (Real.logb 2 ((H.n : ℝ) + 2)) ^ 2 ≤ (10 * (L : ℝ)) ^ 2 :=
            pow_le_pow_left₀ hlog_nn hlog 2
        _ = (10 : ℝ) ^ 2 * (L : ℝ) ^ 2 := by ring
    rw [div_le_div_iff₀ hsqrt_pos hL_pos, one_mul, hsqrt_lam]
    calc pc.c_pc * (Real.logb 2 ((H.n : ℝ) + 2)) ^ 2 * (L : ℝ)
        ≤ pc.c_pc * ((10 : ℝ) ^ 2 * (L : ℝ) ^ 2) * (L : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow2 pc.hc_pc) (le_of_lt hL_pos)
      _ = (pc.c_pc * (10 : ℝ) ^ 2) * (L : ℝ) ^ 3 := by ring
      _ ≤ Real.sqrt (pc.lamConst : ℝ) * (L : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_right hsqrt_C (by positivity)

/-- Step of the inductive size budget at the top level (`t = 0`): `G^C.m + L ≤ 5 * (M + L) ≤ levelBudget N M r'`. -/
theorem levelBudget_step_top {N M r' : ℕ}
    {H : Graph} (hH : H.IsValid) {s : ℕ} (hR : H.IsRestricted s) (hn : 2 ≤ H.n)
    (hHm : H.m ≤ M)
    {out : PathCoverOut} {ε : ℝ} (hε : ε ≤ 1 / (Nat.clog 2 (N + 2) : ℝ))
    (hproj : H.posPart.IsProjection out.G' out.π)
    (hreps : HasReps out.G' out.π out.rep {v | v < H.n})
    (hedge : (out.G'.m : ℝ) ≤ (1 + ε) * (H.m : ℝ))
    (hdeg : ((∑ v ∈ Finset.range out.G'.n, H.deg (out.π v) : ℕ) : ℝ) ≤
      (1 + ε) * (2 * (H.m : ℝ)))
    (comp : ℕ → ℕ) :
    ((sccGraph (restoreWeights H out.G' out.π) comp).m : ℝ) + (Nat.clog 2 (N + 2) : ℝ) ≤
      levelBudget N M r' := by
  set L : ℕ := Nat.clog 2 (N + 2)
  have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast clog2_add_two_pos N
  have hε_le1 : ε ≤ 1 := le_trans hε (div_le_one_of_le₀ hL_ge1 (by linarith))
  have h1 := sccGraph_m_le_general hH hR hn hproj hreps hedge hdeg comp
  have hHm_r : (H.m : ℝ) ≤ (M : ℝ) := by exact_mod_cast hHm
  have h5 : ((sccGraph (restoreWeights H out.G' out.π) comp).m : ℝ) + (L : ℝ) ≤
      5 * ((M : ℝ) + (L : ℝ)) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) H.m]
  have hpow_ge1 : (1 : ℝ) ≤ (1 + 3 / (L : ℝ)) ^ (L - r') :=
    one_le_pow₀ (by linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 3) (by linarith : (0 : ℝ) ≤ (L : ℝ))])
  unfold levelBudget
  have hML_nn : (0 : ℝ) ≤ (M : ℝ) + (L : ℝ) := by positivity
  nlinarith

/-- Step of the inductive size budget at any recursive level (`t ≥ 1`, where `H.inDeg s = 0` and
`1 ≤ r ≤ L`): `G^C.m + L ≤ (1 + 3 / L) * (H.m + L) ≤ levelBudget N M (r - 1)`. -/
theorem levelBudget_step_rec {N M r : ℕ} (hr1 : 1 ≤ r) (hrL : r ≤ Nat.clog 2 (N + 2))
    {H : Graph} (hH : H.IsValid) {s : ℕ} (hR : H.IsRestricted s)
    (hn : 2 ≤ H.n) (hin0 : H.inDeg s = 0)
    (hbud : (H.m : ℝ) + (Nat.clog 2 (N + 2) : ℝ) ≤ levelBudget N M r)
    {out : PathCoverOut} {d lam : ℝ} {ε : ℝ}
    (hd_nn : 0 ≤ d) (hε : ε ≤ 1 / (Nat.clog 2 (N + 2) : ℝ))
    (hG'₀_val : out.G'.IsValid)
    (hcov : H.posPart.IsRepPathCover out.G' out.π out.rep d lam)
    (hedge : (out.G'.m : ℝ) ≤ (1 + ε) * (H.m : ℝ))
    (hdeg : ((∑ v ∈ Finset.range out.G'.n, H.deg (out.π v) : ℕ) : ℝ) ≤
      (1 + ε) * (2 * (H.m : ℝ)))
    (scc : SCCTool) :
    ((sccGraph (restoreWeights H out.G' out.π) (scc.comp (restoreWeights H out.G' out.π))).m : ℝ) +
        (Nat.clog 2 (N + 2) : ℝ) ≤
      levelBudget N M (r - 1) := by
  set L : ℕ := Nat.clog 2 (N + 2)
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast clog2_add_two_pos N
  have h1 := sccGraph_m_le_of_inDeg_zero hH hR hn hin0 hd_nn hG'₀_val hcov hedge hdeg scc
  have hstep : ((sccGraph (restoreWeights H out.G' out.π)
        (scc.comp (restoreWeights H out.G' out.π))).m : ℝ) + (L : ℝ) ≤
      (1 + 3 / (L : ℝ)) * ((H.m : ℝ) + (L : ℝ)) := by
    have h3L : (3 / (L : ℝ)) * (L : ℝ) = 3 := by field_simp
    have h3ε : 3 * ε * (H.m : ℝ) ≤ (3 / (L : ℝ)) * (H.m : ℝ) := by
      have : 3 * ε ≤ 3 / (L : ℝ) := by
        have h3 := mul_le_mul_of_nonneg_left hε (by norm_num : (0 : ℝ) ≤ 3)
        rwa [mul_one_div] at h3
      exact mul_le_mul_of_nonneg_right this (Nat.cast_nonneg _)
    nlinarith
  have hexp : L - (r - 1) = (L - r) + 1 := by omega
  unfold levelBudget at hbud ⊢
  calc ((sccGraph (restoreWeights H out.G' out.π)
        (scc.comp (restoreWeights H out.G' out.π))).m : ℝ) + (L : ℝ)
      ≤ (1 + 3 / (L : ℝ)) * ((H.m : ℝ) + (L : ℝ)) := hstep
    _ ≤ (1 + 3 / (L : ℝ)) * (5 * (1 + 3 / (L : ℝ)) ^ (L - r) * ((M : ℝ) + (L : ℝ))) :=
        mul_le_mul_of_nonneg_left hbud (by positivity)
    _ = 5 * (1 + 3 / (L : ℝ)) ^ ((L - r) + 1) * ((M : ℝ) + (L : ℝ)) := by
        rw [pow_succ]; ring
    _ = 5 * (1 + 3 / (L : ℝ)) ^ (L - (r - 1)) * ((M : ℝ) + (L : ℝ)) := by rw [hexp]

end NegSSSP.KSSSP
