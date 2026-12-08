module

public import NegSSSP.KSSSP.Size
public import NegSSSP.KSSSP.Prog.MathHelpers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 5.3 size bounds under `IsPreRestricted`

The size analysis of `NegSSSP/KSSSP/Size.lean` (`pathCover_n_le`, `sccGraph_m_le_general`,
`sccGraph_m_le_of_inDeg_zero`, `layeredGraph_n_le`, `layeredGraph_m_le`, `logb_n_le_ten_mul_L`,
`levelBudget_step_top`, `levelBudget_step_rec`) never uses the cycle-weight condition of
`Graph.IsRestricted`; it uses only the local conditions of `NegSSSP.Spec.IsPreRestricted`
(`s < H.n` and `(s, v, 0) ∈ H.edges` for all `v < H.n`, `v ≠ s`).

This file states and proves those size bounds directly from `IsPreRestricted`, allowing `kSSSP`
to maintain its size invariant and `O((n + m) log⁸ n)` running time on every pre-restricted input,
even when the input graph contains a negative cycle.
-/

@[expose] public section

namespace NegSSSP.KSSSP

open Graph NegSSSP.Spec

/-- Under `IsPreRestricted H s` with `2 ≤ H.n`, every vertex `u < H.n` has total degree at least
`1` (using the edges `(s, v, 0)` for `v ≠ s`). -/
theorem isPreRestricted_deg_pos {H : Graph} {s : ℕ} (hPR : IsPreRestricted H s)
    (hn : 2 ≤ H.n) {u : ℕ} (hu : u < H.n) : 1 ≤ H.deg u := by
  unfold Graph.deg
  by_cases hus : u = s
  · subst hus
    obtain ⟨v, hv, hne⟩ : ∃ v < H.n, v ≠ u := by
      by_cases hu0 : u = 0
      · exact ⟨1, by omega, by omega⟩
      · exact ⟨0, by omega, by omega⟩
    have hm : (u, v, 0) ∈ H.edges.filter fun e => e.1 = u :=
      List.mem_filter.2 ⟨hPR.2.2 v hv hne, by simp⟩
    have hpos : 0 < H.outDeg u := List.length_pos_of_mem hm
    omega
  · have hm : (s, u, 0) ∈ H.edges.filter fun e => e.2.1 = u :=
      List.mem_filter.2 ⟨hPR.2.2 u hu hus, by simp⟩
    have hpos : 0 < H.inDeg u := List.length_pos_of_mem hm
    omega

theorem pathCover_n_le_deg_sum_pre {H : Graph} {s : ℕ} (hPR : IsPreRestricted H s)
    (hn : 2 ≤ H.n) {G' : Graph} {π : ℕ → ℕ} (hproj : H.posPart.IsProjection G' π) :
    G'.n ≤ ∑ v ∈ Finset.range G'.n, H.deg (π v) := by
  calc G'.n = ∑ _v ∈ Finset.range G'.n, 1 := by simp
    _ ≤ ∑ v ∈ Finset.range G'.n, H.deg (π v) :=
      Finset.sum_le_sum fun v hv => isPreRestricted_deg_pos hPR hn (hproj.1 v (Finset.mem_range.1 hv))

theorem two_mul_m_add_extra_le_deg_sum_pre {H : Graph} (hH : H.IsValid) {s : ℕ}
    (hPR : IsPreRestricted H s) (hn : 2 ≤ H.n)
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
          exact isPreRestricted_deg_pos hPR hn (hproj.1 v hv_lt)
    rw [Finset.card_sdiff_of_subset hR_sub, Finset.card_range, hR_card] at h1
    exact h1
  have hsplit : ∑ v ∈ Finset.range G'.n, H.deg (π v) =
      ∑ v ∈ R, H.deg (π v) + ∑ v ∈ Finset.range G'.n \ R, H.deg (π v) := by
    rw [add_comm, Finset.sum_sdiff hR_sub]
  omega

theorem pathCover_n_le_pre {H : Graph} (hH : H.IsValid) {s : ℕ} (hPR : IsPreRestricted H s)
    (hn : 2 ≤ H.n) {G' : Graph} {π rep : ℕ → ℕ} {ε : ℝ}
    (hproj : H.posPart.IsProjection G' π) (hreps : HasReps G' π rep {v | v < H.n})
    (hdeg : ((∑ v ∈ Finset.range G'.n, H.deg (π v) : ℕ) : ℝ) ≤ (1 + ε) * (2 * (H.m : ℝ))) :
    (G'.n : ℝ) ≤ (H.n : ℝ) + 2 * ε * (H.m : ℝ) := by
  have h1 := two_mul_m_add_extra_le_deg_sum_pre hH hPR hn hproj hreps
  have hle : H.n ≤ G'.n := n_le_of_hasReps hreps
  have h1r : (2 * (H.m : ℝ)) + ((G'.n : ℝ) - (H.n : ℝ)) ≤
      ((∑ v ∈ Finset.range G'.n, H.deg (π v) : ℕ) : ℝ) := by
    have hr : ((2 * H.m + (G'.n - H.n) : ℕ) : ℝ) ≤
        ((∑ v ∈ Finset.range G'.n, H.deg (π v) : ℕ) : ℝ) := by exact_mod_cast h1
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hle] at hr
    exact hr
  linarith

theorem sccGraph_m_le_general_pre {H : Graph} (hH : H.IsValid) {s : ℕ} (hPR : IsPreRestricted H s)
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
    exact pathCover_n_le_pre hH hPR hn hproj hreps hdeg
  have hn_H : (H.n : ℝ) ≤ (H.m : ℝ) + 1 := by exact_mod_cast isPreRestricted_n_le_m_add_one hPR
  have hm_r : ((sccGraph G' comp).m : ℝ) ≤ (G'.m : ℝ) + (G'.n : ℝ) := by exact_mod_cast hm_le
  rw [hm_G'] at hm_r
  linarith

theorem sccGraph_m_le_of_inDeg_zero_pre {H : Graph} (hH : H.IsValid) {s : ℕ}
    (hPR : IsPreRestricted H s) (hn : 2 ≤ H.n) (hin0 : H.inDeg s = 0)
    {out : PathCoverOut} {d lam : ℝ} {ε : ℝ}
    (hd_nn : 0 ≤ d) (hG'₀_val : out.G'.IsValid)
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
  have hus_lt : us < G'.n := (hcov.2.1 s hPR.2.1).1
  have hus_π : out.π us = s := (hcov.2.1 s hPR.2.1).2
  have hno_in_us : ∀ e ∈ G'.edges, e.2.1 ≠ us := by
    intro e he hhead
    have hpr := hproj.2 e he
    have hmH := hH.mem_edges_of_adj hpr.1
    rw [hhead, hus_π] at hmH
    have hmem_f : (out.π e.1, s, H.wt (out.π e.1) s) ∈ H.edges.filter fun x => x.2.1 = s :=
      List.mem_filter.2 ⟨hmH, by simp⟩
    have hpos : 0 < H.inDeg s := List.length_pos_of_mem hmem_f
    omega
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
  have hdropped_ge : H.n - 1 ≤
      (G'.edges.filter fun e => !(scc.comp G' e.1 == scc.comp G' e.2.1)).length := by
    let dropped := G'.edges.filter fun e => !(scc.comp G' e.1 == scc.comp G' e.2.1)
    let img := dropped.map fun e => out.π e.2.1
    have hsub : (Finset.range H.n).erase s ⊆ img.toFinset := by
      intro v hv
      rw [Finset.mem_erase, Finset.mem_range] at hv
      have hmH : (s, v, 0) ∈ H.edges := hPR.2.2 v hv.2 hv.1
      have hsimp : H.posPart.IsSimplePath [s, v] := by
        refine ⟨isPath_posPart.2 (isPath_pair hPR.2.1 hv.2 ⟨_, hmH⟩), ?_⟩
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
      rw [Finset.card_erase_of_mem (Finset.mem_range.2 hPR.2.1), Finset.card_range]
    calc H.n - 1 = ((Finset.range H.n).erase s).card := hcard.symm
      _ ≤ img.toFinset.card := Finset.card_le_card hsub
      _ ≤ img.length := List.toFinset_card_le _
      _ = dropped.length := List.length_map _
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
    exact pathCover_n_le_pre hH hPR hn hcov.1.1 hcov.2.1 hdeg
  have hsum_nat : (sccGraph G' (scc.comp G')).m + (H.n - 1) ≤ out.G'.m + G'.n := by omega
  have hsum_r : ((sccGraph G' (scc.comp G')).m : ℝ) + ((H.n : ℝ) - 1) ≤
      (out.G'.m : ℝ) + (G'.n : ℝ) := by
    have hr : (((sccGraph G' (scc.comp G')).m + (H.n - 1) : ℕ) : ℝ) ≤
        ((out.G'.m + G'.n : ℕ) : ℝ) := by exact_mod_cast hsum_nat
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ H.n), Nat.cast_one] at hr
    exact hr
  linarith

theorem layeredGraph_m_le_pre {H : Graph} {s : ℕ} (hPR : IsPreRestricted H s) (hn : 2 ≤ H.n)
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
      pathCover_n_le_deg_sum_pre hPR hn hproj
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

theorem layeredGraph_n_le_pre {H : Graph} {s : ℕ} (hPR : IsPreRestricted H s) (hn : 2 ≤ H.n)
    {out : PathCoverOut} {ε : ℝ} {x : ℕ}
    (hproj : H.posPart.IsProjection out.G' out.π)
    (hdeg : ((∑ v ∈ Finset.range out.G'.n, H.deg (out.π v) : ℕ) : ℝ) ≤
      (1 + ε) * (2 * (H.m : ℝ))) :
    let G' := restoreWeights H out.G' out.π
    ((layeredGraph H G' out.π out.rep s x).n : ℝ) ≤ 2 * (x : ℝ) * (1 + ε) * (H.m : ℝ) + 1 := by
  intro G'
  have h1 : (G'.n : ℝ) ≤ (1 + ε) * (2 * (H.m : ℝ)) :=
    le_trans (by exact_mod_cast pathCover_n_le_deg_sum_pre hPR hn hproj) hdeg
  have h2 : ((layeredGraph H G' out.π out.rep s x).n : ℝ) = (x : ℝ) * (G'.n : ℝ) + 1 := by
    simp [layeredGraph_n]
  have hx_nn : (0 : ℝ) ≤ (x : ℝ) := Nat.cast_nonneg x
  nlinarith

theorem logb_n_le_ten_mul_L_pre {N M r : ℕ} (hM : M ≤ N * N)
    {H : Graph} {s : ℕ} (hPR : IsPreRestricted H s)
    (hbud : (H.m : ℝ) + (Nat.clog 2 (N + 2) : ℝ) ≤ levelBudget N M r) :
    Real.logb 2 ((H.n : ℝ) + 2) ≤ 10 * (Nat.clog 2 (N + 2) : ℝ) := by
  set L : ℕ := Nat.clog 2 (N + 2)
  have hL_le : (L : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast clog2_add_two_le N
  have hM_le : (M : ℝ) ≤ (N : ℝ) * (N : ℝ) := by exact_mod_cast hM
  have hML : (M : ℝ) + (L : ℝ) ≤ ((N : ℝ) + 2) ^ 2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  have hbud_le : (H.m : ℝ) + (L : ℝ) ≤ 135 * ((N : ℝ) + 2) ^ 2 :=
    le_trans hbud (le_trans (levelBudget_le N M r) (by nlinarith))
  have hn_le_m : (H.n : ℝ) ≤ (H.m : ℝ) + 1 := by exact_mod_cast isPreRestricted_n_le_m_add_one hPR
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

theorem levelBudget_step_top_pre {N M r' : ℕ}
    {H : Graph} (hH : H.IsValid) {s : ℕ} (hPR : IsPreRestricted H s) (hn : 2 ≤ H.n)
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
  have h1 := sccGraph_m_le_general_pre hH hPR hn hproj hreps hedge hdeg comp
  have hHm_r : (H.m : ℝ) ≤ (M : ℝ) := by exact_mod_cast hHm
  have h5 : ((sccGraph (restoreWeights H out.G' out.π) comp).m : ℝ) + (L : ℝ) ≤
      5 * ((M : ℝ) + (L : ℝ)) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) H.m]
  have hpow_ge1 : (1 : ℝ) ≤ (1 + 3 / (L : ℝ)) ^ (L - r') :=
    one_le_pow₀ (by linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 3) (by linarith : (0 : ℝ) ≤ (L : ℝ))])
  unfold levelBudget
  have hML_nn : (0 : ℝ) ≤ (M : ℝ) + (L : ℝ) := by positivity
  nlinarith

theorem levelBudget_step_rec_pre {N M r : ℕ} (hr1 : 1 ≤ r) (hrL : r ≤ Nat.clog 2 (N + 2))
    {H : Graph} (hH : H.IsValid) {s : ℕ} (hPR : IsPreRestricted H s)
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
  have h1 := sccGraph_m_le_of_inDeg_zero_pre hH hPR hn hin0 hd_nn hG'₀_val hcov hedge hdeg scc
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
