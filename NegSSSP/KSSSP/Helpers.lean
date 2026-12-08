module

public import NegSSSP.Graph.Restricted
public import NegSSSP.Graph.Degree
public import NegSSSP.Graph.SCC
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith

/-!
# Small `kSSSP`-specific graph helpers

General facts about paths, distances, potentials (Lemma 3.1), SCCs, degrees, restricted graphs,
and shortest-path trees come from `NegSSSP/Graph/`. This file contains only the few auxiliary
lemmas specific to Section 5 (`erealToInt`, `weight_eq_posPart_sub_negCount`, attaining `distIn`
on nonnegative graphs, `m ≤ n²`, `n ≤ m + 1` for restricted graphs, and the explicit parent
function `sptParent` proved via `Graph.isSPT_of_dist_eq`).
-/

@[expose] public section

namespace NegSSSP.KSSSP

open Graph

/-! ## Converting `EReal` distances to `ℤ` -/

/-- Extract the integer value from an `EReal` (exact when `x = ((z : ℝ) : EReal)`). -/
noncomputable def erealToInt (x : EReal) : ℤ :=
  Int.floor x.toReal

theorem erealToInt_coe (z : ℤ) : erealToInt ((z : ℝ) : EReal) = z := by
  simp [erealToInt]

/-! ## `negCount` and `posPart` weight -/

theorem weight_eq_posPart_sub_negCount {G : Graph} (hG : G.IsValid)
    (hge : ∀ e ∈ G.edges, -1 ≤ e.2.2) {p : List ℕ} (hp : G.IsPath p) :
    G.weight p = G.posPart.weight p - (G.negCount p : ℤ) := by
  match p with
  | [] => simp [Graph.negCount]
  | [_] => simp [Graph.negCount]
  | u :: v :: rest =>
    obtain ⟨_, huv, hrest⟩ := isPath_cons_cons.1 hp
    rw [weight_cons_cons, weight_cons_cons, negCount_cons_cons, wt_posPart]
    have ih := weight_eq_posPart_sub_negCount hG hge hrest
    have hw : -1 ≤ G.wt u v := hge _ (hG.mem_edges_of_adj huv)
    split_ifs with hneg
    · have : G.wt u v = -1 := by omega
      rw [this]; simp [ih]; omega
    · have : max 0 (G.wt u v) = G.wt u v := max_eq_right (by omega)
      rw [this]; push_cast; omega

/-! ## Joining two paths via `dropLast ++` -/

private theorem dropLast_append_eq_append_tail {p₁ p₂ : List ℕ} {v : ℕ}
    (hlast : p₁.getLast? = some v) (hhead : p₂.head? = some v) :
    p₁.dropLast ++ p₂ = p₁ ++ p₂.tail := by
  have hne₁ : p₁ ≠ [] := by intro h; subst h; simp at hlast
  cases p₂ with
  | nil => simp at hhead
  | cons a rest =>
    have ha : a = v := Option.some.inj hhead
    subst ha
    have hgl : p₁.getLast hne₁ = a := by
      rw [List.getLast?_eq_some_getLast hne₁] at hlast; exact Option.some.inj hlast
    rw [List.tail_cons, show a :: rest = [a] ++ rest from rfl, ← List.append_assoc,
      ← hgl, List.dropLast_append_getLast hne₁]

theorem isPath_dropLast_append {G : Graph} {p₁ p₂ : List ℕ} {v : ℕ}
    (hp₁ : G.IsPath p₁) (hp₂ : G.IsPath p₂)
    (hlast : p₁.getLast? = some v) (hhead : p₂.head? = some v) :
    G.IsPath (p₁.dropLast ++ p₂) := by
  rw [dropLast_append_eq_append_tail hlast hhead]
  exact isPath_join hp₁ hp₂ hlast hhead

theorem weight_dropLast_append (G : Graph) {p₁ p₂ : List ℕ} {v : ℕ}
    (hlast : p₁.getLast? = some v) (hhead : p₂.head? = some v) :
    G.weight (p₁.dropLast ++ p₂) = G.weight p₁ + G.weight p₂ := by
  rw [dropLast_append_eq_append_tail hlast hhead]
  exact weight_join hlast hhead

/-! ## Attaining `distIn` on nonnegative graphs -/

/-- On a valid nonnegative graph, if `distIn G A s t ≤ (d : EReal)`, there is a path in `A`
from `s` to `t` of weight at most `d`. -/
theorem exists_path_in_le_of_distIn {G : Graph} (hG : G.IsValid) (hnn : G.IsNonneg)
    {A : Set ℕ} {s t : ℕ} {d : ℝ} (hdist : G.distIn A s t ≤ (d : EReal)) :
    ∃ p, G.IsPathFromTo s t p ∧ (∀ v ∈ p, v ∈ A) ∧ (G.weight p : ℝ) ≤ d := by
  classical
  have hwt_nn : ∀ p, G.IsPath p → 0 ≤ G.weight p := by
    intro p hp
    induction p with
    | nil => simp
    | cons a rest ih =>
      cases rest with
      | nil => simp
      | cons b bs =>
        obtain ⟨_, hab, hrest⟩ := isPath_cons_cons.1 hp
        rw [weight_cons_cons]
        have h1 : 0 ≤ G.wt a b := hnn _ (hG.mem_edges_of_adj hab)
        have h2 := ih hrest
        omega
  have hex : ∃ p, G.IsPathFromTo s t p ∧ ∀ v ∈ p, v ∈ A := by
    by_contra hnone
    push Not at hnone
    have htop : G.distIn A s t = ⊤ := by
      refine le_antisymm le_top (le_iInf₂ fun p hp => ?_)
      obtain ⟨v, hv, hnot⟩ := hnone p hp.1
      exact absurd (hp.2 v hv) hnot
    rw [htop] at hdist
    exact absurd hdist (not_le_of_gt (EReal.coe_lt_top d))
  let P : ℕ → Prop := fun k => ∃ p, (G.IsPathFromTo s t p ∧ ∀ v ∈ p, v ∈ A) ∧ (G.weight p).toNat = k
  have hP : ∃ k, P k := by
    obtain ⟨p₀, hp₀, hA₀⟩ := hex
    exact ⟨(G.weight p₀).toNat, p₀, ⟨hp₀, hA₀⟩, rfl⟩
  obtain ⟨p, ⟨hp, hA⟩, hmin⟩ := Nat.find_spec hP
  have hle_all : ∀ q, (G.IsPathFromTo s t q ∧ ∀ v ∈ q, v ∈ A) → G.weight p ≤ G.weight q := by
    intro q hq
    have h1 := Nat.find_min' hP ⟨q, hq, rfl⟩
    have h2 := hwt_nn p hp.1
    have h3 := hwt_nn q hq.1.1
    omega
  have heq : G.distIn A s t = ((G.weight p : ℝ) : EReal) := by
    apply le_antisymm
    · exact iInf₂_le p ⟨hp, hA⟩
    · exact le_iInf₂ fun q hq => EReal.coe_le_coe_iff.2 (by exact_mod_cast hle_all q hq)
  rw [heq, EReal.coe_le_coe_iff] at hdist
  exact ⟨p, hp, hA, hdist⟩

/-! ## Edge count bounds -/

theorem m_le_n_sq {G : Graph} (hG : G.IsValid) : G.m ≤ G.n * G.n := by
  let pairs := G.edges.map fun e => (e.1, e.2.1)
  have hsub : pairs.toFinset ⊆ Finset.range G.n ×ˢ Finset.range G.n := by
    intro p hp
    rw [List.mem_toFinset, List.mem_map] at hp
    obtain ⟨e, he, rfl⟩ := hp
    exact Finset.mem_product.2 ⟨Finset.mem_range.2 (hG.1 e he).1, Finset.mem_range.2 (hG.1 e he).2⟩
  calc G.m = pairs.length := by simp [Graph.m, pairs]
    _ = pairs.toFinset.card := (List.toFinset_card_of_nodup hG.2).symm
    _ ≤ (Finset.range G.n ×ˢ Finset.range G.n).card := Finset.card_le_card hsub
    _ = G.n * G.n := by simp

theorem isRestricted_n_le_m_add_one {G : Graph} {s : ℕ} (hR : G.IsRestricted s) :
    G.n ≤ G.m + 1 := by
  let outs := (G.edges.filter fun e => e.1 = s).map fun e => e.2.1
  have hsub : (Finset.range G.n).erase s ⊆ outs.toFinset := by
    intro v hv
    rw [Finset.mem_erase, Finset.mem_range] at hv
    rw [List.mem_toFinset, List.mem_map]
    exact ⟨(s, v, 0), List.mem_filter.2 ⟨hR.2.2.2 v hv.2 hv.1, by simp⟩, rfl⟩
  have hcard1 : ((Finset.range G.n).erase s).card = G.n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_range.2 hR.2.2.1), Finset.card_range]
  have hout : G.n - 1 ≤ G.outDeg s := by
    calc G.n - 1 = ((Finset.range G.n).erase s).card := hcard1.symm
      _ ≤ outs.toFinset.card := Finset.card_le_card hsub
      _ ≤ outs.length := List.toFinset_card_le _
      _ = G.outDeg s := by simp [outs, Graph.outDeg]
  have hle := outDeg_le_m G s
  omega

/-! ## Explicit shortest-path tree from distances (via `Graph.isSPT_of_dist_eq`) -/

/-- Parent function constructed from an integer distance function `d` on `G` from source `s`:
for `v ≠ s`, pick the first edge `(u, v, w)` in `G.edges` with `d u + w = d v`. -/
def sptParent (G : Graph) (s : ℕ) (d : ℕ → ℤ) (v : ℕ) : ℕ :=
  if v = s then s
  else ((G.edges.find? fun e => e.2.1 = v ∧ d e.1 + e.2.2 = d v).map Prod.fst).getD s

/-- On a valid restricted graph `(G, s)`, if `d` matches `G.dist s` on `< G.n`, then
`sptParent G s d` is a shortest-path tree of `G` from `s` (proved via `Graph.isSPT_of_dist_eq`). -/
theorem isSPT_sptParent_of_restricted {G : Graph} (hG : G.IsValid) {s : ℕ} (hR : G.IsRestricted s)
    {d : ℕ → ℤ} (hd : ∀ v < G.n, G.dist s v = ((d v : ℝ) : EReal)) :
    G.IsSPT s (sptParent G s d) := by
  have hpar_tight : ∀ v < G.n, v ≠ s →
      sptParent G s d v < G.n ∧ G.Adj (sptParent G s d v) v ∧
        d (sptParent G s d v) + G.wt (sptParent G s d v) v = d v := by
    intro v hv hvs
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
    have hfind_some : (G.edges.find? fun e => decide (e.2.1 = v ∧ d e.1 + e.2.2 = d v)).isSome := by
      rw [List.find?_isSome]
      exact ⟨(u, v, G.wt u v), hG.mem_edges_of_adj huv, decide_eq_true ⟨rfl, htight⟩⟩
    rcases Option.isSome_iff_exists.1 hfind_some with ⟨e, he⟩
    have he_mem : e ∈ G.edges := List.mem_of_find?_eq_some he
    have he_pred_dec := List.find?_some he
    have he_pred : e.2.1 = v ∧ d e.1 + e.2.2 = d v := of_decide_eq_true he_pred_dec
    have hpar_eq : sptParent G s d v = e.1 := by
      simp only [sptParent, hvs, ↓reduceIte, he, Option.map_some, Option.getD_some]
    rw [hpar_eq]
    rcases e with ⟨a, b, c⟩
    simp only at he_pred he_mem ⊢
    rcases he_pred with ⟨rfl, htc⟩
    exact ⟨(hG.1 (a, b, c) he_mem).1, ⟨c, he_mem⟩, by rw [hG.wt_eq_of_mem he_mem]; exact htc⟩
  -- Use `Graph.isSPT_of_dist_eq`!
  refine isSPT_of_dist_eq hR.no_negCycle ?_ ?_ ?_
  · intro v hr hne
    exact (hpar_tight v hr.right_lt hne).2.1
  · intro v hr hne
    obtain ⟨hpu, _, htight⟩ := hpar_tight v hr.right_lt hne
    rw [hd v hr.right_lt, hd _ hpu, ← EReal.coe_add]
    exact congrArg (fun r : ℝ => (r : EReal)) (by exact_mod_cast htight.symm)
  · -- Prove every vertex `v < G.n` reaches `s` along `sptParent` (no cycle of tight edges since
    -- every cycle in a restricted graph has strictly positive weight!).
    intro v hr
    let par := sptParent G s d
    have hstep_tight : ∀ x, x < G.n → x ≠ s →
        par x < G.n ∧ G.Adj (par x) x ∧ d (par x) + G.wt (par x) x = d x :=
      hpar_tight
    -- Walk `par` up to `G.n` times: if it never hits `s`, by pigeonhole two iterates agree,
    -- yielding a tight cycle of weight `0`, contradicting `hR.cycleWeight_pos`!
    by_contra hnever
    push Not at hnever
    have hlt_iter : ∀ k, par^[k] v < G.n := by
      intro k
      induction k with
      | zero => exact hr.right_lt
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact (hstep_tight _ ih (hnever k)).1
    -- `k ↦ par^[k] v` maps `Fin (G.n + 1)` into `Fin G.n`, so two indices `i < j ≤ G.n` collide!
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
        intro x hx; rcases Finset.mem_image.1 hx with ⟨k, _, rfl⟩; exact Finset.mem_range.2 (hlt_iter k)
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_image_of_injOn hinj, Finset.card_range, Finset.card_range] at hcard
      omega
    obtain ⟨i, j, hij, heq⟩ := hcoll
    let u₀ := par^[i] v
    let m := j - i
    have hm_pos : 1 ≤ m := by omega
    have hu₀_eq : par^[m] u₀ = u₀ := by
      dsimp only [u₀, m]; rw [← Function.iterate_add_apply, show j - i + i = j by omega]; exact heq.symm
    -- Build the path `parentPath par u₀ m` from `par^[m] u₀ = u₀` to `u₀` of tight edges!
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
        obtain ⟨hpx_lt, hpx_adj, hpx_tight⟩ := hstep_tight x hx hx0
        have hne' : ∀ t < k, par^[t] (par x) ≠ s := fun t ht => by
          rw [← Function.iterate_succ_apply]; exact hne (t + 1) (by omega)
        obtain ⟨hp_par, hw_par⟩ := ih (par x) hpx_lt hne'
        rw [← Function.iterate_succ_apply] at hp_par hw_par
        refine ⟨⟨isPath_append_singleton hp_par.1 (parentPath_getLast? par (par x) k) hx hpx_adj,
          by simp only [parentPath]; rw [List.head?_append_of_ne_nil _ (parentPath_ne_nil par (par x) k)]; exact hp_par.2.1,
          by simp [parentPath]⟩, ?_⟩
        simp only [parentPath]
        rw [weight_append_singleton (parentPath_getLast? par (par x) k), hw_par]
        simp only [Nat.succ_eq_add_one]
        omega
    have hne_u₀ : ∀ t < m, par^[t] u₀ ≠ s := fun t _ => by
      dsimp only [u₀]; rw [← Function.iterate_add_apply]; exact hnever (t + i)
    obtain ⟨hpm_ft, hpm_wt⟩ := hbuild m u₀ (hlt_iter i) hne_u₀
    rw [hu₀_eq] at hpm_ft hpm_wt
    -- `c = (parentPath par u₀ m).dropLast` is a cycle of weight `0`!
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

end NegSSSP.KSSSP
