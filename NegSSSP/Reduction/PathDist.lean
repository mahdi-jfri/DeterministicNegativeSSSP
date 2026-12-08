module

public import NegSSSP.Reduction.GraphOps

import NegSSSP.Graph.Path
import NegSSSP.Graph.Dist
import NegSSSP.Graph.NegCycle
import Mathlib.Data.List.TakeWhile
import Mathlib.Tactic.Linarith

/-!
# Verification of `simplifyCycle` and `treeDist`

This file proves the specifications of the two linear-time graph traversal helpers used in the
reduction:

* `simplifyCycle_spec`: `simplifyCycle` extracts a simple cycle (`Nodup` and `IsCycle`) from any
  cycle of `G`.
* `treeDist_sound`, `treeDist_ge_of_edges_ge`, `treeDist_le_of_edges_le`, `treeDist_self`,
  `treeDist_eq_dist_of_isSPT`, `treeDist_isSome_of_isSPT_reaches`: soundness, edge-weight
  bounds, and completeness of `treeDist` (`followPar`) on shortest-path trees.
-/

public section

namespace NegSSSP.Reduction

open NegSSSP
open NegSSSP.Graph

/-! ## `simplifyCycle` -/

private theorem findDupPrefix_spec {G : Graph} {seen rest : List ℕ}
    (hseen_nd : seen.Nodup)
    (hpath : ∀ c, seen.reverse ++ rest = c → G.IsCycle c) :
    match findDupPrefix seen rest with
    | some cyc => cyc.Nodup ∧ G.IsCycle cyc
    | none => (seen.reverse ++ rest).Nodup := by
  induction rest generalizing seen with
  | nil =>
    simp only [findDupPrefix, List.append_nil, List.nodup_reverse]
    exact hseen_nd
  | cons x rest ih =>
    simp only [findDupPrefix]
    split_ifs with hx
    · set pref := seen.takeWhile (· ≠ x)
      set drop := seen.dropWhile (· ≠ x)
      have hsplit : pref ++ drop = seen := List.takeWhile_append_dropWhile
      have hdrop_ne : drop ≠ [] := by
        intro hemp
        rw [hemp, List.append_nil] at hsplit
        have hx' : x ∈ pref := hsplit ▸ hx
        have := List.mem_takeWhile_imp hx'
        simp at this
      have hdrop_head : drop.head? = some x := by
        cases hdeq : drop with
        | nil => exact absurd hdeq hdrop_ne
        | cons y ys =>
          have hnot : ¬ (y ≠ x) := by
            have := List.head?_dropWhile_not (p := fun z => decide (z ≠ x)) (l := seen)
            have hdeq' : List.dropWhile (fun z => decide (z ≠ x)) seen = y :: ys := hdeq
            rw [hdeq'] at this
            simpa using this
          simp only [List.head?_cons, Option.some.injEq]
          omega
      cases hdeq : drop with
      | nil => exact absurd hdeq hdrop_ne
      | cons y ys =>
        rw [hdeq] at hdrop_head hsplit
        simp only [List.head?_cons, Option.some.injEq] at hdrop_head
        subst y
        have hx_not_pref : x ∉ pref := fun hm => by
          have := List.mem_takeWhile_imp hm; simp at this
        have hpref_nd : pref.Nodup :=
          (List.nodup_append.mp (hsplit ▸ hseen_nd)).1
        have hcyc_nd : (x :: pref.reverse).Nodup := by
          rw [List.nodup_cons]
          exact ⟨by simpa using hx_not_pref, List.nodup_reverse.mpr hpref_nd⟩
        have hfull := hpath _ rfl
        have hfull_path :
            G.IsPath ((seen.reverse ++ x :: rest) ++ (seen.reverse ++ x :: rest).take 1) :=
          hfull.2
        have hrev : seen.reverse = ys.reverse ++ x :: pref.reverse := by
          rw [← hsplit, List.reverse_append, List.reverse_cons, List.append_assoc]
          rfl
        have hsub_path : G.IsPath ((x :: pref.reverse) ++ [x]) := by
          have hfull_rw :
              (seen.reverse ++ x :: rest) ++ (seen.reverse ++ x :: rest).take 1 =
              ys.reverse ++ (((x :: pref.reverse) ++ [x]) ++
                (rest ++ (seen.reverse ++ x :: rest).take 1)) := by
            simp [hrev, List.append_assoc]
          rw [hfull_rw] at hfull_path
          exact hfull_path.of_infix
            ⟨ys.reverse, rest ++ (seen.reverse ++ x :: rest).take 1, by simp [List.append_assoc]⟩
            (by simp)
        exact ⟨hcyc_nd, Graph.isCycle_iff.mpr ⟨x, rfl, hsub_path⟩⟩
    · have hnd' : (x :: seen).Nodup := List.nodup_cons.mpr ⟨hx, hseen_nd⟩
      have hres := ih hnd'
        (fun c hc => hpath c (by simpa [List.reverse_cons, List.append_assoc] using hc))
      simpa [List.reverse_cons, List.append_assoc] using hres

/-- `simplifyCycle` turns any cycle of `G` into a simple cycle of `G`. -/
theorem simplifyCycle_spec {G : Graph} {c : List ℕ} (hc : G.IsCycle c) :
    (simplifyCycle c).Nodup ∧ G.IsCycle (simplifyCycle c) := by
  unfold simplifyCycle
  have h := findDupPrefix_spec (G := G) (seen := []) (rest := c) List.nodup_nil
    (fun c' hc' => by simpa using hc' ▸ hc)
  cases hres : findDupPrefix [] c with
  | none =>
    rw [hres] at h
    exact ⟨by simpa using h, hc⟩
  | some cyc =>
    rw [hres] at h
    exact h

/-! ## `treeDist` (`followPar`) soundness, bounds, and completeness -/

private theorem isPath_dropLast_edge {G : Graph} {p : List ℕ} {v : ℕ}
    (hp : G.IsPath (p ++ [v])) :
    ∀ u, p.getLast? = some u → G.IsPath p ∧ G.Adj u v := by
  intro u hu
  have hne : p ≠ [] := by intro h; simp [h] at hu
  have hsplit : p = p.dropLast ++ [u] := by
    have hgl : p.getLast hne = u := by
      rw [List.getLast?_eq_some_getLast hne] at hu
      exact Option.some.inj hu
    rw [← hgl]
    exact (List.dropLast_append_getLast hne).symm
  have hp_left : G.IsPath p := hp.of_prefix (List.prefix_append p [v]) hne
  have hp_pair : G.IsPath [u, v] := by
    have hinf : [u, v] <:+: p ++ [v] := ⟨p.dropLast, [], by rw [hsplit]; simp [List.append_assoc]⟩
    exact hp.of_infix hinf (by simp)
  exact ⟨hp_left, (Graph.isPath_cons_cons.mp hp_pair).2.1⟩

theorem followPar_sound {G : Graph} {s : ℕ} (hs : s < G.n) (par : ℕ → ℕ)
    (fuel v : ℕ) (hv : v < G.n) {d : ℤ} (h : followPar G s par fuel v = some d) :
    ∃ p, G.IsPathFromTo s v p ∧ G.weight p = d ∧ p.length ≤ fuel + 1 := by
  induction fuel generalizing v d with
  | zero =>
    simp only [followPar] at h
    split_ifs at h with hvs
    subst hvs
    simp only [Option.some.injEq] at h
    subst h
    exact ⟨[v], Graph.isPathFromTo_singleton hs, Graph.weight_singleton G v, by simp⟩
  | succ fuel ih =>
    simp only [followPar] at h
    split_ifs at h with hvs hcond
    · subst hvs
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨[v], Graph.isPathFromTo_singleton hs, Graph.weight_singleton G v, by simp⟩
    · obtain ⟨hu_lt, hedge⟩ := hcond
      have hadj : G.Adj (par v) v := (hasEdge_iff_adj G (par v) v).mp hedge
      cases hf : followPar G s par fuel (par v) with
      | none => simp [hf] at h
      | some du =>
        rw [hf] at h
        simp only [Option.some.injEq] at h
        subst h
        obtain ⟨p, hp, hpw, hplen⟩ := ih (par v) hu_lt hf
        refine ⟨p ++ [v], ?_, ?_, by simp; omega⟩
        · refine ⟨Graph.isPath_append_singleton hp.1 hp.2.2 hv hadj, ?_, by simp⟩
          rw [List.head?_append_of_ne_nil _ hp.1.1]
          exact hp.2.1
        · rw [Graph.weight_append_singleton hp.2.2, hpw]

theorem treeDist_sound {G : Graph} {s : ℕ} (hs : s < G.n) (par : ℕ → ℕ)
    {v : ℕ} {d : ℤ} (h : treeDist G s par v = some d) :
    ∃ p, G.IsPathFromTo s v p ∧ G.weight p = d ∧ p.length ≤ G.n := by
  unfold treeDist at h
  split_ifs at h with hv
  obtain ⟨p, hp, hpw, hplen⟩ := followPar_sound hs par (G.n - 1) v hv h
  exact ⟨p, hp, hpw, by omega⟩

theorem treeDist_ge_of_edges_ge {G : Graph} {s : ℕ} (hs : s < G.n)
    (par : ℕ → ℕ) {B : ℤ} (hB : ∀ e ∈ G.edges, B ≤ e.2.2) (hB0 : B ≤ 0)
    {v : ℕ} {d : ℤ} (h : treeDist G s par v = some d) :
    ((G.n - 1 : ℕ) : ℤ) * B ≤ d := by
  obtain ⟨p, hp, hpw, hplen⟩ := treeDist_sound hs par h
  have hge := weight_ge_of_edges_ge hB hp.1
  have : ((p.length - 1 : ℕ) : ℤ) ≤ ((G.n - 1 : ℕ) : ℤ) := by omega
  nlinarith

theorem treeDist_le_of_edges_le {G : Graph} {s : ℕ} (hs : s < G.n)
    (par : ℕ → ℕ) {B : ℤ} (hB : ∀ e ∈ G.edges, e.2.2 ≤ B) (hB0 : 0 ≤ B)
    {v : ℕ} {d : ℤ} (h : treeDist G s par v = some d) :
    d ≤ ((G.n - 1 : ℕ) : ℤ) * B := by
  obtain ⟨p, hp, hpw, hplen⟩ := treeDist_sound hs par h
  have hle := weight_le_of_edges_le hB hp.1
  have : ((p.length - 1 : ℕ) : ℤ) ≤ ((G.n - 1 : ℕ) : ℤ) := by omega
  nlinarith

theorem treeDist_self {G : Graph} {s : ℕ} (hs : s < G.n) (par : ℕ → ℕ) :
    treeDist G s par s = some 0 := by
  unfold treeDist
  simp only [hs, ↓reduceIte]
  cases G.n - 1 <;> simp [followPar]

private theorem followPar_of_path {G : Graph} {s : ℕ} {par : ℕ → ℕ}
    {p : List ℕ} {v : ℕ} (hp : G.IsPathFromTo s v p) (hnd : p.Nodup)
    (hpar : ∀ (i : ℕ) (h : i + 1 < p.length), par p[i + 1] = p[i])
    {fuel : ℕ} (hfuel : p.length - 1 ≤ fuel) :
    followPar G s par fuel v = some (G.weight p) := by
  induction fuel generalizing p v with
  | zero =>
    have hlen : p.length ≤ 1 := by omega
    cases p with
    | nil => exact absurd rfl hp.1.1
    | cons a r =>
      cases r with
      | nil =>
        have hhead : a = s := Option.some.inj hp.2.1
        have hlast : a = v := Option.some.inj hp.2.2
        subst hhead; subst hlast
        simp [followPar, Graph.weight_singleton]
      | cons _ _ => simp at hlen
  | succ fuel ih =>
    by_cases hvs : v = s
    · subst hvs
      cases p with
      | nil => exact absurd rfl hp.1.1
      | cons a r =>
        have hhead : a = v := Option.some.inj hp.2.1
        subst hhead
        have hlast := hp.2.2
        cases r with
        | nil => simp [followPar, Graph.weight_singleton]
        | cons b r' =>
          have hs_mem : a ∈ b :: r' := by
            have hne : (b :: r') ≠ [] := by simp
            have hgl : (b :: r').getLast hne = a := by
              rw [List.getLast?_cons_cons, List.getLast?_eq_some_getLast hne] at hlast
              exact Option.some.inj hlast
            rw [← hgl]
            exact List.getLast_mem hne
          exact absurd hs_mem (List.nodup_cons.mp hnd).1
    · have hplen : 2 ≤ p.length := by
        cases p with
        | nil => exact absurd rfl hp.1.1
        | cons a r =>
          cases r with
          | nil =>
            have hhead : a = s := Option.some.inj hp.2.1
            have hlast : a = v := Option.some.inj hp.2.2
            exact absurd (hlast.symm.trans hhead) hvs
          | cons _ _ => simp
      have hne_p : p ≠ [] := hp.1.1
      have hgl : p.getLast hne_p = v := by
        have hlast := hp.2.2
        rw [List.getLast?_eq_some_getLast hne_p] at hlast
        exact Option.some.inj hlast
      have hsplit : p = p.dropLast ++ [v] := by
        rw [← hgl]; exact (List.dropLast_append_getLast hne_p).symm
      have hlen_split : p.length = p.dropLast.length + 1 := by
        conv_lhs => rw [hsplit]
        simp
      have hdl_ne : p.dropLast ≠ [] := by
        intro hemp; rw [hemp] at hlen_split; simp at hlen_split; omega
      let u := p.dropLast.getLast hdl_ne
      have hu_last : p.dropLast.getLast? = some u := List.getLast?_eq_some_getLast hdl_ne
      obtain ⟨hdl_path, hadj⟩ := isPath_dropLast_edge (hsplit ▸ hp.1) u hu_last
      have hdl_head : p.dropLast.head? = some s := by
        cases hdl : p.dropLast with
        | nil => exact absurd hdl hdl_ne
        | cons a _ =>
          have hhead : p.head? = some a := by rw [hsplit, hdl]; rfl
          rw [hp.2.1] at hhead
          simpa using hhead.symm
      have hdl_ft : G.IsPathFromTo s u p.dropLast := ⟨hdl_path, hdl_head, hu_last⟩
      have hdl_nd : p.dropLast.Nodup := (List.nodup_append.mp (hsplit ▸ hnd)).1
      have hdl_par : ∀ (i : ℕ) (h : i + 1 < p.dropLast.length),
          par p.dropLast[i + 1] = p.dropLast[i] := by
        intro i hi
        have hi' : i + 1 < p.length := by omega
        rw [List.getElem_dropLast hi, List.getElem_dropLast (by omega)]
        exact hpar i hi'
      have hdl_pos : 1 ≤ p.dropLast.length := by omega
      have hpar_v : par v = u := by
        have hi : p.dropLast.length - 1 + 1 < p.length := by omega
        have h1 : p[p.dropLast.length - 1 + 1] = v := by
          rw [← hgl, List.getLast_eq_getElem hne_p]
          congr 1; omega
        have h2 : p[p.dropLast.length - 1] = u := by
          have hlt : p.dropLast.length - 1 < p.dropLast.length := by omega
          rw [← List.getElem_dropLast hlt]
          exact (List.getLast_eq_getElem hdl_ne).symm
        rw [← h1, ← h2]
        exact hpar (p.dropLast.length - 1) hi
      have hih := ih hdl_ft hdl_nd hdl_par (by omega)
      have hu_lt : u < G.n := hdl_path.2.1 u (List.getLast_mem hdl_ne)
      simp only [followPar, hvs, ↓reduceIte, hpar_v, hu_lt,
        (hasEdge_iff_adj G u v).mpr hadj, and_self, hih]
      congr 1
      conv_rhs => rw [hsplit]
      exact (Graph.weight_append_singleton hu_last).symm

/-- On a shortest-path tree `par`, `treeDist` computes the exact distance `G.dist s v`
(returning `none` iff `G.dist s v = ⊤`). -/
theorem treeDist_eq_dist_of_isSPT {G : Graph} {s : ℕ} (hs : s < G.n)
    {par : ℕ → ℕ} (hspt : G.IsSPT s par) {v : ℕ} (hv : v < G.n) :
    match treeDist G s par v with
    | some d => G.dist s v = ((d : ℝ) : EReal)
    | none => G.dist s v = ⊤ := by
  by_cases hr : G.Reaches s v
  · obtain ⟨p, hp, hnd, hdist, hpar⟩ := hspt v hr
    have hplen : p.length ≤ G.n := hp.1.length_le_of_nodup hnd
    have htd : treeDist G s par v = some (G.weight p) := by
      unfold treeDist
      simp only [hv, ↓reduceIte]
      exact followPar_of_path hp hnd hpar (by omega)
    rw [htd]
    exact hdist.symm
  · cases htd : treeDist G s par v with
    | none => exact Graph.dist_eq_top_iff.mpr hr
    | some d =>
      obtain ⟨p, hp, _, _⟩ := treeDist_sound hs par htd
      exact absurd ⟨p, hp⟩ hr

theorem treeDist_isSome_of_isSPT_reaches {G : Graph} {s : ℕ} {par : ℕ → ℕ}
    (hspt : G.IsSPT s par) {v : ℕ} (hv : v < G.n) (hr : G.Reaches s v) :
    ∃ d, treeDist G s par v = some d ∧ G.dist s v = ((d : ℝ) : EReal) := by
  obtain ⟨p, hp, hnd, hdist, hpar⟩ := hspt v hr
  have hplen : p.length ≤ G.n := hp.1.length_le_of_nodup hnd
  refine ⟨G.weight p, ?_, hdist.symm⟩
  unfold treeDist
  simp only [hv, ↓reduceIte]
  exact followPar_of_path hp hnd hpar (by omega)

end NegSSSP.Reduction
