module

public import WordRAM.Sep.Tactic
public import WordRAM.Sep.CostSpec
public import WordRAM.Syntax
public import WordRAM.Module
public import NegSSSP.PathCover.Prog.Layout
public import NegSSSP.PathCover.Prog.SetOps

/-!
# Walking up parent pointers to compute `tildeOutVerts` and `tildeInVerts`

This file defines `IsParentTree par u B` (capturing the parent pointers left by Dijkstra on a
settled ball `B` rooted at `u`), proves that shortest-path trees on `outBall` and `inBall`
satisfy it, and implements local-time parent-chain collection:

* `walkOne`: starting from `v0 ∈ B`, walks up `par` while `mark[v] == 0`, marking each newly
  visited vertex and appending it to `out`, stopping at `u` or an already-marked vertex.
  Charges only `O(|new vertices added| + 1)`.
* `walkAncestors`: runs `walkOne` from every vertex of `M ⊆ B`, then resets `mark` via
  `clearVerts`, computing `M.biUnion (fun m => (ancestorChain par u B.card m).toFinset)`
  (which is `tildeOutVerts` for `parOut, Bout` and `tildeInVerts` for `parIn, Bin`) in
  `O(|B| + 1)` time.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std NegSSSP.Graph NegSSSP.Wram

namespace NegSSSP.PathCover

/-! ## Parent trees and ancestor-chain lemmas -/

/-- `par` defines a valid parent tree rooted at `u` on the settled vertex set `B`: every `v ∈ B`
reaches `u` in at most `B.card` steps of `par` without leaving `B`. -/
def IsParentTree (par : ℕ → ℕ) (u : ℕ) (B : Finset ℕ) : Prop :=
  ∀ v ∈ B, ∃ k ≤ B.card, par^[k] v = u ∧ ∀ j ≤ k, par^[j] v ∈ B

/-- Every shortest-path tree `parOut` of `G[outBall G A u d io]` satisfies `IsParentTree`. -/
theorem isParentTree_of_isSPT_outBall {G : Graph} (hnn : G.IsNonneg) {A : Finset ℕ} {u : ℕ}
    {d : ℝ} {io : ℕ} {parOut : ℕ → ℕ}
    (hu : u ∈ A) (hu_lt : u < G.n) (hd : 0 ≤ d)
    (hspt : (G.induce (outBall G A u d io)).IsSPT u parOut) :
    IsParentTree parOut u (outBall G A u d io) := by
  set Bout := outBall G A u d io
  have huB : u ∈ Bout := mem_outBall_self hu_lt hd
  intro v hv
  have hv_dist : (G.induce Bout).dist u v ≤ (((io : ℝ) * d : ℝ) : EReal) := by
    rw [dist_induce_outBall_eq hnn hu hv]
    exact (mem_ballOut_iff.1 hv).2
  have hreach : (G.induce Bout).Reaches u v :=
    dist_lt_top_iff.1 (lt_of_le_of_lt hv_dist (EReal.coe_lt_top _))
  obtain ⟨k, hk, -, hp, hnd, -⟩ := hspt.exists_parentPath hreach
  obtain ⟨_, hmemB⟩ := (isPathFromTo_induce_iff huB).1 hp
  have hlen_le : (parentPath parOut v k).length ≤ Bout.card := by
    have hsub : (parentPath parOut v k).toFinset ⊆ Bout := fun x hx =>
      hmemB x (List.mem_toFinset.1 hx)
    calc (parentPath parOut v k).length
        = (parentPath parOut v k).toFinset.card := (List.toFinset_card_of_nodup hnd).symm
      _ ≤ Bout.card := Finset.card_le_card hsub
  have hk_le : k ≤ Bout.card := by rw [parentPath_length] at hlen_le; omega
  refine ⟨k, hk_le, hk, fun j hj => ?_⟩
  have hidx : k - j < (parentPath parOut v k).length := by rw [parentPath_length]; omega
  have hget := parentPath_getElem parOut v k (k - j) hidx
  have hsub : k - (k - j) = j := by omega
  rw [hsub] at hget
  rw [← hget]
  exact hmemB _ (List.getElem_mem hidx)

/-- Every reversed shortest-path tree `parIn` of `(G[inBall G A u d ii]).reverse` satisfies
`IsParentTree`. -/
theorem isParentTree_of_isSPT_inBall {G : Graph} (hG : G.IsValid) (hnn : G.IsNonneg)
    {A : Finset ℕ} {u : ℕ} {d : ℝ} {ii : ℕ} {parIn : ℕ → ℕ}
    (hu : u ∈ A)
    (hspt : ((G.induce (inBall G A u d ii)).reverse).IsSPT u parIn) :
    IsParentTree parIn u (inBall G A u d ii) := by
  set Bin := inBall G A u d ii
  have hBv : (G.induce Bin).IsValid := hG.induce Bin
  intro v hv
  have hv_dist : ((G.induce Bin).reverse).dist u v ≤ (((ii : ℝ) * d : ℝ) : EReal) := by
    rw [hBv.dist_reverse, dist_induce_inBall_eq hnn hu hv]
    exact (mem_ballIn_iff.1 hv).2
  have hreach : ((G.induce Bin).reverse).Reaches u v :=
    dist_lt_top_iff.1 (lt_of_le_of_lt hv_dist (EReal.coe_lt_top _))
  obtain ⟨k, hk, -, hp, hnd, -⟩ := hspt.exists_parentPath hreach
  have hp_orig : (G.induce Bin).IsPathFromTo v u (parentPath parIn v k).reverse :=
    isPathFromTo_reverse.1 hp
  obtain ⟨_, hmemB⟩ := (isPathFromTo_induce_iff hv).1 hp_orig
  have hlen_le : (parentPath parIn v k).length ≤ Bin.card := by
    have hsub : (parentPath parIn v k).toFinset ⊆ Bin := fun x hx =>
      hmemB x (List.mem_reverse.2 (List.mem_toFinset.1 hx))
    calc (parentPath parIn v k).length
        = (parentPath parIn v k).toFinset.card := (List.toFinset_card_of_nodup hnd).symm
      _ ≤ Bin.card := Finset.card_le_card hsub
  have hk_le : k ≤ Bin.card := by rw [parentPath_length] at hlen_le; omega
  refine ⟨k, hk_le, hk, fun j hj => ?_⟩
  have hidx : k - j < (parentPath parIn v k).length := by rw [parentPath_length]; omega
  have hget := parentPath_getElem parIn v k (k - j) hidx
  have hsub : k - (k - j) = j := by omega
  rw [hsub] at hget
  rw [← hget]
  exact hmemB _ (List.mem_reverse.2 (List.getElem_mem hidx))

/-- Minimal number of `par`-steps from `v` to `u` (when `v ∈ B`). -/
private theorem exists_min_steps {par : ℕ → ℕ} {u : ℕ} {B : Finset ℕ}
    (ht : IsParentTree par u B) {v : ℕ} (hv : v ∈ B) :
    ∃ k ≤ B.card, par^[k] v = u ∧ (∀ j < k, par^[j] v ≠ u) ∧ ∀ j ≤ k, par^[j] v ∈ B := by
  classical
  obtain ⟨k₀, hk₀_le, hk₀_eq, hk₀_mem⟩ := ht v hv
  have hex : ∃ k, par^[k] v = u := ⟨k₀, hk₀_eq⟩
  let k := Nat.find hex
  have hk_eq : par^[k] v = u := Nat.find_spec hex
  have hk_min : ∀ j < k, par^[j] v ≠ u := fun j hj => Nat.find_min hex hj
  have hk_le : k ≤ k₀ := Nat.find_min' hex hk₀_eq
  exact ⟨k, le_trans hk_le hk₀_le, hk_eq, hk_min, fun j hj => hk₀_mem j (le_trans hj hk_le)⟩

theorem IsParentTree.ancestorChain_subset {par : ℕ → ℕ} {u : ℕ} {B : Finset ℕ}
    (ht : IsParentTree par u B) {v : ℕ} (hv : v ∈ B) :
    (ancestorChain par u B.card v).toFinset ⊆ B := by
  obtain ⟨k, hk_le, hk_eq, hk_min, hk_mem⟩ := exists_min_steps ht hv
  rw [ancestorChain_eq_parentPath_reverse hk_eq hk_min hk_le]
  intro x hx
  rw [List.mem_toFinset, List.mem_reverse] at hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  rw [parentPath_getElem par v k i hi]
  exact hk_mem (k - i) (by omega)

theorem IsParentTree.parent_mem {par : ℕ → ℕ} {u : ℕ} {B : Finset ℕ}
    (ht : IsParentTree par u B) {v : ℕ} (hv : v ∈ B) (hne : v ≠ u) :
    par v ∈ B := by
  obtain ⟨k, _, hk_eq, hk_mem⟩ := ht v hv
  cases k with
  | zero => simp at hk_eq; exact absurd hk_eq hne
  | succ k => simpa using hk_mem 1 (by omega)

theorem IsParentTree.ancestorChain_self_root {par : ℕ → ℕ} {u : ℕ} {B : Finset ℕ}
    {v : ℕ} (hv : v ∈ B) (hvu : v = u) :
    ancestorChain par u B.card v = [u] := by
  subst hvu
  have hpos : 0 < B.card := Finset.card_pos.2 ⟨v, hv⟩
  obtain ⟨c, hc⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : B.card ≠ 0)
  rw [hc]; simp [ancestorChain]

theorem IsParentTree.ancestorChain_cons {par : ℕ → ℕ} {u : ℕ} {B : Finset ℕ}
    (ht : IsParentTree par u B) {v : ℕ} (hv : v ∈ B) (hne : v ≠ u) :
    ancestorChain par u B.card v = v :: ancestorChain par u B.card (par v) := by
  obtain ⟨k, hk_le, hk_eq, hk_min, _⟩ := exists_min_steps ht hv
  cases k with
  | zero => simp at hk_eq; exact absurd hk_eq hne
  | succ k =>
    have hk'_eq : par^[k] (par v) = u := by rwa [← Function.iterate_succ_apply]
    have hk'_min : ∀ j < k, par^[j] (par v) ≠ u := fun j hj => by
      rw [← Function.iterate_succ_apply]
      exact hk_min (j + 1) (Nat.succ_lt_succ hj)
    rw [ancestorChain_eq_parentPath_reverse hk_eq hk_min hk_le,
      ancestorChain_eq_parentPath_reverse hk'_eq hk'_min (by omega)]
    simp [parentPath]

theorem IsParentTree.chainLen_parent_lt {par : ℕ → ℕ} {u : ℕ} {B : Finset ℕ}
    (ht : IsParentTree par u B) {v : ℕ} (hv : v ∈ B) (hne : v ≠ u) :
    (ancestorChain par u B.card (par v)).length < (ancestorChain par u B.card v).length := by
  rw [ht.ancestorChain_cons hv hne]; simp

theorem IsParentTree.chainLen_root_lt {par : ℕ → ℕ} {u : ℕ} {B : Finset ℕ}
    (ht : IsParentTree par u B) {v : ℕ} (hv : v ∈ B) (hne : v ≠ u) :
    (ancestorChain par u B.card u).length < (ancestorChain par u B.card v).length := by
  have huB : u ∈ B := by
    obtain ⟨k, _, hk_eq, hk_mem⟩ := ht v hv
    rw [← hk_eq]; exact hk_mem k le_rfl
  rw [IsParentTree.ancestorChain_self_root huB rfl, ht.ancestorChain_cons hv hne]
  have hne_nil : ancestorChain par u B.card (par v) ≠ [] := by
    intro h
    have := mem_ancestorChain_self par u B.card (par v)
    rw [h] at this; simp at this
  have hpos : 0 < (ancestorChain par u B.card (par v)).length :=
    List.length_pos_of_ne_nil hne_nil
  simp; omega

/-- `S` is upward-closed under `ancestorChain` inside `B`. -/
def AncClosed (par : ℕ → ℕ) (u : ℕ) (B S : Finset ℕ) : Prop :=
  S ⊆ B ∧ ∀ x ∈ S, (ancestorChain par u B.card x).toFinset ⊆ S

theorem ancClosed_empty (par : ℕ → ℕ) (u : ℕ) (B : Finset ℕ) :
    AncClosed par u B ∅ :=
  ⟨Finset.empty_subset _, fun _ h => by simp at h⟩

theorem ancClosed_union_chain {par : ℕ → ℕ} {u : ℕ} {B S : Finset ℕ}
    (ht : IsParentTree par u B) (hc : AncClosed par u B S) {v : ℕ} (hv : v ∈ B) :
    AncClosed par u B (S ∪ (ancestorChain par u B.card v).toFinset) := by
  refine ⟨Finset.union_subset hc.1 (ht.ancestorChain_subset hv), fun x hx => ?_⟩
  rcases Finset.mem_union.1 hx with hxS | hxC
  · exact Finset.Subset.trans (hc.2 x hxS) Finset.subset_union_left
  · -- Any vertex `x` on `v`'s ancestor chain has its own chain as a suffix of `v`'s chain.
    obtain ⟨k, hk_le, hk_eq, hk_min, hk_mem⟩ := exists_min_steps ht hv
    rw [List.mem_toFinset, ancestorChain_eq_parentPath_reverse hk_eq hk_min hk_le,
      List.mem_reverse] at hxC
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxC
    rw [parentPath_getElem par v k i hi]
    have hki : k - i ≤ k := Nat.sub_le k i
    have hki_eq : par^[i] (par^[k - i] v) = u := by
      rw [← Function.iterate_add_apply, show i + (k - i) = k by rw [parentPath_length] at hi; omega]
      exact hk_eq
    have hki_min : ∀ j < i, par^[j] (par^[k - i] v) ≠ u := fun j hj => by
      rw [← Function.iterate_add_apply]
      exact hk_min (j + (k - i)) (by rw [parentPath_length] at hi; omega)
    rw [ancestorChain_eq_parentPath_reverse hki_eq hki_min (by rw [parentPath_length] at hi; omega)]
    intro y hy
    refine Finset.mem_union_right _ ?_
    rw [List.mem_toFinset, ancestorChain_eq_parentPath_reverse hk_eq hk_min hk_le,
      List.mem_reverse]
    rw [List.mem_toFinset, List.mem_reverse] at hy
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
    rw [parentPath_getElem par _ i j hj, ← Function.iterate_add_apply]
    have hjlt : j < (parentPath par v k).length := by
      rw [parentPath_length] at hi hj ⊢; omega
    have hget := parentPath_getElem par v k j hjlt
    have heq : k - j = i - j + (k - i) := by rw [parentPath_length] at hi hj; omega
    rw [← heq, ← hget]
    exact List.getElem_mem hjlt

/-- Union of ancestor chains over a vertex list `ms`. -/
def ancBiUnion (par : ℕ → ℕ) (u : ℕ) (B : Finset ℕ) (ms : List ℕ) : Finset ℕ :=
  ms.toFinset.biUnion fun m => (ancestorChain par u B.card m).toFinset

theorem ancBiUnion_take_succ (par : ℕ → ℕ) (u : ℕ) (B : Finset ℕ) (ms : List ℕ)
    {i : ℕ} (hi : i < ms.length) :
    ancBiUnion par u B (ms.take (i + 1)) =
      ancBiUnion par u B (ms.take i) ∪ (ancestorChain par u B.card ms[i]).toFinset := by
  unfold ancBiUnion
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.toFinset_append,
    Finset.union_biUnion]
  simp

theorem ancBiUnion_ancClosed {par : ℕ → ℕ} {u : ℕ} {B : Finset ℕ}
    (ht : IsParentTree par u B) {ms : List ℕ} (hm : ∀ m ∈ ms, m ∈ B) :
    AncClosed par u B (ancBiUnion par u B ms) := by
  induction ms with
  | nil => simpa [ancBiUnion] using ancClosed_empty par u B
  | cons a rest ih =>
    have ha : a ∈ B := hm a (List.mem_cons_self ..)
    have hrest := ih fun x hx => hm x (List.mem_cons_of_mem a hx)
    have heq : ancBiUnion par u B (a :: rest) =
        ancBiUnion par u B rest ∪ (ancestorChain par u B.card a).toFinset := by
      unfold ancBiUnion
      rw [List.toFinset_cons, Finset.biUnion_insert, Finset.union_comm]
    rw [heq]
    exact ancClosed_union_chain ht hrest ha

/-- Ownership of a vertex set `S` stored in the first `S.card` cells of a zero-padded buffer of
capacity `cap` at `out`. -/
def vsetPad (out cap : ℕ) (S : Finset ℕ) : Assn :=
  ⨆ acc : List ℕ, ⌜IsVertList S acc⌝ * Assn.list out (acc ++ List.replicate (cap - acc.length) 0)

instance instAffine_vsetPad (out cap : ℕ) (S : Finset ℕ) : Affine (vsetPad out cap S) := by
  unfold vsetPad; infer_instance

theorem list_le_vsetPad {out cap : ℕ} {S : Finset ℕ} {acc : List ℕ} (h : IsVertList S acc) :
    Assn.list out (acc ++ List.replicate (cap - acc.length) 0) ≤ vsetPad out cap S :=
  Assn.le_iSup_of acc (Assn.le_pure_mul h le_rfl)

theorem list_replicate_le_vsetPad_empty (out cap : ℕ) :
    Assn.list out (List.replicate cap 0) ≤ vsetPad out cap ∅ := by
  have h : IsVertList ∅ ([] : List ℕ) := ⟨List.nodup_nil, by simp⟩
  simpa using list_le_vsetPad (out := out) (cap := cap) h

theorem vsetPad_le_vset_append (out cap : ℕ) (S : Finset ℕ) :
    vsetPad out cap S ≤ vset out S * Assn.list (out + S.card) (List.replicate (cap - S.card) 0) := by
  unfold vsetPad
  refine Assn.iSup_le_iff'.2 fun acc => Assn.pure_mul_le.2 fun h => ?_
  rw [Assn.list_append, h.length_eq]
  exact Assn.mul_le_mul_of_le (list_le_vset h) le_rfl

/-- `vset`-level specification of `clearVerts`: resets `mark[v] := 0` for all `v ∈ A`. -/
def clearVSetSpec (w : ℕ) : Spec (Finset ℕ × List ℕ) where
  pre := fun (A, m) args => ⨆ (a : ℕ) (mark : ℕ),
    ⌜args = [a, A.card, mark] ∧ A ⊆ Finset.range m.length ∧
      (∀ v < m.length, v ∉ A → m.getD v 0 = 0) ∧ 1 < 2 ^ w⌝ *
      vset a A * Assn.list mark m
  post := fun (A, m) args r => ⨆ (a : ℕ) (mark : ℕ),
    ⌜args = [a, A.card, mark] ∧ r = 0⌝ *
      vset a A * Assn.list mark (List.replicate m.length 0)

theorem clearVSet_meets {w : ℕ} {p : Program} {f Kc : ℕ}
    (hclear : Meets w p f ((clearVertsSpec w).withCost fun x _ => Kc * (x.1.length + 1))) :
    Meets w p f ((clearVSetSpec w).withCost fun x _ => Kc * (x.1.card + 1)) := by
  let S₁ : Spec ((Finset ℕ × List ℕ) × List ℕ) := {
    pre := fun ((A, m), vs) args =>
      ⌜IsVertList A vs⌝ * ((clearVertsSpec w).withCost fun x _ => Kc * (x.1.length + 1)).pre (vs, m) args
    post := fun ((A, m), vs) args v =>
      ⌜IsVertList A vs⌝ * (clearVertsSpec w).post (vs, m) args v
  }
  have hm₁ : Meets w p f S₁ := by
    obtain ⟨body, hproc, ht⟩ := hclear
    refine ⟨body, hproc, fun ⟨⟨A, m⟩, vs⟩ args => ?_⟩
    refine (Tri.pure_pre fun hvl : IsVertList A vs =>
      (ht (vs, m) args).conseq (fun _ => Assn.le_mul_gc _) (fun o _ => ?_)).conseq
      (fun ρ => ?_) (fun _ _ => Assn.le_mul_gc _)
    · exact le_trans (Assn.le_pure_mul hvl le_rfl) (Assn.le_mul_gc _)
    · simp only [S₁]; rw [mul_left_comm]; exact Assn.le_mul_gc _
  refine meets_of_exists_witness ?_ ?_ hm₁
  · intro ⟨A, m⟩ args
    simp only [S₁, Spec.withCost, clearVSetSpec, clearVertsSpec, vset]
    sep_entail
    all_goals first
      | (rw [h_4.length_eq]; exact h)
      | (exact fun v hv => h_4.lt_of_subset_range h_1 hv)
      | (exact fun v hv hnot => h_2 v hv (fun hA => hnot (h_4.mem_iff.2 hA)))
      | (rw [h_4.length_eq]; omega)
  · intro ⟨A, m⟩ vs args v
    simp only [S₁, Spec.withCost, clearVSetSpec, clearVertsSpec, vset]
    sep_entail
    rw [h.length_eq] at h_1; exact h_1

/-! ## `walkOne`: walking up `par` from one vertex `v0` -/

/-- Starting from `v0`, walk up `par` while `mark[v] == 0`, marking each newly visited vertex
and appending it to `out` at cursor `cnt`, returning the updated cursor. -/
wram_def walkOne (par, mark, out, u, v0, cnt) {
  v := v0
  c := cnt
  while mem[mark + v] == 0 {
    mem[mark + v] := 1
    mem[out + c] := v
    c := c + 1
    if v == u {
      skip
    } else {
      v := mem[par + v]
    }
  }
  return c
}

def walkOneSpec (w : ℕ) : Spec (ℕ × (ℕ → ℕ) × List ℕ × ℕ × Finset ℕ × List ℕ × ℕ) where
  pre := fun (n, par, parArr, u, B, out0, v0) args =>
    ⨆ (parPtr : ℕ) (mark : ℕ) (out : ℕ),
      ⌜args = [parPtr, mark, out, u, v0, out0.length] ∧
        parArr.length = n ∧ (∀ v ∈ B, parArr.getD v 0 = par v) ∧
        B ⊆ Finset.range n ∧ IsParentTree par u B ∧
        out0.Nodup ∧ AncClosed par u B out0.toFinset ∧ v0 ∈ B ∧
        B.card < 2 ^ w ∧ 1 < 2 ^ w⌝ *
        Assn.list parPtr parArr *
        Assn.list mark (markArr n out0.toFinset 1) *
        Assn.list out (out0 ++ List.replicate (B.card - out0.length) 0)
  post := fun (n, par, parArr, u, B, out0, v0) args r =>
    ⨆ (out1 : List ℕ) (parPtr : ℕ) (mark : ℕ) (out : ℕ),
      let S1 := out0.toFinset ∪ (ancestorChain par u B.card v0).toFinset
      ⌜args = [parPtr, mark, out, u, v0, out0.length] ∧
        out1.Nodup ∧ out1.toFinset = S1 ∧ r = out1.length⌝ *
        Assn.list parPtr parArr *
        Assn.list mark (markArr n S1 1) *
        Assn.list out (out1 ++ List.replicate (B.card - out1.length) 0)

attribute [local irreducible] markArr ancestorChain in
theorem walkOne_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some walkOne) :
    Meets w p f ((walkOneSpec w).withCost fun x _ =>
      let (_, par, _, u, B, out0, v0) := x
      45 * ((out0.toFinset ∪ (ancestorChain par u B.card v0).toFinset).card - out0.toFinset.card) + 30) := by
  sep_enter ⟨n, par, parArr, u, B, out0, v0⟩ with hplen hpar hBn ht hnd0 hcl0 hv0 hBw hw1
  set S0 := out0.toFinset
  set St := S0 ∪ (ancestorChain par u B.card v0).toFinset
  have hSt_sub : St ⊆ B := Finset.union_subset hcl0.1 (ht.ancestorChain_subset hv0)
  have hSt_le : St.card ≤ B.card := Finset.card_le_card hSt_sub
  have hlen0 : out0.length = S0.card := (List.toFinset_card_of_nodup hnd0).symm
  sep_step
  sep_step
  sep_while (fun q : ℕ × List ℕ =>
    let v := q.1
    let acc := q.2
    let S := acc.toFinset
    (⟨[parPtr, mark, out, u, v0, out0.length, v, acc.length],
      v < n ∧ v ∈ B ∧ acc.Nodup ∧ S0 ⊆ S ∧ S ⊆ St ∧
      S ∪ (ancestorChain par u B.card v).toFinset = St ∧
      (∀ x ∈ S \ S0, (v = u ∧ x = u) ∨
        (ancestorChain par u B.card v).length < (ancestorChain par u B.card x).length),
      45 * (St.card - acc.length) + 12,
      [Assn.list parPtr parArr,
       Assn.list mark (markArr n S 1),
       Assn.list out (acc ++ List.replicate (B.card - acc.length) 0)]⟩ : SInv))
    (fun q => St.card - q.2.length) from (v0, out0) with ⟨v, acc⟩
  · -- Loop body: `mark[v] == 0`, so `v ∉ acc.toFinset`.
    set S := acc.toFinset
    have hv_lt : v < n := hinv
    have hnotS : v ∉ S := by
      intro hmem
      have hm := markArr_getElem (n := n) (S := S) (val := 1) (i := v) (by simp [hv_lt])
      simp only [hmem, ↓reduceIte] at hm
      rw [hm] at hcond; exact absurd hcond (by decide)
    have hnot_acc : v ∉ acc := fun h => hnotS (List.mem_toFinset.2 h)
    have hacc_len : acc.length = S.card := (List.toFinset_card_of_nodup hinv_2).symm
    have hv_St : v ∈ St := by
      rw [← hinv_5]
      exact Finset.mem_union_right _ (List.mem_toFinset.2 (mem_ancestorChain_self ..))
    have hcard_lt : S.card < St.card := by
      have hss : S ⊂ St := Finset.ssubset_iff_subset_ne.2 ⟨hinv_4, fun heq => hnotS (heq.symm ▸ hv_St)⟩
      exact Finset.card_lt_card hss
    have hacc_lt_B : acc.length < B.card := by omega
    have hnd' : (acc ++ [v]).Nodup := by
      rw [List.nodup_append]; exact ⟨hinv_2, List.nodup_singleton v, fun x hx y hy heq => by
        simp only [List.mem_singleton] at hy; subst hy; subst heq; exact hnot_acc hx⟩
    have htoFin' : (acc ++ [v]).toFinset = insert v S := by
      ext x; simp [S]
    have hlen' : (acc ++ [v]).length = acc.length + 1 := by simp
    have hmark_upd : (markArr n S 1).set v 1 = markArr n (insert v S) 1 :=
      markArr_set_insert n S 1 v
    have hout_upd : (acc ++ List.replicate (B.card - acc.length) 0).set acc.length v =
        (acc ++ [v]) ++ List.replicate (B.card - (acc ++ [v]).length) 0 := by
      rw [hlen']; exact set_append_replicate hacc_lt_B
    have hout_len : (acc ++ List.replicate (B.card - acc.length) 0).length = B.card := by
      simp; omega
    sep_step
    sep_step
    sep_step
    sep_step
    · -- `v == u`
      subst hcond_1
      sep_step
      sep_exists (v, acc ++ [v])
      · rw [htoFin']; exact Finset.Subset.trans hinv_3 (Finset.subset_insert _ _)
      · rw [htoFin']; exact Finset.insert_subset_iff.2 ⟨hv_St, hinv_4⟩
      · intro x hx
        rw [htoFin', Finset.mem_sdiff, Finset.mem_insert] at hx
        rcases hx.1 with rfl | hxS
        · exact Or.inl ⟨rfl, rfl⟩
        · have hx' : x ∈ S \ S0 := Finset.mem_sdiff.2 ⟨hxS, hx.2⟩
          rcases hinv_6 x hx' with ⟨-, rfl⟩ | hlt
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr hlt
    · -- `v ≠ u`
      have hpar_eq : parArr[v]'(by omega) = par v := by
        rw [← List.getD_eq_getElem _ 0 (by omega)]; exact hpar v hinv_1
      have hpar_B : par v ∈ B := ht.parent_mem hinv_1 hcond_1
      have hpar_lt : par v < n := Finset.mem_range.1 (hBn hpar_B)
      sep_step
      sep_exists (par v, acc ++ [v])
      · rw [htoFin']; exact Finset.Subset.trans hinv_3 (Finset.subset_insert _ _)
      · rw [htoFin']; exact Finset.insert_subset_iff.2 ⟨hv_St, hinv_4⟩
      · rw [htoFin', Finset.insert_union, ← hinv_5]
        have hch := ht.ancestorChain_cons hinv_1 hcond_1
        ext x; simp [hch]
      · intro x hx
        rw [htoFin', Finset.mem_sdiff, Finset.mem_insert] at hx
        have hlt_pv := ht.chainLen_parent_lt hinv_1 hcond_1
        rcases hx.1 with rfl | hxS
        · exact Or.inr hlt_pv
        · have hx' : x ∈ S \ S0 := Finset.mem_sdiff.2 ⟨hxS, hx.2⟩
          rcases hinv_6 x hx' with ⟨hvu, _⟩ | hlt
          · exact absurd hvu hcond_1
          · exact Or.inr (lt_trans hlt_pv hlt)
  · -- Loop exit: `mark[v] ≠ 0`, so `v ∈ acc.toFinset`.
    set S := acc.toFinset
    have hv_lt : v < n := hinv
    have hvS : v ∈ S := by
      by_contra hnot
      have hm := markArr_getElem (n := n) (S := S) (val := 1) (i := v) (by simp [hv_lt])
      simp only [hnot, ↓reduceIte] at hm
      exact hcond hm
    have hch_sub : (ancestorChain par u B.card v).toFinset ⊆ S := by
      by_cases hvS0 : v ∈ S0
      · exact Finset.Subset.trans (hcl0.2 v hvS0) hinv_3
      · have hv_diff : v ∈ S \ S0 := Finset.mem_sdiff.2 ⟨hvS, hvS0⟩
        rcases hinv_6 v hv_diff with ⟨hvu, _⟩ | hlt
        · rw [IsParentTree.ancestorChain_self_root hinv_1 hvu]
          intro x hx; simp only [List.mem_toFinset, List.mem_singleton] at hx
          subst hx; exact hvu ▸ hvS
        · exact absurd hlt (lt_irrefl _)
    have hS_eq : S = St := by
      rw [← hinv_5]
      exact (Finset.union_eq_left.2 hch_sub).symm
    have hacc_len : acc.length = St.card := by
      rw [← hS_eq, List.toFinset_card_of_nodup hinv_2]
    sep_step
    rw [hS_eq]
  · exact Finset.mem_range.1 (hBn hv0)
  · exact Finset.subset_union_left
  · intro x hx; rw [Finset.mem_sdiff] at hx; exact absurd hx.1 hx.2

/-- `vsetPad`-level specification of `walkOne`, hiding the concrete list `out0`/`out1`. -/
def walkOnePadSpec (w : ℕ) : Spec (ℕ × (ℕ → ℕ) × List ℕ × ℕ × Finset ℕ × Finset ℕ × ℕ) where
  pre := fun (n, par, parArr, u, B, S0, v0) args =>
    ⨆ (parPtr : ℕ) (mark : ℕ) (out : ℕ),
      ⌜args = [parPtr, mark, out, u, v0, S0.card] ∧
        parArr.length = n ∧ (∀ v ∈ B, parArr.getD v 0 = par v) ∧
        B ⊆ Finset.range n ∧ IsParentTree par u B ∧
        AncClosed par u B S0 ∧ v0 ∈ B ∧ B.card < 2 ^ w ∧ 1 < 2 ^ w⌝ *
        Assn.list parPtr parArr *
        Assn.list mark (markArr n S0 1) *
        vsetPad out B.card S0
  post := fun (n, par, parArr, u, B, S0, v0) args r =>
    ⨆ (parPtr : ℕ) (mark : ℕ) (out : ℕ),
      let S1 := S0 ∪ (ancestorChain par u B.card v0).toFinset
      ⌜args = [parPtr, mark, out, u, v0, S0.card] ∧ r = S1.card⌝ *
        Assn.list parPtr parArr *
        Assn.list mark (markArr n S1 1) *
        vsetPad out B.card S1

theorem walkOnePad_meets {w : ℕ} {p : Program} {f : ℕ}
    (hwalk : Meets w p f ((walkOneSpec w).withCost fun x _ =>
      let (_, par, _, u, B, out0, v0) := x
      45 * ((out0.toFinset ∪ (ancestorChain par u B.card v0).toFinset).card - out0.toFinset.card) + 30)) :
    Meets w p f ((walkOnePadSpec w).withCost fun x _ =>
      let (_, par, _, u, B, S0, v0) := x
      45 * ((S0 ∪ (ancestorChain par u B.card v0).toFinset).card - S0.card) + 30) := by
  let S₁ : Spec ((ℕ × (ℕ → ℕ) × List ℕ × ℕ × Finset ℕ × Finset ℕ × ℕ) × List ℕ) := {
    pre := fun ((n, par, parArr, u, B, S0, v0), out0) args =>
      ⌜IsVertList S0 out0⌝ *
        ((walkOneSpec w).withCost fun x _ =>
          let (_, par, _, u, B, out0, v0) := x
          45 * ((out0.toFinset ∪ (ancestorChain par u B.card v0).toFinset).card -
            out0.toFinset.card) + 30).pre (n, par, parArr, u, B, out0, v0) args
    post := fun ((n, par, parArr, u, B, S0, v0), out0) args r =>
      ⌜IsVertList S0 out0⌝ * (walkOneSpec w).post (n, par, parArr, u, B, out0, v0) args r
  }
  have hm₁ : Meets w p f S₁ := by
    obtain ⟨body, hproc, ht⟩ := hwalk
    refine ⟨body, hproc, fun ⟨⟨n, par, parArr, u, B, S0, v0⟩, out0⟩ args => ?_⟩
    refine (Tri.pure_pre fun hvl : IsVertList S0 out0 =>
      (ht (n, par, parArr, u, B, out0, v0) args).conseq (fun _ => Assn.le_mul_gc _)
        (fun o _ => le_trans (Assn.le_pure_mul hvl le_rfl) (Assn.le_mul_gc _))).conseq
      (fun ρ => ?_) (fun _ _ => Assn.le_mul_gc _)
    simp only [S₁]; rw [mul_left_comm]; exact Assn.le_mul_gc _
  refine meets_of_exists_witness ?_ ?_ hm₁
  · intro ⟨n, par, parArr, u, B, S0, v0⟩ args
    simp only [S₁, Spec.withCost, walkOnePadSpec, walkOneSpec, vsetPad]
    sep_entail
    all_goals first
      | exact congrArg (fun S => markArr n S 1) h_9.2.symm
      | (rw [h_9.length_eq]; exact h)
      | exact h_9.1
      | (rw [h_9.2]; exact h_5)
      | (rw [h_9.2]; omega)
  · intro ⟨n, par, parArr, u, B, S0, v0⟩ out0 args r
    simp only [S₁, Spec.withCost, walkOnePadSpec, walkOneSpec, vsetPad]
    sep_entail
    all_goals first
      | exact congrArg (fun S => markArr n (S ∪ (ancestorChain par u B.card v0).toFinset) 1) h.2
      | (rw [h.length_eq] at h_1; exact h_1)
      | exact ⟨h_2, by rw [h_3, h.2]⟩
      | (have hvl1 : IsVertList (S0 ∪ (ancestorChain par u B.card v0).toFinset) out1 :=
          ⟨h_2, by rw [h_3, h.2]⟩; rw [h_4, hvl1.length_eq])

/-! ## `walkAncestors`: collecting `M.biUnion ancestorChain` in `O(|B| + 1)` -/

/-- Walk up `par` from every vertex in `mAddr[0 .. mLen - 1]`, write the collected ancestor set
into `out`, reset `mark` to all zeros, and return the size of the collected set. -/
wram_def walkAncestors (walkOneP clearP : ℕ) (mAddr, mLen, parPtr, u, mark, out) {
  cnt := 0
  for i in 0 .. mLen {
    m := mem[mAddr + i]
    cnt := walkOneP(parPtr, mark, out, u, m, cnt)
  }
  x := clearP(out, cnt, mark)
  return cnt
}

def walkAncestorsListSpec (w : ℕ) :
    Spec ((ℕ × (ℕ → ℕ) × List ℕ × ℕ × Finset ℕ × Finset ℕ) × List ℕ) where
  pre := fun ((n, par, parArr, u, B, M), ms) args =>
    ⨆ (mAddr : ℕ) (parPtr : ℕ) (mark : ℕ) (out : ℕ),
      ⌜args = [mAddr, M.card, parPtr, u, mark, out] ∧
        IsVertList M ms ∧ M ⊆ B ∧ B ⊆ Finset.range n ∧
        parArr.length = n ∧ (∀ v ∈ B, parArr.getD v 0 = par v) ∧
        IsParentTree par u B ∧ B.card < 2 ^ w ∧ 1 < 2 ^ w⌝ *
        Assn.list mAddr ms *
        Assn.list parPtr parArr *
        Assn.list mark (List.replicate n 0) *
        Assn.list out (List.replicate B.card 0)
  post := fun ((n, par, parArr, u, B, M), _) args r =>
    ⨆ (mAddr : ℕ) (parPtr : ℕ) (mark : ℕ) (out : ℕ),
      let res := M.biUnion fun m => (ancestorChain par u B.card m).toFinset
      ⌜args = [mAddr, M.card, parPtr, u, mark, out] ∧ r = res.card⌝ *
        vset mAddr M *
        Assn.list parPtr parArr *
        Assn.list mark (List.replicate n 0) *
        vset out res *
        Assn.list (out + res.card) (List.replicate (B.card - res.card) 0)

def walkAncestorsSpec (w : ℕ) :
    Spec (ℕ × (ℕ → ℕ) × List ℕ × ℕ × Finset ℕ × Finset ℕ) where
  pre := fun (n, par, parArr, u, B, M) args =>
    ⨆ (mAddr : ℕ) (parPtr : ℕ) (mark : ℕ) (out : ℕ),
      ⌜args = [mAddr, M.card, parPtr, u, mark, out] ∧
        M ⊆ B ∧ B ⊆ Finset.range n ∧
        parArr.length = n ∧ (∀ v ∈ B, parArr.getD v 0 = par v) ∧
        IsParentTree par u B ∧ B.card < 2 ^ w ∧ 1 < 2 ^ w⌝ *
        vset mAddr M *
        Assn.list parPtr parArr *
        Assn.list mark (List.replicate n 0) *
        Assn.list out (List.replicate B.card 0)
  post := fun (n, par, parArr, u, B, M) args r =>
    ⨆ (mAddr : ℕ) (parPtr : ℕ) (mark : ℕ) (out : ℕ),
      let res := M.biUnion fun m => (ancestorChain par u B.card m).toFinset
      ⌜args = [mAddr, M.card, parPtr, u, mark, out] ∧ r = res.card⌝ *
        vset mAddr M *
        Assn.list parPtr parArr *
        Assn.list mark (List.replicate n 0) *
        vset out res *
        Assn.list (out + res.card) (List.replicate (B.card - res.card) 0)

theorem walkAncestorsList_meets {w : ℕ} {p : Program} {f walkOneP clearP Kc : ℕ}
    (hp : p.procs[f]? = some (walkAncestors walkOneP clearP))
    (hwalk : Meets w p walkOneP ((walkOneSpec w).withCost fun x _ =>
      let (_, par, _, u, B, out0, v0) := x
      45 * ((out0.toFinset ∪ (ancestorChain par u B.card v0).toFinset).card - out0.toFinset.card) + 30))
    (hclear : Meets w p clearP ((clearVertsSpec w).withCost fun x _ => Kc * (x.1.length + 1))) :
    Meets w p f ((walkAncestorsListSpec w).withCost fun x _ =>
      (Kc + 110) * x.1.2.2.2.2.1.card + Kc + 50) := by
  have hwalkPad := walkOnePad_meets hwalk
  have hclearV := clearVSet_meets hclear
  sep_enter ⟨⟨n, par, parArr, u, B, M⟩, ms⟩ with hvM hMB hBn hplen hpar ht hBw hw1
  set res := M.biUnion fun m => (ancestorChain par u B.card m).toFinset
  have hmlen : ms.length = M.card := hvM.length_eq
  have hM_le : M.card ≤ B.card := Finset.card_le_card hMB
  have hm_B : ∀ m ∈ ms, m ∈ B := fun m hm => hMB (hvM.mem_iff.1 hm)
  have hres_eq : ancBiUnion par u B ms = res := by unfold ancBiUnion; rw [hvM.2]
  have hres_sub : res ⊆ B := by
    rw [← hres_eq]; exact (ancBiUnion_ancClosed ht hm_B).1
  have hres_le : res.card ≤ B.card := Finset.card_le_card hres_sub
  sep_step
  sep_apply (congrArg (Assn.list mark) (markArr_empty n 1).symm)
  sep_apply list_replicate_le_vsetPad_empty out B.card
  sep_for (fun i (m : ℕ) =>
    let Si := ancBiUnion par u B (ms.take i)
    ⟨[mAddr, M.card, parPtr, u, mark, out, Si.card, i, m, 0],
     i ≤ M.card,
     45 * (res.card - Si.card) + 50 * (M.card - i) + Kc * (B.card + 1) + 25,
     [Assn.list mAddr ms,
      Assn.list parPtr parArr,
      Assn.list mark (markArr n Si 1),
      vsetPad out B.card Si]⟩) with m
  · have hi_ms : i < ms.length := by omega
    have hmi_B : ms[i]'hi_ms ∈ B := hm_B _ (List.getElem_mem hi_ms)
    have hcl_i : AncClosed par u B (ancBiUnion par u B (ms.take i)) :=
      ancBiUnion_ancClosed ht fun x hx => hm_B x (List.mem_of_mem_take hx)
    have hsucc : ancBiUnion par u B (ms.take (i + 1)) =
        ancBiUnion par u B (ms.take i) ∪ (ancestorChain par u B.card (ms[i]'hi_ms)).toFinset :=
      ancBiUnion_take_succ par u B ms hi_ms
    have hsub_i1 : ancBiUnion par u B (ms.take (i + 1)) ⊆ res := by
      rw [← hres_eq]
      refine Finset.biUnion_subset_biUnion_of_subset_left _ ?_
      intro x hx; rw [List.mem_toFinset] at hx ⊢
      exact List.mem_of_mem_take hx
    have hcard_i_le : (ancBiUnion par u B (ms.take i)).card ≤
        (ancBiUnion par u B (ms.take (i + 1))).card := by
      rw [hsucc]; exact Finset.card_le_card Finset.subset_union_left
    have hcard_i1_le : (ancBiUnion par u B (ms.take (i + 1))).card ≤ res.card :=
      Finset.card_le_card hsub_i1
    sep_step
    sep_step from (n, par, parArr, u, B, ancBiUnion par u B (ms.take i), ms[i]'hi_ms)
    rw [← hsucc]
    omega
  · -- Loop exit: unpack `vsetPad` into `vset * replicate`, clear `mark` via `clearVSet`.
    have htake : ms.take M.card = ms := by rw [← hmlen, List.take_length]
    have hfin_eq : ancBiUnion par u B (ms.take M.card) = res := by rw [htake, hres_eq]
    rw [hfin_eq]
    sep_apply vsetPad_le_vset_append out B.card res
    have hres_n : res ⊆ Finset.range (markArr n res 1).length := by
      simp only [length_markArr]; exact Finset.Subset.trans hres_sub hBn
    have hzero : ∀ v < (markArr n res 1).length, v ∉ res → (markArr n res 1).getD v 0 = 0 := by
      intro v hv hnot
      rw [List.getD_eq_getElem _ _ hv, markArr_getElem]
      simp [hnot]
    sep_step from (res, markArr n res 1)
    sep_apply list_le_vset (a := mAddr) hvM
    sep_run
    push_cast; wr_nlinarith

theorem walkAncestors_meets {w : ℕ} {p : Program} {f walkOneP clearP Kc : ℕ}
    (hp : p.procs[f]? = some (walkAncestors walkOneP clearP))
    (hwalk : Meets w p walkOneP ((walkOneSpec w).withCost fun x _ =>
      let (_, par, _, u, B, out0, v0) := x
      45 * ((out0.toFinset ∪ (ancestorChain par u B.card v0).toFinset).card - out0.toFinset.card) + 30))
    (hclear : Meets w p clearP ((clearVertsSpec w).withCost fun x _ => Kc * (x.1.length + 1))) :
    Meets w p f ((walkAncestorsSpec w).withCost fun x _ =>
      (Kc + 110) * x.2.2.2.2.1.card + Kc + 50) := by
  refine meets_of_exists_witness ?_ (fun _ _ _ _ => Assn.le_mul_gc _)
    (walkAncestorsList_meets hp hwalk hclear)
  intro ⟨n, par, parArr, u, B, M⟩ args
  simp only [Spec.withCost, walkAncestorsSpec, walkAncestorsListSpec, vset]
  sep_entail

theorem walkAncestors_meetsO {w : ℕ} {p : Program} {f walkOneP clearP : ℕ}
    (hp : p.procs[f]? = some (walkAncestors walkOneP clearP))
    (hwalk : Meets w p walkOneP ((walkOneSpec w).withCost fun x _ =>
      let (_, par, _, u, B, out0, v0) := x
      45 * ((out0.toFinset ∪ (ancestorChain par u B.card v0).toFinset).card - out0.toFinset.card) + 30))
    (hclear : MeetsO w p clearP (clearVertsSpec w) fun x _ => x.1.length + 1) :
    MeetsO w p f (walkAncestorsSpec w) fun x _ => x.2.2.2.2.1.card + 1 := by
  obtain ⟨Kc, hKc⟩ := hclear
  exact MeetsO.of_meets (walkAncestors_meets hp hwalk hKc) (by wram_dominated)

/-! ## Module -/

/-- Module containing `walkOne` and `walkAncestors`. Calls `"clearVerts"` from `setOpsMod`. -/
def walkAncestorsMod : Module String := ⟨[
  ("walkOne", fun _ => walkOne),
  ("walkAncestors", fun idx => walkAncestors (idx "walkOne") (idx "clearVerts"))
]⟩

theorem walkAncestorsMod_meetsO {w : ℕ} {p : Program} {idx : String → ℕ}
    (hp : walkAncestorsMod.Placed p idx)
    (hclear : MeetsO w p (idx "clearVerts") (clearVertsSpec w) fun x _ => x.1.length + 1) :
    MeetsO w p (idx "walkAncestors") (walkAncestorsSpec w) fun x _ => x.2.2.2.2.1.card + 1 := by
  have hw := walkOne_meets (w := w)
    (hp.get (n := "walkOne") (b := fun _ => walkOne) (by simp [walkAncestorsMod]))
  exact walkAncestors_meetsO
    (hp.get (n := "walkAncestors")
      (b := fun idx => walkAncestors (idx "walkOne") (idx "clearVerts"))
      (by simp [walkAncestorsMod])) hw hclear

end NegSSSP.PathCover
