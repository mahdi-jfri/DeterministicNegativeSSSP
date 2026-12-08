module

public import WordRAM.Sep.Tactic
public import WordRAM.Sep.CostSpec
public import WordRAM.Syntax
public import WordRAM.Module
public import NegSSSP.PathCover.Prog.WalkAncestors
public import NegSSSP.PathCover.Prog.CompactInduce

/-!
# Computing `tildeOutVerts`, `tildeInVerts`, `midVertices`, and `midGraph` (`H^mid`, Section 4.2)

This file implements Case 2's middle-graph construction on the word RAM:

* `midVertsFromM`: given `M = Bout ∩ Bin` and the parent arrays `parOut` and `parIn` left by
  Dijkstra on `Bout` and `Bin`, computes `tildeOutVerts parOut u Bout Bin`,
  `tildeInVerts parIn u Bout Bin`, and `midVertices parOut parIn u Bout Bin`, in
  `O(|Bout| + |Bin| + 1)`.
* `midVertsProg`: from `Bout`, `Bin`, `parOut`, `parIn`, computes `M`, `tildeOutVerts`,
  `tildeInVerts`, and `midVertices`, in `O(|Bout| + |Bin| + 1)`.
* `midGraphProg`: computes `M` and `midVertices` and calls `compactInduceAt` to build
  `repProj h (midGraph G parOut parIn u Bout Bin)` at header address `h`, returning `h + used`
  with `used ≤ midGraphSpace G parOut parIn u Bout Bin`, in
  `O(|Bout| + |Bin| + outDegSum G Vmid + |Vmid| * Nat.clog 2 |Vmid| + 1)` (the `|Vmid| log |Vmid|`
  term comes from sorting `Vmid` to match `midGraph`'s `compactInduce` vertex numbering).

All procedures are collected in `midGraphMod : Module String` with `midGraphMod_meetsO`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std NegSSSP.Graph NegSSSP.Wram

namespace NegSSSP.PathCover

/-! ## Pure subset and cardinality lemmas for `midVertices` -/

theorem tildeOutVerts_subset_of_parentTree {parOut : ℕ → ℕ} {u : ℕ} {Bout Bin : Finset ℕ}
    (ht : IsParentTree parOut u Bout) :
    tildeOutVerts parOut u Bout Bin ⊆ Bout := by
  intro v hv
  obtain ⟨m, hm, hv_ch⟩ := Finset.mem_biUnion.1 hv
  exact ht.ancestorChain_subset (Finset.mem_inter.1 hm).1 hv_ch

theorem tildeInVerts_subset_of_parentTree {parIn : ℕ → ℕ} {u : ℕ} {Bout Bin : Finset ℕ}
    (ht : IsParentTree parIn u Bin) :
    tildeInVerts parIn u Bout Bin ⊆ Bin := by
  intro v hv
  obtain ⟨m, hm, hv_ch⟩ := Finset.mem_biUnion.1 hv
  exact ht.ancestorChain_subset (Finset.mem_inter.1 hm).2 hv_ch

theorem midVertices_subset_union {parOut parIn : ℕ → ℕ} {u : ℕ} {Bout Bin : Finset ℕ}
    (htOut : IsParentTree parOut u Bout) (htIn : IsParentTree parIn u Bin) :
    midVertices parOut parIn u Bout Bin ⊆ Bout ∪ Bin :=
  Finset.union_subset
    (Finset.Subset.trans (tildeOutVerts_subset_of_parentTree htOut) Finset.subset_union_left)
    (Finset.Subset.trans (tildeInVerts_subset_of_parentTree htIn) Finset.subset_union_right)

theorem midVertices_card_le {parOut parIn : ℕ → ℕ} {u : ℕ} {Bout Bin : Finset ℕ}
    (htOut : IsParentTree parOut u Bout) (htIn : IsParentTree parIn u Bin) :
    (midVertices parOut parIn u Bout Bin).card ≤ Bout.card + Bin.card :=
  le_trans (Finset.card_le_card (midVertices_subset_union htOut htIn)) (Finset.card_union_le _ _)

/-! ## `midVertsFromM` and `midVertsProg` -/

/-- From `M = Bout ∩ Bin` at `mOut`, compute `tildeOutVerts` at `tOut`, `tildeInVerts` at `tIn`,
and `midVertices` at `midOut`, returning `(midVertices parOut parIn u Bout Bin).card`. -/
wram_def midVertsFromM (walkP unionP : ℕ)
    (mOut, mLen, parOut, parIn, u, mark, tOut, tIn, midOut) {
  lenOut := walkP(mOut, mLen, parOut, u, mark, tOut)
  lenIn := walkP(mOut, mLen, parIn, u, mark, tIn)
  midLen := unionP(tOut, lenOut, tIn, lenIn, mark, midOut)
  return midLen
}

def midVertsFromMSpec (w : ℕ) :
    Spec (ℕ × (ℕ → ℕ) × (ℕ → ℕ) × List ℕ × List ℕ × ℕ × Finset ℕ × Finset ℕ) where
  pre := fun (n, parOut, parIn, parOutArr, parInArr, u, Bout, Bin) args =>
    ⨆ (mOut : ℕ) (parOutPtr : ℕ) (parInPtr : ℕ) (mark : ℕ) (tOut : ℕ) (tIn : ℕ) (midOut : ℕ),
      ⌜args = [mOut, (Bout ∩ Bin).card, parOutPtr, parInPtr, u, mark, tOut, tIn, midOut] ∧
        Bout ⊆ Finset.range n ∧ Bin ⊆ Finset.range n ∧
        parOutArr.length = n ∧ (∀ v ∈ Bout, parOutArr.getD v 0 = parOut v) ∧
        parInArr.length = n ∧ (∀ v ∈ Bin, parInArr.getD v 0 = parIn v) ∧
        IsParentTree parOut u Bout ∧ IsParentTree parIn u Bin ∧
        midOut + Bout.card + Bin.card < 2 ^ w ∧ 1 < 2 ^ w⌝ *
        vset mOut (Bout ∩ Bin) *
        Assn.list parOutPtr parOutArr * Assn.list parInPtr parInArr *
        Assn.list mark (List.replicate n 0) *
        Assn.list tOut (List.replicate Bout.card 0) *
        Assn.list tIn (List.replicate Bin.card 0) *
        Assn.list midOut (List.replicate (Bout.card + Bin.card) 0)
  post := fun (n, parOut, parIn, parOutArr, parInArr, u, Bout, Bin) args r =>
    ⨆ (mOut : ℕ) (parOutPtr : ℕ) (parInPtr : ℕ) (mark : ℕ) (tOut : ℕ) (tIn : ℕ) (midOut : ℕ),
      let tO := tildeOutVerts parOut u Bout Bin
      let tI := tildeInVerts parIn u Bout Bin
      let vm := midVertices parOut parIn u Bout Bin
      ⌜args = [mOut, (Bout ∩ Bin).card, parOutPtr, parInPtr, u, mark, tOut, tIn, midOut] ∧
        r = vm.card⌝ *
        vset mOut (Bout ∩ Bin) *
        Assn.list parOutPtr parOutArr * Assn.list parInPtr parInArr *
        Assn.list mark (List.replicate n 0) *
        vset tOut tO * vset tIn tI * vset midOut vm

theorem midVertsFromM_meets {w : ℕ} {p : Program} {f walkP unionP Kw Ku : ℕ}
    (hp : p.procs[f]? = some (midVertsFromM walkP unionP))
    (hwalk : Meets w p walkP ((walkAncestorsSpec w).withCost fun x _ => Kw * (x.2.2.2.2.1.card + 1)))
    (hunion : Meets w p unionP ((setUnionSpec w).withCost fun x _ =>
      Ku * (x.2.1.card + x.2.2.card + 1))) :
    Meets w p f ((midVertsFromMSpec w).withCost fun x _ =>
      (Kw + Ku) * (x.2.2.2.2.2.2.1.card + x.2.2.2.2.2.2.2.card + 1) + Kw + 45) := by
  sep_enter ⟨n, parOut, parIn, parOutArr, parInArr, u, Bout, Bin⟩
    with hBoutn hBinn hpOlen hpO hpIlen hpI htO htI hfit hw1
  have hBO_lt : Bout.card < 2 ^ w := by omega
  have hBI_lt : Bin.card < 2 ^ w := by omega
  have hM_subO : Bout ∩ Bin ⊆ Bout := Finset.inter_subset_left
  have hM_subI : Bout ∩ Bin ⊆ Bin := Finset.inter_subset_right
  sep_step from (n, parOut, parOutArr, u, Bout, Bout ∩ Bin)
  sep_step from (n, parIn, parInArr, u, Bin, Bout ∩ Bin)
  change lenOut = (tildeOutVerts parOut u Bout Bin).card at hlenOut
  change lenIn = (tildeInVerts parIn u Bout Bin).card at hlenIn
  have htO_sub : tildeOutVerts parOut u Bout Bin ⊆ Bout := tildeOutVerts_subset_of_parentTree htO
  have htI_sub : tildeInVerts parIn u Bout Bin ⊆ Bin := tildeInVerts_subset_of_parentTree htI
  have htO_le : (tildeOutVerts parOut u Bout Bin).card ≤ Bout.card := Finset.card_le_card htO_sub
  have htI_le : (tildeInVerts parIn u Bout Bin).card ≤ Bin.card := Finset.card_le_card htI_sub
  have htO_n : tildeOutVerts parOut u Bout Bin ⊆ Finset.range n := Finset.Subset.trans htO_sub hBoutn
  have htI_n : tildeInVerts parIn u Bout Bin ⊆ Finset.range n := Finset.Subset.trans htI_sub hBinn
  have hsplit_mid : Bout.card + Bin.card =
      ((tildeOutVerts parOut u Bout Bin).card + (tildeInVerts parIn u Bout Bin).card) +
      (Bout.card + Bin.card -
        ((tildeOutVerts parOut u Bout Bin).card + (tildeInVerts parIn u Bout Bin).card)) := by omega
  sep_apply (congrArg (fun k => Assn.list midOut (List.replicate k 0)) hsplit_mid)
  sep_apply list_replicate_split midOut
    ((tildeOutVerts parOut u Bout Bin).card + (tildeInVerts parIn u Bout Bin).card)
    (Bout.card + Bin.card -
      ((tildeOutVerts parOut u Bout Bin).card + (tildeInVerts parIn u Bout Bin).card))
  have hfit_u : midOut + (tildeOutVerts parOut u Bout Bin).card +
      (tildeInVerts parIn u Bout Bin).card < 2 ^ w := by omega
  sep_step from (n, tildeOutVerts parOut u Bout Bin, tildeInVerts parIn u Bout Bin)
  change midLen = (midVertices parOut parIn u Bout Bin).card at hmidLen
  sep_run
  push_cast; wr_nlinarith

theorem midVertsFromM_meetsO {w : ℕ} {p : Program} {f walkP unionP : ℕ}
    (hp : p.procs[f]? = some (midVertsFromM walkP unionP))
    (hwalk : MeetsO w p walkP (walkAncestorsSpec w) fun x _ => x.2.2.2.2.1.card + 1)
    (hunion : MeetsO w p unionP (setUnionSpec w) fun x _ => x.2.1.card + x.2.2.card + 1) :
    MeetsO w p f (midVertsFromMSpec w) fun x _ =>
      x.2.2.2.2.2.2.1.card + x.2.2.2.2.2.2.2.card + 1 := by
  obtain ⟨Kw, hKw⟩ := hwalk
  obtain ⟨Ku, hKu⟩ := hunion
  exact MeetsO.of_meets (midVertsFromM_meets hp hKw hKu) (by wram_dominated)

/-- Compute `M = Bout ∩ Bin`, `tildeOutVerts`, `tildeInVerts`, and `midVertices` from `Bout`,
`Bin`, and the parent arrays `parOut`, `parIn`, in `O(|Bout| + |Bin| + 1)`. -/
wram_def midVertsProg (interP fromMP : ℕ)
    (bOutAddr, bOutLen, bInAddr, bInLen, parOutPtr, parInPtr, u, mark, mOut, tOut, tIn, midOut) {
  mLen := interP(bOutAddr, bOutLen, bInAddr, bInLen, mark, mOut)
  midLen := fromMP(mOut, mLen, parOutPtr, parInPtr, u, mark, tOut, tIn, midOut)
  return midLen
}

def midVertsSpec (w : ℕ) :
    Spec (ℕ × (ℕ → ℕ) × (ℕ → ℕ) × List ℕ × List ℕ × ℕ × Finset ℕ × Finset ℕ) where
  pre := fun (n, parOut, parIn, parOutArr, parInArr, u, Bout, Bin) args =>
    ⨆ (bOutAddr : ℕ) (bInAddr : ℕ) (parOutPtr : ℕ) (parInPtr : ℕ) (mark : ℕ)
      (mOut : ℕ) (tOut : ℕ) (tIn : ℕ) (midOut : ℕ),
      ⌜args = [bOutAddr, Bout.card, bInAddr, Bin.card, parOutPtr, parInPtr, u, mark,
          mOut, tOut, tIn, midOut] ∧
        Bout ⊆ Finset.range n ∧ Bin ⊆ Finset.range n ∧
        parOutArr.length = n ∧ (∀ v ∈ Bout, parOutArr.getD v 0 = parOut v) ∧
        parInArr.length = n ∧ (∀ v ∈ Bin, parInArr.getD v 0 = parIn v) ∧
        IsParentTree parOut u Bout ∧ IsParentTree parIn u Bin ∧
        midOut + Bout.card + Bin.card < 2 ^ w ∧ 1 < 2 ^ w⌝ *
        vset bOutAddr Bout * vset bInAddr Bin *
        Assn.list parOutPtr parOutArr * Assn.list parInPtr parInArr *
        Assn.list mark (List.replicate n 0) *
        Assn.list mOut (List.replicate Bout.card 0) *
        Assn.list tOut (List.replicate Bout.card 0) *
        Assn.list tIn (List.replicate Bin.card 0) *
        Assn.list midOut (List.replicate (Bout.card + Bin.card) 0)
  post := fun (n, parOut, parIn, parOutArr, parInArr, u, Bout, Bin) args r =>
    ⨆ (bOutAddr : ℕ) (bInAddr : ℕ) (parOutPtr : ℕ) (parInPtr : ℕ) (mark : ℕ)
      (mOut : ℕ) (tOut : ℕ) (tIn : ℕ) (midOut : ℕ),
      ⌜args = [bOutAddr, Bout.card, bInAddr, Bin.card, parOutPtr, parInPtr, u, mark,
          mOut, tOut, tIn, midOut] ∧
        r = (midVertices parOut parIn u Bout Bin).card⌝ *
        vset bOutAddr Bout * vset bInAddr Bin *
        Assn.list parOutPtr parOutArr * Assn.list parInPtr parInArr *
        Assn.list mark (List.replicate n 0) *
        vset mOut (Bout ∩ Bin) *
        vset tOut (tildeOutVerts parOut u Bout Bin) *
        vset tIn (tildeInVerts parIn u Bout Bin) *
        vset midOut (midVertices parOut parIn u Bout Bin)

theorem midVertsProg_meets {w : ℕ} {p : Program} {f interP fromMP Ki Kf : ℕ}
    (hp : p.procs[f]? = some (midVertsProg interP fromMP))
    (hinter : Meets w p interP ((setInterSpec w).withCost fun x _ =>
      Ki * (x.2.1.card + x.2.2.card + 1)))
    (hfrom : Meets w p fromMP ((midVertsFromMSpec w).withCost fun x _ =>
      Kf * (x.2.2.2.2.2.2.1.card + x.2.2.2.2.2.2.2.card + 1))) :
    Meets w p f ((midVertsSpec w).withCost fun x _ =>
      (Ki + Kf) * (x.2.2.2.2.2.2.1.card + x.2.2.2.2.2.2.2.card + 1) + 40) := by
  sep_enter ⟨n, parOut, parIn, parOutArr, parInArr, u, Bout, Bin⟩
    with hBoutn hBinn hpOlen hpO hpIlen hpI htO htI hfit hw1
  sep_step from (n, Bout, Bin)
  sep_step from (n, parOut, parIn, parOutArr, parInArr, u, Bout, Bin)
  sep_run

theorem midVertsProg_meetsO {w : ℕ} {p : Program} {f interP fromMP : ℕ}
    (hp : p.procs[f]? = some (midVertsProg interP fromMP))
    (hinter : MeetsO w p interP (setInterSpec w) fun x _ => x.2.1.card + x.2.2.card + 1)
    (hfrom : MeetsO w p fromMP (midVertsFromMSpec w) fun x _ =>
      x.2.2.2.2.2.2.1.card + x.2.2.2.2.2.2.2.card + 1) :
    MeetsO w p f (midVertsSpec w) fun x _ =>
      x.2.2.2.2.2.2.1.card + x.2.2.2.2.2.2.2.card + 1 := by
  obtain ⟨Ki, hKi⟩ := hinter
  obtain ⟨Kf, hKf⟩ := hfrom
  exact MeetsO.of_meets (midVertsProg_meets hp hKi hKf) (by wram_dominated)

/-! ## `midGraphProg`: building `H^mid = midGraph G parOut parIn u Bout Bin` -/

/-- Tank cells sufficient for `midGraphProg`. -/
def midGraphSpace (G : Graph) (parOut parIn : ℕ → ℕ) (u : ℕ) (Bout Bin : Finset ℕ) : ℕ :=
  8 + 3 * Bout.card + 2 * Bin.card + compactInduceAtSpace G (midVertices parOut parIn u Bout Bin)

/-- Build `midGraph G parOut parIn u Bout Bin` with its 8-word header at `h`, returning `h + used`
with `used ≤ midGraphSpace G parOut parIn u Bout Bin`. -/
wram_def midGraphProg (interP fromMP ciAtP : ℕ)
    (o, b, wt, bOutAddr, bOutLen, bInAddr, bInLen, parOutPtr, parInPtr, u, mark, h) {
  mOut := h + 8
  tOut := mOut + bOutLen
  tIn := tOut + bOutLen
  midOut := tIn + bInLen
  hData := midOut + bOutLen + bInLen
  mLen := interP(bOutAddr, bOutLen, bInAddr, bInLen, mark, mOut)
  midLen := fromMP(mOut, mLen, parOutPtr, parInPtr, u, mark, tOut, tIn, midOut)
  hEnd := ciAtP(o, b, wt, midOut, midLen, mOut, mLen, mark, h, hData)
  return hEnd
}

/-- Specification of `midGraphProg`: builds `repProj h (midGraph G parOut parIn u Bout Bin)` in
`O(|Bout| + |Bin| + outDegSum G Vmid + |Vmid| * Nat.clog 2 |Vmid| + 1)`. -/
def midGraphSpec (w : ℕ) :
    Spec (Graph × (ℕ → ℕ) × (ℕ → ℕ) × List ℕ × List ℕ × ℕ × Finset ℕ × Finset ℕ × ℕ) where
  pre := fun (G, parOut, parIn, parOutArr, parInArr, u, Bout, Bin, r) args =>
    ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (bOutAddr : ℕ) (bInAddr : ℕ)
      (parOutPtr : ℕ) (parInPtr : ℕ) (mark : ℕ) (h : ℕ),
      ⌜args = [o, b, wt, bOutAddr, Bout.card, bInAddr, Bin.card,
          parOutPtr, parInPtr, u, mark, h] ∧
        EdgesValid G ∧ Bout ⊆ Finset.range G.n ∧ Bin ⊆ Finset.range G.n ∧
        parOutArr.length = G.n ∧ (∀ v ∈ Bout, parOutArr.getD v 0 = parOut v) ∧
        parInArr.length = G.n ∧ (∀ v ∈ Bin, parInArr.getD v 0 = parIn v) ∧
        IsParentTree parOut u Bout ∧ IsParentTree parIn u Bin ∧
        h + midGraphSpace G parOut parIn u Bout Bin < 2 ^ w⌝ *
        wadjNat o b wt G *
        vset bOutAddr Bout * vset bInAddr Bin *
        Assn.list parOutPtr parOutArr * Assn.list parInPtr parInArr *
        Assn.list mark (List.replicate G.n 0) *
        Assn.tank h (midGraphSpace G parOut parIn u Bout Bin + r)
  post := fun (G, parOut, parIn, parOutArr, parInArr, u, Bout, Bin, r) args v =>
    ⨆ (used : ℕ) (o : ℕ) (b : ℕ) (wt : ℕ) (bOutAddr : ℕ) (bInAddr : ℕ)
      (parOutPtr : ℕ) (parInPtr : ℕ) (mark : ℕ) (h : ℕ),
      ⌜args = [o, b, wt, bOutAddr, Bout.card, bInAddr, Bin.card,
          parOutPtr, parInPtr, u, mark, h] ∧
        used ≤ midGraphSpace G parOut parIn u Bout Bin ∧ v = h + used⌝ *
        wadjNat o b wt G *
        vset bOutAddr Bout * vset bInAddr Bin *
        Assn.list parOutPtr parOutArr * Assn.list parInPtr parInArr *
        Assn.list mark (List.replicate G.n 0) *
        repProj h (midGraph G parOut parIn u Bout Bin) *
        Assn.tank (h + used) (midGraphSpace G parOut parIn u Bout Bin - used + r)

theorem midGraphProg_meets {w : ℕ} {p : Program} {f interP fromMP ciAtP Ki Kf Kci : ℕ}
    (hp : p.procs[f]? = some (midGraphProg interP fromMP ciAtP))
    (hinter : Meets w p interP ((setInterSpec w).withCost fun x _ =>
      Ki * (x.2.1.card + x.2.2.card + 1)))
    (hfrom : Meets w p fromMP ((midVertsFromMSpec w).withCost fun x _ =>
      Kf * (x.2.2.2.2.2.2.1.card + x.2.2.2.2.2.2.2.card + 1)))
    (hci : Meets w p ciAtP ((compactInduceAtSpec w).withCost fun x _ =>
      Kci * (outDegSum x.1 x.2.1 + x.2.1.card * Nat.clog 2 x.2.1.card +
        x.2.1.card + x.2.2.1.card + 1))) :
    Meets w p f ((midGraphSpec w).withCost fun x _ =>
      let (G, parOut, parIn, _, _, u, Bout, Bin, _) := x
      let Vmid := midVertices parOut parIn u Bout Bin
      (Ki + Kf + 2 * Kci) * (Bout.card + Bin.card + outDegSum G Vmid +
        Vmid.card * Nat.clog 2 Vmid.card + 1) + 90) := by
  sep_enter ⟨G, parOut, parIn, parOutArr, parInArr, u, Bout, Bin, r⟩
    with hG hBoutn hBinn hpOlen hpO hpIlen hpI htO htI hfit
  let Vmid := midVertices parOut parIn u Bout Bin
  have hw8 : 8 < 2 ^ w := by
    unfold midGraphSpace compactInduceAtSpace at hfit; omega
  have hw1 : 1 < 2 ^ w := by omega
  have hVmid_sub : Vmid ⊆ Finset.range G.n :=
    Finset.Subset.trans (midVertices_subset_union htO htI) (Finset.union_subset hBoutn hBinn)
  have hM_sub : Bout ∩ Bin ⊆ Finset.range G.n :=
    Finset.Subset.trans Finset.inter_subset_left hBoutn
  have hVmid_le : Vmid.card ≤ Bout.card + Bin.card := midVertices_card_le htO htI
  have hM_le : (Bout ∩ Bin).card ≤ Bout.card := Finset.card_le_card Finset.inter_subset_left
  have hsp : midGraphSpace G parOut parIn u Bout Bin + r =
      (8 + (Bout.card + (Bout.card + (Bin.card + (Bout.card + Bin.card))))) +
        (compactInduceAtSpace G Vmid + r) := by
    dsimp only [Vmid, midGraphSpace]; omega
  sep_apply (congrArg (Assn.tank h) hsp)
  sep_apply Assn.tank_take h
    (8 + (Bout.card + (Bout.card + (Bin.card + (Bout.card + Bin.card)))))
    (compactInduceAtSpace G Vmid + r)
  sep_apply list_replicate_split h 8
    (Bout.card + (Bout.card + (Bin.card + (Bout.card + Bin.card))))
  sep_apply list_replicate_split (h + 8) Bout.card
    (Bout.card + (Bin.card + (Bout.card + Bin.card)))
  sep_apply list_replicate_split (h + 8 + Bout.card) Bout.card
    (Bin.card + (Bout.card + Bin.card))
  sep_apply list_replicate_split (h + 8 + Bout.card + Bout.card) Bin.card
    (Bout.card + Bin.card)
  -- Address arithmetic bounds for pointer computations
  have hb1 : h + 8 < 2 ^ w := by unfold midGraphSpace at hfit; omega
  sep_step
  have hb2 : h + 8 + Bout.card < 2 ^ w := by unfold midGraphSpace at hfit; omega
  sep_step
  have hb3 : h + 8 + Bout.card + Bout.card < 2 ^ w := by unfold midGraphSpace at hfit; omega
  sep_step
  have hb4 : h + 8 + Bout.card + Bout.card + Bin.card < 2 ^ w := by
    unfold midGraphSpace at hfit; omega
  sep_step
  have hb5 : h + 8 + Bout.card + Bout.card + Bin.card + Bout.card + Bin.card < 2 ^ w := by
    unfold midGraphSpace at hfit; omega
  sep_step
  sep_step from (G.n, Bout, Bin)
  have hfit_mid : midOut + Bout.card + Bin.card < 2 ^ w := by
    rw [hmidOut, htIn, htOut]; unfold midGraphSpace at hfit; omega
  sep_step from (G.n, parOut, parIn, parOutArr, parInArr, u, Bout, Bin)
  have hhData_eq : hData = h + (8 + (Bout.card + (Bout.card + (Bin.card + (Bout.card + Bin.card))))) := by
    rw [hhData, hmidOut, htIn, htOut]; omega
  have hfit_ci : hData + compactInduceAtSpace G Vmid < 2 ^ w := by
    rw [hhData_eq]; dsimp only [Vmid, midGraphSpace] at hfit ⊢; omega
  sep_apply (congrArg (fun a => Assn.tank a (compactInduceAtSpace G Vmid + r)) hhData_eq.symm)
  sep_step from (G, Vmid, Bout ∩ Bin, r)
  sep_step
  sep_exists (8 + 3 * Bout.card + 2 * Bin.card + used)
  have hclog : (0 : ℤ) ≤ (Vmid.card : ℤ) * (Nat.clog 2 Vmid.card : ℤ) :=
    mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have hci_le : (Vmid.card : ℤ) + ((Bout ∩ Bin).card : ℤ) ≤ 2 * (Bout.card : ℤ) + (Bin.card : ℤ) := by
    omega
  push_cast; wr_nlinarith

theorem midGraphProg_meetsO {w : ℕ} {p : Program} {f interP fromMP ciAtP : ℕ}
    (hp : p.procs[f]? = some (midGraphProg interP fromMP ciAtP))
    (hinter : MeetsO w p interP (setInterSpec w) fun x _ => x.2.1.card + x.2.2.card + 1)
    (hfrom : MeetsO w p fromMP (midVertsFromMSpec w) fun x _ =>
      x.2.2.2.2.2.2.1.card + x.2.2.2.2.2.2.2.card + 1)
    (hci : MeetsO w p ciAtP (compactInduceAtSpec w) fun x _ =>
      outDegSum x.1 x.2.1 + x.2.1.card * Nat.clog 2 x.2.1.card + x.2.1.card + x.2.2.1.card + 1) :
    MeetsO w p f (midGraphSpec w) fun x _ =>
      let (G, parOut, parIn, _, _, u, Bout, Bin, _) := x
      let Vmid := midVertices parOut parIn u Bout Bin
      Bout.card + Bin.card + outDegSum G Vmid + Vmid.card * Nat.clog 2 Vmid.card + 1 := by
  obtain ⟨Ki, hKi⟩ := hinter
  obtain ⟨Kf, hKf⟩ := hfrom
  obtain ⟨Kci, hKci⟩ := hci
  exact MeetsO.of_meets (midGraphProg_meets hp hKi hKf hKci) (by wram_dominated)

/-! ## Module -/

/-- Module containing `midVertsFromM`, `midVertsProg`, and `midGraphProg`. Calls `"setInter"` and
`"setUnion"` from `setOpsMod`, `"walkAncestors"` from `walkAncestorsMod`, and `"compactInduceAt"`
from `compactInduceMod`. -/
def midGraphMod : Module String := ⟨[
  ("midVertsFromM", fun idx => midVertsFromM (idx "walkAncestors") (idx "setUnion")),
  ("midVertsProg", fun idx => midVertsProg (idx "setInter") (idx "midVertsFromM")),
  ("midGraphProg", fun idx => midGraphProg (idx "setInter") (idx "midVertsFromM") (idx "compactInduceAt"))
]⟩

theorem midGraphMod_meetsO {w : ℕ} {p : Program} {idx : String → ℕ}
    (hp : midGraphMod.Placed p idx)
    (hinter : MeetsO w p (idx "setInter") (setInterSpec w) fun x _ => x.2.1.card + x.2.2.card + 1)
    (hunion : MeetsO w p (idx "setUnion") (setUnionSpec w) fun x _ => x.2.1.card + x.2.2.card + 1)
    (hwalk : MeetsO w p (idx "walkAncestors") (walkAncestorsSpec w) fun x _ => x.2.2.2.2.1.card + 1)
    (hci : MeetsO w p (idx "compactInduceAt") (compactInduceAtSpec w) fun x _ =>
      outDegSum x.1 x.2.1 + x.2.1.card * Nat.clog 2 x.2.1.card + x.2.1.card + x.2.2.1.card + 1) :
    MeetsO w p (idx "midVertsProg") (midVertsSpec w)
      (fun x _ => x.2.2.2.2.2.2.1.card + x.2.2.2.2.2.2.2.card + 1) ∧
    MeetsO w p (idx "midGraphProg") (midGraphSpec w) (fun x _ =>
      let (G, parOut, parIn, _, _, u, Bout, Bin, _) := x
      let Vmid := midVertices parOut parIn u Bout Bin
      Bout.card + Bin.card + outDegSum G Vmid + Vmid.card * Nat.clog 2 Vmid.card + 1) := by
  have hfrom := midVertsFromM_meetsO
    (hp.get (n := "midVertsFromM")
      (b := fun idx => midVertsFromM (idx "walkAncestors") (idx "setUnion"))
      (by simp [midGraphMod])) hwalk hunion
  have hmv := midVertsProg_meetsO
    (hp.get (n := "midVertsProg")
      (b := fun idx => midVertsProg (idx "setInter") (idx "midVertsFromM"))
      (by simp [midGraphMod])) hinter hfrom
  have hmg := midGraphProg_meetsO
    (hp.get (n := "midGraphProg")
      (b := fun idx => midGraphProg (idx "setInter") (idx "midVertsFromM") (idx "compactInduceAt"))
      (by simp [midGraphMod])) hinter hfrom hci
  exact ⟨hmv, hmg⟩

end NegSSSP.PathCover
