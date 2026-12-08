module

public import NegSSSP.KSSSP.Model
public import NegSSSP.Wram.WeightOps
public import NegSSSP.Spec.Programs
public import NegSSSP.KSSSP.Prog.MathHelpers
public import WordRAM.Sep.CostSpec
import WordRAM.Sep.Tactic

/-!
# Layered potential `φ` and distance combination on the word RAM

Implements the two linear-time glue procedures around Lemma 5.4 in Section 5.1:

* `buildLayeredPhi`: constructs `encPhi (x * G'.n + 1) (layeredPotential G' x (GC.dist G'.n))`
  from the distance array `ds'` of `G^C` in `O(x * G'.n + x + 1)` time;
* `combineLayeredDists`: computes `combineDists G' π x f'' φ` into a `DistWord`-encoded array of
  length `nH` in `O(x * G'.n + x + 1)` time using `zAdd` and `zLt`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std NegSSSP.Wram NegSSSP.Spec

namespace NegSSSP.KSSSP

/-! ## Part 1: Building the layered potential `φ` -/

/-- Pure characterization of `encPhi (x * G'.n + 1) (layeredPotential G' x d)`: `x` identical
copies of `u' ↦ encInt (erealToInt (d u'))` followed by `[0]` for the super-source `s''`. -/
theorem encPhi_layeredPotential (G' : Graph) (x : ℕ) (d : ℕ → EReal) :
    encPhi (x * G'.n + 1) (layeredPotential G' x d) =
      ((List.range x).flatMap fun _ =>
        (List.range G'.n).map fun u' => encInt (erealToInt (d u'))) ++ [0] := by
  unfold encPhi
  rw [List.range_succ, List.map_append, List.map_singleton]
  have hlast : encInt (layeredPotential G' x d (x * G'.n)) = 0 := by
    simp [layeredPotential]
  rw [hlast]
  congr 1
  clear hlast
  induction x with
  | zero => simp
  | succ k ih =>
    have hmul : (k + 1) * G'.n = k * G'.n + G'.n := by ring
    rw [hmul, List.range_add, List.map_append, List.range_succ, List.flatMap_append,
      List.flatMap_singleton]
    congr 1
    · rw [← ih]
      apply List.map_congr_left
      intro v hv
      have hv' : v < k * G'.n := List.mem_range.1 hv
      have hv'' : v < (k + 1) * G'.n := by rw [hmul]; omega
      simp [layeredPotential, hv', hv'']
    · rw [List.map_map]
      apply List.map_congr_left
      intro u' hu'
      have hu'' : u' < G'.n := List.mem_range.1 hu'
      simp only [Function.comp_apply, layeredPotential,
        show k * G'.n + u' < (k + 1) * G'.n by rw [hmul]; omega, ↓reduceIte,
        Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hu'']

/-- Copies clamped encoded potentials `encInt (clampPhiInt n' ds'[u'])` for `u' ∈ 0 .. n'`
into zero-initialized `dst[0 .. n']`: writes `d - 1` when `0 < d` and `d - 1 < 2 * n' + 1`,
and leaves `0` otherwise. -/
wram_def copyPhiLayer (dsPtr, n', dst) {
  lim := 2 * n' + 1
  for u' in 0 .. n' {
    d := mem[dsPtr + u']
    if 0 < d {
      v := d - 1
      if v < lim {
        mem[dst + u'] := v
      }
    }
  }
  return 0
}

def copyPhiLayerSpec (w : ℕ) : Spec (List ℕ × ℕ) where
  pre := fun (ds', n') args => ⨆ (dsPtr : ℕ) (dst : ℕ),
    ⌜args = [dsPtr, n', dst] ∧ n' ≤ ds'.length ∧
      2 * n' + 1 < 2 ^ w ∧ dst + n' < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list dsPtr ds' * Assn.list dst (List.replicate n' 0)
  post := fun (ds', n') args v => ⨆ (dsPtr : ℕ) (dst : ℕ),
    ⌜args = [dsPtr, n', dst] ∧ v = 0⌝ *
      Assn.list dsPtr ds' *
      Assn.list dst ((ds'.take n').map fun x => encInt (clampPhiInt n' x))

private theorem set_clamp_step {ds' : List ℕ} {n' u' : ℕ}
    (hu' : u' < n') (hlen : n' ≤ ds'.length)
    (hval : encInt (clampPhiInt n' (ds'[u']'(by omega))) = ds'[u']'(by omega) - 1) :
    ((ds'.take u').map (fun x => encInt (clampPhiInt n' x)) ++ List.replicate (n' - u') 0).set u'
        (ds'[u']'(by omega) - 1) =
      (ds'.take (u' + 1)).map (fun x => encInt (clampPhiInt n' x)) ++ List.replicate (n' - (u' + 1)) 0 := by
  have h1 : (ds'.take (u' + 1)).map (fun x => encInt (clampPhiInt n' x)) =
      (ds'.take u').map (fun x => encInt (clampPhiInt n' x)) ++ [ds'[u'] - 1] := by
    rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some,
      List.map_append, List.map_singleton, hval]
  have hrem : n' - u' = 1 + (n' - (u' + 1)) := by omega
  have hlt : ((ds'.take u').map (fun x => encInt (clampPhiInt n' x))).length = u' := by simp; omega
  rw [h1, hrem, List.replicate_add, List.set_append_right _ _ (by omega), hlt, Nat.sub_self]
  simp [List.append_assoc]

private theorem keep_clamp_step {ds' : List ℕ} {n' u' : ℕ}
    (hu' : u' < n') (hlen : n' ≤ ds'.length)
    (hzero : encInt (clampPhiInt n' (ds'[u']'(by omega))) = 0) :
    (ds'.take u').map (fun x => encInt (clampPhiInt n' x)) ++ List.replicate (n' - u') 0 =
      (ds'.take (u' + 1)).map (fun x => encInt (clampPhiInt n' x)) ++ List.replicate (n' - (u' + 1)) 0 := by
  have h1 : (ds'.take (u' + 1)).map (fun x => encInt (clampPhiInt n' x)) =
      (ds'.take u').map (fun x => encInt (clampPhiInt n' x)) ++ [0] := by
    rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some,
      List.map_append, List.map_singleton, hzero]
  have hrem : n' - u' = 1 + (n' - (u' + 1)) := by omega
  rw [h1, hrem, List.replicate_add]
  simp [List.append_assoc]

theorem copyPhiLayer_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some copyPhiLayer) :
    Meets w p f ((copyPhiLayerSpec w).withCost fun x _ => 60 * x.2 + 30) := by
  sep_enter ⟨ds', n'⟩ with hlen hlim hdst hw
  have h0 : List.replicate n' 0 =
      (ds'.take 0).map (fun x => encInt (clampPhiInt n' x)) ++ List.replicate (n' - 0) 0 := by simp
  sep_apply (congrArg (Assn.list dst) h0)
  sep_step
  subst hlim_1
  sep_for (fun u' (t : ℕ × ℕ) =>
      ⟨[dsPtr, n', dst, 2 * n' + 1, u', t.1, t.2],
       u' ≤ n',
       50 * (n' - u') + 10,
       [Assn.list dsPtr ds',
        Assn.list dst ((ds'.take u').map (fun x => encInt (clampPhiInt n' x)) ++
          List.replicate (n' - u') 0)]⟩)
    with ⟨d0, v0⟩
  · have hlen_dst : ((ds'.take u').map (fun x => encInt (clampPhiInt n' x)) ++
        List.replicate (n' - u') 0).length = n' := by simp; omega
    sep_step
    sep_step
    · -- 0 < d
      sep_step
      sep_step
      · -- d - 1 < 2 * n' + 1
        have hclamp_val : encInt (clampPhiInt n' (ds'[u']'(by omega))) = ds'[u']'(by omega) - 1 := by
          rw [encInt_clampPhiInt]
          exact ite_eq_left_iff.2 fun h => absurd ⟨by omega, by omega⟩ h
        sep_run
        rw [hv]; exact set_clamp_step hhi hlen hclamp_val
      · -- ¬ (d - 1 < 2 * n' + 1)
        have hzero : encInt (clampPhiInt n' (ds'[u']'(by omega))) = 0 := by
          rw [encInt_clampPhiInt]
          exact ite_eq_right_iff.2 fun h => by omega
        sep_run
        exact keep_clamp_step hhi hlen hzero
    · -- ¬ (0 < d)
      have hzero : encInt (clampPhiInt n' (ds'[u']'(by omega))) = 0 := by
        rw [encInt_clampPhiInt]
        exact ite_eq_right_iff.2 fun h => by omega
      sep_run
      exact keep_clamp_step hhi hlen hzero
  · sep_run

/-- Fills `phi[0 .. x * n']` with `encPhi (x * G'.n + 1) (clampedLayeredPotential G' x ds')`
from any distance-shaped array `ds'` of length at least `G'.n`. -/
wram_def buildLayeredPhi (copyLayerP : ℕ) (dsPtr, n', x, phiPtr) {
  base := 0
  for i in 0 .. x {
    ign := copyLayerP(dsPtr, n', phiPtr + base)
    base := base + n'
  }
  return 0
}

def buildLayeredPhiSpec (w : ℕ) : Spec (Graph × List ℕ × ℕ) where
  pre := fun (G', ds', x) args => ⨆ (dsPtr : ℕ) (phiPtr : ℕ),
    ⌜args = [dsPtr, G'.n, x, phiPtr] ∧
      G'.n ≤ ds'.length ∧ 2 * G'.n + 1 < 2 ^ w ∧
      phiPtr + (x * G'.n + 1) < 2 ^ w ∧ x < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list dsPtr ds' * Assn.list phiPtr (List.replicate (x * G'.n + 1) 0)
  post := fun (G', ds', x) args v => ⨆ (dsPtr : ℕ) (phiPtr : ℕ),
    ⌜args = [dsPtr, G'.n, x, phiPtr] ∧ v = 0⌝ *
      Assn.list dsPtr ds' *
      Assn.list phiPtr (encPhi (x * G'.n + 1) (clampedLayeredPotential G' x ds'))

private theorem take_map_clamp_eq_row {G' : Graph} {ds' : List ℕ} (hlen : G'.n ≤ ds'.length) :
    (ds'.take G'.n).map (fun x => encInt (clampPhiInt G'.n x)) =
      (List.range G'.n).map fun u' =>
        encInt (erealToInt ((clampPhiInt G'.n (ds'.getD u' 0) : ℝ) : EReal)) := by
  apply List.ext_getElem
  · simp [hlen]
  · intro u' h1 h2
    simp only [List.getElem_map, List.getElem_take, List.getElem_range, erealToInt_coe]
    have hu' : u' < G'.n := by simpa using h2
    rw [List.getD_eq_getElem _ _ (by omega)]

private theorem list_replicate_split_phi (a m k : ℕ) :
    Assn.list a (List.replicate (m + k) 0) =
      Assn.list a (List.replicate m 0) * Assn.list (a + m) (List.replicate k 0) := by
  rw [List.replicate_add, Assn.list_append, List.length_replicate]

theorem buildLayeredPhi_meets {w : ℕ} {p : Program} {f copyLayerP : ℕ}
    (hp : p.procs[f]? = some (buildLayeredPhi copyLayerP))
    (hcopy : Meets w p copyLayerP ((copyPhiLayerSpec w).withCost fun x _ => 60 * x.2 + 30)) :
    Meets w p f ((buildLayeredPhiSpec w).withCost fun x _ =>
      (60 * x.1.n + 90) * x.2.2 + 30) := by
  sep_enter ⟨G', ds', x⟩ with hdsLen hlim hphiFit hxLt hw
  have hlayer_eq := take_map_clamp_eq_row (G' := G') hdsLen
  set row := (List.range G'.n).map fun u' =>
    encInt (erealToInt ((clampPhiInt G'.n (ds'.getD u' 0) : ℝ) : EReal))
  have hrow_len : row.length = G'.n := by simp [row]
  sep_apply list_replicate_split_phi phiPtr (x * G'.n) 1
  have h0 : Assn.list phiPtr (List.replicate (x * G'.n) 0) =
      Assn.list phiPtr ((List.range 0).flatMap fun _ => row) *
      Assn.list (phiPtr + 0 * G'.n) (List.replicate ((x - 0) * G'.n) 0) := by
    simp [Assn.list_nil]
  sep_apply h0
  sep_step
  sep_for (fun i (ign0 : ℕ) =>
      ⟨[dsPtr, G'.n, x, phiPtr, i * G'.n, i, ign0],
       i ≤ x,
       (60 * G'.n + 80) * (x - i) + 10,
       [Assn.list dsPtr ds',
        Assn.list phiPtr ((List.range i).flatMap fun _ => row),
        Assn.list (phiPtr + i * G'.n) (List.replicate ((x - i) * G'.n) 0),
        Assn.list (phiPtr + x * G'.n) (List.replicate 1 0)]⟩)
    with ign0
  · have hmul_step : (x - i) * G'.n = G'.n + (x - (i + 1)) * G'.n := by
      have : x - i = 1 + (x - (i + 1)) := by omega
      rw [this, Nat.add_mul, Nat.one_mul]
    sep_apply (congrArg (fun k => Assn.list (phiPtr + i * G'.n) (List.replicate k 0)) hmul_step)
    sep_apply list_replicate_split_phi (phiPtr + i * G'.n) G'.n ((x - (i + 1)) * G'.n)
    have hdst_lt : phiPtr + i * G'.n + G'.n < 2 ^ w := by
      have : (i + 1) * G'.n ≤ x * G'.n := Nat.mul_le_mul_right G'.n (by omega)
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    sep_step from (ds', G'.n)
    sep_apply (congrArg (Assn.list (phiPtr + i * G'.n)) hlayer_eq)
    have hlen_pre : ((List.range i).flatMap fun _ => row).length = i * G'.n := by
      simp [hrow_len, List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul]
    have hjoin : Assn.list phiPtr ((List.range i).flatMap fun _ => row) *
        Assn.list (phiPtr + i * G'.n) row =
        Assn.list phiPtr ((List.range (i + 1)).flatMap fun _ => row) := by
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, Assn.list_append, hlen_pre]
    sep_apply hjoin
    sep_run
    have ha : phiPtr + i * G'.n + G'.n = phiPtr + (i + 1) * G'.n := by ring
    rw [ha]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    ring_nf
    sep_entail
  · simp only [Nat.sub_self, Nat.zero_mul, List.replicate_zero, Assn.list_nil]
    have hlen_all : ((List.range x).flatMap fun _ => row).length = x * G'.n := by
      simp [hrow_len, List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul]
    have hrep1 : List.replicate 1 0 = [0] := rfl
    sep_apply (congrArg (Assn.list (phiPtr + x * G'.n)) hrep1)
    have hfin_join : Assn.list phiPtr ((List.range x).flatMap fun _ => row) *
        Assn.list (phiPtr + x * G'.n) [0] =
        Assn.list phiPtr (encPhi (x * G'.n + 1) (clampedLayeredPotential G' x ds')) := by
      unfold clampedLayeredPotential
      rw [encPhi_layeredPotential, Assn.list_append, hlen_all]
    sep_apply hfin_join
    sep_run

/-! ## Part 2: Combining distances across layers (`combineLayeredDists`) -/

/-- Infimum over vertices `u' < k` in the layer starting at `base` that project to `u`. -/
noncomputable def layerInf (π : ℕ → ℕ) (f'' : ℕ → EReal) (φ : ℕ → ℤ)
    (base k : ℕ) (u : ℕ) : EReal :=
  ⨅ (u' : ℕ) (_ : u' < k) (_ : π u' = u),
    f'' (base + u') + ((φ (base + u') : ℝ) : EReal)

/-- Infimum over layers `j < i` and vertices `u' < n'` that project to `u`. -/
noncomputable def prefixLayersInf (n' : ℕ) (π : ℕ → ℕ) (f'' : ℕ → EReal) (φ : ℕ → ℤ)
    (i : ℕ) (u : ℕ) : EReal :=
  ⨅ (j : ℕ) (_ : j < i) (u' : ℕ) (_ : u' < n') (_ : π u' = u),
    f'' (j * n' + u') + ((φ (j * n' + u') : ℝ) : EReal)

theorem layerInf_zero (π : ℕ → ℕ) (f'' : ℕ → EReal) (φ : ℕ → ℤ) (base u : ℕ) :
    layerInf π f'' φ base 0 u = ⊤ := by
  simp [layerInf]

theorem layerInf_succ (π : ℕ → ℕ) (f'' : ℕ → EReal) (φ : ℕ → ℤ) (base k u : ℕ) :
    layerInf π f'' φ base (k + 1) u =
      layerInf π f'' φ base k u ⊓
        if π k = u then f'' (base + k) + ((φ (base + k) : ℝ) : EReal) else ⊤ := by
  apply le_antisymm
  · refine le_inf ?_ ?_
    · refine le_iInf fun u' => le_iInf fun hu' => le_iInf fun hπ => ?_
      exact iInf_le_of_le u' (iInf_le_of_le (by omega) (iInf_le_of_le hπ le_rfl))
    · split_ifs with hπ
      · exact iInf_le_of_le k (iInf_le_of_le (by omega) (iInf_le_of_le hπ le_rfl))
      · exact le_top
  · refine le_iInf fun u' => le_iInf fun hu' => le_iInf fun hπ => ?_
    rcases Nat.lt_succ_iff_lt_or_eq.mp hu' with hlt | rfl
    · exact le_trans inf_le_left
        (iInf_le_of_le u' (iInf_le_of_le hlt (iInf_le_of_le hπ le_rfl)))
    · refine le_trans inf_le_right ?_
      simp [hπ]

theorem prefixLayersInf_zero (n' : ℕ) (π : ℕ → ℕ) (f'' : ℕ → EReal) (φ : ℕ → ℤ) (u : ℕ) :
    prefixLayersInf n' π f'' φ 0 u = ⊤ := by
  simp [prefixLayersInf]

theorem prefixLayersInf_succ (n' : ℕ) (π : ℕ → ℕ) (f'' : ℕ → EReal) (φ : ℕ → ℤ) (i u : ℕ) :
    prefixLayersInf n' π f'' φ (i + 1) u =
      prefixLayersInf n' π f'' φ i u ⊓ layerInf π f'' φ (i * n') n' u := by
  apply le_antisymm
  · refine le_inf ?_ ?_
    · refine le_iInf fun j => le_iInf fun hj => le_iInf fun u' => le_iInf fun hu' =>
        le_iInf fun hπ => ?_
      exact iInf_le_of_le j (iInf_le_of_le (by omega)
        (iInf_le_of_le u' (iInf_le_of_le hu' (iInf_le_of_le hπ le_rfl))))
    · refine le_iInf fun u' => le_iInf fun hu' => le_iInf fun hπ => ?_
      exact iInf_le_of_le i (iInf_le_of_le (by omega)
        (iInf_le_of_le u' (iInf_le_of_le hu' (iInf_le_of_le hπ le_rfl))))
  · refine le_iInf fun j => le_iInf fun hj => le_iInf fun u' => le_iInf fun hu' =>
      le_iInf fun hπ => ?_
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · exact le_trans inf_le_left
        (iInf_le_of_le j (iInf_le_of_le hlt
          (iInf_le_of_le u' (iInf_le_of_le hu' (iInf_le_of_le hπ le_rfl)))))
    · exact le_trans inf_le_right
        (iInf_le_of_le u' (iInf_le_of_le hu' (iInf_le_of_le hπ le_rfl)))

theorem prefixLayersInf_eq_combineDists (G' : Graph) (π : ℕ → ℕ) (x : ℕ)
    (f'' : ℕ → EReal) (φ : ℕ → ℤ) (u : ℕ) :
    prefixLayersInf G'.n π f'' φ x u = combineDists G' π x f'' φ u := rfl

private theorem distWord_update_keep {nH u : ℕ} {ds : List ℕ} {g : ℕ → EReal} {x : EReal}
    (hds : ∀ v < nH, DistWord (g v) (ds.getD v 0))
    (hle : g u ≤ x) :
    ∀ v < nH, DistWord (g v ⊓ if u = v then x else ⊤) (ds.getD v 0) := by
  intro v hv
  by_cases huv : u = v
  · subst huv; simp only [↓reduceIte, inf_eq_left.mpr hle]; exact hds u hv
  · simp only [huv, ↓reduceIte, inf_top_eq]; exact hds v hv

private theorem distWord_update_set {nH u : ℕ} {ds : List ℕ} {g : ℕ → EReal} {z : ℤ}
    (hlen : ds.length = nH) (_hu : u < nH)
    (hds : ∀ v < nH, DistWord (g v) (ds.getD v 0))
    (hlt : ((z : ℝ) : EReal) ≤ g u) :
    ∀ v < nH, DistWord (g v ⊓ if u = v then ((z : ℝ) : EReal) else ⊤)
      ((ds.set u (encInt z + 1)).getD v 0) := by
  intro v hv
  have hv_lt : v < (ds.set u (encInt z + 1)).length := by simp [hlen, hv]
  rw [List.getD_eq_getElem _ _ hv_lt, List.getElem_set]
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte, inf_eq_right.mpr hlt]
    exact Or.inr ⟨z, rfl, rfl⟩
  · simp only [huv, ↓reduceIte, inf_top_eq]
    rw [← List.getD_eq_getElem _ 0 (by omega)]
    exact hds v hv

/-- Scans one layer (vertices `base + u'` for `u' ∈ 0 .. n'`), updating `outD[π[u']]` with
`min(outD[π[u']], d''[base + u'] + phi[base + u'])`. -/
wram_def combineLayeredLayer (zAddP zLtP : ℕ) (d''Ptr, phiPtr, piPtr, n', base, outPtr) {
  for u' in 0 .. n' {
    dw := mem[d''Ptr + base + u']
    if 0 < dw {
      u := mem[piPtr + u']
      cand := zAddP(dw - 1, mem[phiPtr + base + u'])
      cur := mem[outPtr + u]
      if cur == 0 {
        mem[outPtr + u] := cand + 1
      } else {
        lt := zLtP(cand, cur - 1)
        if lt == 1 {
          mem[outPtr + u] := cand + 1
        }
      }
    }
  }
  return 0
}

def combineLayeredLayerSpec (w : ℕ) :
    Spec (List ℕ × (ℕ → EReal) × (ℕ → ℤ) × List ℕ × ℕ × ℕ × (ℕ → EReal) × List ℕ) where
  pre := fun (ds'', f'', φ, πs, base, nH, acc, out0) args =>
      ⨆ (d''Ptr : ℕ) (phiPtr : ℕ) (piPtr : ℕ) (outPtr : ℕ),
    let n' := πs.length
    let π := fun u' => πs.getD u' 0
    ⌜args = [d''Ptr, phiPtr, piPtr, n', base, outPtr] ∧
      base + n' ≤ ds''.length ∧ out0.length = nH ∧
      (∀ u' < n', π u' < nH) ∧
      (∀ v < ds''.length, DistWord (f'' v) (ds''.getD v 0)) ∧
      (∀ v < nH, DistWord (acc v) (out0.getD v 0)) ∧
      (∀ u' < n', ∀ z : ℤ, f'' (base + u') = ((z : ℝ) : EReal) →
        encInt (z + φ (base + u')) + 1 < 2 ^ w) ∧
      base + n' < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list d''Ptr ds'' * Assn.list phiPtr (encPhi ds''.length φ) *
      Assn.list piPtr πs * Assn.list outPtr out0
  post := fun (ds'', f'', φ, πs, base, nH, acc, _) args v =>
      ⨆ (d''Ptr : ℕ) (phiPtr : ℕ) (piPtr : ℕ) (outPtr : ℕ) (out1 : List ℕ),
    let n' := πs.length
    let π := fun u' => πs.getD u' 0
    ⌜args = [d''Ptr, phiPtr, piPtr, n', base, outPtr] ∧ v = 0 ∧
      out1.length = nH ∧
      (∀ u < nH, DistWord (acc u ⊓ layerInf π f'' φ base n' u) (out1.getD u 0))⌝ *
      Assn.list d''Ptr ds'' * Assn.list phiPtr (encPhi ds''.length φ) *
      Assn.list piPtr πs * Assn.list outPtr out1

theorem combineLayeredLayer_meets {w : ℕ} {p : Program} {f zAddP zLtP : ℕ}
    (hp : p.procs[f]? = some (combineLayeredLayer zAddP zLtP))
    (hadd : Meets w p zAddP ((zAddSpec w).withCost fun _ _ => 35))
    (hlt : Meets w p zLtP ((zLtSpec w).withCost fun _ _ => 30)) :
    Meets w p f ((combineLayeredLayerSpec w).withCost fun x _ =>
      160 * x.2.2.2.1.length + 30) := by
  sep_enter ⟨ds'', f'', φ, πs, base, nH, acc, out0⟩
    with hbaseLe houtLen hπlt hf'' hacc haddFit hbaseLt hw
  set n' := πs.length
  set π : ℕ → ℕ := fun u' => πs.getD u' 0
  have hacc0 : ∀ v < nH, DistWord (acc v ⊓ layerInf π f'' φ base 0 v) (out0.getD v 0) := by
    intro v hv; rw [layerInf_zero, inf_top_eq]; exact hacc v hv
  sep_for (fun u' (t : List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
      ⟨[d''Ptr, phiPtr, piPtr, n', base, outPtr, u',
        t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2],
       u' ≤ n' ∧ t.1.length = nH ∧
         (∀ v < nH, DistWord (acc v ⊓ layerInf π f'' φ base u' v) (t.1.getD v 0)),
       150 * (n' - u') + 12,
       [Assn.list d''Ptr ds'', Assn.list phiPtr (encPhi ds''.length φ),
        Assn.list piPtr πs, Assn.list outPtr t.1]⟩)
    with ⟨ds, dw0, u0, cand0, cur0, lt0⟩
  · have hu'_ds'' : base + u' < ds''.length := by omega
    have hu_lt : π u' < nH := hπlt u' hhi
    have hpi_get : πs[u']'(by omega) = π u' := (List.getD_eq_getElem _ 0 (by omega)).symm
    have hphi_get : (encPhi ds''.length φ)[base + u']'(by simp; omega) =
        encInt (φ (base + u')) := by simp [encPhi]
    have hds_pi : ds.getD (π u') 0 = ds[πs[u']]'(by omega) := by
      rw [← hpi_get, List.getD_eq_getElem _ _ (by omega)]
    have hstep_inf : ∀ v, acc v ⊓ layerInf π f'' φ base (u' + 1) v =
        (acc v ⊓ layerInf π f'' φ base u' v) ⊓
          if π u' = v then f'' (base + u') + ((φ (base + u') : ℝ) : EReal) else ⊤ := by
      intro v; rw [layerInf_succ, inf_assoc]
    sep_step
    sep_step
    · -- dw > 0
      have hdw_ne : ds''.getD (base + u') 0 ≠ 0 := by
        rw [List.getD_eq_getElem _ _ hu'_ds'']; rw [hdw] at hcond; omega
      obtain ⟨z, hz_eq, hdw_enc⟩ := DistWord.of_ne_zero (hf'' (base + u') hu'_ds'') hdw_ne
      rw [List.getD_eq_getElem _ _ hu'_ds''] at hdw_enc
      have hdw_eq : dw = encInt z + 1 := by rw [hdw, hdw_enc]
      have hz_fit : encInt (z + φ (base + u')) + 1 < 2 ^ w := haddFit u' hhi z hz_eq
      have hsum_er : f'' (base + u') + ((φ (base + u') : ℝ) : EReal) =
          (((z + φ (base + u') : ℤ) : ℝ) : EReal) := by
        rw [hz_eq, ← EReal.coe_add]; push_cast; rfl
      sep_step
      have hsub1 : dw - 1 = encInt z := by omega
      sep_step from (z, φ (base + u'))
      subst hcand
      sep_step
      sep_step
      · -- cur == 0
        have hcur0 : ds.getD (π u') 0 = 0 := by rw [hds_pi, ← hcur]; exact hcond_1
        have htop : acc (π u') ⊓ layerInf π f'' φ base u' (π u') = ⊤ :=
          DistWord.eq_top_of_zero (hcur0 ▸ hinv_2 (π u') hu_lt)
        sep_run
        exact fun v hv => by
          rw [hstep_inf v, hsum_er, hpi_get]
          exact distWord_update_set hinv_1 hu_lt hinv_2 (by rw [htop]; exact le_top) v hv
      · -- cur ≠ 0
        have hcur_ne : ds.getD (π u') 0 ≠ 0 := by rw [hds_pi, ← hcur]; exact hcond_1
        obtain ⟨z0, hz0_eq, hcur_enc⟩ := DistWord.of_ne_zero (hinv_2 (π u') hu_lt) hcur_ne
        have hcur_sub : cur - 1 = encInt z0 := by rw [hcur, ← hds_pi, hcur_enc]; omega
        sep_step from (z + φ (base + u'), z0)
        subst hlt_1
        sep_step
        · -- cand < cur - 1, i.e. z + φ < z0
          have hlt_z : z + φ (base + u') < z0 := by split_ifs at hcond_2; simp_all
          have hle_er : (((z + φ (base + u') : ℤ) : ℝ) : EReal) ≤
              acc (π u') ⊓ layerInf π f'' φ base u' (π u') := by
            rw [hz0_eq]
            exact_mod_cast (show ((z + φ (base + u') : ℤ) : ℝ) ≤ (z0 : ℝ) by exact_mod_cast le_of_lt hlt_z)
          sep_run
          exact fun v hv => by
            rw [hstep_inf v, hsum_er, hpi_get]
            exact distWord_update_set hinv_1 hu_lt hinv_2 hle_er v hv
        · -- ¬ (z + φ < z0), i.e. z0 ≤ z + φ
          have hge_z : z0 ≤ z + φ (base + u') := by split_ifs at hcond_2 <;> omega
          have hle_er : acc (π u') ⊓ layerInf π f'' φ base u' (π u') ≤
              (((z + φ (base + u') : ℤ) : ℝ) : EReal) := by
            rw [hz0_eq]
            exact_mod_cast (show (z0 : ℝ) ≤ ((z + φ (base + u') : ℤ) : ℝ) by exact_mod_cast hge_z)
          sep_run
          exact fun v hv => by
            rw [hstep_inf v, hsum_er]
            exact distWord_update_keep hinv_2 hle_er v hv
    · -- dw == 0
      have hdw0 : ds''.getD (base + u') 0 = 0 := by
        rw [List.getD_eq_getElem _ _ hu'_ds'']; rw [hdw] at hcond; omega
      have htop : f'' (base + u') = ⊤ :=
        DistWord.eq_top_of_zero (hdw0 ▸ hf'' (base + u') hu'_ds'')
      have hsum_top : f'' (base + u') + ((φ (base + u') : ℝ) : EReal) = ⊤ := by
        rw [htop]; exact EReal.top_add_coe _
      sep_run
      exact fun v hv => by
        rw [hstep_inf v, hsum_top]
        exact distWord_update_keep hinv_2 le_top v hv
  · sep_run

/-- Combines distances across all `x` layers of `G''` into `outPtr[0 .. nH - 1]`. -/
wram_def combineLayeredDists (combineLayerP : ℕ) (d''Ptr, phiPtr, piPtr, n', x, outPtr) {
  base := 0
  for i in 0 .. x {
    ign := combineLayerP(d''Ptr, phiPtr, piPtr, n', base, outPtr)
    base := base + n'
  }
  return 0
}

def combineLayeredDistsSpec (w : ℕ) :
    Spec (Graph × List ℕ × (ℕ → EReal) × (ℕ → ℤ) × List ℕ × ℕ × ℕ) where
  pre := fun (G', ds'', f'', φ, πs, x, nH) args =>
      ⨆ (d''Ptr : ℕ) (phiPtr : ℕ) (piPtr : ℕ) (outPtr : ℕ),
    let π := fun u' => πs.getD u' 0
    ⌜args = [d''Ptr, phiPtr, piPtr, G'.n, x, outPtr] ∧
      πs.length = G'.n ∧ x * G'.n + 1 = ds''.length ∧
      (∀ u' < G'.n, π u' < nH) ∧
      (∀ v < ds''.length, DistWord (f'' v) (ds''.getD v 0)) ∧
      (∀ v < x * G'.n, ∀ z : ℤ, f'' v = ((z : ℝ) : EReal) →
        encInt (z + φ v) + 1 < 2 ^ w) ∧
      x * G'.n < 2 ^ w ∧ x < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list d''Ptr ds'' * Assn.list phiPtr (encPhi ds''.length φ) *
      Assn.list piPtr πs * Assn.list outPtr (List.replicate nH 0)
  post := fun (G', ds'', f'', φ, πs, x, nH) args v =>
      ⨆ (d''Ptr : ℕ) (phiPtr : ℕ) (piPtr : ℕ) (outPtr : ℕ) (outD : List ℕ),
    let π := fun u' => πs.getD u' 0
    ⌜args = [d''Ptr, phiPtr, piPtr, G'.n, x, outPtr] ∧ v = 0 ∧
      outD.length = nH ∧
      (∀ u < nH, DistWord (combineDists G' π x f'' φ u) (outD.getD u 0))⌝ *
      Assn.list d''Ptr ds'' * Assn.list phiPtr (encPhi ds''.length φ) *
      Assn.list piPtr πs * Assn.list outPtr outD

theorem combineLayeredDists_meets {w : ℕ} {p : Program} {f combineLayerP : ℕ}
    (hp : p.procs[f]? = some (combineLayeredDists combineLayerP))
    (hlay : Meets w p combineLayerP
      ((combineLayeredLayerSpec w).withCost fun x _ => 160 * x.2.2.2.1.length + 30)) :
    Meets w p f ((combineLayeredDistsSpec w).withCost fun x _ =>
      (160 * x.1.n + 60) * x.2.2.2.2.2.1 + 30) := by
  sep_enter ⟨G', ds'', f'', φ, πs, x, nH⟩
    with hπlen hds''Len hπlt hf'' haddFit hxnLt hxLt hw
  set π : ℕ → ℕ := fun u' => πs.getD u' 0
  have hinit : ∀ u < nH, DistWord (prefixLayersInf G'.n π f'' φ 0 u)
      ((List.replicate nH 0).getD u 0) := by
    intro u hu
    rw [prefixLayersInf_zero, List.getD_eq_getElem _ _ (by simp; exact hu), List.getElem_replicate]
    exact Or.inl ⟨rfl, rfl⟩
  sep_step
  sep_for (fun i (t : List ℕ × ℕ) =>
      ⟨[d''Ptr, phiPtr, piPtr, G'.n, x, outPtr, i * G'.n, i, t.2],
       i ≤ x ∧ t.1.length = nH ∧
         (∀ u < nH, DistWord (prefixLayersInf G'.n π f'' φ i u) (t.1.getD u 0)),
       (160 * G'.n + 50) * (x - i) + 12,
       [Assn.list d''Ptr ds'', Assn.list phiPtr (encPhi ds''.length φ),
        Assn.list piPtr πs, Assn.list outPtr t.1]⟩)
    with ⟨ds, ign0⟩
  · have hmul : (i + 1) * G'.n ≤ x * G'.n := Nat.mul_le_mul_right G'.n (by omega)
    have hmul_eq : i * G'.n + G'.n = (i + 1) * G'.n := by ring
    have hbaseLe : i * G'.n + πs.length ≤ ds''.length := by omega
    have hbaseLt : i * G'.n + πs.length < 2 ^ w := by omega
    have hπlt' : ∀ u' < πs.length, πs.getD u' 0 < nH := by rwa [hπlen]
    have haddFit' : ∀ u' < πs.length, ∀ z : ℤ, f'' (i * G'.n + u') = ((z : ℝ) : EReal) →
        encInt (z + φ (i * G'.n + u')) + 1 < 2 ^ w := by
      intro u' hu' z hz
      exact haddFit (i * G'.n + u') (by omega) z hz
    sep_step from (ds'', f'', φ, πs, i * G'.n, nH, prefixLayersInf G'.n π f'' φ i, ds)
      with hign hout1Len hout1Dist
    sep_run
    exact fun u hu => by rw [prefixLayersInf_succ]; simpa only [hπlen] using hout1Dist u hu
  · sep_run

/-- Module for layered potential construction and distance combination.
Depends on `zAdd` and `zLt`. -/
def potCombineMod : Module String := ⟨[
  ("copyPhiLayer", fun _ => copyPhiLayer),
  ("buildLayeredPhi", fun idx => buildLayeredPhi (idx "copyPhiLayer")),
  ("combineLayeredLayer", fun idx => combineLayeredLayer (idx "zAdd") (idx "zLt")),
  ("combineLayeredDists", fun idx => combineLayeredDists (idx "combineLayeredLayer"))
]⟩

theorem potCombineMod_noRand : potCombineMod.NoRand := by wram_no_rand

end NegSSSP.KSSSP
