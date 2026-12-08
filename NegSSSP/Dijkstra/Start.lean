module

public import NegSSSP.Dijkstra.State
public import WordRAM.Sep.Tactic
public import WordRAM.Sep.CostSpec
public import WordRAM.Syntax
public import WordRAM.Cost.Dominated

/-!
# Starting a stepwise Dijkstra run (`dijStart`)

`dijStart (st, n, u)` initializes a zeroed `dijStateSize n`-word block at `st` into the initial
Dijkstra state `dijState st n W (dijCoreInit u)` for source `u < n`, in `O(1)` steps (no `O(n)`
initialization loop).
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace NegSSSP.Dijkstra

/-- Initialize a zeroed `dijStateSize n` block at `st` for a Dijkstra run from source `u`. -/
wram_def dijStart (st, n, u) {
  a2 := st + n + n
  a3 := a2 + n
  a4 := a3 + n
  a6 := a4 + n + n
  hdr := a6 + n
  mem[a2 + u] := 1
  mem[a3 + 0] := u
  mem[a4 + u] := 1
  mem[a6 + 0] := u
  mem[hdr + 0] := 1
  mem[hdr + 2] := 1
  return 0
}

/-- The concrete `DijRaw` produced by `dijStart`. -/
def dijRawInit (n u : ℕ) : DijRaw where
  dist := List.replicate n 0
  par := List.replicate n 0
  state := (List.replicate n 0).set u 1
  arr := (List.replicate n 0).set 0 u
  pos := (List.replicate n 0).set u 1
  settled := List.replicate n 0
  touched := (List.replicate n 0).set 0 u
  sz := 1
  nTouched := 1
  hdrEdgePos := 0
  hdrEdgeEnd := 0

theorem dijRep_init {n u : ℕ} (W : ℕ → List (ℕ × ℕ)) (hu : u < n) :
    DijRep n W (dijCoreInit u) (dijRawInit n u) := by
  have hrep0 : ∀ (i : ℕ), (List.replicate n 0).getD i 0 = 0 := by
    intro i; simp [List.getD_eq_getElem?_getD]
  have hbij : HeapBij n 1 ((List.replicate n 0).set 0 u) ((List.replicate n 0).set u 1) := by
    refine ⟨by simp, by simp, by omega, ?_, ?_, ?_, ?_⟩
    · intro i hi
      have hi0 : i = 0 := by omega
      subst hi0; rw [getD_set_self' (by simp; omega)]; exact hu
    · intro i hi
      have hi0 : i = 0 := by omega
      subst hi0; rw [getD_set_self' (by simp; omega), getD_set_self' (by simp; omega)]
    · intro i hge hi
      rw [getD_set_ne' (by omega), hrep0]
    · intro v hv
      by_cases hvu : v = u
      · subst hvu; right
        rw [getD_set_self' (by simp; omega)]
        exact ⟨le_rfl, by rw [Nat.sub_self, getD_set_self' (by simp; omega)]⟩
      · left; rw [getD_set_ne' hvu, hrep0]
  have hord : HeapOrd 1 ((List.replicate n 0).set 0 u) (List.replicate n 0) := by
    intro i hipos hi; omega
  refine ⟨by simp [dijRawInit], by simp [dijRawInit], by simp [dijRawInit], by simp [dijRawInit],
    by simp [dijRawInit], hbij, hord, ?_, ?_, ?_, by simp [dijCoreInit],
    by intro i hi; simp [dijCoreInit] at hi, by intro i _ _; simp [dijRawInit],
    by dsimp [dijRawInit]; omega, ?_, ?_, ?_, ?_, by simp [dijCoreInit]⟩
  · intro v hv hnone
    have hvu : v ≠ u := by
      intro hc; subst hc; simp [dijCoreInit] at hnone
    dsimp only [dijRawInit]
    rw [getD_set_ne' hvu, hrep0]
    exact ⟨rfl, rfl, rfl, rfl⟩
  · intro v hv d hd _
    simp only [dijCoreInit] at hd
    split_ifs at hd with hvu
    subst hvu; cases hd
    dsimp only [dijRawInit, dijCoreInit]
    rw [getD_set_self' (by simp; omega), hrep0]
    exact ⟨rfl, rfl, rfl, by omega⟩
  · intro v _ _ _ hmem; simp [dijCoreInit] at hmem
  · have ht1 : ((List.replicate n 0).set 0 u).take 1 = [u] := by
      cases hn : n with
      | zero => omega
      | succ m => simp [List.replicate_succ]
    dsimp only [dijRawInit]; rw [ht1]; exact List.nodup_singleton u
  · intro i hi
    have hi0 : i = 0 := by dsimp [dijRawInit] at hi; omega
    subst hi0
    dsimp only [dijRawInit, dijCoreInit]
    rw [getD_set_self' (by simp; omega)]
    exact ⟨hu, by simp⟩
  · intro v _ hne
    have hvu : v = u := by
      by_contra hc; apply hne; simp [dijCoreInit, hc]
    subst hvu
    exact ⟨0, by dsimp [dijRawInit]; omega, by
      dsimp only [dijRawInit]; rw [getD_set_self' (by simp; omega)]⟩
  · intro i hge hi
    simp only [dijRawInit] at hge ⊢
    rw [getD_set_ne' (by omega), hrep0]

/-- Specification of `dijStart`: turns a zeroed `dijStateSize n` block at `st` into
`dijState st n W (dijCoreInit u)` in `O(1)` steps. -/
def dijStartSpec (w : ℕ) : Spec (ℕ × (ℕ → List (ℕ × ℕ)) × ℕ) where
  pre := fun (n, _, u) args =>
    ⨆ (st : ℕ),
      ⌜args = [st, n, u] ∧ u < n ∧ st + dijStateSize n < 2 ^ w⌝ *
      Assn.list st (List.replicate (dijStateSize n) 0)
  post := fun (n, W, u) args ret =>
    ⨆ (st : ℕ),
      ⌜args = [st, n, u] ∧ ret = 0⌝ *
      dijState st n W (dijCoreInit u)

/-- Explicit step bound for `dijStart`. -/
def dijStartCost : ℕ := 100

theorem dijStart_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some dijStart) :
    Meets w p f ((dijStartSpec w).withCost fun _ _ => dijStartCost) := by
  sep_enter ⟨n, W, u⟩ with hu hfit
  have hfit' : st + 7 * n + 10 < 2 ^ w := by unfold dijStateSize at hfit; wr_omega
  sep_apply zeroBlock_split st n
  sep_run
  have hrep := dijRep_init W hu
  have hi2 : a2 + u - (st + 2 * n) = u := by wr_omega
  have hi4 : a4 + u - (st + 4 * n) = u := by wr_omega
  have hi7 : a6 + n + 2 - (st + 7 * n) = 2 := by wr_omega
  rw [hi2, hi4, hi7]
  have hhdr : ((List.replicate 10 0).set 0 1).set 2 1 = dijHdr (dijCoreInit u) (dijRawInit n u) := rfl
  rw [hhdr]
  sep_apply (dijRawAssn_eq st n (dijCoreInit u) (dijRawInit n u)).symm
  sep_apply dijRawAssn_le_dijState hrep
  sep_entail
  simp only [dijStartCost]; wr_omega

theorem dijStart_meetsO {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some dijStart) :
    MeetsO w p f (dijStartSpec w) fun _ _ => 1 :=
  MeetsO.of_meets (dijStart_meets hp) ⟨dijStartCost, fun _ => by dsimp only; wr_omega⟩

end NegSSSP.Dijkstra
