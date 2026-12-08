module

public import NegSSSP.Dijkstra.State
public import WordRAM.Sep.Tactic
public import WordRAM.Sep.CostSpec
public import WordRAM.Syntax
public import WordRAM.Cost.Dominated

/-!
# Constant-time query procedures on a Dijkstra state

Provides `O(1)` read-only accessors on `dijState st n W core`:
* `dijHeapSize (st, n)`: returns `sz` (`0 ↔ core.heapEmpty`).
* `dijMinKey (st, n)`: when the heap is nonempty, returns `dist[arr[0]]` (the least unsettled key).
* `dijIsScanning (st, n)`: returns `1` if `core.scanning`, else `0`.
* `dijSettledCount (st, n)`: returns `core.sett.length`.
* `dijAccesses (st, n)`: returns `core.accesses`.
* `dijSettledAt (st, n, i)`: for `i < core.sett.length`, returns `core.sett.getD i 0`.
* `dijDistAt (st, n, v)`: for `v < n` with `core.tent v = some d`, returns `d`.
* `dijParAt (st, n, v)`: for `v < n` with `core.tent v ≠ none`, returns `core.par v`.
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace NegSSSP.Dijkstra

/-! ### Helper to unpack `dijState` for `sep_enter` -/

theorem dijState_unfold_le {st n : ℕ} {W : ℕ → List (ℕ × ℕ)} {core : DijCore} {P : Prop} {F : Assn} :
    ⌜P⌝ * dijState st n W core * F ≤
      (⨆ (raw : DijRaw), ⌜P ∧ DijRep n W core raw⌝ * dijRawAssn st n core raw * F) * Assn.gc := by
  refine le_trans ?_ (Assn.le_mul_gc _)
  unfold dijState
  rw [Assn.mul_iSup, Assn.iSup_mul]
  refine iSup_le fun raw => ?_
  refine le_trans ?_ (Assn.le_iSup_of raw le_rfl)
  rw [← mul_assoc]
  have hpure : (⌜P⌝ * ⌜DijRep n W core raw⌝ : Assn) ≤ ⌜P ∧ DijRep n W core raw⌝ := by
    intro g c h
    obtain ⟨g₁, g₂, c₁, c₂, -, rfl, rfl, ⟨h1, rfl, rfl⟩, ⟨h2, rfl, rfl⟩⟩ := h
    exact ⟨⟨h1, h2⟩, by simp, by simp⟩
  exact Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le hpure le_rfl) le_rfl

/-- Lift a `Meets` proof whose precondition unpacks `raw : DijRaw` (with an optional extra owned
assertion `extra`) into a `Spec` whose precondition uses `dijState`. -/
theorem meets_of_dijRaw {α : Type*} {w : ℕ} {p : Program} {f : ℕ}
    {S : Spec α} {T : α → List ℕ → ℕ}
    {nOf : α → ℕ} {WOf : α → ℕ → List (ℕ × ℕ)} {coreOf : α → DijCore}
    {P : α → List ℕ → ℕ → Prop} {extra : α → List ℕ → ℕ → Assn}
    (hpre : ∀ x args, S.pre x args =
      ⨆ (st : ℕ), ⌜P x args st⌝ * dijState st (nOf x) (WOf x) (coreOf x) * extra x args st)
    (hraw : Meets w p f
      { pre := fun x args =>
          ⨆ (st : ℕ) (raw : DijRaw),
            ⌜P x args st ∧ DijRep (nOf x) (WOf x) (coreOf x) raw⌝ *
            dijRawAssn st (nOf x) (coreOf x) raw * extra x args st * $ (T x args : ℤ)
        post := S.post }) :
    Meets w p f (S.withCost T) := by
  refine hraw.conseq (fun x args => ?_) (fun _ _ _ => Assn.le_mul_gc _)
  simp only [Spec.withCost, hpre]
  rw [Assn.iSup_mul]
  refine iSup_le fun st => ?_
  rw [mul_assoc (⌜P x args st⌝ * _)]
  refine le_trans (dijState_unfold_le (F := extra x args st * $ (T x args : ℤ))) ?_
  refine Assn.mul_le_mul_of_le (iSup_le fun raw => ?_) le_rfl
  refine le_trans ?_ (Assn.le_iSup_of st (Assn.le_iSup_of raw le_rfl))
  rw [mul_assoc (⌜_⌝ * _)]

/-- Specialization of `meets_of_dijRaw` when there is no extra owned assertion. -/
theorem meets_of_dijRaw_only {α : Type*} {w : ℕ} {p : Program} {f : ℕ}
    {S : Spec α} {T : α → List ℕ → ℕ}
    {nOf : α → ℕ} {WOf : α → ℕ → List (ℕ × ℕ)} {coreOf : α → DijCore}
    {P : α → List ℕ → ℕ → Prop}
    (hpre : ∀ x args, S.pre x args =
      ⨆ (st : ℕ), ⌜P x args st⌝ * dijState st (nOf x) (WOf x) (coreOf x))
    (hraw : Meets w p f
      { pre := fun x args =>
          ⨆ (st : ℕ) (raw : DijRaw),
            ⌜P x args st ∧ DijRep (nOf x) (WOf x) (coreOf x) raw⌝ *
            dijRawAssn st (nOf x) (coreOf x) raw * $ (T x args : ℤ)
        post := S.post }) :
    Meets w p f (S.withCost T) := by
  refine meets_of_dijRaw (nOf := nOf) (WOf := WOf) (coreOf := coreOf) (P := P)
    (extra := fun _ _ _ => 1)
    (fun x args => by simp [hpre]) (by simpa using hraw)

def dijQueryCost : ℕ := 50

/-! ### `dijHeapSize` -/

/-- Return the current heap size `sz` (`0` iff the heap is empty). -/
wram_def dijHeapSize (st, n) {
  hdr := st + n + n + n + n + n + n + n
  return mem[hdr + 0]
}

/-- Specification of `dijHeapSize`. -/
def dijHeapSizeSpec (w : ℕ) : Spec (ℕ × (ℕ → List (ℕ × ℕ)) × DijCore) where
  pre := fun (n, W, core) args =>
    ⨆ (st : ℕ),
      ⌜args = [st, n] ∧ st + dijStateSize n < 2 ^ w ∧
        ∀ v d, core.tent v = some d → v < n⌝ *
      dijState st n W core
  post := fun (n, W, core) args ret =>
    ⨆ (st : ℕ),
      ⌜args = [st, n] ∧ (ret = 0 ↔ core.heapEmpty)⌝ *
      dijState st n W core

theorem dijHeapSize_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some dijHeapSize) :
    Meets w p f ((dijHeapSizeSpec w).withCost fun _ _ => dijQueryCost) := by
  refine meets_of_dijRaw_only
    (nOf := fun x => x.1) (WOf := fun x => x.2.1) (coreOf := fun x => x.2.2)
    (P := fun x args st => args = [st, x.1] ∧ st + dijStateSize x.1 < 2 ^ w ∧
      ∀ v d, x.2.2.tent v = some d → v < x.1)
    (fun ⟨_, _, _⟩ _ => rfl) ?_
  sep_enter ⟨n, W, core⟩ with hfit hseen hrep
  have hfit' : st + 7 * n + 10 < 2 ^ w := by unfold dijStateSize at hfit; wr_omega
  sep_apply dijRawAssn_eq st n core raw
  sep_run
  sep_apply (dijRawAssn_eq st n core raw).symm
  sep_apply dijRawAssn_le_dijState hrep
  sep_entail
  · simp only [dijQueryCost]; wr_omega
  · exact hrep.heapEmpty_iff hseen

theorem dijHeapSize_meetsO {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some dijHeapSize) :
    MeetsO w p f (dijHeapSizeSpec w) fun _ _ => 1 :=
  MeetsO.of_meets (dijHeapSize_meets hp) ⟨dijQueryCost, fun _ => by dsimp only; wr_omega⟩

/-! ### `dijMinKey` -/

/-- Return the minimum key `dist[arr[0]]` of a nonempty heap. -/
wram_def dijMinKey (st, n) {
  a3 := st + n + n + n
  v := mem[a3 + 0]
  return mem[st + v]
}

/-- Specification of `dijMinKey`. -/
def dijMinKeySpec (w : ℕ) : Spec (ℕ × (ℕ → List (ℕ × ℕ)) × DijCore) where
  pre := fun (n, W, core) args =>
    ⨆ (st : ℕ),
      ⌜args = [st, n] ∧ st + dijStateSize n < 2 ^ w ∧
        (∀ v d, core.tent v = some d → v < n) ∧ ¬ core.heapEmpty⌝ *
      dijState st n W core
  post := fun (n, W, core) args ret =>
    ⨆ (st : ℕ),
      ⌜args = [st, n] ∧ ∃ v, core.IsMinUnsettled v ret⌝ *
      dijState st n W core

theorem dijMinKey_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some dijMinKey) :
    Meets w p f ((dijMinKeySpec w).withCost fun _ _ => dijQueryCost) := by
  refine meets_of_dijRaw_only
    (nOf := fun x => x.1) (WOf := fun x => x.2.1) (coreOf := fun x => x.2.2)
    (P := fun x args st => args = [st, x.1] ∧ st + dijStateSize x.1 < 2 ^ w ∧
      (∀ v d, x.2.2.tent v = some d → v < x.1) ∧ ¬ x.2.2.heapEmpty)
    (fun ⟨_, _, _⟩ _ => rfl) ?_
  sep_enter ⟨n, W, core⟩ with hfit hseen hne hrep
  have hfit' : st + 7 * n + 10 < 2 ^ w := by unfold dijStateSize at hfit; wr_omega
  have hsz_pos : 0 < raw.sz := Nat.pos_of_ne_zero fun h0 => hne ((hrep.heapEmpty_iff hseen).mp h0)
  have hsz_le : raw.sz ≤ n := hrep.heap_bij.sz_le
  have hal : raw.arr.length = n := hrep.heap_bij.arr_len
  have hdl : raw.dist.length = n := hrep.dist_len
  have hroot_eq : raw.arr.getD 0 0 = raw.arr[0]'(by wr_omega) :=
    List.getD_eq_getElem _ _ (by wr_omega)
  have hroot_lt : raw.arr[0]'(by wr_omega) < n := hroot_eq ▸ hrep.heap_bij.arr_lt 0 hsz_pos
  have hmin := hrep.isMinUnsettled_root hseen hsz_pos
  sep_apply dijRawAssn_eq st n core raw
  sep_run
  sep_apply (dijRawAssn_eq st n core raw).symm
  sep_apply dijRawAssn_le_dijState hrep
  sep_entail
  · simp only [dijQueryCost]; wr_omega
  · have hdg : raw.dist.getD (raw.arr.getD 0 0) 0 = raw.dist[v]'(by wr_omega) := by
      rw [hroot_eq, List.getD_eq_getElem _ _ (by wr_omega)]
      congr 1; exact hv.symm
    exact ⟨raw.arr.getD 0 0, hdg ▸ hmin⟩

theorem dijMinKey_meetsO {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some dijMinKey) :
    MeetsO w p f (dijMinKeySpec w) fun _ _ => 1 :=
  MeetsO.of_meets (dijMinKey_meets hp) ⟨dijQueryCost, fun _ => by dsimp only; wr_omega⟩

/-! ### `dijIsScanning`, `dijSettledCount`, `dijAccesses` -/

/-- Return `1` if a vertex is currently being scanned, else `0`. -/
wram_def dijIsScanning (st, n) {
  hdr := st + n + n + n + n + n + n + n
  return mem[hdr + 3]
}

def dijIsScanningSpec (w : ℕ) : Spec (ℕ × (ℕ → List (ℕ × ℕ)) × DijCore) where
  pre := fun (n, W, core) args =>
    ⨆ (st : ℕ), ⌜args = [st, n] ∧ st + dijStateSize n < 2 ^ w⌝ * dijState st n W core
  post := fun (n, W, core) args ret =>
    ⨆ (st : ℕ), ⌜args = [st, n] ∧ ret = if core.scanning then 1 else 0⌝ * dijState st n W core

theorem dijIsScanning_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some dijIsScanning) :
    Meets w p f ((dijIsScanningSpec w).withCost fun _ _ => dijQueryCost) := by
  refine meets_of_dijRaw_only
    (nOf := fun x => x.1) (WOf := fun x => x.2.1) (coreOf := fun x => x.2.2)
    (P := fun x args st => args = [st, x.1] ∧ st + dijStateSize x.1 < 2 ^ w)
    (fun ⟨_, _, _⟩ _ => rfl) ?_
  sep_enter ⟨n, W, core⟩ with hfit hrep
  have hfit' : st + 7 * n + 10 < 2 ^ w := by unfold dijStateSize at hfit; wr_omega
  sep_apply dijRawAssn_eq st n core raw
  sep_run
  sep_apply (dijRawAssn_eq st n core raw).symm
  sep_apply dijRawAssn_le_dijState hrep
  sep_entail
  · simp only [dijQueryCost]; wr_omega
  · have h3 : hdr + 3 - (st + 7 * n) = 3 := by wr_omega
    simp only [h3, dijHdr]; rfl

theorem dijIsScanning_meetsO {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some dijIsScanning) :
    MeetsO w p f (dijIsScanningSpec w) fun _ _ => 1 :=
  MeetsO.of_meets (dijIsScanning_meets hp) ⟨dijQueryCost, fun _ => by dsimp only; wr_omega⟩

/-- Return the number of settled vertices `core.sett.length`. -/
wram_def dijSettledCount (st, n) {
  hdr := st + n + n + n + n + n + n + n
  return mem[hdr + 1]
}

def dijSettledCountSpec (w : ℕ) : Spec (ℕ × (ℕ → List (ℕ × ℕ)) × DijCore) where
  pre := fun (n, W, core) args =>
    ⨆ (st : ℕ), ⌜args = [st, n] ∧ st + dijStateSize n < 2 ^ w⌝ * dijState st n W core
  post := fun (n, W, core) args ret =>
    ⨆ (st : ℕ), ⌜args = [st, n] ∧ ret = core.sett.length⌝ * dijState st n W core

theorem dijSettledCount_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some dijSettledCount) :
    Meets w p f ((dijSettledCountSpec w).withCost fun _ _ => dijQueryCost) := by
  refine meets_of_dijRaw_only
    (nOf := fun x => x.1) (WOf := fun x => x.2.1) (coreOf := fun x => x.2.2)
    (P := fun x args st => args = [st, x.1] ∧ st + dijStateSize x.1 < 2 ^ w)
    (fun ⟨_, _, _⟩ _ => rfl) ?_
  sep_enter ⟨n, W, core⟩ with hfit hrep
  have hfit' : st + 7 * n + 10 < 2 ^ w := by unfold dijStateSize at hfit; wr_omega
  sep_apply dijRawAssn_eq st n core raw
  sep_run
  sep_apply (dijRawAssn_eq st n core raw).symm
  sep_apply dijRawAssn_le_dijState hrep
  sep_entail
  · simp only [dijQueryCost]; wr_omega
  · have h1 : hdr + 1 - (st + 7 * n) = 1 := by wr_omega
    simp only [h1, dijHdr]; rfl

theorem dijSettledCount_meetsO {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some dijSettledCount) :
    MeetsO w p f (dijSettledCountSpec w) fun _ _ => 1 :=
  MeetsO.of_meets (dijSettledCount_meets hp) ⟨dijQueryCost, fun _ => by dsimp only; wr_omega⟩

/-- Return the total edge accesses `core.accesses` performed so far. -/
wram_def dijAccesses (st, n) {
  hdr := st + n + n + n + n + n + n + n
  return mem[hdr + 8]
}

def dijAccessesSpec (w : ℕ) : Spec (ℕ × (ℕ → List (ℕ × ℕ)) × DijCore) where
  pre := fun (n, W, core) args =>
    ⨆ (st : ℕ), ⌜args = [st, n] ∧ st + dijStateSize n < 2 ^ w⌝ * dijState st n W core
  post := fun (n, W, core) args ret =>
    ⨆ (st : ℕ), ⌜args = [st, n] ∧ ret = core.accesses⌝ * dijState st n W core

theorem dijAccesses_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some dijAccesses) :
    Meets w p f ((dijAccessesSpec w).withCost fun _ _ => dijQueryCost) := by
  refine meets_of_dijRaw_only
    (nOf := fun x => x.1) (WOf := fun x => x.2.1) (coreOf := fun x => x.2.2)
    (P := fun x args st => args = [st, x.1] ∧ st + dijStateSize x.1 < 2 ^ w)
    (fun ⟨_, _, _⟩ _ => rfl) ?_
  sep_enter ⟨n, W, core⟩ with hfit hrep
  have hfit' : st + 7 * n + 10 < 2 ^ w := by unfold dijStateSize at hfit; wr_omega
  sep_apply dijRawAssn_eq st n core raw
  sep_run
  sep_apply (dijRawAssn_eq st n core raw).symm
  sep_apply dijRawAssn_le_dijState hrep
  sep_entail
  · simp only [dijQueryCost]; wr_omega
  · have h8 : hdr + 8 - (st + 7 * n) = 8 := by wr_omega
    simp only [h8, dijHdr]; rfl

theorem dijAccesses_meetsO {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some dijAccesses) :
    MeetsO w p f (dijAccessesSpec w) fun _ _ => 1 :=
  MeetsO.of_meets (dijAccesses_meets hp) ⟨dijQueryCost, fun _ => by dsimp only; wr_omega⟩

/-! ### `dijSettledAt`, `dijDistAt`, `dijParAt` -/

/-- Return the `i`-th settled vertex (`i < core.sett.length`). -/
wram_def dijSettledAt (st, n, i) {
  a5 := st + n + n + n + n + n
  return mem[a5 + i]
}

def dijSettledAtSpec (w : ℕ) : Spec (ℕ × (ℕ → List (ℕ × ℕ)) × DijCore × ℕ) where
  pre := fun (n, W, core, i) args =>
    ⨆ (st : ℕ), ⌜args = [st, n, i] ∧ st + dijStateSize n < 2 ^ w ∧ i < core.sett.length⌝ *
      dijState st n W core
  post := fun (n, W, core, i) args ret =>
    ⨆ (st : ℕ), ⌜args = [st, n, i] ∧ ret = core.sett.getD i 0⌝ * dijState st n W core

theorem dijSettledAt_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some dijSettledAt) :
    Meets w p f ((dijSettledAtSpec w).withCost fun _ _ => dijQueryCost) := by
  refine meets_of_dijRaw_only
    (nOf := fun x => x.1) (WOf := fun x => x.2.1) (coreOf := fun x => x.2.2.1)
    (P := fun x args st => args = [st, x.1, x.2.2.2] ∧ st + dijStateSize x.1 < 2 ^ w ∧
      x.2.2.2 < x.2.2.1.sett.length)
    (fun ⟨_, _, _, _⟩ _ => rfl) ?_
  sep_enter ⟨n, W, core, i⟩ with hfit hi hrep
  have hfit' : st + 7 * n + 10 < 2 ^ w := by unfold dijStateSize at hfit; wr_omega
  have hsl : raw.settled.length = n := hrep.settled_len
  have hle : core.sett.length ≤ n := hrep.sett_le
  sep_apply dijRawAssn_eq st n core raw
  sep_run
  sep_apply (dijRawAssn_eq st n core raw).symm
  sep_apply dijRawAssn_le_dijState hrep
  sep_entail
  · simp only [dijQueryCost]; wr_omega
  · have hi5 : a5 + i - (st + 5 * n) = i := by wr_omega
    rw [← List.getD_eq_getElem _ 0 (by wr_omega), hi5, hrep.sett_vals i hi]

theorem dijSettledAt_meetsO {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some dijSettledAt) :
    MeetsO w p f (dijSettledAtSpec w) fun _ _ => 1 :=
  MeetsO.of_meets (dijSettledAt_meets hp) ⟨dijQueryCost, fun _ => by dsimp only; wr_omega⟩

/-- Return `dist[v]` for a seen vertex `v < n`. -/
wram_def dijDistAt (st, n, v) {
  return mem[st + v]
}

def dijDistAtSpec (w : ℕ) : Spec (ℕ × (ℕ → List (ℕ × ℕ)) × DijCore × ℕ × ℕ) where
  pre := fun (n, W, core, v, d) args =>
    ⨆ (st : ℕ), ⌜args = [st, n, v] ∧ st + dijStateSize n < 2 ^ w ∧ v < n ∧
      core.tent v = some d⌝ * dijState st n W core
  post := fun (n, W, core, v, d) args ret =>
    ⨆ (st : ℕ), ⌜args = [st, n, v] ∧ ret = d⌝ * dijState st n W core

theorem dijDistAt_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some dijDistAt) :
    Meets w p f ((dijDistAtSpec w).withCost fun _ _ => dijQueryCost) := by
  refine meets_of_dijRaw_only
    (nOf := fun x => x.1) (WOf := fun x => x.2.1) (coreOf := fun x => x.2.2.1)
    (P := fun x args st => args = [st, x.1, x.2.2.2.1] ∧ st + dijStateSize x.1 < 2 ^ w ∧
      x.2.2.2.1 < x.1 ∧ x.2.2.1.tent x.2.2.2.1 = some x.2.2.2.2)
    (fun ⟨_, _, _, _, _⟩ _ => rfl) ?_
  sep_enter ⟨n, W, core, v, d⟩ with hfit hv htv hrep
  have hfit' : st + 7 * n + 10 < 2 ^ w := by unfold dijStateSize at hfit; wr_omega
  have hdl : raw.dist.length = n := hrep.dist_len
  have hd_eq : raw.dist.getD v 0 = d := by
    by_cases hvs : v ∈ core.sett
    · exact (hrep.settled_spec v hv d htv hvs).2.1
    · exact (hrep.queued_spec v hv d htv hvs).2.1
  sep_apply dijRawAssn_eq st n core raw
  sep_run
  sep_apply (dijRawAssn_eq st n core raw).symm
  sep_apply dijRawAssn_le_dijState hrep
  sep_entail
  · simp only [dijQueryCost]; wr_omega
  · rw [← List.getD_eq_getElem _ 0 (by wr_omega), hd_eq]

theorem dijDistAt_meetsO {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some dijDistAt) :
    MeetsO w p f (dijDistAtSpec w) fun _ _ => 1 :=
  MeetsO.of_meets (dijDistAt_meets hp) ⟨dijQueryCost, fun _ => by dsimp only; wr_omega⟩

/-- Return `par[v]` for a seen vertex `v < n`. -/
wram_def dijParAt (st, n, v) {
  return mem[st + n + v]
}

def dijParAtSpec (w : ℕ) : Spec (ℕ × (ℕ → List (ℕ × ℕ)) × DijCore × ℕ) where
  pre := fun (n, W, core, v) args =>
    ⨆ (st : ℕ), ⌜args = [st, n, v] ∧ st + dijStateSize n < 2 ^ w ∧ v < n ∧
      core.tent v ≠ none⌝ * dijState st n W core
  post := fun (n, W, core, v) args ret =>
    ⨆ (st : ℕ), ⌜args = [st, n, v] ∧ ret = core.par v⌝ * dijState st n W core

theorem dijParAt_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some dijParAt) :
    Meets w p f ((dijParAtSpec w).withCost fun _ _ => dijQueryCost) := by
  refine meets_of_dijRaw_only
    (nOf := fun x => x.1) (WOf := fun x => x.2.1) (coreOf := fun x => x.2.2.1)
    (P := fun x args st => args = [st, x.1, x.2.2.2] ∧ st + dijStateSize x.1 < 2 ^ w ∧
      x.2.2.2 < x.1 ∧ x.2.2.1.tent x.2.2.2 ≠ none)
    (fun ⟨_, _, _, _⟩ _ => rfl) ?_
  sep_enter ⟨n, W, core, v⟩ with hfit hv htv hrep
  have hfit' : st + 7 * n + 10 < 2 ^ w := by unfold dijStateSize at hfit; wr_omega
  have hpl : raw.par.length = n := hrep.par_len
  obtain ⟨d, hd⟩ : ∃ d, core.tent v = some d := Option.ne_none_iff_exists'.mp htv
  have hp_eq : raw.par.getD v 0 = core.par v := by
    by_cases hvs : v ∈ core.sett
    · exact (hrep.settled_spec v hv d hd hvs).2.2.1
    · exact (hrep.queued_spec v hv d hd hvs).2.2.1
  sep_apply dijRawAssn_eq st n core raw
  sep_run
  sep_apply (dijRawAssn_eq st n core raw).symm
  sep_apply dijRawAssn_le_dijState hrep
  sep_entail
  · simp only [dijQueryCost]; wr_omega
  · rw [← List.getD_eq_getElem _ 0 (by wr_omega), hp_eq]

theorem dijParAt_meetsO {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some dijParAt) :
    MeetsO w p f (dijParAtSpec w) fun _ _ => 1 :=
  MeetsO.of_meets (dijParAt_meets hp) ⟨dijQueryCost, fun _ => by dsimp only; wr_omega⟩

end NegSSSP.Dijkstra
