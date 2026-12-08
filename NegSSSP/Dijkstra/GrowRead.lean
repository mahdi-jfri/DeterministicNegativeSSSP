module

public import NegSSSP.Dijkstra.GrowAbstract
public import NegSSSP.Dijkstra.GrowStep
public import NegSSSP.Dijkstra.Cleanup

/-!
# Reading finished balls, SPT parents, and dual cleanup (`GrowRead.lean`)

This file implements the result-reading and cleanup procedures for Section 4.2 ball growing:

* `dijGrowRead (sctP, satP, datP, patP) (st, md, n, d, bufBall, bufPrev, bufPar)`:
  for a finished growing side (`gs.done = true`, at stopping index `i = stopOut` or `stopIn`),
  scans the `ns = |ball(i)|` settled vertices in `O(|ball(i)| + 1)` time (no `O(n)` term), writing:
  - `bufBall[0 .. ns - 1]`: duplicate-free vertex list `ballList` of `ball(i)`;
  - `bufPar[0 .. ns - 1]`: parent list `parList` aligned with `ballList` (`parList[k] = par (ballList[k])`);
  - `bufPrev[0 .. cnt - 1]`: duplicate-free vertex list `prevList` of `ball(i - 1)` (vertices at
    distance `≤ (i - 1) * d`), returning `cnt = |ball(i - 1)| ≤ ns`.
  Together with `growRead_isSPT_out` and `growRead_isSPT_in`, any parent function matching
  `(ballList, parList)` (as well as `gs.core.par` directly) satisfies
  `(G.induce B^out).IsSPT u par` (out-side) and `((G.induce B^in).reverse).IsSPT u par` (in-side),
  matching `PathCoverChoices`.

* `dijGrowCleanup (clnP) (st1, st2, md, n)`:
  cleans up both `dijState` blocks and zeroes the 6-word metadata block `md` in
  `O(seenCard n core1 + seenCard n core2 + 1)` time (at most `O(core1.accesses + core2.accesses + 1)`,
  no `O(n)` term), restoring all three blocks to all zeros.
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace NegSSSP.Dijkstra

open NegSSSP NegSSSP.PathCover

/-! ### Prefix list helpers for `dijGrowRead` -/

/-- Prefix of `src` copied into `dst` over positions `0 .. k - 1`. -/
def copyPrefix (src dst : List ℕ) (k : ℕ) : List ℕ :=
  src.take k ++ dst.drop k

@[simp, sep_len]
theorem length_copyPrefix {src dst : List ℕ} {k : ℕ}
    (hk : k ≤ src.length) (hlen : src.length = dst.length) :
    (copyPrefix src dst k).length = dst.length := by
  simp [copyPrefix]; omega

theorem copyPrefix_zero (src dst : List ℕ) : copyPrefix src dst 0 = dst := by
  simp [copyPrefix]

theorem copyPrefix_full {src dst : List ℕ} (hlen : src.length = dst.length) :
    copyPrefix src dst src.length = src := by
  simp [copyPrefix, hlen]

theorem copyPrefix_set {src dst : List ℕ} {k : ℕ}
    (hk : k < src.length) (hlen : src.length = dst.length) :
    (copyPrefix src dst k).set k (src.getD k 0) = copyPrefix src dst (k + 1) := by
  refine List.ext_getElem (by simp [copyPrefix]; omega) fun j hj1 hj2 => ?_
  simp only [List.length_set, length_copyPrefix (le_of_lt hk) hlen] at hj1
  by_cases hjk : j = k
  · subst hjk
    rw [List.getElem_set_self, List.getD_eq_getElem _ _ hk]
    simp only [copyPrefix, List.getElem_append_left (by simp; omega : j < (src.take (j + 1)).length),
      List.getElem_take]
  · rw [List.getElem_set_ne (Ne.symm hjk)]
    by_cases hlt : j < k
    · simp only [copyPrefix,
        List.getElem_append_left (by simp; omega : j < (src.take k).length),
        List.getElem_append_left (by simp; omega : j < (src.take (k + 1)).length),
        List.getElem_take]
    · have hgt : k + 1 ≤ j := by omega
      have hlen1 : (src.take k).length = k := by simp; omega
      have hlen2 : (src.take (k + 1)).length = k + 1 := by simp; omega
      simp only [copyPrefix,
        List.getElem_append_right (by omega : (src.take k).length ≤ j),
        List.getElem_append_right (by omega : (src.take (k + 1)).length ≤ j),
        List.getElem_drop, hlen1, hlen2]
      congr 1; omega

/-- Prefix of filtered inner-ball vertices written into `dst` over `0 .. cnt - 1`. -/
def filtPrefix (l dst : List ℕ) (p : ℕ → Bool) (k : ℕ) : List ℕ :=
  let pref := (l.take k).filter p
  pref ++ dst.drop pref.length

theorem filter_take_length_le (l : List ℕ) (p : ℕ → Bool) (k : ℕ) :
    ((l.take k).filter p).length ≤ l.length := by
  exact le_trans (List.length_filter_le _ _) (by simp)

@[simp, sep_len]
theorem length_filtPrefix {l dst : List ℕ} {p : ℕ → Bool} {k : ℕ} (hlen : l.length = dst.length) :
    (filtPrefix l dst p k).length = dst.length := by
  have hle := filter_take_length_le l p k
  simp [filtPrefix]; omega

theorem filtPrefix_zero (l dst : List ℕ) (p : ℕ → Bool) : filtPrefix l dst p 0 = dst := by
  simp [filtPrefix]

theorem filtPrefix_full (l dst : List ℕ) (p : ℕ → Bool) :
    filtPrefix l dst p l.length = l.filter p ++ dst.drop (l.filter p).length := by
  simp [filtPrefix]

theorem filter_take_succ (l : List ℕ) (p : ℕ → Bool) {k : ℕ} (hk : k < l.length) :
    (l.take (k + 1)).filter p =
      if p (l.getD k 0) then (l.take k).filter p ++ [l.getD k 0] else (l.take k).filter p := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.filter_append,
    List.filter_cons, List.filter_nil, List.getD_eq_getElem _ _ hk]
  split_ifs <;> simp

theorem filtPrefix_step_true {l dst : List ℕ} {p : ℕ → Bool} {k : ℕ}
    (hk : k < l.length) (hlen : l.length = dst.length) (hp : p (l.getD k 0) = true) :
    (filtPrefix l dst p k).set ((l.take k).filter p).length (l.getD k 0) =
      filtPrefix l dst p (k + 1) := by
  set pref := (l.take k).filter p with hpref_def
  have hlt_k : pref.length ≤ k := le_trans (List.length_filter_le _ _) (by simp)
  have hpref_succ : (l.take (k + 1)).filter p = pref ++ [l.getD k 0] := by
    rw [filter_take_succ l p hk, hp]; simp [hpref_def]
  refine List.ext_getElem (by rw [List.length_set, length_filtPrefix hlen, length_filtPrefix hlen])
    fun j hj1 hj2 => ?_
  simp only [List.length_set, length_filtPrefix hlen] at hj1
  by_cases hjp : j = pref.length
  · subst hjp
    rw [List.getElem_set_self]
    simp only [filtPrefix, hpref_succ,
      List.getElem_append_left (by simp : pref.length < (pref ++ [l.getD k 0]).length),
      List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton]
  · rw [List.getElem_set_ne (Ne.symm hjp)]
    by_cases hlt : j < pref.length
    · simp only [filtPrefix, hpref_succ, ← hpref_def,
        List.getElem_append_left hlt,
        List.getElem_append_left (by simp; omega : j < (pref ++ [l.getD k 0]).length)]
    · have hgt : pref.length + 1 ≤ j := by omega
      simp only [filtPrefix, hpref_succ, ← hpref_def,
        List.getElem_append_right (by omega : pref.length ≤ j),
        List.getElem_append_right (by simp; omega : (pref ++ [l.getD k 0]).length ≤ j),
        List.getElem_drop, List.length_append, List.length_singleton]
      congr 1; omega

theorem filtPrefix_step_false {l dst : List ℕ} {p : ℕ → Bool} {k : ℕ}
    (hk : k < l.length) (hp : p (l.getD k 0) = false) :
    filtPrefix l dst p (k + 1) = filtPrefix l dst p k := by
  simp only [filtPrefix, filter_take_succ l p hk, hp, Bool.false_eq_true, ↓reduceIte]

/-! ### `dijGrowRead`: extract `ball(i)`, `ball(i - 1)`, and SPT parents in `O(|ball(i)| + 1)` -/

/-- Read the finished ball `ball(i)` into `bufBall`, its SPT parents into `bufPar`, and the
inner ball `ball(i - 1)` into `bufPrev`, returning `|ball(i - 1)|`. -/
wram_def dijGrowRead (sctP satP datP patP : ℕ) (st, md, n, d, bufBall, bufPrev, bufPar) {
  idx := mem[md + 0]
  im1 := idx - 1
  rPrev := im1 * d
  ns := sctP(st, n)
  cnt := 0
  for k in 0 .. ns {
    v := satP(st, n, k)
    mem[bufBall + k] := v
    pv := patP(st, n, v)
    mem[bufPar + k] := pv
    dv := datP(st, n, v)
    if rPrev < dv {
      x := 0
    } else {
      mem[bufPrev + cnt] := v
      cnt := cnt + 1
    }
  }
  return cnt
}

/-- Precondition facts for `dijGrowRead` on a finished growing side. -/
def GrowReadPre (w : ℕ) (G : Graph) (W : ℕ → List (ℕ × ℕ)) (A : Finset ℕ)
    (u d a b : ℕ) (gs : GrowSide) (initBall initPrev initPar : List ℕ)
    (st md bufBall bufPrev bufPar : ℕ) : Prop :=
  st + dijStateSize G.n < 2 ^ w ∧
  md + 3 < 2 ^ w ∧
  G.n * G.maxWeight + 2 * d + 2 < 2 ^ w ∧
  GrowSideInv G W A u d a b gs ∧
  gs.done = true ∧
  initBall.length = gs.core.sett.length ∧
  initPrev.length = gs.core.sett.length ∧
  initPar.length = gs.core.sett.length ∧
  bufBall + gs.core.sett.length < 2 ^ w ∧
  bufPrev + gs.core.sett.length < 2 ^ w ∧
  bufPar + gs.core.sett.length < 2 ^ w

/-- Postcondition facts for `dijGrowRead` (out-side form; see `growRead_post_in` for in-side). -/
def GrowReadPost (G : Graph) (A : Finset ℕ) (u d a b : ℕ) (gs : GrowSide)
    (ballList prevList parList : List ℕ) (ret : ℕ) : Prop :=
  let Bout := outBall G A u (d : ℝ) (stopOut G A u d a b)
  let BoutPrev := outBall G A u (d : ℝ) (stopOut G A u d a b - 1)
  ballList = gs.core.sett ∧
  ballList.Nodup ∧
  ballList.toFinset = Bout ∧
  ballList.length = Bout.card ∧
  prevList.Nodup ∧
  prevList.toFinset = BoutPrev ∧
  prevList.length = ret ∧
  ret = BoutPrev.card ∧
  ret ≤ ballList.length ∧
  parList = gs.core.sett.map gs.core.par ∧
  parList.length = ballList.length ∧
  (∀ k < ballList.length, parList.getD k 0 = gs.core.par (ballList.getD k 0)) ∧
  (G.induce Bout).IsSPT u gs.core.par ∧
  (∀ par' : ℕ → ℕ, (∀ k < ballList.length, par' (ballList.getD k 0) = parList.getD k 0) →
    (G.induce Bout).IsSPT u par')

/-- Specification of `dijGrowRead`. -/
def dijGrowReadSpec (w : ℕ) :
    Spec (Graph × (ℕ → List (ℕ × ℕ)) × Finset ℕ × ℕ × ℕ × ℕ × ℕ × GrowSide ×
      List ℕ × List ℕ × List ℕ) where
  pre := fun (G, W, A, u, d, a, b, gs, initBall, initPrev, initPar) args =>
    ⨆ (st : ℕ) (md : ℕ) (bufBall : ℕ) (bufPrev : ℕ) (bufPar : ℕ),
      ⌜args = [st, md, G.n, d, bufBall, bufPrev, bufPar] ∧
        GrowReadPre w G W A u d a b gs initBall initPrev initPar st md bufBall bufPrev bufPar⌝ *
      dijState st G.n W gs.core *
      Assn.list md (growMeta gs) *
      Assn.list bufBall initBall *
      Assn.list bufPrev initPrev *
      Assn.list bufPar initPar
  post := fun (G, W, A, u, d, a, b, gs, _initBall, _initPrev, _initPar) args ret =>
    ⨆ (st : ℕ) (md : ℕ) (bufBall : ℕ) (bufPrev : ℕ) (bufPar : ℕ)
      (ballList : List ℕ) (prevList : List ℕ) (parList : List ℕ),
      ⌜args = [st, md, G.n, d, bufBall, bufPrev, bufPar] ∧
        GrowReadPost G A u d a b gs ballList prevList parList ret⌝ *
      dijState st G.n W gs.core *
      Assn.list md (growMeta gs) *
      Assn.list bufBall ballList *
      Assn.list bufPrev prevList *
      Assn.block (bufPrev + prevList.length) (ballList.length - prevList.length) *
      Assn.list bufPar parList

/-- Cost of `dijGrowRead`: `O(|ball(stopOut)| + 1)` with no `O(n)` term. -/
noncomputable def dijGrowReadCost (G : Graph) (A : Finset ℕ) (u d a b : ℕ) : ℕ :=
  (3 * dijQueryCost + 100) * (outBall G A u (d : ℝ) (stopOut G A u d a b)).card +
    dijQueryCost + 100

theorem dijGrowRead_meets {w : ℕ} {p : Program} {f sctP satP datP patP : ℕ}
    (hp : p.procs[f]? = some (dijGrowRead sctP satP datP patP))
    (hsct : Meets w p sctP ((dijSettledCountSpec w).withCost fun _ _ => dijQueryCost))
    (hsat : Meets w p satP ((dijSettledAtSpec w).withCost fun _ _ => dijQueryCost))
    (hdat : Meets w p datP ((dijDistAtSpec w).withCost fun _ _ => dijQueryCost))
    (hpat : Meets w p patP ((dijParAtSpec w).withCost fun _ _ => dijQueryCost)) :
    Meets w p f ((dijGrowReadSpec w).withCost fun x _ =>
      dijGrowReadCost x.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1) := by
  sep_enter ⟨G, W, A, u, d, a, b, gs, initBall, initPrev, initPar⟩ with hpre
  obtain ⟨hfit, hmd, hrad_fit, hgs, hdone, hlb, hlp, hlpar, hbb, hbp, hbpar⟩ := hpre
  have h1w : 1 < 2 ^ w := by unfold dijStateSize at hfit; wr_omega
  have hidx_eq : gs.idx = stopOut G A u d a b := (hgs.done_spec hdone).1
  have hidx_ge1 : 1 ≤ gs.idx := by rw [hidx_eq]; exact one_le_stopOut G A u d a b
  have hstop_mul := stopOut_mul_d_le hgs.dij.nonneg A u d a b hgs.ab_le
  have hsub_nm : (G.n - 1) * G.maxWeight ≤ G.n * G.maxWeight :=
    Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have hrprev_lt : (gs.idx - 1) * d < 2 ^ w := by
    have h1 : (gs.idx - 1) * d ≤ stopOut G A u d a b * d :=
      Nat.mul_le_mul_right d (by rw [hidx_eq]; exact Nat.sub_le _ _)
    wr_omega
  have hsett_eq : gs.core.sett.toFinset = outBall G A u (d : ℝ) (stopOut G A u d a b) :=
    hgs.done_sett_eq hdone
  have hns_card : gs.core.sett.length = (outBall G A u (d : ℝ) (stopOut G A u d a b)).card := by
    rw [← hsett_eq, List.toFinset_card_of_nodup hgs.dij.sett_nodup]
  let pred : ℕ → Bool := fun v => decide ((gs.core.tent v).getD 0 ≤ (gs.idx - 1) * d)
  let parSrc : List ℕ := gs.core.sett.map gs.core.par
  have hparSrc_len : parSrc.length = gs.core.sett.length := List.length_map _
  -- Load `idx`, compute `im1 := idx - 1`, `rPrev := im1 * d`, call `dijSettledCount`, `cnt := 0`
  sep_step
  have hidx0 : idx = gs.idx := by simpa [growMeta] using hidx
  subst hidx0
  sep_step
  subst him1
  sep_step
  subst hrPrev
  sep_step from (G.n, W, gs.core)
  subst hns
  sep_step
  -- Rewrite initial buffers into `copyPrefix` / `filtPrefix` at `k = 0`
  sep_apply (congrArg (Assn.list bufBall) (copyPrefix_zero gs.core.sett initBall)).symm
  sep_apply (congrArg (Assn.list bufPar) (copyPrefix_zero parSrc initPar)).symm
  sep_apply (congrArg (Assn.list bufPrev) (filtPrefix_zero gs.core.sett initPrev pred)).symm
  -- Scan `k = 0 .. gs.core.sett.length - 1`
  sep_for (fun k (q : ℕ × ℕ × ℕ × ℕ) =>
    (⟨[st, md, G.n, d, bufBall, bufPrev, bufPar, gs.idx, gs.idx - 1, (gs.idx - 1) * d,
        gs.core.sett.length, ((gs.core.sett.take k).filter pred).length,
        k, q.1, q.2.1, q.2.2.1, q.2.2.2],
      True,
      (((3 * dijQueryCost + 80) * (gs.core.sett.length - k) + 40 : ℕ) : ℤ),
      [dijState st G.n W gs.core,
       Assn.list md (growMeta gs),
       Assn.list bufBall (copyPrefix gs.core.sett initBall k),
       Assn.list bufPrev (filtPrefix gs.core.sett initPrev pred k),
       Assn.list bufPar (copyPrefix parSrc initPar k)]⟩ : SInv))
    with ⟨vR, pvR, dvR, xR⟩
  · -- Loop body (`k < gs.core.sett.length`)
    have hv_mem : gs.core.sett.getD k 0 ∈ gs.core.sett := by
      rw [List.getD_eq_getElem _ _ hhi]; exact List.getElem_mem hhi
    have hv_lt : gs.core.sett.getD k 0 < G.n := hgs.dij.sett_lt _ hv_mem
    obtain ⟨dv0, htv0, -, -⟩ := hgs.dij.sett_tent _ hv_mem
    have htv_ne : gs.core.tent (gs.core.sett.getD k 0) ≠ none := by rw [htv0]; simp
    have hcnt_le : ((gs.core.sett.take k).filter pred).length ≤ k :=
      le_trans (List.length_filter_le _ _) (by simp)
    have hlen_b : (copyPrefix gs.core.sett initBall k).length = gs.core.sett.length := by
      rw [length_copyPrefix (le_of_lt hhi) hlb.symm, hlb]
    have hlen_p : (copyPrefix parSrc initPar k).length = gs.core.sett.length := by
      rw [length_copyPrefix (by rw [hparSrc_len]; exact le_of_lt hhi) (by rw [hparSrc_len, hlpar]), hlpar]
    have hlen_pr : (filtPrefix gs.core.sett initPrev pred k).length = gs.core.sett.length := by
      rw [length_filtPrefix hlp.symm, hlp]
    -- `v := satP(st, n, k)`
    sep_step from (G.n, W, gs.core, k)
    -- `mem[bufBall + k] := v`
    sep_step
    -- `pv := patP(st, n, v)`
    sep_step from (G.n, W, gs.core, gs.core.sett.getD k 0)
    -- `mem[bufPar + k] := pv`
    sep_step
    -- `dv := datP(st, n, v)`
    sep_step from (G.n, W, gs.core, gs.core.sett.getD k 0, dv0)
    have hball_step : (copyPrefix gs.core.sett initBall k).set k (gs.core.sett.getD k 0) =
        copyPrefix gs.core.sett initBall (k + 1) :=
      copyPrefix_set hhi hlb.symm
    have hpar_get : parSrc.getD k 0 = gs.core.par (gs.core.sett.getD k 0) := by
      rw [List.getD_eq_getElem _ _ (by rw [hparSrc_len]; exact hhi),
        List.getD_eq_getElem _ _ hhi]
      simp [parSrc]
    have hpar_step : (copyPrefix parSrc initPar k).set k (gs.core.par (gs.core.sett.getD k 0)) =
        copyPrefix parSrc initPar (k + 1) := by
      rw [← hpar_get]
      exact copyPrefix_set (by rw [hparSrc_len]; exact hhi) (by rw [hparSrc_len, hlpar])
    sep_step
    · -- `rPrev < dv`: `pred v = false`
      have hpf : pred (gs.core.sett.getD k 0) = false := by
        simp only [pred, htv0, Option.getD_some, decide_eq_false_iff_not, not_le]
        exact hcond
      have hlen_next : ((gs.core.sett.take (k + 1)).filter pred).length =
          ((gs.core.sett.take k).filter pred).length := by
        rw [filter_take_succ gs.core.sett pred hhi, hpf]; simp
      sep_apply (congrArg (Assn.list bufBall) hball_step)
      sep_apply (congrArg (Assn.list bufPar) hpar_step)
      sep_apply (congrArg (Assn.list bufPrev) (filtPrefix_step_false hhi hpf)).symm
      sep_run
    · -- `dv ≤ rPrev`: `pred v = true`
      have hpt : pred (gs.core.sett.getD k 0) = true := by
        simp only [pred, htv0, Option.getD_some, decide_eq_true_eq]
        wr_omega
      have hlen_next : ((gs.core.sett.take (k + 1)).filter pred).length =
          ((gs.core.sett.take k).filter pred).length + 1 := by
        rw [filter_take_succ gs.core.sett pred hhi, hpt]; simp
      have hprev_step : (filtPrefix gs.core.sett initPrev pred k).set
            ((gs.core.sett.take k).filter pred).length (gs.core.sett.getD k 0) =
          filtPrefix gs.core.sett initPrev pred (k + 1) :=
        filtPrefix_step_true hhi hlp.symm hpt
      sep_step
      sep_apply (congrArg (Assn.list bufBall) hball_step)
      sep_apply (congrArg (Assn.list bufPar) hpar_step)
      sep_apply (congrArg (Assn.list bufPrev) hprev_step)
      sep_run
  · -- Loop exit (`k = gs.core.sett.length`)
    let prevList := gs.core.sett.filter pred
    have htake_all : gs.core.sett.take gs.core.sett.length = gs.core.sett := List.take_length
    have hcnt_eq : ((gs.core.sett.take gs.core.sett.length).filter pred).length = prevList.length := by
      rw [htake_all]
    have hball_done : copyPrefix gs.core.sett initBall gs.core.sett.length = gs.core.sett :=
      copyPrefix_full hlb.symm
    have hpar_done : copyPrefix parSrc initPar gs.core.sett.length = parSrc := by
      have h1 : parSrc.length = gs.core.sett.length := hparSrc_len
      rw [← h1]; exact copyPrefix_full (by rw [h1, hlpar])
    have hprev_done : filtPrefix gs.core.sett initPrev pred gs.core.sett.length =
        prevList ++ initPrev.drop prevList.length :=
      filtPrefix_full gs.core.sett initPrev pred
    have htail_len : (initPrev.drop prevList.length).length =
        gs.core.sett.length - prevList.length := by
      rw [List.length_drop, hlp]
    sep_apply (congrArg (Assn.list bufBall) hball_done)
    sep_apply (congrArg (Assn.list bufPar) hpar_done)
    sep_apply (congrArg (Assn.list bufPrev) hprev_done)
    sep_apply (Assn.list_append bufPrev prevList (initPrev.drop prevList.length))
    sep_apply (Assn.list_le_block (a := bufPrev + prevList.length) htail_len)
    obtain ⟨hprev_nd, hprev_fin⟩ := hgs.prevBall_filter hdone
    have hprev_card : prevList.length = (outBall G A u (d : ℝ) (stopOut G A u d a b - 1)).card := by
      rw [← hprev_fin, List.toFinset_card_of_nodup hprev_nd]
    have hprev_le : prevList.length ≤ gs.core.sett.length := List.length_filter_le _ _
    have hpar_get_all : ∀ k < gs.core.sett.length,
        parSrc.getD k 0 = gs.core.par (gs.core.sett.getD k 0) := fun k hk => by
      rw [List.getD_eq_getElem _ _ (by rw [hparSrc_len]; exact hk), List.getD_eq_getElem _ _ hk]
      simp [parSrc]
    have hspt_core : (G.induce (outBall G A u (d : ℝ) (stopOut G A u d a b))).IsSPT u gs.core.par :=
      hgs.isSPT_out hdone fun _ _ => rfl
    have hspt_congr : ∀ par' : ℕ → ℕ,
        (∀ k < gs.core.sett.length, par' (gs.core.sett.getD k 0) = parSrc.getD k 0) →
        (G.induce (outBall G A u (d : ℝ) (stopOut G A u d a b))).IsSPT u par' := by
      intro par' hagree
      refine hgs.isSPT_out hdone fun v hv => ?_
      obtain ⟨k, hk, hvk⟩ := List.getElem_of_mem hv
      have h1 := hagree k hk
      rw [List.getD_eq_getElem _ _ hk, hvk] at h1
      rw [h1, hpar_get_all k hk, List.getD_eq_getElem _ _ hk, hvk]
    have hpost : GrowReadPost G A u d a b gs gs.core.sett prevList parSrc prevList.length :=
      ⟨rfl, hgs.dij.sett_nodup, hsett_eq, hns_card, hprev_nd, hprev_fin, rfl, hprev_card,
        hprev_le, rfl, hparSrc_len, hpar_get_all, hspt_core, hspt_congr⟩
    rw [hcnt_eq]
    sep_run
  · -- Entry cost
    simp only [dijGrowReadCost, hns_card, Nat.sub_zero]
    push_cast; simp only [dijQueryCost]; wr_omega

theorem dijGrowRead_meetsO {w : ℕ} {p : Program} {f sctP satP datP patP : ℕ}
    (hp : p.procs[f]? = some (dijGrowRead sctP satP datP patP))
    (hsct : Meets w p sctP ((dijSettledCountSpec w).withCost fun _ _ => dijQueryCost))
    (hsat : Meets w p satP ((dijSettledAtSpec w).withCost fun _ _ => dijQueryCost))
    (hdat : Meets w p datP ((dijDistAtSpec w).withCost fun _ _ => dijQueryCost))
    (hpat : Meets w p patP ((dijParAtSpec w).withCost fun _ _ => dijQueryCost)) :
    MeetsO w p f (dijGrowReadSpec w) fun x _ =>
      (outBall x.1 x.2.2.1 x.2.2.2.1 (x.2.2.2.2.1 : ℝ)
        (stopOut x.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1)).card + 1 :=
  MeetsO.of_meets (dijGrowRead_meets hp hsct hsat hdat hpat)
    ⟨3 * dijQueryCost + 80 + dijQueryCost + 80, fun x => by
      dsimp only [dijGrowReadCost]; nlinarith⟩

/-- In-side specialization of `GrowReadPost`: when `dijGrowRead` runs on the finished in-side
(on `G.reverse`), `ballList` is `inBall G A u d (stopIn ...)`, `prevList` is
`inBall G A u d (stopIn ... - 1)`, and `gs.core.par` (and any `par'` matching `(ballList, parList)`)
is an SPT of `(G.induce (inBall ...)).reverse` from `u`, matching `PathCoverChoices`. -/
theorem growRead_post_in {G : Graph} (hv : G.IsValid) {A : Finset ℕ} {u d a b ret : ℕ}
    {gs : GrowSide} {ballList prevList parList : List ℕ}
    (hpost : GrowReadPost G.reverse A u d a b gs ballList prevList parList ret) :
    let Bin := inBall G A u (d : ℝ) (stopIn G A u d a b)
    let BinPrev := inBall G A u (d : ℝ) (stopIn G A u d a b - 1)
    ballList.Nodup ∧ ballList.toFinset = Bin ∧ ballList.length = Bin.card ∧
    prevList.Nodup ∧ prevList.toFinset = BinPrev ∧ prevList.length = ret ∧
    ret = BinPrev.card ∧
    ((G.induce Bin).reverse).IsSPT u gs.core.par ∧
    (∀ par' : ℕ → ℕ, (∀ k < ballList.length, par' (ballList.getD k 0) = parList.getD k 0) →
      ((G.induce Bin).reverse).IsSPT u par') := by
  dsimp only [GrowReadPost] at hpost
  rw [stopOut_reverse hv, outBall_reverse hv, outBall_reverse hv, Graph.reverse_induce] at hpost
  exact ⟨hpost.2.1, hpost.2.2.1, hpost.2.2.2.1, hpost.2.2.2.2.1, hpost.2.2.2.2.2.1,
    hpost.2.2.2.2.2.2.1, hpost.2.2.2.2.2.2.2.1, hpost.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hpost.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-! ### `dijGrowCleanup`: dual-state + metadata local cleanup -/

/-- Seen vertex count is at most `core.accesses + 1` (so cleanup runs in `O(accesses + 1)`). -/
theorem seenCard_le_accesses_add_one {G : Graph} {W : ℕ → List (ℕ × ℕ)} {extraDeg : ℕ → ℕ}
    {A : Finset ℕ} {u : ℕ} {core : DijCore} (h : DijInv G W extraDeg A u core) :
    seenCard G.n core ≤ core.accesses + 1 := by
  have hsc := h.seen_card
  unfold seenCard
  have heq : ((Finset.range G.n).filter fun v => core.tent v ≠ none).card =
      ((Finset.range G.n).filter fun v => core.tent v ≠ none).card := rfl
  omega

/-- Clean up both Dijkstra state blocks (`st1`, `st2`) and the 6-word metadata block `md`,
restoring all three blocks to all zeros in `O(seenCard n core1 + seenCard n core2 + 1)` time. -/
wram_def dijGrowCleanup (clnP : ℕ) (st1, st2, md, n) {
  x := clnP(st1, n)
  x := clnP(st2, n)
  mem[md + 0] := 0
  mem[md + 1] := 0
  mem[md + 2] := 0
  mem[md + 3] := 0
  mem[md + 4] := 0
  mem[md + 5] := 0
  return 0
}

/-- Specification of `dijGrowCleanup`. -/
def dijGrowCleanupSpec (w : ℕ) :
    Spec (ℕ × (ℕ → List (ℕ × ℕ)) × (ℕ → List (ℕ × ℕ)) × DijCore × DijCore × List ℕ) where
  pre := fun (n, W1, W2, core1, core2, mdL) args =>
    ⨆ (st1 : ℕ) (st2 : ℕ) (md : ℕ),
      ⌜args = [st1, st2, md, n] ∧
        st1 + dijStateSize n < 2 ^ w ∧
        st2 + dijStateSize n < 2 ^ w ∧
        md + 6 < 2 ^ w ∧
        mdL.length = 6 ∧
        core1.sett.Nodup ∧ (∀ v ∈ core1.sett, v < n ∧ core1.tent v ≠ none) ∧
        core2.sett.Nodup ∧ (∀ v ∈ core2.sett, v < n ∧ core2.tent v ≠ none)⌝ *
      dijState st1 n W1 core1 *
      dijState st2 n W2 core2 *
      Assn.list md mdL
  post := fun (n, _W1, _W2, _core1, _core2, _mdL) args ret =>
    ⨆ (st1 : ℕ) (st2 : ℕ) (md : ℕ),
      ⌜args = [st1, st2, md, n] ∧ ret = 0⌝ *
      Assn.list st1 (List.replicate (dijStateSize n) 0) *
      Assn.list st2 (List.replicate (dijStateSize n) 0) *
      Assn.list md (List.replicate 6 0)

def dijGrowCleanupCost (s1 s2 : ℕ) : ℕ :=
  dijCleanupCost s1 + dijCleanupCost s2 + 80

private theorem set_six_zeros {l : List ℕ} (hl : l.length = 6) :
    (((((l.set 0 0).set 1 0).set 2 0).set 3 0).set 4 0).set 5 0 = List.replicate 6 0 := by
  rcases l with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | _⟩⟩⟩⟩⟩⟩ <;>
    simp_all

theorem dijGrowCleanup_meets {w : ℕ} {p : Program} {f clnP : ℕ}
    (hp : p.procs[f]? = some (dijGrowCleanup clnP))
    (hcln : Meets w p clnP ((dijCleanupSpec w).withCost fun x _ =>
      dijCleanupCost (seenCard x.1 x.2.2))) :
    Meets w p f ((dijGrowCleanupSpec w).withCost fun x _ =>
      dijGrowCleanupCost (seenCard x.1 x.2.2.2.1) (seenCard x.1 x.2.2.2.2.1)) := by
  sep_enter ⟨n, W1, W2, core1, core2, mdL⟩ with hfit1 hfit2 hmd hmdl hnd1 hs1 hnd2 hs2
  sep_step from (n, W1, core1)
  sep_step from (n, W2, core2)
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_apply (congrArg (Assn.list md) (set_six_zeros hmdl))
  sep_run
  simp only [dijGrowCleanupCost, dijCleanupCost]; wr_omega

theorem dijGrowCleanup_meetsO {w : ℕ} {p : Program} {f clnP zeroP : ℕ}
    (hp : p.procs[f]? = some (dijGrowCleanup clnP))
    (hcln : p.procs[clnP]? = some (dijCleanup zeroP))
    (hzero : p.procs[zeroP]? = some dijZeroPrefix) :
    MeetsO w p f (dijGrowCleanupSpec w) fun x _ =>
      seenCard x.1 x.2.2.2.1 + seenCard x.1 x.2.2.2.2.1 + 1 :=
  MeetsO.of_meets (dijGrowCleanup_meets hp (dijCleanup_meets hcln (dijZeroPrefix_meets hzero)))
    ⟨1200, fun x => by
      dsimp only [dijGrowCleanupCost, dijCleanupCost]; wr_omega⟩

end NegSSSP.Dijkstra
