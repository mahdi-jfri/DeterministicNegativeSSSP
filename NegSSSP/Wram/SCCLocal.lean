module

public import WordRAM.Sep.BridgeRunner
public import NegSSSP.Wram.SCC
import WordRAM.Exec

/-!
# Local runner specification and bounded-free-memory `computeSCC`

`WordRAM.runner_meets` (`WordRAM/Sep/BridgeRunner.lean`) and `NegSSSP.Wram.computeSCC_meets`
(`NegSSSP/Wram/SCC.lean`) take `Assn.free h (2 ^ w - h)`, owning all free cells up to `2 ^ w`.
However, `runner Q c b` only reads `[a, a + len)` and only reads/writes `[h, h + 1 + 2 ^ w')`
(where `w' = wordSize c x`), leaving every other memory cell untouched.

This file proves the local versions for all callers of `sccMod`:

* `runner_spec_local` and `runner_meets_local` (`runnerLocalSpec`): `runner Q c b` owns only
  `Assn.list a x * Assn.free h (1 + 2 ^ wordSize c x)` and frames all other cells.
* `computeSCC_meets_free` and `computeSCC_meetsO_free` (`computeSCCFreeSpec`): the
  `computeSCC` procedure of `NegSSSP/Wram/SCC.lean` owns `Assn.free h (sccSpace G.n G.m)`
  (without credits) and returns `Assn.gc * Assn.free v (h + sccSpace G.n G.m - v)` with
  `h ≤ v ≤ h + sccSpace G.n G.m`, allowing callers to invoke `computeSCC` inside a bounded
  free-memory slice without paying one step per reserved cell.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std
open Cslib.Algorithms.WordRAM.DFS

namespace NegSSSP.Wram

/-! ## Local specification of `runner Q c b` -/

private theorem two_pow_lt_two_pow_of_lt {a b : ℕ} (h : 2 ^ a < 2 ^ b) : a < b := by
  by_contra hle
  have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.le_of_not_lt hle)
  omega

/-- Local version of `WordRAM.runner_spec`: requires zero memory only on `[h, h + 1 + 2 ^ w')`
and proves that memory outside `[h, h + 1 + 2 ^ w')` is completely unchanged. -/
theorem runner_spec_local {w : ℕ} {p : Program} {Q : Program} {c b a len h pos : ℕ}
    {mem : ℕ → ℕ} {x out : List ℕ} {cost : ℕ} {ω : ℕ → Bool}
    (hp : p.HasAt b (runner Q c b))
    (hpos : a + len ≤ h)
    (hlen : len = x.length)
    (hlist : ListAt mem a x)
    (hzero : ∀ j < 1 + 2 ^ wordSize c x, mem (h + j) = 0)
    (hw : h + 2 ^ (wordSize c x + 1) + 2 ≤ 2 ^ w)
    (hrun : RunsTo (wordSize c x) Q x (subBits w (wordSize c x) pos ω) out cost) :
    ∃ body o st' c_H,
      p.procs[b]? = some body ∧
      Runs w p ω body (startState [a, len, h] mem pos) o st' c_H ∧
      o.value = h + 1 + 2 ^ wordSize c x ∧
      st'.mem h = out.length ∧
      ListAt st'.mem (h + 1) out ∧
      (∀ j, j < h ∨ h + 1 + 2 ^ wordSize c x ≤ j → st'.mem j = mem j) ∧
      c_H ≤ runnerScale Q * (cost + len + wordSize c x + 1) := by
  set w' := wordSize c x
  have h4 : 4 ≤ 2 ^ w := by
    have : 2 ≤ 2 ^ (w' + 1) := by
      have : 1 ≤ 2 ^ w' := Nat.one_le_two_pow
      rw [Nat.pow_succ]; omega
    omega
  have hlt1 : 1 < 2 ^ w := by omega
  have hhw' : h + 1 + 2 ^ w' ≤ 2 ^ w := by
    have : 1 + 2 ^ w' ≤ 2 ^ (w' + 1) := by
      have : 1 ≤ 2 ^ w' := Nat.one_le_two_pow
      rw [Nat.pow_succ]; omega
    omega
  have hw_le : w' ≤ w := by
    have : 2 ^ w' < 2 ^ w := by omega
    exact le_of_lt (two_pow_lt_two_pow_of_lt this)
  have h2w' : 2 ^ (w' + 1) + 2 ≤ 2 ^ w := by omega
  rcases hrun with ⟨fuel, hrun_eq⟩
  simp only [run] at hrun_eq
  cases hex_top : exec w' Q (subBits w w' pos ω) fuel (.call 0 0 [.const x.length])
      { mem := initMem x, regs := fun _ => 0, pos := 0 } with
  | none => simp [hex_top] at hrun_eq
  | some res_top =>
    rcases res_top with ⟨o_top, st_top, c_top⟩
    simp only [hex_top, Option.some.injEq, Prod.mk.injEq] at hrun_eq
    rcases hrun_eq with ⟨hout_eq, hcost_eq⟩
    have hruns_top : Runs w' Q (subBits w w' pos ω) (.call 0 0 [.const x.length])
        { mem := initMem x, regs := fun _ => 0, pos := 0 } o_top st_top c_top :=
      ⟨fuel, hex_top⟩
    rw [runs_call_iff] at hruns_top
    rcases hruns_top with ⟨vs_top, body0, o0, st0, c0, hargs_top, hproc0, hrun0, _, rfl, rfl⟩
    simp only [Function.update_self] at hout_eq
    simp only [evalArgs, Expr.eval] at hargs_top
    have hlen_lt_w' : x.length < 2 ^ w' := by
      by_contra hnot
      simp [hnot] at hargs_top
    simp only [hlen_lt_w', ↓reduceIte, Option.some.injEq] at hargs_top
    subst hargs_top
    have hx_mem_lt : ∀ v ∈ x, v < 2 ^ w' := by
      intro v hv
      cases c with
      | zero =>
        simp only [w', wordSize, Nat.zero_mul, pow_zero] at hlen_lt_w'
        have hxnil : x = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hxnil; cases hv
      | succ c' =>
        exact Link.mem_lt_two_pow_wordSize (Nat.succ_pos c') hv
    have hq_mem0 : ∀ addr, initMem x addr < 2 ^ w' := by
      intro addr
      simp only [initMem, List.getD_eq_getElem?_getD]
      cases hget : x[addr]? with
      | none => simp
      | some v => exact hx_mem_lt v (List.mem_of_getElem? hget)
    have hq_regs0 : ∀ r, (startState [x.length] (initMem x) 0).regs r < 2 ^ w' := by
      intro r
      rcases r with _ | r
      · simpa [startState] using hlen_lt_w'
      · simp [startState]
    have hal : a + x.length < 2 ^ w := by omega
    have hbody0_mem : body0 ∈ Q.procs := by
      rw [List.getElem?_eq_some_iff] at hproc0
      rcases hproc0 with ⟨h0_lt, rfl⟩
      exact List.getElem_mem h0_lt
    have hproc0_len : 0 < Q.procs.length := by
      rw [List.getElem?_eq_some_iff] at hproc0; exact hproc0.1
    have hproc_entry : p.procs[b]? = some (runnerEntry Q c b) := by
      simpa [runner] using hp 0 (by simp [runner])
    have hproc_b1 : p.procs[b + 1]? = some (relocStmt Q.regBound b body0) := by
      have hhas := hp 1 (by simp [runner]; exact hproc0_len)
      rw [List.getElem?_eq_some_iff] at hproc0
      rcases hproc0 with ⟨_, rfl⟩
      simpa [runner] using hhas
    set st_start := startState [a, len, h] mem pos
    have hnodup_cw : ([0, 1, 3, 4, 5, 6, 7] : List ℕ).Nodup := by decide
    have hcw := Link.computeWordSize_runs (p := p) (ω := ω) hnodup_cw
      (show st_start.regs 0 = a by simp [st_start, startState])
      (show st_start.regs 1 = x.length by simp [st_start, startState, hlen])
      (show ListAt st_start.mem a x by simpa [st_start, startState] using hlist)
      hal h2w'
    rcases hcw with ⟨st1, c_cw, hcw_r, hst1_w', hst1_W, hst1_m, hst1_p, hst1_regs, hc_cw⟩
    have hst1_a : st1.regs 0 = a := by
      rw [hst1_regs 0 (by omega) (by omega) (by omega) (by omega) (by omega)]
      simp [st_start, startState]
    have hst1_len : st1.regs 1 = x.length := by
      rw [hst1_regs 1 (by omega) (by omega) (by omega) (by omega) (by omega)]
      simp [st_start, startState, hlen]
    have hst1_h : st1.regs 2 = h := by
      rw [hst1_regs 2 (by omega) (by omega) (by omega) (by omega) (by omega)]
      simp [st_start, startState]
    have hh1_lt : h + 1 < 2 ^ w := by omega
    have he_base : (Expr.bin .add (.reg 2) (.const 1)).eval w st1 = some (h + 1) := by
      simp [Expr.eval, BinOp.eval, hst1_h, hlt1, hh1_lt]
    set st2 : State := { st1 with regs := Function.update st1.regs 6 (h + 1) }
    have hsetBase : Runs w p ω (.assign 6 (.bin .add (.reg 2) (.const 1))) st1 .normal st2 4 := by
      rw [runs_assign_iff]
      exact ⟨h + 1, he_base, rfl, rfl, by simp [Expr.size]⟩
    have hnodup_cp : ([0, 6, 1, 5] : List ℕ).Nodup := by decide
    have hdst_lt : (h + 1) + x.length < 2 ^ w := by omega
    have hcp := Link.copyWords_runs (p := p) (ω := ω) hnodup_cp
      (show st2.regs 0 = a by simp [st2, hst1_a])
      (show st2.regs 6 = h + 1 by simp [st2])
      (show st2.regs 1 = x.length by simp [st2, hst1_len])
      (show ListAt st2.mem a x by rw [show st2.mem = mem from hst1_m]; exact hlist)
      (show a + x.length ≤ h + 1 by omega)
      hdst_lt h4
    rcases hcp with ⟨st3, c_cp, hcp_r, hst3_list, hst3_outs, hst3_pos, hst3_regs, hc_cp⟩
    set R := Q.regBound
    have h1R : 1 ≤ R := Link.one_le_regBound Q
    set callArgs : List Expr :=
      [.reg 1] ++ List.replicate (R - 1) (.const 0) ++ [.reg 6, .reg 4]
    have hst3_1 : st3.regs 1 = x.length := by rw [hst3_regs 1 (by omega)]; simp [st2, hst1_len]
    have hst3_2 : st3.regs 2 = h := by rw [hst3_regs 2 (by omega)]; simp [st2, hst1_h]
    have hst3_4 : st3.regs 4 = 2 ^ w' := by rw [hst3_regs 4 (by omega)]; simp [st2, hst1_W, w']
    have hst3_6 : st3.regs 6 = h + 1 := by rw [hst3_regs 6 (by omega)]; simp [st2]
    have hcall_eval : evalArgs w st3 callArgs =
        some ([x.length] ++ List.replicate (R - 1) 0 ++ [h + 1, 2 ^ w']) := by
      have ha1 : evalArgs w st3 [.reg 1] = some [x.length] := by simp [evalArgs, Expr.eval, hst3_1]
      have ha2 : evalArgs w st3 (List.replicate (R - 1) (.const 0)) =
          some (List.replicate (R - 1) 0) := Link.evalArgs_replicate_zero
      have ha3 : evalArgs w st3 [.reg 6, .reg 4] = some [h + 1, 2 ^ w'] := by
        simp [evalArgs, Expr.eval, hst3_6, hst3_4]
      exact Link.evalArgs_append (Link.evalArgs_append ha1 ha2) ha3
    set vs_call := [x.length] ++ List.replicate (R - 1) 0 ++ [h + 1, 2 ^ w']
    set st_H_call : State := startState vs_call st3.mem st3.pos
    have hbase_call : st_H_call.regs R = h + 1 := by
      have hlen1 : ([x.length] ++ List.replicate (R - 1) 0).length = R := by simp; omega
      simp only [st_H_call, startState, vs_call, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (le_of_eq hlen1), hlen1, Nat.sub_self]; simp
    have hW_call : st_H_call.regs (R + 1) = 2 ^ w' := by
      have hlen1 : ([x.length] ++ List.replicate (R - 1) 0).length = R := by simp; omega
      simp only [st_H_call, startState, vs_call, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by omega), hlen1, show R + 1 - R = 1 by omega]; simp
    have hregs_call : ∀ r < R, st_H_call.regs r = (startState [x.length] (initMem x) 0).regs r := by
      intro r hr
      simp only [st_H_call, startState, vs_call, List.getD_eq_getElem?_getD]
      have hlen1 : ([x.length] ++ List.replicate (R - 1) 0).length = R := by simp; omega
      rw [List.getElem?_append_left (by omega)]
      cases r with
      | zero => simp
      | succ r' =>
        have hr' : r' < R - 1 := by omega
        simp [hr']
    have hmem_call : ∀ addr < 2 ^ w', st_H_call.mem (h + 1 + addr) = initMem x addr := by
      intro addr haddr_lt
      simp only [st_H_call, startState, initMem, List.getD_eq_getElem?_getD]
      by_cases had : addr < x.length
      · rw [hst3_list addr had, List.getElem?_eq_getElem had]; rfl
      · have haddr_ge : x.length ≤ addr := Nat.le_of_not_lt had
        rw [hst3_outs (h + 1 + addr) (Or.inr (by omega)), hst1_m]
        have hststart_mem_eq : st_start.mem = mem := rfl
        have hz := hzero (1 + addr) (by omega)
        rw [show h + (1 + addr) = h + 1 + addr by omega] at hz
        rw [hststart_mem_eq, hz, List.getElem?_eq_none haddr_ge]; rfl
    rcases hrun0 with ⟨fuel0, hex0⟩
    have hp_reloc : ∀ f body, Q.procs[f]? = some body →
        p.procs[b + 1 + f]? = some (relocStmt Q.regBound b body) := by
      intro f body hfq
      rw [List.getElem?_eq_some_iff] at hfq
      rcases hfq with ⟨hf, rfl⟩
      have hhas := hp (f + 1) (by simp [runner]; exact hf)
      simpa [runner, show b + (f + 1) = b + 1 + f by omega] using hhas
    have hreloc := Link.runs_relocStmt hp_reloc hw_le hhw' h4 fuel0 body0
      (startState [x.length] (initMem x) 0) st_H_call 0 o0 st0 c0
      (Link.regBound_le_of_mem hbody0_mem)
      hbase_call hW_call hregs_call hq_regs0 hq_mem0 hmem_call
      (by simp [startState])
      (by simp [st_H_call, startState, hst3_pos, st2, hst1_p, st_start]) hex0
    rcases hreloc with ⟨st_H1, c_H1, k', hr_body, hc_H1, ho0_lt, _, _, _, _, _, hmem1, houts1,
      _, _⟩
    set st4 : State := { st_H1 with regs := Function.update st3.regs 7 o0.value }
    have hcall_r : Runs w p ω (.call 7 (b + 1) callArgs) st3 .normal st4
        (argsSize callArgs + c_H1 + 1) :=
      runs_call_iff.mpr ⟨vs_call, relocStmt R b body0, o0, st_H1, c_H1,
        hcall_eval, hproc_b1, hr_body, rfl, rfl, rfl⟩
    have hlen_out_eq : out.length = o0.value := by rw [← hout_eq]; simp
    have ho0_lt_w : o0.value < 2 ^ w := by
      have : 2 ^ w' ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw_le
      omega
    have hh_lt : h < 2 ^ w := by omega
    have hstore_r : Runs w p ω (.store (.reg 2) (.reg 7)) st4 .normal
        { st4 with mem := Function.update st4.mem h o0.value } 3 := by
      rw [runs_store_iff]
      refine ⟨h, o0.value, ?_, ?_, rfl, rfl, by simp [Expr.size]⟩
      · simp [Expr.eval, st4, hst3_2]
      · simp [Expr.eval, st4]
    set st5 : State := { st4 with mem := Function.update st4.mem h o0.value }
    have hret_r : Runs w p ω (.ret (.bin .add (.reg 6) (.reg 4))) st5
        (.returned (h + 1 + 2 ^ w')) st5 4 := by
      rw [runs_ret_iff]
      refine ⟨h + 1 + 2 ^ w', ?_, rfl, rfl, by simp [Expr.size]⟩
      have h5_6 : st5.regs 6 = h + 1 := by simp [st5, st4, hst3_6]
      have h5_4 : st5.regs 4 = 2 ^ w' := by simp [st5, st4, hst3_4]
      have hsum_lt : (h + 1) + 2 ^ w' < 2 ^ w := by omega
      simp [Expr.eval, BinOp.eval, h5_6, h5_4, hsum_lt]
    have hargs_sz : argsSize callArgs = R + 2 := by
      simp only [callArgs, Link.argsSize_append, Link.argsSize_replicate_const]
      simp [argsSize, Expr.size]; omega
    set c_rest := argsSize callArgs + c_H1 + 1 + (3 + 4 + 1) + 1
    have hseq_tail :=
      runs_seq_iff.mpr (Or.inr ⟨st4, argsSize callArgs + c_H1 + 1, 3 + 4 + 1, hcall_r,
        runs_seq_iff.mpr (Or.inr ⟨st5, 3, 4, hstore_r, hret_r, rfl⟩), rfl⟩)
    have hseq3 := runs_seq_iff.mpr (Or.inr ⟨st3, c_cp, c_rest, hcp_r, hseq_tail, rfl⟩)
    have hseq2 := runs_seq_iff.mpr (Or.inr ⟨st2, 4, c_cp + c_rest + 1, hsetBase, hseq3, rfl⟩)
    set c_tot := c_cw + (4 + (c_cp + c_rest + 1) + 1) + 1
    have hseq1 : Runs w p ω (runnerEntry Q c b) st_start (.returned (h + 1 + 2 ^ w')) st5 c_tot := by
      have htmp := runs_seq_iff.mpr (Or.inr ⟨st1, c_cw, 4 + (c_cp + c_rest + 1) + 1, hcw_r, hseq2, rfl⟩)
      simpa [runnerEntry, callArgs, R] using htmp
    refine ⟨runnerEntry Q c b, .returned (h + 1 + 2 ^ w'), st5, c_tot,
      hproc_entry, hseq1, rfl, by simp [st5, hlen_out_eq], ?_, ?_, ?_⟩
    · intro i hi
      have hlen_o : i < o0.value := by rw [hlen_out_eq] at hi; exact hi
      have hne : h + 1 + i ≠ h := by omega
      simp only [st5, st4, Function.update_apply, hne, ↓reduceIte]
      rw [hmem1 i (by omega)]
      have hout_i : out[i] = st0.mem i := by
        calc out[i] = out.getD i 0 := by simp [List.getD_eq_getElem?_getD, hi]
        _ = ((List.range o0.value).map st0.mem).getD i 0 := by rw [← hout_eq]
        _ = st0.mem i := by simp [List.getD_eq_getElem?_getD, hlen_o]
      exact hout_i.symm
    · intro j hj
      have hne : j ≠ h := by omega
      simp only [st5, st4, Function.update_apply, hne, ↓reduceIte]
      rcases hj with hj | hj
      · rw [houts1 j (Or.inl (by omega)), show st_H_call.mem = st3.mem from rfl,
          hst3_outs j (Or.inl (by omega)), show st2.mem = st1.mem from rfl, hst1_m]
        rfl
      · rw [houts1 j (Or.inr hj), show st_H_call.mem = st3.mem from rfl,
          hst3_outs j (Or.inr (by omega)), show st2.mem = st1.mem from rfl, hst1_m]
        rfl
    · have hc_cost : c0 + 2 = cost := by
        rw [← hcost_eq]; simp [argsSize, Expr.size]; omega
      have hcost_ge : 2 ≤ cost := by omega
      have hc0_eq : cost = c0 + 2 := hc_cost.symm
      have hm1 : (R + 6) * c0 ≤ (R + 80) * c0 := Nat.mul_le_mul_right c0 (by omega)
      have hmul_sum : (R + 80) * (cost + len + w' + 1) =
          (R + 80) * c0 + 2 * (R + 80) + (R + 80) * len + (R + 80) * w' + (R + 80) := by
        rw [hc0_eq]; ring
      have hc_H1' : c_H1 ≤ (R + 6) * c0 := hc_H1
      have hlen_m : 57 * len ≤ (R + 80) * len := Nat.mul_le_mul_right len (by omega)
      have hw'_m : 40 * w' ≤ (R + 80) * w' := Nat.mul_le_mul_right w' (by omega)
      have htot : c_tot ≤ (R + 80) * (cost + len + w' + 1) := by
        dsimp only [c_tot, c_rest]; omega
      exact htot

/-- Local specification of `runner Q c b`: owns only `Assn.list a x` and
`Assn.free h (1 + 2 ^ wordSize c x)`. -/
def runnerLocalSpec (w c : ℕ) (Q : Program) (T : List ℕ → ℕ) (Good : List ℕ → List ℕ → Prop) :
    Spec (ℕ × List ℕ × ℕ) where
  pre y args := ⌜args = [y.1, y.2.1.length, y.2.2] ∧ y.1 + y.2.1.length ≤ y.2.2 ∧
      y.2.2 + 2 ^ (wordSize c y.2.1 + 1) + 2 ≤ 2 ^ w ∧
      ∀ ω' : ℕ → Bool, ∃ out cost, RunsTo (wordSize c y.2.1) Q y.2.1 ω' out cost ∧
        cost ≤ T y.2.1 ∧ Good y.2.1 out⌝ *
    $ ((runnerScale Q * (T y.2.1 + y.2.1.length + wordSize c y.2.1 + 1) : ℕ) : ℤ) *
    (Assn.list y.1 y.2.1 * Assn.free y.2.2 (1 + 2 ^ wordSize c y.2.1))
  post y _ v := ⨆ out : List ℕ, ⌜v = y.2.2 + 1 + 2 ^ wordSize c y.2.1 ∧ Good y.2.1 out⌝ *
    (Assn.list y.1 y.2.1 * (Assn.seq y.2.2 out *
      Assn.block (y.2.2 + 1 + out.length) (2 ^ wordSize c y.2.1 - out.length)))

/-- `runner Q c b` meets `runnerLocalSpec` (framing all cells outside
`[a, a + x.length) ∪ [h, h + 1 + 2 ^ w')`). -/
theorem runner_meets_local {w : ℕ} {p : Program} {Q : Program} {c b : ℕ} {T : List ℕ → ℕ}
    {Good : List ℕ → List ℕ → Prop} (hc : 1 ≤ c) (hp : p.HasAt b (runner Q c b)) :
    Meets w p b (runnerLocalSpec w c Q T Good) := by
  refine ⟨_, hp.head, fun ⟨a, x, h⟩ args => ?_⟩
  intro st ω hh hf cr hpre hd hin hok hw
  obtain ⟨hρ, hpre⟩ := Assn.pure_mul_apply.mp hpre
  obtain ⟨⟨hargs, hpos, hbud, hgood⟩, hx⟩ := Assn.pure_credits_apply.mp hpre
  dsimp only at hargs hpos hbud hgood hx
  subst hargs
  set w' := wordSize c x with hw'
  obtain ⟨hx_h, hf_h, cx, cf, hdx, rfl, hcr, hlist_a, hfree_h⟩ := hx
  have hcx0 : cx = 0 := Assn.list_credits hlist_a
  have hcf0 : cf = 0 := Assn.list_credits hfree_h
  have hd_union := Heap.disjoint_union_left.mp hd
  have hin_union := (Heap.in_union hd).mp hin
  have hin_own := (Heap.in_union hdx).mp hin_union.1
  have hlistAt : ListAt st.mem a x := Assn.listAt_of_list hlist_a hin_own.1
  have hfreeAt : ListAt st.mem h (List.replicate (1 + 2 ^ w') 0) :=
    Assn.listAt_of_list hfree_h hin_own.2
  have hzero : ∀ j < 1 + 2 ^ w', st.mem (h + j) = 0 := fun j hj => by
    have := hfreeAt j (by simpa using hj)
    simpa using this
  obtain ⟨out, cost, hrunQ, hcost, hG⟩ := hgood (subBits w w' st.pos ω)
  have hout : out.length < 2 ^ w' :=
    hrunQ.length_lt fun y hy => lt_two_pow_wordSize_of_mem hc hy
  obtain ⟨body, o, st₁, k, hproc, hrun, hv, hlen, houtAt, houts, hk⟩ :=
    runner_spec_local (pos := st.pos) (ω := ω) (mem := st.mem) hp hpos rfl hlistAt hzero hbud hrunQ
  rw [← hw'] at hv houts hk
  rw [hp.head] at hproc
  cases hproc
  rw [show startState [a, x.length, h] st.mem st.pos = st from
    (eq_startState_of_regs (st := st) hρ).symm] at hrun
  have hpow' : 2 ^ (w' + 1) = 2 * 2 ^ w' := by rw [Nat.pow_succ]; ring
  have hpow : 1 ≤ 2 ^ w' := Nat.one_le_two_pow
  -- Rebuild the owned heap for the updated window `[h, h + 1 + 2 ^ w')`.
  let newList : List ℕ := (List.range (1 + 2 ^ w')).map fun j => st₁.mem (h + j)
  have hnewAt : ListAt st₁.mem h newList := fun i hi => by
    simp only [newList, List.length_map, List.length_range] at hi ⊢
    simp [newList]
  have hnewLen : h + newList.length ≤ 2 ^ w := by
    simp only [newList, List.length_map, List.length_range]; omega
  obtain ⟨hnew, hnew_list, hnew_in, hnew_ok⟩ := Assn.exists_list_of_listAt hnewAt hnewLen
  have hdisj_ax_new : hx_h.Disjoint hnew := by
    intro addr
    by_cases h1 : hx_h addr = none
    · exact Or.inl h1
    · right
      by_contra h2
      have d1 := Assn.list_dom hlist_a h1
      have d2 := Assn.list_dom hnew_list h2
      simp only [newList, List.length_map, List.length_range] at d2
      omega
  have hdisj_new_f : hnew.Disjoint hf := by
    intro addr
    by_cases h1 : hnew addr = none
    · exact Or.inl h1
    · right
      have d1 := Assn.list_dom hnew_list h1
      simp only [newList, List.length_map, List.length_range] at d1
      have hdom_f : hf_h addr ≠ none := by
        have hj : addr - h < (List.replicate (1 + 2 ^ w') 0).length := by simp; omega
        have hle := Assn.list_le_pointsTo (a := h) (l := List.replicate (1 + 2 ^ w') 0) hj _ _ hfree_h
        obtain ⟨h1', h2', _, _, _, heq_u, _, hpt, _⟩ := hle
        obtain ⟨rfl, _⟩ := hpt
        rw [heq_u]
        have : h + (addr - h) = addr := by omega
        rw [this, Heap.union_apply_of_some (Heap.single_apply_self addr _)]
        simp
      rcases hd_union.2 addr with hnone | hnone
      · exact absurd hnone hdom_f
      · exact hnone
  have hin_ax : hx_h.In st₁.mem := by
    intro addr v haddr
    have hdom : hx_h addr ≠ none := by rw [haddr]; simp
    have d1 := Assn.list_dom hlist_a hdom
    rw [houts addr (Or.inl (by omega))]
    exact hin_own.1 addr v haddr
  have hin_f : hf.In st₁.mem := by
    intro addr v haddr
    have hnot_in : addr < h ∨ h + 1 + 2 ^ w' ≤ addr := by
      by_contra hmid
      push Not at hmid
      have hj : addr - h < (List.replicate (1 + 2 ^ w') 0).length := by simp; omega
      have hle := Assn.list_le_pointsTo (a := h) (l := List.replicate (1 + 2 ^ w') 0) hj _ _ hfree_h
      obtain ⟨h1', h2', _, _, _, heq_u, _, hpt, _⟩ := hle
      obtain ⟨rfl, _⟩ := hpt
      have hdom_f : hf_h addr ≠ none := by
        rw [heq_u]
        have : h + (addr - h) = addr := by omega
        rw [this, Heap.union_apply_of_some (Heap.single_apply_self addr _)]
        simp
      rcases hd_union.2 addr with hnone | hnone
      · exact absurd hnone hdom_f
      · rw [haddr] at hnone; simp at hnone
    rw [houts addr hnot_in]
    exact hin_union.2 addr v haddr
  have hnew_le : Assn.list h newList ≤
      Assn.seq h out * Assn.block (h + 1 + out.length) (2 ^ w' - out.length) := by
    rw [Assn.list_eq_cells]
    have heq_cells : Assn.cells (Set.Ico h (h + newList.length))
        (fun j => newList.getD (j - h) 0) = Assn.cells (Set.Ico h (h + 1 + 2 ^ w')) st₁.mem := by
      have hl : h + newList.length = h + 1 + 2 ^ w' := by
        simp only [newList, List.length_map, List.length_range]; omega
      rw [hl]
      apply Assn.cells_congr
      intro j hj
      simp only [Set.mem_Ico] at hj
      have hsub : j - h < newList.length := by
        simp only [newList, List.length_map, List.length_range]; omega
      rw [List.getD_eq_getElem _ _ hsub]
      simp only [newList, List.getElem_map, List.getElem_range]
      congr 1; omega
    rw [heq_cells]
    exact Assn.cells_Ico_le_seq_block hlen houtAt hout.le
  have hok_ax : hx_h.AddrOk w := (Heap.addrOk_union.mp hok).1
  refine ⟨o, st₁, k, hx_h.union hnew, cr - k, hrun, ?_,
    Heap.disjoint_union_left.mpr ⟨hd_union.1, hdisj_new_f⟩,
    (Heap.in_union (Heap.disjoint_union_left.mpr ⟨hd_union.1, hdisj_new_f⟩)).mpr
      ⟨(Heap.in_union hdisj_ax_new).mpr ⟨hin_ax, hnew_in⟩, hin_f⟩,
    Heap.addrOk_union.mpr ⟨hok_ax, hnew_ok⟩, ?_⟩
  · have hk_le : k ≤ runnerScale Q * (T x + x.length + w' + 1) :=
      le_trans hk (Nat.mul_le_mul_left _ (by omega))
    refine Assn.mul_gc_of_le (c := 0) ((Assn.iSup_apply _ _ _).mpr ⟨out, ?_⟩) (by omega)
    refine Assn.pure_mul_apply.mpr ⟨⟨hv, hG⟩, ?_⟩
    have hm := Assn.mul_intro hdisj_ax_new hlist_a (hnew_le _ _ hnew_list)
    rw [hcx0, add_zero] at hm
    exact hm
  · have hk_le : k ≤ runnerScale Q * (T x + x.length + w' + 1) :=
      le_trans hk (Nat.mul_le_mul_left _ (by omega))
    omega

/-! ## Free-memory specification of `computeSCC` -/

/-- Free-memory specification of `computeSCC`: takes `Assn.free h (sccSpace G.n G.m)` (no credits)
and returns `Assn.gc * Assn.free v (h + sccSpace G.n G.m - v)` with `h ≤ v ≤ h + sccSpace G.n G.m`,
preserving the exact end address `h + sccSpace G.n G.m` of the free slice. -/
def computeSCCFreeSpec (w : ℕ) : Spec (Graph × List ℕ) where
  pre := fun (G, buf) args => ⨆ (o : ℕ) (b : ℕ) (compAddr : ℕ) (h : ℕ),
    ⌜args = [o, b, G.n, G.m, compAddr, h] ∧ EdgesValid G ∧ buf.length = G.n ∧
      1 < 2 ^ w ∧ h + sccSpace G.n G.m ≤ 2 ^ w⌝ *
      Assn.adj o b G.n (outAdj G) * Assn.list compAddr buf * Assn.free h (sccSpace G.n G.m)
  post := fun (G, _) args v => ⨆ (o : ℕ) (b : ℕ) (compAddr : ℕ) (h : ℕ) (comp : List ℕ),
    ⌜args = [o, b, G.n, G.m, compAddr, h] ∧ h ≤ v ∧ v ≤ h + sccSpace G.n G.m ∧
      IsTopoSCC G comp⌝ *
      Assn.adj o b G.n (outAdj G) * Assn.list compAddr comp * Assn.gc *
      Assn.free v (h + sccSpace G.n G.m - v)

private theorem seq_eq_cons_local (a : ℕ) (l : List ℕ) :
    Assn.seq a l = (a ↦ l.length) * Assn.list (a + 1) l := rfl

/-- `computeSCC` (`NegSSSP/Wram/SCC.lean`) meets the free-memory `computeSCCFreeSpec` in
`computeSCCConst * (G.n + G.m + 1)` steps. -/
theorem computeSCC_meets_free {w : ℕ} {p : Program} {f copyP runP : ℕ}
    (hp : p.procs[f]? = some (computeSCC copyP runP))
    (hcopy : Meets w p copyP ((copySpec w).withCost fun x _ => 17 * x.1.length + 10))
    (hrun : p.HasAt runP (runner sccWramProg sccWordConst runP)) :
    Meets w p f ((computeSCCFreeSpec w).withCost fun x _ =>
      computeSCCConst * (x.1.n + x.1.m + 1)) := by
  set T : List ℕ → ℕ := fun x => sccSimK * (257 * x.length + 1)
  set Good : List ℕ → List ℕ → Prop := fun x out =>
    ∀ G : Graph, ∀ hG : EdgesValid G, x = (toCslibGraph G hG).encodeCSR →
      out = sccWords (toCslibGraph G hG)
  have hrunner : Meets w p runP (runnerLocalSpec w sccWordConst sccWramProg T Good) :=
    runner_meets_local one_le_sccWordConst hrun
  sep_enter ⟨G, buf⟩ with hG hbuf hw hsp
  set w' := wordSize sccWordConst (toCslibGraph G hG).encodeCSR
  have hpow_le : 2 ^ (w' + 1) ≤ 2 * (4 * G.n + 4 * G.m + 12) ^ sccWordConst :=
    two_pow_sccWordSize_le G hG
  have hpow1 : 1 ≤ 2 ^ w' := Nat.one_le_two_pow
  have hpow_double : 2 ^ (w' + 1) = 2 * 2 ^ w' := by rw [Nat.pow_succ]; ring
  have hused_le : (G.n + G.m + 3) + (1 + 2 ^ w') ≤ sccSpace G.n G.m := by
    unfold sccSpace; omega
  set remSp := sccSpace G.n G.m - ((G.n + G.m + 3) + (1 + 2 ^ w'))
  have hsp_split : sccSpace G.n G.m = ((G.n + G.m + 3) + (1 + 2 ^ w')) + remSp := by omega
  sep_apply (congrArg (Assn.free h) hsp_split)
  sep_apply Assn.free_add h ((G.n + G.m + 3) + (1 + 2 ^ w')) remSp
  sep_apply list_replicate_split h (G.n + G.m + 3) (1 + 2 ^ w')
  have hsplit1 : G.n + G.m + 3 = 2 + ((G.n + 1) + G.m) := by omega
  sep_apply (congrArg (fun k => Assn.list h (List.replicate k 0)) hsplit1)
  sep_apply list_replicate_split h 2 ((G.n + 1) + G.m)
  sep_apply list_replicate_split (h + 2) (G.n + 1) G.m
  have hadj_unfold : Assn.adj o b G.n (outAdj G) =
      Assn.list o (offsets G.n (outAdj G)) * Assn.list b (targets G.n (outAdj G)) := rfl
  sep_apply hadj_unfold
  have hrep2 : List.replicate 2 0 = [0, 0] := rfl
  sep_apply (congrArg (Assn.list h) hrep2)
  have htlen : (targets G.n (outAdj G)).length = G.m := length_targets_outAdj hG
  have hsp_lt : h + G.n + G.m + 5 < 2 ^ w := by
    unfold sccSpace at hsp
    have : 0 < 2 * (4 * G.n + 4 * G.m + 12) ^ sccWordConst :=
      Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
    omega
  sep_step
  sep_step
  sep_step
  sep_step
  have hset2 : (([0, 0] : List ℕ).set 0 G.n).set 1 G.m = [G.n, G.m] := rfl
  sep_apply (congrArg (Assn.list h) hset2)
  have hjoin1 : Assn.list h [G.n, G.m] * Assn.list (h + 2) (offsets G.n (outAdj G)) =
      Assn.list h (G.n :: G.m :: offsets G.n (outAdj G)) :=
    (Assn.list_append h [G.n, G.m] (offsets G.n (outAdj G))).symm
  have hjoin2 : Assn.list h (G.n :: G.m :: offsets G.n (outAdj G)) *
        Assn.list (h + 2 + (G.n + 1)) (targets G.n (outAdj G)) =
      Assn.list h (toCslibGraph G hG).encodeCSR := by
    rw [encodeCSR_toCslibGraph G hG]
    have hl : (G.n :: G.m :: offsets G.n (outAdj G)).length = 2 + (G.n + 1) := by
      simp [length_offsets_outAdj]; omega
    have happ := (Assn.list_append h (G.n :: G.m :: offsets G.n (outAdj G))
      (targets G.n (outAdj G))).symm
    rw [hl, ← Nat.add_assoc] at happ
    exact happ
  sep_apply hjoin1
  sep_apply hjoin2
  sep_step
  subst hh1
  have hcsr_len : (toCslibGraph G hG).encodeCSR.length = G.n + G.m + 3 :=
    encodeCSR_length G hG
  have hfree_eq : Assn.list (h + (G.n + G.m + 3)) (List.replicate (1 + 2 ^ w') 0) =
      Assn.free (h + G.n + G.m + 3) (1 + 2 ^ w') := by
    unfold Assn.free; congr 1; omega
  sep_apply hfree_eq
  have hrun_bud : h + G.n + G.m + 3 + 2 ^ (w' + 1) + 2 ≤ 2 ^ w := by
    unfold sccSpace at hsp; omega
  have hrun_good : ∀ ω' : ℕ → Bool, ∃ out cost,
      RunsTo w' sccWramProg (toCslibGraph G hG).encodeCSR ω' out cost ∧
      cost ≤ T (toCslibGraph G hG).encodeCSR ∧ Good (toCslibGraph G hG).encodeCSR out := by
    intro ω'
    obtain ⟨cost, hr, hc⟩ := sccWramProg_runsTo G hG ω'
    refine ⟨sccWords (toCslibGraph G hG), cost, hr, ?_, fun G' hG' heq =>
      encodeCSR_unique_sccWords hG hG' heq⟩
    refine le_trans hc (Nat.mul_le_mul_left _ ?_)
    rw [hcsr_len]; omega
  have hrun_cost :
      runnerScale sccWramProg *
        (T (toCslibGraph G hG).encodeCSR + (toCslibGraph G hG).encodeCSR.length + w' + 1) ≤
      (computeSCCConst - 120) * (G.n + G.m + 1) := by
    have hws := sccWordSize_le_linear G hG
    have h1 : 257 * (G.n + G.m + 3) + 1 ≤ 800 * (G.n + G.m + 1) := by omega
    have hT : T (toCslibGraph G hG).encodeCSR ≤ 800 * sccSimK * (G.n + G.m + 1) := by
      simp only [T, hcsr_len]
      calc sccSimK * (257 * (G.n + G.m + 3) + 1)
          ≤ sccSimK * (800 * (G.n + G.m + 1)) := Nat.mul_le_mul_left _ h1
        _ = 800 * sccSimK * (G.n + G.m + 1) := by ring
    have h2 : 2 * G.n + 2 * G.m + 6 ≤ 6 * (G.n + G.m + 1) := by omega
    have hW : w' ≤ 6 * sccWordConst * (G.n + G.m + 1) :=
      le_trans hws (by
        calc sccWordConst * (2 * G.n + 2 * G.m + 6)
            ≤ sccWordConst * (6 * (G.n + G.m + 1)) := Nat.mul_le_mul_left _ h2
          _ = 6 * sccWordConst * (G.n + G.m + 1) := by ring)
    have hinner : T (toCslibGraph G hG).encodeCSR + (toCslibGraph G hG).encodeCSR.length + w' + 1 ≤
        (800 * sccSimK + 6 * sccWordConst + 10) * (G.n + G.m + 1) := by
      rw [hcsr_len]
      have hlin : (800 * sccSimK + 6 * sccWordConst + 10) * (G.n + G.m + 1) =
          800 * sccSimK * (G.n + G.m + 1) + 6 * sccWordConst * (G.n + G.m + 1) +
            10 * (G.n + G.m + 1) := by ring
      omega
    have hsub : computeSCCConst - 120 =
        runnerScale sccWramProg * (800 * sccSimK + 6 * sccWordConst + 10) := by
      unfold computeSCCConst; omega
    rw [hsub, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ hinner
  sep_step from (h, (toCslibGraph G hG).encodeCSR, h + G.n + G.m + 3) with hgood hh2_eq
  have hout_eq : out = sccWords (toCslibGraph G hG) := hgood G hG rfl
  subst hout_eq
  sep_apply seq_eq_cons_local (h + G.n + G.m + 3) (sccWords (toCslibGraph G hG))
  have hout_len : (sccWords (toCslibGraph G hG)).length = G.n := by
    simp [sccWords, toCslibGraph]
  sep_step from (sccWords (toCslibGraph G hG), buf)
  have hfree_eq :
      Assn.free (h + ((G.n + G.m + 3) + (1 + 2 ^ w'))) remSp =
      Assn.free h2 (h + sccSpace G.n G.m - h2) := by
    have haddr : h + ((G.n + G.m + 3) + (1 + 2 ^ w')) = h2 := by
      rw [hh2_eq]; dsimp only [w']; omega
    have hrem_eq : remSp = h + sccSpace G.n G.m - h2 := by
      dsimp only [remSp]; omega
    rw [haddr, hrem_eq]
  sep_apply hfree_eq
  sep_run
  rw [hadj_unfold]
  sep_entail
  · have hsub : computeSCCConst = (computeSCCConst - 120) + 120 := by
      unfold computeSCCConst; omega
    have htot : computeSCCConst * (G.n + G.m + 1) =
        (computeSCCConst - 120) * (G.n + G.m + 1) + 120 * (G.n + G.m + 1) := by
      conv_lhs => rw [hsub, Nat.add_mul]
    rw [length_offsets_outAdj, htlen, hout_len]
    have hnat :
        10 + (17 * (G.n + 1) + 10) + 9 + (17 * G.m + 10) + 18 +
          runnerScale sccWramProg *
            (T (toCslibGraph G hG).encodeCSR + (toCslibGraph G hG).encodeCSR.length + w' + 1) +
          9 + (17 * G.n + 10) + 9 ≤
        computeSCCConst * (G.n + G.m + 1) := by
      rw [htot]; omega
    have hnat_z :
        (10 : ℤ) + (17 * ((G.n : ℤ) + 1) + 10) + 9 + (17 * (G.m : ℤ) + 10) + 18 +
          (runnerScale sccWramProg : ℤ) *
            ((T (toCslibGraph G hG).encodeCSR : ℤ) + ((toCslibGraph G hG).encodeCSR.length : ℤ) +
              (wordSize sccWordConst (toCslibGraph G hG).encodeCSR : ℤ) + 1) +
          9 + (17 * (G.n : ℤ) + 10) + 9 ≤
        (computeSCCConst : ℤ) * ((G.n : ℤ) + (G.m : ℤ) + 1) := by
      exact_mod_cast hnat
    push_cast at hnat_z ⊢
    omega
  · rw [hh2_eq]
    have : h + G.n + G.m + 3 + 1 + 2 ^ w' = h + ((G.n + G.m + 3) + (1 + 2 ^ w')) := by omega
    dsimp only [w'] at this hused_le
    omega
  · exact isTopoSCC_sccWords G hG

theorem computeSCC_meetsO_free {w : ℕ} {p : Program} {f copyP runP : ℕ}
    (hp : p.procs[f]? = some (computeSCC copyP runP))
    (hcopy : p.procs[copyP]? = some copy)
    (hrun : p.HasAt runP (runner sccWramProg sccWordConst runP)) :
    MeetsO w p f (computeSCCFreeSpec w) fun x _ => x.1.n + x.1.m + 1 :=
  MeetsO.of_meets (computeSCC_meets_free hp (copy_meets hcopy) hrun)
    ⟨computeSCCConst, fun _ => by dsimp; wr_omega⟩

end NegSSSP.Wram
