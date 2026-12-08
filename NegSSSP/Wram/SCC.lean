module

public import WordRAM.Sep.Tactic
public import WordRAM.Sep.CostSpec
public import WordRAM.Sep.BridgeRunner
public import WordRAM.Std.Adjacency
public import WordRAM.Std.Array
public import WordRAM.Syntax
public import WordRAM.Module
public import WordRAMCslib.Statements
public import CslibFrontier.Algorithms.WordRAM.DFS.Programs
public import NegSSSP.Graph.SCC
public import NegSSSP.Wram.GraphLayout

/-!
# Strongly connected components in topological order

This file wraps cslib-frontier's linear-time Kosaraju SCC program
(`Cslib.Algorithms.WordRAM.DFS.sccProgram`, `256 * (n + m + 1)` instructions) inside our word RAM
via `WordRAMCslib.det_ofCslib` and `WordRAM.runner` (`WordRAM.runner_meets`).

The main procedure `computeSCC` takes a graph's out-adjacency arrays `Assn.adj o b G.n (outAdj G)`
(valid for both `wadj` and `wadjNat` by framing out the weights), serializes them into
cslib-frontier's CSR input `[n, m] ++ offsets ++ targets`, invokes the relocated `sccProgram` via
`runner`, and copies the resulting component indices `comp` into the caller's output array, in
`O(G.n + G.m + 1)` time.

The output satisfies `IsTopoSCC G comp`:
* `comp.length = G.n` and `comp[v] < G.n` for all `v < G.n`,
* `comp[u] = comp[v] ↔ v ∈ G.scc u` for all `u, v < G.n`, and
* `comp[u] < comp[v]` for every edge `(u, v)` of `G` with `v ∉ G.scc u`
  (cslib-frontier's `indexComponents` already numbers SCCs in increasing topological order).

Modules provided for linking:
* `sccMod` (`"computeSCC"`, calling `"copy"` of `arrayMod` and `"sccRunner"`),
* `sccRunnerMod` (placing `runner sccWramProg sccWordConst (idx "sccRunner")` cleanly in a
  `Module String`, together with `sccRunnerMod_noRand`, `sccRunnerMod_hasAt`, and
  `nodup_append_sccRunnerMod`).
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std
open Cslib.Algorithms.Lean.DFS
open Cslib.Algorithms.WordRAM.DFS

namespace NegSSSP.Wram

/-! ### Topological SCC specification -/

/-- `comp` numbers the SCCs of `G` in topological order of the condensation DAG:
length `G.n`, entries below `G.n`, and `G.IsTopoSCC (fun v => comp.getD v 0)`. -/
def IsTopoSCC (G : Graph) (comp : List ℕ) : Prop :=
  comp.length = G.n ∧
  (∀ v < G.n, comp.getD v 0 < G.n) ∧
  G.IsTopoSCC (fun v => comp.getD v 0)

theorem IsTopoSCC.le_of_adj {G : Graph} {comp : List ℕ} (h : IsTopoSCC G comp)
    {u v : ℕ} (hu : u < G.n) (hv : v < G.n) (hadj : G.Adj u v) :
    comp.getD u 0 ≤ comp.getD v 0 :=
  h.2.2.le_of_adj hu hv hadj

/-! ### Converting `NegSSSP.Graph` to cslib-frontier's `DFS.Graph` -/

/-- Convert a valid `NegSSSP.Graph` to a `Cslib.Algorithms.WordRAM.DFS.Graph` with identical
CSR adjacency lists. -/
def toCslibGraph (G : Graph) (hG : EdgesValid G) : Cslib.Algorithms.WordRAM.DFS.Graph where
  n := G.n
  adj u := (outAdj G u.val).attach.map fun ⟨v, hv⟩ => ⟨v, outAdj_lt hG hv⟩

theorem toCslibGraph_adj_map_val (G : Graph) (hG : EdgesValid G) (u : Fin G.n) :
    ((toCslibGraph G hG).adj u).map Fin.val = outAdj G u.val := by
  simp [toCslibGraph]

theorem toCslibGraph_adj_length (G : Graph) (hG : EdgesValid G) (u : Fin G.n) :
    ((toCslibGraph G hG).adj u).length = (outAdj G u.val).length := by
  rw [← toCslibGraph_adj_map_val G hG u, List.length_map]

theorem csrOffset_toCslibGraph (G : Graph) (hG : EdgesValid G) {u : ℕ} (hu : u ≤ G.n) :
    csrOffset (toCslibGraph G hG).adj u = start (outAdj G) u := by
  induction u with
  | zero => rfl
  | succ u ih =>
    have hlt : u < (toCslibGraph G hG).n := by change u < G.n; omega
    rw [csrOffset_succ (toCslibGraph G hG).adj hlt, ih (by omega), start_succ]
    exact congrArg (start (outAdj G) u + ·) (toCslibGraph_adj_length G hG ⟨u, hlt⟩)

theorem toCslibGraph_m (G : Graph) (hG : EdgesValid G) :
    (toCslibGraph G hG).m = G.m := by
  unfold Cslib.Algorithms.WordRAM.DFS.Graph.m
  change csrOffset (toCslibGraph G hG).adj G.n = G.m
  rw [csrOffset_toCslibGraph G hG le_rfl, start_outAdj_n hG]

theorem encodeCSR_toCslibGraph (G : Graph) (hG : EdgesValid G) :
    (toCslibGraph G hG).encodeCSR =
      G.n :: G.m :: (offsets G.n (outAdj G) ++ targets G.n (outAdj G)) := by
  unfold Cslib.Algorithms.WordRAM.DFS.Graph.encodeCSR
  rw [toCslibGraph_m G hG]
  change G.n :: G.m :: ((List.range (G.n + 1)).map (csrOffset (toCslibGraph G hG).adj) ++
    (List.finRange G.n).flatMap fun u => ((toCslibGraph G hG).adj u).map Fin.val) = _
  congr 2
  congr 1
  · unfold offsets
    apply List.map_congr_left
    intro u hu
    exact csrOffset_toCslibGraph G hG (Nat.le_of_lt_succ (List.mem_range.mp hu))
  · unfold targets
    have hfr : List.finRange G.n = (List.range G.n).attach.map
        fun x => (⟨x.1, List.mem_range.mp x.2⟩ : Fin G.n) := by
      refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
      simp
    change (List.finRange G.n).flatMap (fun u : Fin G.n => ((toCslibGraph G hG).adj u).map Fin.val) = _
    rw [hfr, List.flatMap_map]
    have hcongr : (List.range G.n).attach.flatMap
        (fun a : { u // u ∈ List.range G.n } =>
          ((toCslibGraph G hG).adj ⟨a.1, List.mem_range.mp a.2⟩).map Fin.val) =
        (List.range G.n).attach.flatMap (fun a => outAdj G a.1) := by
      apply List.flatMap_congr; intro x _
      exact toCslibGraph_adj_map_val G hG ⟨x.1, List.mem_range.mp x.2⟩
    change (List.range G.n).attach.flatMap
      (fun a : { u // u ∈ List.range G.n } =>
        ((toCslibGraph G hG).adj ⟨a.1, List.mem_range.mp a.2⟩).map Fin.val) = _
    rw [hcongr]
    rw [← List.flatMap_map]
    exact congrArg (List.flatMap (outAdj G)) (by simp)

theorem edge_toCslibGraph_iff (G : Graph) (hG : EdgesValid G) (u v : Fin G.n) :
    Edge (toCslibGraph G hG).adj u v ↔ G.Adj u.val v.val := by
  unfold Edge
  rw [← mem_outAdj_iff, ← toCslibGraph_adj_map_val G hG u, List.mem_map]
  constructor
  · intro hv; exact ⟨v, hv, rfl⟩
  · rintro ⟨w, hw, hval⟩
    have : w = v := Fin.ext hval
    rwa [← this]

private theorem reaches_of_reflTransGen (G : Graph) (hG : EdgesValid G) {u v : Fin G.n}
    (h : Relation.ReflTransGen (Edge (toCslibGraph G hG).adj) u v) : G.Reaches u.val v.val := by
  induction h with
  | refl =>
    exact ⟨[u.val], ⟨by simp, by simp [u.isLt], List.isChain_singleton _⟩, rfl, rfl⟩
  | @tail b c _ hbc ih =>
    obtain ⟨p, ⟨hne, hmem, hch⟩, hhd, hlt⟩ := ih
    have hadj : G.Adj b.val c.val := (edge_toCslibGraph_iff G hG b c).mp hbc
    refine ⟨p ++ [c.val], ⟨by simp, ?_, ?_⟩, ?_, by simp⟩
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hmem x hx
      · simp only [List.mem_singleton] at hx; subst hx; exact c.isLt
    · rw [List.isChain_append]
      refine ⟨hch, List.isChain_singleton _, fun x hx y hy => ?_⟩
      rw [hlt] at hx; cases hx
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy; subst hy
      exact hadj
    · rw [List.head?_append_of_ne_nil _ hne, hhd]

private theorem reflTransGen_of_path (G : Graph) (hG : EdgesValid G) :
    ∀ {p : List ℕ} {u v : Fin G.n}, G.IsPathFromTo u.val v.val p →
      Relation.ReflTransGen (Edge (toCslibGraph G hG).adj) u v
  | [], _, _, ⟨⟨hne, _, _⟩, _, _⟩ => absurd rfl hne
  | [a], u, v, ⟨_, hhd, hlt⟩ => by
    simp only [List.head?_cons, Option.some.injEq] at hhd
    simp only [List.getLast?_singleton, Option.some.injEq] at hlt
    have : u = v := Fin.ext (hhd.symm.trans hlt)
    subst this; exact .refl
  | a :: b :: rest, u, v, ⟨⟨_, hmem, hch⟩, hhd, hlt⟩ => by
    simp only [List.head?_cons, Option.some.injEq] at hhd
    have hb : b < G.n := hmem b (by simp)
    rw [List.isChain_cons_cons] at hch
    have hedge : Edge (toCslibGraph G hG).adj u ⟨b, hb⟩ :=
      (edge_toCslibGraph_iff G hG u ⟨b, hb⟩).mpr (by simpa [hhd] using hch.1)
    have hrest : G.IsPathFromTo b v.val (b :: rest) :=
      ⟨⟨by simp, fun x hx => hmem x (List.mem_cons_of_mem a hx), hch.2⟩, rfl, by
        simpa [List.getLast?_cons_cons] using hlt⟩
    exact Relation.ReflTransGen.head hedge (reflTransGen_of_path G hG hrest)

theorem stronglyConnected_toCslibGraph_iff (G : Graph) (hG : EdgesValid G) (u v : Fin G.n) :
    StronglyConnected (toCslibGraph G hG).adj u v ↔ v.val ∈ G.scc u.val := by
  unfold StronglyConnected Graph.scc
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨reaches_of_reflTransGen G hG h1, reaches_of_reflTransGen G hG h2⟩
  · rintro ⟨⟨p1, hp1⟩, ⟨p2, hp2⟩⟩
    exact ⟨reflTransGen_of_path G hG hp1, reflTransGen_of_path G hG hp2⟩

/-- `sccWords (toCslibGraph G hG)` satisfies `IsTopoSCC G`. -/
theorem isTopoSCC_sccWords (G : Graph) (hG : EdgesValid G) :
    IsTopoSCC G (sccWords (toCslibGraph G hG)) := by
  have hcond : IsSCCCondensation (toCslibGraph G hG).adj
      (sccs (toCslibGraph G hG).adj (List.finRange (toCslibGraph G hG).n)) :=
    isSCCCondensation_sccs fun v => List.mem_finRange v
  have hlen : (sccWords (toCslibGraph G hG)).length = G.n := by
    simp [sccWords, toCslibGraph]
  have hget : ∀ u (hu : u < G.n),
      (sccWords (toCslibGraph G hG)).getD u 0 =
        indexComponents (sccs (toCslibGraph G hG).adj (List.finRange (toCslibGraph G hG).n))
          ⟨u, hu⟩ := by
    intro u hu
    rw [List.getD_eq_getElem _ _ (by omega)]
    simp only [sccWords, List.getElem_map, List.getElem_finRange]
    rfl
  have hcomps_le :
      (sccs (toCslibGraph G hG).adj (List.finRange (toCslibGraph G hG).n)).length ≤ G.n := by
    have hc := hcond.length_le_card
    rw [Fintype.card_fin] at hc
    exact hc
  refine ⟨hlen, ?_, ?_, ?_⟩
  · intro v hv
    rw [hget v hv]
    exact lt_of_lt_of_le (hcond.indexComponents_lt ⟨v, hv⟩) hcomps_le
  · intro u hu v hv
    dsimp only
    rw [hget u hu, hget v hv, hcond.indexComponents_eq_iff]
    exact stronglyConnected_toCslibGraph_iff G hG ⟨u, hu⟩ ⟨v, hv⟩
  · intro u hu v hv hadj hnscc
    dsimp only
    rw [hget u hu, hget v hv]
    exact hcond.indexComponents_lt_of_edge
      ((edge_toCslibGraph_iff G hG ⟨u, hu⟩ ⟨v, hv⟩).mpr hadj)
      (fun hsc => hnscc ((stronglyConnected_toCslibGraph_iff G hG ⟨u, hu⟩ ⟨v, hv⟩).mp hsc))

/-! ### Standalone WordRAM program for `sccProgram` via `det_ofCslib` -/

theorem scc_ofCslib_exists :
    ∃ (P : WordRAM.Program) (K W : ℕ), P.IsDeterministic ∧ P.IsNonRecursive ∧
      ∀ w, W ≤ w → ∀ (input : List ℕ), Cslib.WordRAM.InputFits w input →
        ∀ (out : List ℕ) (n : ℕ), Cslib.WordRAM.ExecutesList w sccProgram (.init input) out n →
          ∃ cost, (∀ ω, WordRAM.RunsTo w P input ω out cost) ∧
            cost ≤ K * (n + out.length + 1) :=
  WordRAMCslib.det_ofCslib sccProgram not_readsWidth_sccProgram

/-- Our standalone deterministic `WordRAM.Program` simulating cslib-frontier's `sccProgram`. -/
noncomputable def sccWramProg : WordRAM.Program := scc_ofCslib_exists.choose

/-- Constant factor of the `det_ofCslib` simulation of `sccProgram`. -/
noncomputable def sccSimK : ℕ := scc_ofCslib_exists.choose_spec.choose

/-- Minimum word size required by `sccWramProg`. -/
noncomputable def sccMinW : ℕ := scc_ofCslib_exists.choose_spec.choose_spec.choose

/-- Word-size constant `c` passed to `runner sccWramProg sccWordConst`. -/
noncomputable def sccWordConst : ℕ := max 4 sccMinW

theorem sccWramProg_isDeterministic : sccWramProg.IsDeterministic :=
  scc_ofCslib_exists.choose_spec.choose_spec.choose_spec.1

theorem one_le_sccWordConst : 1 ≤ sccWordConst := by
  unfold sccWordConst; omega

/-- Polynomial upper bound on the heap space consumed by `computeSCC` on a graph with `n`
vertices and `m` edges. -/
noncomputable def sccSpace (n m : ℕ) : ℕ :=
  n + m + 6 + 2 * (4 * n + 4 * m + 12) ^ sccWordConst

theorem sccSpace_mono {n₁ n₂ m₁ m₂ : ℕ} (hn : n₁ ≤ n₂) (hm : m₁ ≤ m₂) :
    sccSpace n₁ m₁ ≤ sccSpace n₂ m₂ := by
  unfold sccSpace
  have hpow : (4 * n₁ + 4 * m₁ + 12) ^ sccWordConst ≤ (4 * n₂ + 4 * m₂ + 12) ^ sccWordConst :=
    Nat.pow_le_pow_left (by omega) sccWordConst
  omega

theorem encodeCSR_length (G : Graph) (hG : EdgesValid G) :
    (toCslibGraph G hG).encodeCSR.length = G.n + G.m + 3 := by
  rw [encodeCSR_toCslibGraph G hG]
  simp only [List.length_cons, List.length_append, length_offsets_outAdj, length_targets_outAdj hG]
  omega

private theorem encodeCSR_foldr_max_le (G : Graph) (hG : EdgesValid G) :
    (toCslibGraph G hG).encodeCSR.foldr max 0 ≤ G.n + G.m := by
  have hle : ∀ x ∈ (toCslibGraph G hG).encodeCSR, x ≤ G.n + G.m := by
    intro x hx
    rw [encodeCSR_toCslibGraph G hG] at hx
    simp only [List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | rfl | hx | hx
    · omega
    · omega
    · simp only [offsets, List.mem_map, List.mem_range] at hx
      rcases hx with ⟨u, hu, rfl⟩
      have h1 := start_mono (outAdj G) (Nat.le_of_lt_succ hu)
      rw [start_outAdj_n hG] at h1; omega
    · have := targets_outAdj_lt hG hx; omega
  generalize (toCslibGraph G hG).encodeCSR = l at hle ⊢
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldr_cons]
    exact max_le (hle a (List.mem_cons_self ..)) (ih fun x hx => hle x (List.mem_cons_of_mem _ hx))

theorem sccWordSize_ge_minW (G : Graph) (hG : EdgesValid G) :
    sccMinW ≤ wordSize sccWordConst (toCslibGraph G hG).encodeCSR := by
  have h2 : 2 ≤ Nat.log 2 ((toCslibGraph G hG).encodeCSR.length +
      (toCslibGraph G hG).encodeCSR.foldr max 0 + 2) + 1 := by
    have hge : 2 ^ 1 ≤ (toCslibGraph G hG).encodeCSR.length +
        (toCslibGraph G hG).encodeCSR.foldr max 0 + 2 := by omega
    have := Nat.le_log_of_pow_le (by norm_num) hge
    omega
  unfold wordSize
  have hle : sccMinW ≤ sccWordConst := le_max_right 4 sccMinW
  calc sccMinW ≤ sccWordConst := hle
    _ = sccWordConst * 1 := (Nat.mul_one _).symm
    _ ≤ sccWordConst * _ := Nat.mul_le_mul_left _ (by omega)

theorem sccWordSize_fits_wordBound (G : Graph) (hG : EdgesValid G) :
    Cslib.WordRAM.Fits (wordSize sccWordConst (toCslibGraph G hG).encodeCSR)
      (toCslibGraph G hG).wordBound := by
  unfold Cslib.WordRAM.Fits Cslib.Algorithms.WordRAM.DFS.Graph.wordBound
  rw [toCslibGraph_m G hG]
  set x := (toCslibGraph G hG).encodeCSR
  set L := Nat.log 2 (x.length + x.foldr max 0 + 2) + 1
  have hlt : x.length + x.foldr max 0 + 2 < 2 ^ L := Nat.lt_pow_succ_log_self (by norm_num) _
  have hlen : x.length = G.n + G.m + 3 := encodeCSR_length G hG
  have hbase : G.n + G.m + 5 < 2 ^ L := by omega
  have hpow4 : (2 ^ L) ^ 4 ≤ 2 ^ wordSize sccWordConst x := by
    rw [← Nat.pow_mul, wordSize]
    exact Nat.pow_le_pow_right (by norm_num)
      (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right L (le_max_left 4 sccMinW))
  have h16 : 16 * (G.n + G.m + 1) < (G.n + G.m + 5) ^ 4 := by
    set s := G.n + G.m
    have h2 : (s + 5) ^ 4 = s ^ 4 + 20 * s ^ 3 + 150 * s ^ 2 + 500 * s + 625 := by ring
    omega
  exact lt_of_lt_of_le (lt_of_lt_of_le h16 (Nat.pow_le_pow_left hbase.le 4)) hpow4

theorem sccWordSize_le_linear (G : Graph) (hG : EdgesValid G) :
    wordSize sccWordConst (toCslibGraph G hG).encodeCSR ≤
      sccWordConst * (2 * G.n + 2 * G.m + 6) := by
  unfold wordSize
  apply Nat.mul_le_mul_left
  have hlen := encodeCSR_length G hG
  have hmax := encodeCSR_foldr_max_le G hG
  have hlog : Nat.log 2 ((toCslibGraph G hG).encodeCSR.length +
      (toCslibGraph G hG).encodeCSR.foldr max 0 + 2) ≤
      (toCslibGraph G hG).encodeCSR.length + (toCslibGraph G hG).encodeCSR.foldr max 0 + 2 :=
    Nat.log_le_self 2 _
  omega

theorem two_pow_sccWordSize_le (G : Graph) (hG : EdgesValid G) :
    2 ^ (wordSize sccWordConst (toCslibGraph G hG).encodeCSR + 1) ≤
      2 * (4 * G.n + 4 * G.m + 12) ^ sccWordConst := by
  set x := (toCslibGraph G hG).encodeCSR
  set k := x.length + x.foldr max 0 + 2
  have hpow_log : 2 ^ Nat.log 2 k ≤ k := Nat.pow_log_le_self 2 (by omega)
  have hbase : 2 ^ (Nat.log 2 k + 1) ≤ 2 * k := by
    rw [Nat.pow_succ]; omega
  have hk_le : 2 * k ≤ 4 * G.n + 4 * G.m + 12 := by
    have hlen : x.length = G.n + G.m + 3 := encodeCSR_length G hG
    have hmax : x.foldr max 0 ≤ G.n + G.m := encodeCSR_foldr_max_le G hG
    omega
  have h1 : 2 ^ wordSize sccWordConst x ≤ (4 * G.n + 4 * G.m + 12) ^ sccWordConst := by
    unfold wordSize
    rw [Nat.mul_comm, Nat.pow_mul]
    exact Nat.pow_le_pow_left (le_trans hbase hk_le) sccWordConst
  rw [Nat.pow_succ, Nat.mul_comm]
  exact Nat.mul_le_mul_left 2 h1

theorem sccWramProg_runsTo (G : Graph) (hG : EdgesValid G) (ω : ℕ → Bool) :
    ∃ cost, WordRAM.RunsTo (wordSize sccWordConst (toCslibGraph G hG).encodeCSR)
        sccWramProg (toCslibGraph G hG).encodeCSR ω (sccWords (toCslibGraph G hG)) cost ∧
      cost ≤ sccSimK * (257 * (G.n + G.m + 1) + 1) := by
  have hfit := sccWordSize_fits_wordBound G hG
  have hfits := (toCslibGraph G hG).inputFits_encodeCSR hfit
  have hspec := scc_ofCslib_exists.choose_spec.choose_spec.choose_spec.2.2
  obtain ⟨steps, hexec, hsteps⟩ :=
    computesListInTime_sccProgram (toCslibGraph G hG) _ hfit hfits
  obtain ⟨cost, hruns, hcost⟩ :=
    hspec _ (sccWordSize_ge_minW G hG) _ hfits _ _ hexec
  have hlen_out : (sccWords (toCslibGraph G hG)).length = G.n := by
    simp [sccWords, toCslibGraph]
  have hm_eq := toCslibGraph_m G hG
  refine ⟨cost, hruns ω, le_trans hcost (Nat.mul_le_mul_left _ ?_)⟩
  rw [hlen_out]
  have hsteps' : steps ≤ 256 * (G.n + G.m + 1) := by
    change steps ≤ 256 * ((toCslibGraph G hG).n + (toCslibGraph G hG).m + 1) at hsteps
    rw [hm_eq] at hsteps
    exact hsteps
  omega

/-! ### Module placing `runner sccWramProg sccWordConst` -/

/-- Name of the `f`-th relocated helper procedure inside `sccRunnerMod`. -/
def sccRunnerHelperName (f : ℕ) : String :=
  "__sccRunner_" ++ String.ofList (List.replicate f 'a')

/-- A `Module String` placing `runner sccWramProg sccWordConst (idx "sccRunner")` with entry point
named `"sccRunner"`. -/
noncomputable def sccRunnerMod : Module String :=
  ⟨("sccRunner", fun idx => runnerEntry sccWramProg sccWordConst (idx "sccRunner")) ::
    (List.range sccWramProg.procs.length).map fun f =>
      (sccRunnerHelperName f, fun idx =>
        relocStmt sccWramProg.regBound (idx "sccRunner") (sccWramProg.procs.getD f .nop))⟩

private theorem relocStmt_noRand {R b : ℕ} {s : Stmt} (h : s.NoRand) :
    (relocStmt R b s).NoRand := by
  induction s with
  | nop => trivial
  | assign _ _ => trivial
  | store _ _ => trivial
  | rand _ => exact h.elim
  | seq s t ihs iht => exact ⟨ihs h.1, iht h.2⟩
  | cond _ s t ihs iht => exact ⟨ihs h.1, iht h.2⟩
  | loop _ body ih => exact ih h
  | call _ _ _ => trivial
  | ret _ => trivial

private theorem computeWordSizeStmt_noRand (c a l w W t1 t2 t3 : ℕ) :
    (computeWordSizeStmt c a l w W t1 t2 t3).NoRand := by
  cases c <;> simp [computeWordSizeStmt, Stmt.NoRand]

private theorem copyWordsStmt_noRand (s d l i : ℕ) : (copyWordsStmt s d l i).NoRand := by
  simp [copyWordsStmt, Stmt.NoRand]

theorem sccRunnerMod_noRand : sccRunnerMod.NoRand := by
  intro q hq idx
  simp only [sccRunnerMod, List.mem_cons, List.mem_map, List.mem_range] at hq
  rcases hq with rfl | ⟨f, hf, rfl⟩
  · simp only [runnerEntry, Stmt.NoRand]
    exact ⟨computeWordSizeStmt_noRand .., trivial, copyWordsStmt_noRand .., trivial, trivial, trivial⟩
  · refine relocStmt_noRand ?_
    rw [List.getD_eq_getElem _ _ hf]
    exact sccWramProg_isDeterministic _ (List.getElem_mem hf)

theorem sccRunnerMod_bodies (idx : String → ℕ) :
    sccRunnerMod.bodies idx = runner sccWramProg sccWordConst (idx "sccRunner") := by
  simp only [Module.bodies, sccRunnerMod, runner, List.map_cons, List.map_map]
  congr 1
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  simp only [List.length_map] at h₂
  simp only [List.getElem_map, List.getElem_range, Function.comp_apply]
  rw [List.getD_eq_getElem _ _ h₂]

/-- In any linked program with distinct names containing `sccRunnerMod`, `runner` is placed at
`linkIndex ms "sccRunner"`. -/
theorem sccRunnerMod_hasAt {pre post : List (Module String)}
    (hnd : (linkNames (pre ++ sccRunnerMod :: post)).Nodup) :
    (link (pre ++ sccRunnerMod :: post)).HasAt
      (linkIndex (pre ++ sccRunnerMod :: post) "sccRunner")
      (runner sccWramProg sccWordConst (linkIndex (pre ++ sccRunnerMod :: post) "sccRunner")) := by
  have h1 := link_hasAt pre post sccRunnerMod
  have h0 := linkIndex_eq hnd 0 (by simp [sccRunnerMod])
  have hname : (sccRunnerMod.procs[0]'(by simp [sccRunnerMod])).1 = "sccRunner" := rfl
  rw [hname, Nat.add_zero] at h0
  rw [sccRunnerMod_bodies] at h1
  rw [h0] at h1 ⊢
  exact h1

/-- Distinctness helper for appending `sccRunnerMod` to a list of concrete modules whose names
avoid `"sccRunner"` and strings whose character list starts with `"__sccRunner_"`. -/
theorem nodup_append_sccRunnerMod {ms : List (Module String)}
    (hnd : (linkNames ms).Nodup)
    (hdisj : ∀ s ∈ linkNames ms, s ≠ "sccRunner" ∧ s.toList.take 12 ≠ "__sccRunner_".toList) :
    (linkNames (ms ++ [sccRunnerMod])).Nodup := by
  rw [linkNames, linkProcs_append, List.map_append, List.nodup_append]
  have hr_names : (linkProcs [sccRunnerMod]).map Prod.fst =
      "sccRunner" :: (List.range sccWramProg.procs.length).map sccRunnerHelperName := by
    simp [linkProcs, sccRunnerMod, List.map_map]
  have hinj : Function.Injective sccRunnerHelperName := by
    intro a b hab
    have hlen := congrArg (fun s : String => s.toList.length) hab
    simp [sccRunnerHelperName] at hlen
    exact hlen
  have hpref : ∀ f : ℕ, (sccRunnerHelperName f).toList.take 12 = "__sccRunner_".toList := by
    intro f
    simp [sccRunnerHelperName]
  have hne : ∀ f : ℕ, "sccRunner" ≠ sccRunnerHelperName f := by
    intro f h
    have hp := hpref f
    rw [← h] at hp
    exact absurd hp (by decide)
  rw [hr_names]
  refine ⟨hnd, ?_, ?_⟩
  · rw [List.nodup_cons]
    refine ⟨?_, (List.nodup_range).map hinj⟩
    simp only [List.mem_map, List.mem_range, not_exists, not_and]
    intro f _ h; exact hne f h.symm
  · intro a ha b hb hab
    subst hab
    have hda := hdisj a ha
    simp only [List.mem_cons, List.mem_map, List.mem_range] at hb
    rcases hb with rfl | ⟨f, _, rfl⟩
    · exact hda.1 rfl
    · exact hda.2 (hpref f)

/-! ### Wrapper procedure `computeSCC` -/

/-- Compute the SCCs of a graph in topological order.
Takes `[o, b, n, m, compAddr, h]` where `(o, b)` holds `Assn.adj o b n (outAdj G)`, `compAddr`
points to an array of `n` cells, and `h` is the heap pointer with `Assn.free h (2 ^ w - h)`.
Writes `comp` satisfying `IsTopoSCC G comp` into `compAddr` and returns the new heap pointer. -/
wram_def computeSCC (copyP runP : ℕ) (o, b, n, m, compAddr, h) {
  mem[h] := n
  mem[h + 1] := m
  x := copyP(o, h + 2, n + 1)
  x := copyP(b, h + 3 + n, m)
  h1 := h + n + m + 3
  h2 := runP(h, n + m + 3, h1)
  x := copyP(h1 + 1, compAddr, n)
  return h2
}

/-- Specification of `computeSCC`: computes a topological SCC numbering `IsTopoSCC G comp`
while leaving `Assn.adj o b G.n (outAdj G)` untouched. -/
def computeSCCSpec (w : ℕ) : Spec (Graph × List ℕ) where
  pre := fun (G, buf) args => ⨆ (o : ℕ) (b : ℕ) (compAddr : ℕ) (h : ℕ),
    ⌜args = [o, b, G.n, G.m, compAddr, h] ∧ EdgesValid G ∧ buf.length = G.n ∧
      1 < 2 ^ w ∧ h + sccSpace G.n G.m ≤ 2 ^ w⌝ *
      Assn.adj o b G.n (outAdj G) * Assn.list compAddr buf * Assn.free h (2 ^ w - h)
  post := fun (G, _) args v => ⨆ (o : ℕ) (b : ℕ) (compAddr : ℕ) (h : ℕ) (comp : List ℕ),
    ⌜args = [o, b, G.n, G.m, compAddr, h] ∧ h ≤ v ∧ v ≤ h + sccSpace G.n G.m ∧
      IsTopoSCC G comp⌝ *
      Assn.adj o b G.n (outAdj G) * Assn.list compAddr comp * Assn.free v (2 ^ w - v)

private theorem free_split_prefix (h k tot : ℕ) (hk : k ≤ tot) :
    Assn.free h tot = Assn.list h (List.replicate k 0) * Assn.free (h + k) (tot - k) := by
  have heq : tot = k + (tot - k) := by omega
  conv_lhs => rw [heq]
  exact Assn.free_add h k (tot - k)

private theorem seq_eq_cons (a : ℕ) (l : List ℕ) :
    Assn.seq a l = (a ↦ l.length) * Assn.list (a + 1) l := rfl

instance instAffine_block (a n : ℕ) : Affine (Assn.block a n) := ⟨Assn.noDebt_block a n⟩

/-- Cost constant for `computeSCC`. -/
noncomputable def computeSCCConst : ℕ :=
  runnerScale sccWramProg * (800 * sccSimK + 6 * sccWordConst + 10) + 120

theorem encodeCSR_unique_sccWords {G G' : Graph} (hG : EdgesValid G) (hG' : EdgesValid G')
    (heq : (toCslibGraph G hG).encodeCSR = (toCslibGraph G' hG').encodeCSR) :
    sccWords (toCslibGraph G hG) = sccWords (toCslibGraph G' hG') := by
  have hsame_graph : toCslibGraph G' hG' = toCslibGraph G hG := by
    cases hCG1 : toCslibGraph G' hG' with | mk n1 adj1 =>
    cases hCG2 : toCslibGraph G hG with | mk n2 adj2 =>
    have heq' : (Cslib.Algorithms.WordRAM.DFS.Graph.mk n1 adj1).encodeCSR =
        (Cslib.Algorithms.WordRAM.DFS.Graph.mk n2 adj2).encodeCSR := by
      rw [← hCG1, ← hCG2]; exact heq.symm
    have hn12 : n1 = n2 := by
      have := congrArg (fun l => l.getD 0 0) heq'
      simpa [Cslib.Algorithms.WordRAM.DFS.Graph.encodeCSR] using this
    subst hn12
    congr 1
    funext u
    have hcsr1 := Cslib.Algorithms.WordRAM.DFS.Graph.csrAt_init ⟨n1, adj1⟩
    have hcsr2 := Cslib.Algorithms.WordRAM.DFS.Graph.csrAt_init ⟨n1, adj2⟩
    rw [heq'] at hcsr1
    have hoff : ∀ k ≤ n1, csrOffset adj1 k = csrOffset adj2 k := fun k hk =>
      (hcsr1.1 k hk).symm.trans (hcsr2.1 k hk)
    have hlen_u : (adj1 u).length = (adj2 u).length := by
      have h1 := hoff u.val u.isLt.le
      have h2 := hoff (u.val + 1) u.isLt
      rw [csrOffset_succ adj1 u.isLt, csrOffset_succ adj2 u.isLt] at h2
      have hu_eta : (⟨u.val, u.isLt⟩ : Fin n1) = u := Fin.eta u _
      rw [hu_eta] at h2
      omega
    refine List.ext_getElem hlen_u fun k hk1 hk2 => Fin.ext ?_
    have h1 := hcsr1.2 u k hk1
    have h2 := hcsr2.2 u k hk2
    rw [hoff u.val u.isLt.le] at h1
    exact h1.symm.trans h2
  rw [hsame_graph]

theorem computeSCC_meets {w : ℕ} {p : Program} {f copyP runP : ℕ}
    (hp : p.procs[f]? = some (computeSCC copyP runP))
    (hcopy : Meets w p copyP ((copySpec w).withCost fun x _ => 17 * x.1.length + 10))
    (hrun : p.HasAt runP (runner sccWramProg sccWordConst runP)) :
    Meets w p f ((computeSCCSpec w).withCost fun x _ =>
      computeSCCConst * (x.1.n + x.1.m + 1)) := by
  set T : List ℕ → ℕ := fun x => sccSimK * (257 * x.length + 1)
  set Good : List ℕ → List ℕ → Prop := fun x out =>
    ∀ G : Graph, ∀ hG : EdgesValid G, x = (toCslibGraph G hG).encodeCSR →
      out = sccWords (toCslibGraph G hG)
  have hrunner : Meets w p runP (runnerSpec w sccWordConst sccWramProg T Good) :=
    runner_meets one_le_sccWordConst hrun
  sep_enter ⟨G, buf⟩ with hG hbuf hw hsp
  have hsp_lt : h + G.n + G.m + 5 < 2 ^ w := by
    unfold sccSpace at hsp
    have : 0 < 2 * (4 * G.n + 4 * G.m + 12) ^ sccWordConst :=
      Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
    omega
  have hle_tot : G.n + G.m + 3 ≤ 2 ^ w - h := by omega
  sep_apply free_split_prefix h (G.n + G.m + 3) (2 ^ w - h) hle_tot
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
  have hfree_eq : Assn.free (h + (G.n + G.m + 3)) (2 ^ w - h - (G.n + G.m + 3)) =
      Assn.free (h + G.n + G.m + 3) (2 ^ w - (h + G.n + G.m + 3)) := by
    congr 1 <;> omega
  sep_apply hfree_eq
  have hrun_bud : h + G.n + G.m + 3 +
      2 ^ (wordSize sccWordConst (toCslibGraph G hG).encodeCSR + 1) + 2 ≤ 2 ^ w := by
    have hpow := two_pow_sccWordSize_le G hG
    unfold sccSpace at hsp; omega
  have hrun_good : ∀ ω' : ℕ → Bool, ∃ out cost,
      RunsTo (wordSize sccWordConst (toCslibGraph G hG).encodeCSR)
        sccWramProg (toCslibGraph G hG).encodeCSR ω' out cost ∧
      cost ≤ T (toCslibGraph G hG).encodeCSR ∧ Good (toCslibGraph G hG).encodeCSR out := by
    intro ω'
    obtain ⟨cost, hr, hc⟩ := sccWramProg_runsTo G hG ω'
    refine ⟨sccWords (toCslibGraph G hG), cost, hr, ?_, fun G' hG' heq =>
      encodeCSR_unique_sccWords hG hG' heq⟩
    refine le_trans hc (Nat.mul_le_mul_left _ ?_)
    rw [hcsr_len]; omega
  have hrun_cost :
      runnerScale sccWramProg *
        (T (toCslibGraph G hG).encodeCSR + (toCslibGraph G hG).encodeCSR.length +
          wordSize sccWordConst (toCslibGraph G hG).encodeCSR + 1) ≤
      (computeSCCConst - 120) * (G.n + G.m + 1) := by
    have hws := sccWordSize_le_linear G hG
    have h1 : 257 * (G.n + G.m + 3) + 1 ≤ 800 * (G.n + G.m + 1) := by omega
    have hT : T (toCslibGraph G hG).encodeCSR ≤ 800 * sccSimK * (G.n + G.m + 1) := by
      simp only [T, hcsr_len]
      calc sccSimK * (257 * (G.n + G.m + 3) + 1)
          ≤ sccSimK * (800 * (G.n + G.m + 1)) := Nat.mul_le_mul_left _ h1
        _ = 800 * sccSimK * (G.n + G.m + 1) := by ring
    have h2 : 2 * G.n + 2 * G.m + 6 ≤ 6 * (G.n + G.m + 1) := by omega
    have hW : wordSize sccWordConst (toCslibGraph G hG).encodeCSR ≤
        6 * sccWordConst * (G.n + G.m + 1) :=
      le_trans hws (by
        calc sccWordConst * (2 * G.n + 2 * G.m + 6)
            ≤ sccWordConst * (6 * (G.n + G.m + 1)) := Nat.mul_le_mul_left _ h2
          _ = 6 * sccWordConst * (G.n + G.m + 1) := by ring)
    have hinner : T (toCslibGraph G hG).encodeCSR + (toCslibGraph G hG).encodeCSR.length +
        wordSize sccWordConst (toCslibGraph G hG).encodeCSR + 1 ≤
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
  sep_apply seq_eq_cons (h + G.n + G.m + 3) (sccWords (toCslibGraph G hG))
  have hout_len : (sccWords (toCslibGraph G hG)).length = G.n := by
    simp [sccWords, toCslibGraph]
  sep_step from (sccWords (toCslibGraph G hG), buf)
  sep_run
  · rw [hadj_unfold]
    sep_entail
    have hsub : computeSCCConst = (computeSCCConst - 120) + 120 := by
      unfold computeSCCConst; omega
    have htot : computeSCCConst * (G.n + G.m + 1) =
        (computeSCCConst - 120) * (G.n + G.m + 1) + 120 * (G.n + G.m + 1) := by
      conv_lhs => rw [hsub, Nat.add_mul]
    rw [length_offsets_outAdj, htlen, hout_len]
    have hnat :
        10 + (17 * (G.n + 1) + 10) + 9 + (17 * G.m + 10) + 18 +
          runnerScale sccWramProg *
            (T (toCslibGraph G hG).encodeCSR + (toCslibGraph G hG).encodeCSR.length +
              wordSize sccWordConst (toCslibGraph G hG).encodeCSR + 1) +
          9 + (17 * G.n + 10) + 9 ≤
        computeSCCConst * (G.n + G.m + 1) := by
      rw [htot]; omega
    have hnat_z := Int.ofNat_le.mpr hnat
    push_cast at hnat_z ⊢
    omega
  · have hpow := two_pow_sccWordSize_le G hG
    have h1 : 2 ^ wordSize sccWordConst (toCslibGraph G hG).encodeCSR ≤
        2 ^ (wordSize sccWordConst (toCslibGraph G hG).encodeCSR + 1) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    unfold sccSpace; omega
  · exact isTopoSCC_sccWords G hG

theorem computeSCC_meetsO {w : ℕ} {p : Program} {f copyP runP : ℕ}
    (hp : p.procs[f]? = some (computeSCC copyP runP))
    (hcopy : p.procs[copyP]? = some copy)
    (hrun : p.HasAt runP (runner sccWramProg sccWordConst runP)) :
    MeetsO w p f (computeSCCSpec w) fun x _ => x.1.n + x.1.m + 1 :=
  MeetsO.of_meets (computeSCC_meets hp (copy_meets hcopy) hrun)
    ⟨computeSCCConst, fun _ => by dsimp; wr_omega⟩

/-! ### Module -/

/-- The SCC module: `"computeSCC"` calls `"copy"` of `arrayMod` and `"sccRunner"` of
`sccRunnerMod`. -/
def sccMod : Module String :=
  ⟨[("computeSCC", fun idx => computeSCC (idx "copy") (idx "sccRunner"))]⟩

theorem sccMod_noRand : sccMod.NoRand := by wram_no_rand

/-- In every program placing `sccMod`, `arrayMod`, and `runner sccWramProg sccWordConst` at
`idx "sccRunner"`, `computeSCC` computes topological SCCs in `O(n + m + 1)` time. -/
theorem sccMod_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hp : sccMod.Placed p idx) (ha : arrayMod.Placed p idx)
    (hr : p.HasAt (idx "sccRunner") (runner sccWramProg sccWordConst (idx "sccRunner"))) :
    MeetsO w p (idx "computeSCC") (computeSCCSpec w) fun x _ => x.1.n + x.1.m + 1 :=
  computeSCC_meetsO
    (hp.get (n := "computeSCC") (b := fun idx => computeSCC (idx "copy") (idx "sccRunner"))
      (by simp [sccMod]))
    (arrayMod_get ha (n := "copy") (s := copy) (by simp [arrayMod]))
    hr

end NegSSSP.Wram
