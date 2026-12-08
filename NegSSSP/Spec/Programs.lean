module

public import WordRAM.Sep.CostSpec
public import WordRAM.Sep.Layouts
public import NegSSSP.Wram.GraphLayout
public import NegSSSP.Wram.SignedInt
public import NegSSSP.Wram.SCC
public import NegSSSP.Graph.Defs
public import NegSSSP.PathCover.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log

/-!
# Specifications of the main programs

The programs of Theorem 1.1 call one another: the program of Lemma 5.2 calls a restricted SSSP
solver (Lemma 5.3), whose recursion `kSSSP` calls the path cover program (Theorem 4.5) and the
programs of Lemmas 5.4 and 5.5, and these call Dijkstra's algorithm. This file states the specification of each callee; each caller takes its callees' specifications
as hypotheses (`MeetsO w p f (spec w) cost`), as `computeSCC` takes the one of `copy`.

Only definitions are here. Each specification says what the paper's result says, on the memory
layouts of `NegSSSP/Wram/GraphLayout.lean`:

* `nonnegSSSPSpec`: Dijkstra's algorithm on a graph with nonnegative weights (the distances and a
  shortest-path tree), cost `nonnegSSSPCost`, that is `O((n + m) log n)`.
* `lemma54Spec`: Lemma 5.4, the distances in a graph whose edges inside SCCs are nonnegative,
  cost `nonnegSSSPCost`. It runs on every valid graph, within its cost, and its answer is correct
  when the edges inside SCCs are nonnegative.
* `lemma55Spec`: Lemma 5.5, the distances in a graph without negative cycles whose shortest paths
  from `s` use at most `k` negative edges, cost `lemma55Cost`, that is `O(k (n + m) log n)`. It
  runs on every valid graph, and its answer is correct under these two conditions. It asks for
  `k ≤ n`: Appendix A bounds the time by `O(km log |V(G')|) = O(km log n)` "since
  `|V(G')| ≤ (k + 1) n`", which needs `k` polynomial in `n`, and `k ≤ n` loses nothing, since a
  simple path has fewer than `n` edges (and `kSSSP` calls Lemma 5.5 only with `k ≤ n`).
* `pathCoverSpec`: Theorem 4.5 as Section 5.1 uses it, a path cover with representatives with
  `IsPathCoverOutput`, cost `pathCoverCost`, that is `O(√λ (n + m) log² n)` (one `log` more than
  Theorem 4.5 states; see `corrections/paper.md`, entries 1 and 6).
* `restrictedSSSPSpec`: Lemma 5.3, a shortest-path tree of a restricted graph (Definition 5.1),
  cost `restrictedSSSPCost`, that is `O((n + m) log⁸ n)`. It runs on every valid graph that meets
  the local conditions of Definition 5.1 (`IsPreRestricted`), and its answer is correct when the
  graph is restricted.

**Why three of them run beyond the paper's condition.** The reduction of Lemma 5.2 calls the
restricted solver on graphs that are not restricted when `G` has a negative cycle, and detects the
cycle by checking the answer. [BCF23] relies on the solver stopping within its time bound on every
such input. A specification says nothing outside its precondition, not even that the program
stops, so the precondition of `restrictedSSSPSpec` holds the conditions that can be checked
locally, and the cycle condition moves to the postcondition. The solver then runs Lemmas 5.4 and
5.5 on graphs built from answers that may be wrong, so the same holds for them. The answers that
may be wrong still have the shape of answers (`IsDistShape`), so that callers can compute with
them.

**Conventions.** The arguments are the addresses of the arrays, the numbers of vertices and edges,
the other inputs, and the heap pointer `h`. A procedure owns the free cells from `h` to
`h + space` (`Assn.free`, without credits) and returns the new heap pointer `h + space`; the tank
after it (`Assn.tank (h + space) r`) is the caller's and comes back unchanged. The free cells carry
no credits because memory is not time: the time of a call is its cost, while `computeSCC`, which
runs `sccProgram` through `runner`, reserves `2 ^ wordSize` cells, polynomially many, and touches
few of them. (With `Assn.tank h (space + r)`, a caller would pay one step per reserved cell.)
The outputs lie at fixed places from `h`, or, when their size is not known in advance (the path
cover), the procedure writes their addresses and sizes in a header at `h`. What else it used is given up (`Assn.gc`). Distances are written one word each
(`DistWord`). Numbers are bounded by `WordFits`: each specification asks for words wide enough
for a polynomial in `n` and the largest absolute weight `W`, with an exponent that covers the
numbers of the program and of its callees. The space functions and the exponents are explicit constants covering each procedure and its
callees.
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace NegSSSP.Spec

open NegSSSP.Wram

/-! ## Distances and trees in memory -/

/-- A distance in one word: `0` for `+∞`, and `encInt z + 1` for an integer `z`. -/
def DistWord (x : EReal) (d : ℕ) : Prop :=
  (x = ⊤ ∧ d = 0) ∨ ∃ z : ℤ, x = ((z : ℝ) : EReal) ∧ d = encInt z + 1

/-- `ds` has the shape of a list of distances in `G` without being one: `n` words, each `+∞` or
an integer of absolute value at most `(n + 1)² (W + 1)`. -/
def IsDistShape (G : Graph) (ds : List ℕ) : Prop :=
  ds.length = G.n ∧ ∀ v < G.n, ds.getD v 0 = 0 ∨
    ∃ z : ℤ, z.natAbs ≤ (G.n + 1) ^ 2 * (G.maxWeight + 1) ∧ ds.getD v 0 = encInt z + 1

/-- The conditions of Definition 5.1 (`Graph.IsRestricted`) that do not concern cycles: weights in
`[-1, n]`, `s < n`, and an edge of weight `0` from `s` to every other vertex. -/
def IsPreRestricted (H : Graph) (s : ℕ) : Prop :=
  (∀ e ∈ H.edges, -1 ≤ e.2.2 ∧ e.2.2 ≤ H.n) ∧ s < H.n ∧ ∀ v < H.n, v ≠ s → (s, v, 0) ∈ H.edges

/-- `ds` holds the distances from `s` in `G`, one word each. -/
def IsDistList (G : Graph) (s : ℕ) (ds : List ℕ) : Prop :=
  ds.length = G.n ∧ ∀ v < G.n, DistWord (G.dist s v) (ds.getD v 0)

/-- `par` holds the parents of a shortest-path tree of `G` from `s`. -/
def IsParList (G : Graph) (s : ℕ) (par : List ℕ) : Prop :=
  par.length = G.n ∧ G.IsSPT s fun v => par.getD v 0

/-- Words of `w` bits are wide enough for `G`: `(n + 2)^e · (W + 2)^e < 2^w`. -/
def WordFits (e : ℕ) (G : Graph) (w : ℕ) : Prop :=
  (G.n + 2) ^ e * (G.maxWeight + 2) ^ e < 2 ^ w

/-- `⌈log₂ (n + 2)⌉`, the logarithm in the costs. -/
def lg (n : ℕ) : ℕ := Nat.clog 2 (n + 2)

/-! ## Dijkstra's algorithm -/

/-- Memory used by `nonnegSSSPSpec`, outputs included. -/
def nonnegSSSPSpace (n : ℕ) : ℕ := 16 * n + 16

/-- Exponent of `WordFits` for `nonnegSSSPSpec`. -/
def nonnegSSSPFit : ℕ := 3

/-- Cost of `nonnegSSSPSpec` and of `lemma54Spec`: `(n + m + 1) ⌈log₂ (n + 2)⌉`. -/
def nonnegSSSPCost (G : Graph) : ℕ := (G.n + G.m + 1) * lg G.n

/-- Dijkstra's algorithm from `s` on a valid graph with nonnegative weights, given by its
out-adjacency arrays: the distances from `s` at `h` and the parents of a shortest-path tree at
`h + n`. Arguments `[o, b, wt, n, m, s, h]`. -/
def nonnegSSSPSpec (w : ℕ) : Spec (Graph × ℕ × ℕ) where
  pre := fun (G, s, r) args => ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (h : ℕ),
    ⌜args = [o, b, wt, G.n, G.m, s, h] ∧ G.IsValid ∧ G.IsNonneg ∧ s < G.n ∧
      WordFits nonnegSSSPFit G w ∧ h + nonnegSSSPSpace G.n < 2 ^ w⌝ *
      wadjNat o b wt G * Assn.free h (nonnegSSSPSpace G.n) * Assn.tank (h + nonnegSSSPSpace G.n) r
  post := fun (G, s, r) args v => ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (h : ℕ) (ds : List ℕ)
      (par : List ℕ),
    ⌜args = [o, b, wt, G.n, G.m, s, h] ∧ v = h + nonnegSSSPSpace G.n ∧
      IsDistList G s ds ∧ IsParList G s par⌝ *
      wadjNat o b wt G * Assn.list h ds * Assn.list (h + G.n) par * Assn.gc * Assn.tank v r

/-! ## Lemmas 5.4 and 5.5 -/

/-- Memory used by `lemma54Spec`, the output included. Includes `sccSpace n m` for `computeSCC`
(which runs `sccProgram` through `runner`). -/
noncomputable def lemma54Space (n m : ℕ) : ℕ := sccSpace n m + 64 * (n + m) + 64

/-- Exponent of `WordFits` for `lemma54Spec`: Dijkstra's algorithm runs on `G_φ`, whose weights
are at most `W (n + 1)`, so it needs `(n + 2)³ (W (n + 1) + 2)³ ≤ (n + 2)⁶ (W + 2)⁶`. -/
def lemma54Fit : ℕ := 6

/-- Lemma 5.4: the distances from `s` in a valid graph whose edges inside SCCs have nonnegative
weight, given by its out-adjacency arrays with signed weights, at `h`. On every valid graph it
stops within its cost with words of the shape of distances (`IsDistShape`), and they are the
distances when the edges inside SCCs are nonnegative. Arguments `[o, b, wt, n, m, s, h]`. -/
def lemma54Spec (w : ℕ) : Spec (Graph × ℕ × ℕ) where
  pre := fun (G, s, r) args => ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (h : ℕ),
    ⌜args = [o, b, wt, G.n, G.m, s, h] ∧ G.IsValid ∧ s < G.n ∧
      WordFits lemma54Fit G w ∧ h + lemma54Space G.n G.m < 2 ^ w⌝ *
      wadj o b wt G * Assn.free h (lemma54Space G.n G.m) * Assn.tank (h + lemma54Space G.n G.m) r
  post := fun (G, s, r) args v => ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (h : ℕ) (ds : List ℕ),
    ⌜args = [o, b, wt, G.n, G.m, s, h] ∧ v = h + lemma54Space G.n G.m ∧ IsDistShape G ds ∧
      ((∀ e ∈ G.edges, e.2.1 ∈ G.scc e.1 → 0 ≤ e.2.2) → IsDistList G s ds)⌝ *
      wadj o b wt G * Assn.list h ds * Assn.gc * Assn.tank v r

/-- Memory used by `lemma55Spec`, the output included. Includes `lemma54Space` on the
`(k + 1)`-layer graph (at most `(k + 1) n` vertices and `(k + 1) m` edges). -/
noncomputable def lemma55Space (n m k : ℕ) : ℕ :=
  lemma54Space ((k + 1) * n) ((k + 1) * m) + 128 * (k + 1) * (n + m + 1)

/-- Exponent of `WordFits` for `lemma55Spec`: Lemma 5.4 runs on `k + 1 ≤ n + 1` layers, that is on
at most `(n + 1) n ≤ (n + 2)²` vertices. -/
def lemma55Fit : ℕ := 12

/-- Cost of `lemma55Spec`: `(k + 1) (n + m + 1) ⌈log₂ (n + 2)⌉`. -/
def lemma55Cost (G : Graph) (k : ℕ) : ℕ := (k + 1) * (G.n + G.m + 1) * lg G.n

/-- Lemma 5.5: the distances from `s` in a valid graph with no negative cycle in which every
shortest path from `s` uses at most `k ≤ n` negative edges, at `h`. On every valid graph it stops
within its cost with words of the shape of distances, and they are the distances under these two
conditions. Arguments `[o, b, wt, n, m, s, k, h]`. -/
def lemma55Spec (w : ℕ) : Spec (Graph × ℕ × ℕ × ℕ) where
  pre := fun (G, s, k, r) args => ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (h : ℕ),
    ⌜args = [o, b, wt, G.n, G.m, s, k, h] ∧ G.IsValid ∧ s < G.n ∧ k ≤ G.n ∧
      WordFits lemma55Fit G w ∧ h + lemma55Space G.n G.m k < 2 ^ w⌝ *
      wadj o b wt G * Assn.free h (lemma55Space G.n G.m k) * Assn.tank (h + lemma55Space G.n G.m k) r
  post := fun (G, s, k, r) args v => ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (h : ℕ) (ds : List ℕ),
    ⌜args = [o, b, wt, G.n, G.m, s, k, h] ∧ v = h + lemma55Space G.n G.m k ∧
      IsDistShape G ds ∧
      ((∀ c, ¬ G.IsNegCycle c) → (∀ v p, G.IsShortestPath s v p → G.negCount p ≤ k) →
        IsDistList G s ds)⌝ *
      wadj o b wt G * Assn.list h ds * Assn.gc * Assn.tank v r

/-! ## The path cover (Theorem 4.5) -/

/-- What Section 5.1 uses of a path cover `(G', π, rep)` of `H` (Theorem 4.5): `G'` is valid, it is
a `d`-path cover of `H` with diameter slack `λ` and representatives (`IsRepPathCover`), it has at
most `(1 + c · log²(n + 2) / √λ) · m` edges, and `∑_{v ∈ V(G')} deg_H(π(v))` is at most
`(1 + c · log²(n + 2) / √λ) · 2m` (the paper writes `m` here; see `corrections/paper.md`, entry 2). The
constant `c` is a parameter; `theorem_4_5` gives one. -/
def IsPathCoverOutput (c : ℝ) (H G' : Graph) (π rep : ℕ → ℕ) (d lam : ℕ) : Prop :=
  G'.IsValid ∧ H.IsRepPathCover G' π rep (d : ℝ) (lam : ℝ) ∧
    (G'.m : ℝ) ≤ (1 + c * Real.logb 2 ((H.n : ℝ) + 2) ^ 2 / Real.sqrt (lam : ℝ)) * (H.m : ℝ) ∧
    ((∑ v ∈ Finset.range G'.n, H.deg (π v) : ℕ) : ℝ) ≤
      (1 + c * Real.logb 2 ((H.n : ℝ) + 2) ^ 2 / Real.sqrt (lam : ℝ)) * (2 * (H.m : ℝ))

/-- Exponent of `WordFits` for `pathCoverSpec`: covers `(2 m)² ≤ 4 n⁴` for the Case 1 integer test
and `n W + 2 d_eff + 2` for bounded-distance Dijkstra growing. -/
def pathCoverFit : ℕ := 5

/-- Cost of `pathCoverSpec`: `(n + m + 1) (⌊√λ⌋ + 1) ⌈log₂ (n + 2)⌉²`. -/
def pathCoverCost (H : Graph) (lam : ℕ) : ℕ := (H.n + H.m + 1) * (Nat.sqrt lam + 1) * lg H.n ^ 2

/-- The path cover of Theorem 4.5 on a valid graph with nonnegative weights, for `1 ≤ d` and
`λ ≥ 10000 log⁴(n + 2)`. It returns the new heap pointer `h + space`, and writes at `h` the
header `[n', m', o', b', wt', p, q]`: `G'` (with `n'` vertices and `m'` edges) has its
out-adjacency arrays at `o', b', wt'`, `π` is the list of length `n'` at `p`, and `rep` is the
list of length `n` at `q`. Arguments `[o, b, wt, n, m, d, λ, h]`. -/
def pathCoverSpec (w : ℕ) (c : ℝ) (space : ℕ → ℕ → ℕ → ℕ) :
    Spec (Graph × ℕ × ℕ × ℕ) where
  pre := fun (H, d, lam, r) args => ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (h : ℕ),
    ⌜args = [o, b, wt, H.n, H.m, d, lam, h] ∧ H.IsValid ∧ H.IsNonneg ∧ 1 ≤ d ∧
      10000 * Real.logb 2 ((H.n : ℝ) + 2) ^ 4 ≤ (lam : ℝ) ∧
      WordFits pathCoverFit H w ∧ h + space H.n H.m lam < 2 ^ w⌝ *
      wadjNat o b wt H * Assn.free h (space H.n H.m lam) * Assn.tank (h + space H.n H.m lam) r
  post := fun (H, d, lam, r) args v => ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (h : ℕ) (G' : Graph)
      (o' : ℕ) (b' : ℕ) (wt' : ℕ) (p : ℕ) (q : ℕ) (πs : List ℕ) (reps : List ℕ),
    ⌜args = [o, b, wt, H.n, H.m, d, lam, h] ∧ v = h + space H.n H.m lam ∧
      πs.length = G'.n ∧ reps.length = H.n ∧
      IsPathCoverOutput c H G' (fun x => πs.getD x 0) (fun x => reps.getD x 0) d lam⌝ *
      wadjNat o b wt H * Assn.list h [G'.n, G'.m, o', b', wt', p, q] *
      wadjNat o' b' wt' G' * Assn.list p πs * Assn.list q reps * Assn.gc *
      Assn.tank v r

/-! ## Restricted SSSP (Lemma 5.3) -/

/-- Exponent of `WordFits` for `restrictedSSSPSpec`. It covers the numbers of all levels of the
recursion of `kSSSP`, whose graphs have polynomially many vertices. -/
def restrictedSSSPFit : ℕ := 128

/-- Cost of `restrictedSSSPSpec`: `(n + m + 1) ⌈log₂ (n + 2)⌉⁸`. -/
def restrictedSSSPCost (H : Graph) : ℕ := (H.n + H.m + 1) * lg H.n ^ 8

/-- Lemma 5.3: the parents of a shortest-path tree from `s` of a restricted graph (Definition 5.1),
given by its out-adjacency arrays with signed weights, at `h`. On every valid graph that meets the
local conditions of Definition 5.1 it stops within its cost with `n` words, and they are the
parents of a shortest-path tree when the graph is restricted. It returns the new heap pointer
`h + space`. Arguments `[o, b, wt, n, m, s, h]`. -/
def restrictedSSSPSpec (w : ℕ) (space : ℕ → ℕ → ℕ) : Spec (Graph × ℕ × ℕ) where
  pre := fun (H, s, r) args => ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (h : ℕ),
    ⌜args = [o, b, wt, H.n, H.m, s, h] ∧ H.IsValid ∧ IsPreRestricted H s ∧
      WordFits restrictedSSSPFit H w ∧ h + space H.n H.m < 2 ^ w⌝ *
      wadj o b wt H * Assn.free h (space H.n H.m) * Assn.tank (h + space H.n H.m) r
  post := fun (H, s, r) args v => ⨆ (o : ℕ) (b : ℕ) (wt : ℕ) (h : ℕ) (par : List ℕ),
    ⌜args = [o, b, wt, H.n, H.m, s, h] ∧ v = h + space H.n H.m ∧ par.length = H.n ∧
      (H.IsRestricted s → IsParList H s par)⌝ *
      wadj o b wt H * Assn.list h par * Assn.gc * Assn.tank v r

end NegSSSP.Spec
