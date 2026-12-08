module

public import WordRAM.Model
public import NegSSSP.Statement.Graph
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# The main theorem: statement

This file states Theorem 1.1 of B. Haeupler, Y. Jiang and T. Saranurak, *Deterministic
Negative-Weight Shortest Paths in Nearly Linear Time via Path Covers* (arXiv:2511.08551v1,
Section 1), over the machine of `WordRAM/Model.lean`.

> In the negative weight single-source shortest paths (SSSP) problem, given an `m`-edge
> `n`-vertex directed weighted graph `G = (V, E, w)` with possibly negative edge weight
> `w(e) ∈ {-W, …, W - 1, W}` for each `e ∈ E` and a source vertex `s ∈ V`, the goal is to either
> compute the distance from `s` to every other vertex or find a negative-weight cycle. (Section 1)

> **The single-source shortest path problem (SSSP).** Given a directed graph `G = (V, E)` with
> integer (possibly negative) edge weights and a source `s ∈ V`, either output `dist_G(s, v)` for
> every `v ∈ V`, or output a negative cycle of `G`. (Section 3)

> **Theorem 1.1 (Deterministic SSSP).** There is a deterministic algorithm solving the negative
> weight single-source shortest path problem in `O(m log⁸ n log(nW))` time.

How the statement reads the words of the paper:

* "A deterministic algorithm": a program `P` with no `rand` statement
  (`Program.IsDeterministic`). Its run is the same for every sequence `ω` of random bits, and the
  statement asks for a correct answer within the time bound for every `ω`.
* The paper bounds time only, and the statement allows recursion. The machine keeps the registers
  of each running procedure on a call stack outside memory. Each call is a step and adds one frame
  of a size fixed by the program, so the stack never has more frames than the run has steps.
* The paper does not name its machine. It is the word RAM of `WordRAM/Model.lean`, with words of
  `wordSize c input = c · (⌊log₂(len + max + 2)⌋ + 1)` bits for one fixed constant `c`, where
  `len` is the length of the input and `max` is its largest number. The input holds `n` and the
  absolute values of the weights, and its length is `4m + 3` with `m ≤ n²`, so words have
  `Θ(log(n + 2) + log(W + 2))` bits. When `n, W ≥ 2` this is `Θ(log(nW))`, as usual for shortest
  paths with integer weights.
* The input is `s :: G.encode` (`Graph.encode`: `n`, `m`, then each edge as its tail, its head and
  its weight in two words). Every valid graph is allowed (`Graph.IsValid`). `W` is the largest
  absolute value of a weight (`Graph.maxWeight`), the least `W` for which the weights lie in
  `{-W, …, W}`. The time bound grows with `W`, so it then holds for every larger `W` as well.
* "Either output `dist_G(s, v)` for every `v ∈ V`, or output a negative cycle of `G`": the output
  is `0` followed by the distances of the vertices `0, …, n - 1` from `s`, two words each
  (`WritesDist`: an integer or `+∞`), or `1`, `k` and the distinct vertices `v_1, …, v_k` of a
  negative cycle of `G` (`IsSSSPAnswer`). The cycle must be simple (`Graph.IsNegCycle`), which is
  stronger than the textbook "cycle" that the paper refers to.
* The distances in the output are never `-∞`. The paper lets a distance be `-∞` "so that every
  distance is well-defined", and `Graph.dist` keeps that value, but the output does not use it. So
  when a negative cycle can be reached from `s`, some distance is `-∞` and the output must be a
  negative cycle. Reading the convention as an allowed output would accept `-∞` in place of a
  cycle, a weaker statement than the usual problem and than what the paper proves: the reduction
  of Lemma 5.2 finds a negative cycle whenever `G` has one.
* When `G` has a negative cycle and none can be reached from `s`, both answers are correct, since
  the paper asks for "a negative cycle of `G`", not one reached from `s`, and every distance is
  then an integer or `+∞`. When `G` has no negative cycle, only the distances are correct.
* The time `O(m log⁸ n log(nW))` is at most `K·n + K·m·log⁸(n + 2)·log(nW + 2)` steps
  (`ssspTime`), with logarithms to base `2`. Writing `n + 2` for `n` and `nW + 2` for `nW` keeps
  the logarithms positive and changes them by at most a constant factor when `n, nW ≥ 2`. The term
  `K·n` is not in the printed bound. The output has `2n + 1` words, so no program meets the printed
  bound on graphs with many more vertices than edges. When `n ≤ m`, `K·n` is at most `K·m`.
* The program `P` and the constants `c` and `K` do not depend on the input.
-/

@[expose] public section

namespace NegSSSP

open WordRAM

/-- The output `out` answers SSSP on `G` from `s` (Section 3): either `0` followed by
`dist_G(s, v)` for `v = 0, …, n - 1`, two words each, each an integer or `+∞`, or `1`, `k`, and
the distinct vertices `v_1, …, v_k` of a negative cycle of `G`. -/
def IsSSSPAnswer (G : Graph) (s : ℕ) (out : List ℕ) : Prop :=
  (∃ ws : List (List ℕ), ws.length = G.n ∧ (∀ v < G.n, WritesDist (G.dist s v) (ws.getD v [])) ∧
      out = 0 :: ws.flatten) ∨
    ∃ c, G.IsNegCycle c ∧ out = 1 :: c.length :: c

/-- The time bound of Theorem 1.1, `K·n + K·m·log⁸(n + 2)·log(nW + 2)`, with logarithms to
base `2`. -/
noncomputable def ssspTime (K : ℝ) (G : Graph) : ℝ :=
  K * G.n + K * G.m * Real.logb 2 (G.n + 2) ^ 8 * Real.logb 2 (G.n * G.maxWeight + 2)

/-- **Theorem 1.1** (Deterministic SSSP, Section 1). There are a word size constant `c`, a
constant `K` and a deterministic program `P` such that, for every graph `G` with integer weights
and every source `s`, on the input `s :: G.encode` and on words of `wordSize c` bits, `P` halts
with the distances from `s` or a simple negative cycle of `G`, within
`K·n + K·m·log⁸(n + 2)·log(nW + 2)` steps. -/
def SSSPStatement : Prop :=
  ∃ (c : ℕ) (K : ℝ) (P : Program), P.IsDeterministic ∧
    ∀ G : Graph, G.IsValid → ∀ s < G.n, ∀ ω, ∃ out cost,
      RunsTo (wordSize c (s :: G.encode)) P (s :: G.encode) ω out cost ∧
      IsSSSPAnswer G s out ∧ (cost : ℝ) ≤ ssspTime K G

end NegSSSP
