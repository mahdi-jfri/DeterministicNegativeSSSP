# Deterministic negative-weight shortest paths in nearly linear time, in Lean

This repository contains a Lean 4 proof of Theorem 1.1 of B. Haeupler, Y. Jiang and
T. Saranurak, *Deterministic Negative-Weight Shortest Paths in Nearly Linear Time via Path Covers*
([arXiv:2511.08551v1](https://arxiv.org/abs/2511.08551v1)).

> **Theorem 1.1.** There is a deterministic algorithm solving the negative weight single-source
> shortest path problem in `O(m log⁸ n log(nW))` time.

The algorithm is one program for the word RAM, with no random bits. The proof shows that on every
input the program halts within `K·n + K·m·log⁸(n + 2)·log(nW + 2)` steps, for a constant `K`, with
the distances from the source or with a negative cycle. This is the paper's bound when `n = O(m)`.
The term `K·n` pays for writing the `n` distances, which the paper's bound leaves out.

```lean
theorem NegSSSP.theorem_1_1 : SSSPStatement
```

[`NegSSSP/Comparator/Challenge.lean`](NegSSSP/Comparator/Challenge.lean) states the theorem, and
[`NegSSSP/Comparator/Solution.lean`](NegSSSP/Comparator/Solution.lean) proves it. The challenge
imports only Mathlib: it repeats the definitions of the three files of the statement, so it can
be read without the library.

The formalization found places where the paper is wrong. The proofs here fix them.
[`corrections/paper.md`](corrections/paper.md) describes each one, and
[`paper/deterministic-negative-sssp-corrected.pdf`](paper/deterministic-negative-sssp-corrected.pdf)
is a copy of the paper with each one corrected in place. None of them changes Theorem 1.1.

- The theorem depends only on `propext`, `Classical.choice` and `Quot.sound`.
- The library has about 150 files and 95,000 lines of Lean, excluding dependencies.

## The statement

| Theorem | Statement | Weights | Output | Time |
| --- | --- | --- | --- | --- |
| `theorem_1_1` | `SSSPStatement` | integers in `{-W, …, W}` | the distances from `s`, or a negative cycle | `K·n + K·m·log⁸(n + 2)·log(nW + 2)` |

The statement is in [`NegSSSP/Statement/Main.lean`](NegSSSP/Statement/Main.lean), and the graphs,
paths, distances and the encoding of the input are in
[`NegSSSP/Statement/Graph.lean`](NegSSSP/Statement/Graph.lean). It says: there are a word size
constant `c`, a constant `K` and one program `P` with no `rand` statement with the following
property. For every directed graph `G` on `n` vertices with `m` edges and integer weights, every
source `s`, and all random bits `ω` (which `P` does not read), `P` halts on the input, at the word
size `wordSize c`, with a correct answer, within `K·n + K·m·log⁸(n + 2)·log(nW + 2)` steps, where
`W` is the largest absolute value of a weight.

- The input is `s`, then `n`, then `m`, then each edge as its tail, its head and its weight. Loops
  are allowed, and parallel edges are not.
- The output is `0` followed by `dist_G(s, v)` for `v = 0, …, n − 1`, each an integer or `+∞`, or
  `1`, `k` and the distinct vertices `v_1, …, v_k` of a negative cycle of `G`.

[`NegSSSP/Checks/StatementExamples.lean`](NegSSSP/Checks/StatementExamples.lean) checks the
definitions on three small graphs.

## Readings of the paper

The docstring of [`NegSSSP/Statement/Main.lean`](NegSSSP/Statement/Main.lean) explains how the
statement reads the paper. In short:

- "A deterministic algorithm" is one program with no `rand` statement
  (`WordRAM.Program.IsDeterministic`). The statement asks for the run on all random bits. For a
  deterministic program these runs are all the same.
- The output never contains `-∞`. The paper sets a distance to `-∞` "so that every distance is
  well-defined", but asks for the distances or a negative cycle. So when the source reaches a
  negative cycle, the program must output a cycle. The cycle must be simple.
- Time `O(m log⁸ n log(nW))` means at most `K·n + K·m·log⁸(n + 2)·log(nW + 2)` steps, with
  logarithms to base 2. The output has `2n + 1` words, so the term `K·n` is needed when `G` has
  many more vertices than edges. Writing `n + 2` for `n` and `nW + 2` for `nW` keeps the
  logarithms positive.

## The machine model

The machine is the word RAM of the package [WordRAM](https://github.com/mahdi-jfri/WordRam)
(`WordRAM/Model.lean`, pinned in [`lakefile.toml`](lakefile.toml)). A program is a list of
procedures. Every operation on words costs one step, whatever the values are, and a call costs one
step. Words have `wordSize c input = c · (⌊log₂(len + max + 2)⌋ + 1)` bits, where `len` is the
length of the input and `max` is its largest number. The input holds `n` and the absolute values
of the weights, and its length is `4m + 3` with `m ≤ n²`, so words have
`Θ(log(n + 2) + log(W + 2))` bits. When `n, W ≥ 2` this is `Θ(log(nW))`, as usual for shortest
paths with integer weights. The paper bounds only the
time, and the statement allows recursion: the machine keeps the registers of each running
procedure on a call stack outside memory. The package also provides the program logic, the proof
tactics and the linking of programs that the proofs use.

## Cited results

Every result of another work that the proofs use is proved, here or in a package that this
library imports:

- Lemma 3.1, Johnson's reweighting (`NegSSSP.Graph.lemma_3_1`);
- Lemma 5.2, the reduction of [BCF23, Sections 4 and 5] from general graphs to restricted graphs
  (Definition 5.1), proved here for any deterministic restricted solver
  (`NegSSSP.Reduction.ssspReduction_isSSSPAnswer`, and `NegSSSP.Reduction.ssspStatement_of_callees`
  for the programs). [BCF23] is K. Bringmann, A. Cassis and N. Fischer, *Negative-Weight
  Single-Source Shortest Paths in Near-Linear Time: Now Faster!*
  ([arXiv:2304.05279v1](https://arxiv.org/abs/2304.05279v1)). See `corrections/paper.md` for why
  its argument needs a change here;
- Dijkstra's algorithm with a binary heap, as Sections 4 and 5 use it: a full run on a graph with
  nonnegative weights in `O((n + m) log n)` time, and the interleaved forward and backward ball
  growing of Section 4.2 (`NegSSSP/Dijkstra/`);
- the strongly connected components of a graph in topological order, in `O(n + m)` time, by the
  program of [cslib-frontier](https://github.com/cslib-community/cslib-frontier) (Kosaraju's
  algorithm), which WordRAM relates to its own word RAM (`NegSSSP/Wram/SCC.lean`).

## The paper's results

| Paper | Lean | File |
| --- | --- | --- |
| Lemma 3.1 | `NegSSSP.Graph.lemma_3_1` | `NegSSSP/Graph/Potential.lean` |
| Theorem 4.5 | `NegSSSP.PathCover.theorem_4_5` (with `theorem_4_5_correct`) | `NegSSSP/PathCover/Size/Theorem45.lean`, `NegSSSP/PathCover/Correct.lean` |
| Lemma 4.8 | `NegSSSP.PathCover.lemma_4_8` | `NegSSSP/PathCover/Growing.lean` |
| Lemma 4.9 | `NegSSSP.PathCover.lemma_4_9` | `NegSSSP/PathCover/Size/Lemma49.lean` |
| Lemma 4.10 | `NegSSSP.PathCover.lemma_4_10`, `lemma_4_10_work` | `NegSSSP/PathCover/Size/Lemma410.lean`, `Work.lean` |
| Lemma 4.11 | `NegSSSP.PathCover.lemma_4_11` | `NegSSSP/PathCover/Size/Lemma410.lean` |
| Lemma 5.2 | `NegSSSP.Reduction.ssspReduction_isSSSPAnswer` | `NegSSSP/Reduction/Main.lean` |
| Lemma 5.3 | `NegSSSP.KSSSP.lemma_5_3_math`, `restrictedSSSP_meetsO` | `NegSSSP/KSSSP/Recurrence.lean`, `NegSSSP/KSSSP/Prog/Main.lean` |
| Lemma 5.4 | `NegSSSP.FewNeg.lemma_5_4` | `NegSSSP/FewNeg/Lemma54.lean` |
| Lemma 5.5 | `NegSSSP.FewNeg.lemma_5_5` | `NegSSSP/FewNeg/Lemma55.lean` |
| Lemma 5.6 | `NegSSSP.KSSSP.lemma_5_6` | `NegSSSP/KSSSP/Recurrence.lean` |
| Lemmas 5.7–5.9 | `NegSSSP.KSSSP.lemma_5_7`, `lemma_5_8`, `lemma_5_9` | `NegSSSP/KSSSP/Correctness.lean` |
| Lemmas 5.10 and 5.11 | `NegSSSP.KSSSP.lemma_5_10`, `lemma_5_11` | `NegSSSP/KSSSP/DistBounds.lean` |
| Theorem 1.1 | `NegSSSP.theorem_1_1` | `NegSSSP/Comparator/Solution.lean` |

Theorem 1.3 is Theorem 4.5 with `λ = 10000 log⁶ n`, as the paper says after Theorem 4.5.

Most of these are statements about models: Lean functions that follow the paper's algorithms step
by step, with the paper's count of time. The programs of the `Prog/` directories and of
`NegSSSP/Dijkstra/` are proved to meet the conclusions of these lemmas, at a cost that is a
constant times the model's count (`NegSSSP/Spec/Programs.lean` states what each program
guarantees). The theorem is about the programs.

## Where the proof departs from the paper

The statement is the paper's, read as above. The proofs follow the paper. Where a statement, an
algorithm or a step of a proof is wrong as written, the proofs make the smallest change that
repairs it, and [`corrections/paper.md`](corrections/paper.md) gives each one with the Lean names
that prove it. It has 9 entries:

1. **Theorems 1.3 and 4.5 and Lemma 4.10, the running time** (statement mistake). The bounds miss
   a factor `log n`: Dijkstra's algorithm pays `O(log n)` per edge it scans. Theorem 4.5 takes time
   `O(√λ · m log² n)`, and Theorem 1.3 takes time `O(m log⁵ n)`. In Section 5, the path cover
   still takes less time than Lemma 5.4 on the layered graph, so the time of Lemma 5.3 is the same.
2. **Theorem 4.5, the degree-sum bound** (statement mistake). The "moreover" bound must have `2m`
   in place of `m`, since the degrees of the vertices of a graph add up to `2m`.
3. **Case 2, the representatives of `H^mid`** (algorithm mistake). A vertex of `H^mid` outside
   `B^in` takes its representative in the middle layer, and then a short path through it has no
   lift. The middle layer gets representatives only on `B^out ∩ B^in`.
4. **Section 4.2, "the other case is handled symmetrically"** (algorithm mistake). The mirror of
   Case 2 fails: a path of one edge has no lift. When backward growing stops first, Case 2 nests
   the last two layers.
5. **Section 4.4, the edge bound** (proof gap). Lemmas 4.9 and 4.10 give only
   `(1 + O(log² n / √λ)) · 2m` edges, not `(1 + 100 log² n / √λ) · m`, and three inequalities in
   the proof of Lemma 4.10 are false. A sharper induction gives the constant `100`.
6. **Lemma 4.10, the running time of Case 1** (algorithm mistake). Building the layered graph
   from scratch takes time `Θ(m²)` on a path, and the proof uses a size bound that fails for
   `B̄^out`. The program builds the layers in place, and a new induction bounds the time.
7. **Lemma 5.2, the reduction of [BCF23]** (proof gap). The reduction uses the restricted solver's
   answer without checking it, which is sound only for the solver of [BCF23], and it fails with
   `kSSSP` on a graph with a negative cycle. Each scaling step checks the answer in linear time.
8. **Section 5.3, the size of `G'_SCC` and the recurrence** (proof gap). The edges from the new
   source can make `G'_SCC` larger than `(1 + 1 / log n) m`, and the number of vertices grows
   across the recursion. A bound on the sizes at each level of the recursion keeps the time
   `O(m log⁸ n)`.
9. **Lemma 5.5, Dijkstra's algorithm on the layered graph** (algorithm mistake). The layered graph
   has negative edges, and Dijkstra's algorithm gives wrong distances on a graph with 4 vertices.
   Its strongly connected components lie in single layers, so Lemma 5.4 applies instead.

None of them changes Theorem 1.1.

Besides these corrections, the proofs make a few choices that the paper leaves open:

- **`ε'`.** Section 4.2 sets `ε' = 9 log n / λ`. The proofs take `ε' = 9 ⌈log₂ n⌉ / λ`, so that
  the stopping test of the ball growing is an exact test on integers. Lemma 4.8 and the bounds of
  Section 4.4 hold with it.
- **Rounding in Section 5.** `λ`, `d_cov = ⌊k / (2λ)⌋` and `⌊k / 2⌋` are integers, `λ` is fixed by
  the number of vertices of the top-level graph, and the base case is `k < 2λ`.
- **Isolated vertices.** The program first removes the vertices without edges, in `O(n + m)`
  time, so that the rest of the run has at most `2m + 1` vertices.
- **Inputs outside a lemma's hypotheses.** When `G` has a negative cycle, the reduction of
  Lemma 5.2 calls the restricted solver on graphs that are not restricted, and finds the cycle by
  checking the answer. So the solver must halt within its time bound on such graphs too. The
  programs of Lemmas 5.3, 5.4 and 5.5 halt within their time bounds on every valid input, and
  their answers are correct when the hypotheses of the lemma hold
  ([`NegSSSP/Spec/Programs.lean`](NegSSSP/Spec/Programs.lean)).

## Layout

| Path | Contents |
| --- | --- |
| `NegSSSP/Statement` | the statement of Theorem 1.1 |
| `NegSSSP/Graph` | graphs, paths, potentials (Lemma 3.1), strongly connected components, shortest-path trees, restricted graphs (Definition 5.1) |
| `NegSSSP/PathCover` | path covers (Section 4): Definitions 4.1–4.4 and 4.7, the algorithm `PathCover`, Lemmas 4.8–4.11, Theorem 4.5, and its program (`Prog/`) |
| `NegSSSP/Dijkstra` | Dijkstra's algorithm with a binary heap, and the interleaved ball growing of Section 4.2 |
| `NegSSSP/FewNeg` | Lemmas 5.4 and 5.5 (Appendix A), and their programs (`Prog/`) |
| `NegSSSP/KSSSP` | the restricted solver `kSSSP` (Sections 5.1–5.3), Lemmas 5.3 and 5.6–5.11, and its program (`Prog/`) |
| `NegSSSP/Reduction` | the deterministic reduction of Lemma 5.2, and its program (`Prog/`) |
| `NegSSSP/Wram` | graphs in memory, signed integers, the strongly connected components program, and other shared programs |
| `NegSSSP/Spec` | what each program guarantees: its precondition, its result and its time |
| `NegSSSP/Link` | the program of Theorem 1.1, linked from the programs above, and the theorem |
| `NegSSSP/Checks` | the axiom check, and checks of the definitions on small examples |
| `NegSSSP/Comparator/Challenge.lean` | the statement, for comparator, with only Mathlib imports |
| `NegSSSP/Comparator/Solution.lean` | the theorem |
| `corrections` | the corrections to the paper |
| `paper` | the corrected copy of the paper, from its LaTeX source |

The docstrings cite the paper by section and result number. Some also give lines of a file of the
paper's LaTeX source, such as `4_pathcover.tex:114`. These are lines of the source of version 1 on
arXiv. The corrected copy in `paper/` adds text to these files, so its line numbers differ.

## Build

The build uses Lean `v4.36.0` and Mathlib `fc4f59e`. To download Mathlib's prebuilt files and
build, run from the repository root:

```sh
lake exe cache get
lake build
```

The build prints one expected `sorry` warning, for the statement of
`NegSSSP/Comparator/Challenge.lean`.

The corrected copy of the paper is built by `paper/build.sh`, with `pdflatex`.

## Checking

The build above also builds `NegSSSP/Checks/Axioms.lean`, which fails unless every declaration of
the library uses only `propext`, `Classical.choice` and `Quot.sound`.

[`comparator.json`](comparator.json) sets up [comparator](https://github.com/leanprover/comparator)
for `NegSSSP/Comparator/Challenge.lean` and `NegSSSP/Comparator/Solution.lean`. Comparator checks
that the theorem of the solution has the statement of the challenge, that every definition the
statement uses is the same in both, and that the proof uses only the three axioms. It also checks
the proofs again with the independent kernel `nanoda`. Lean `v4.36.0` includes comparator as
`lake comparator`, which needs [bubblewrap](https://github.com/containers/bubblewrap) (`bwrap`).
`nanoda_bin` is in the `bin` directory of the Lean toolchain. After the build above, run:

```sh
PATH="$(dirname "$(elan which lean)"):$PATH" lake comparator
```

Comparator writes the export of the solution to the temporary directory. If `/tmp` is small,
point `TMPDIR` to a directory with enough space (the export is about 730 MB). We have run
comparator with this configuration and the default stack size, and it accepts the solution: both
nanoda and Lean's own kernel accept it.

The paper is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), and so is
the corrected copy in `paper/`. The rest of this repository is licensed under
[Apache-2.0](LICENSE).
