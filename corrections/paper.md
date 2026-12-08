# Corrections to *Deterministic Negative-Weight Shortest Paths in Nearly Linear Time via Path Covers*

B. Haeupler, Y. Jiang and T. Saranurak, *Deterministic Negative-Weight Shortest Paths in Nearly
Linear Time via Path Covers*, [arXiv:2511.08551v1](https://arxiv.org/abs/2511.08551v1).

The corrected copy of the paper is `paper/deterministic-negative-sssp-corrected.pdf` in this
repository. Each correction there has a note marked F1, F2, …, in the order of the text, and the
entries below are in the same order. Places in the paper are given as lines of the files of its
LaTeX source on arXiv, such as `4_pathcover.tex:114`.

[BCF23] is K. Bringmann, A. Cassis and N. Fischer, *Negative-Weight Single-Source Shortest Paths
in Near-Linear Time: Now Faster!*, FOCS 2023,
[arXiv:2304.05279v1](https://arxiv.org/abs/2304.05279v1).

## 1. Theorems 1.3 and 4.5 and Lemma 4.10, the running time

**Kind.** Statement mistake.

**Where.** Section 1, Theorem 1.3 (`1_intro_new.tex:192–194`), Section 4.1, Theorem 4.5
(`4_pathcover.tex:42`), Section 4.4, Lemma 4.10 (`4_pathcover.tex:351`), and Section 5.3
(`5_SSSP.tex:177`).

**What is wrong.** In the proof of Lemma 4.10, Dijkstra's algorithm pays `O(log n)` time per edge
access using a binary heap (`4_pathcover.tex:356, 358`), and both Case 1 (`4_pathcover.tex:386`) and
Case 2 (`4_pathcover.tex:416`) conclude with running time `log(deg_G(A)) · O(log n · deg_G(A) / ε)`.
At `A = V` (where `deg_G(V) = 2m` and `1 / ε = √λ`), this is `O(√λ · m log² n)`. However, Lemma
4.10's statement (`4_pathcover.tex:351`) drops the `log n` factor, writing `log(deg_G(A)) ·
O(deg_G(A) / ε)`, and Theorem 4.5 (`4_pathcover.tex:42`), Theorem 1.3 (`1_intro_new.tex:193`, where
`λ = 10000 log⁶ n`), and Section 5.3 (`5_SSSP.tex:177`) inherit the missing factor, claiming `O(√λ ·
m log n)` and `O(m log⁴ n)` respectively. On sparse graphs (`m = Θ(n)`), a Fibonacci heap does not
remove this factor because Dijkstra still performs `Θ(deg_G(B^{out}))` extract-min operations
costing `O(log n)` each.

**Fix.** Restore the `log n` factor in all four running-time bounds: `log(deg_G(A) + 2) · O(log n ·
deg_G(A) / ε)` in Lemma 4.10, `O(√λ · m log² n)` in Theorem 4.5, and `O(m log⁵ n)` in Theorem 1.3
and Section 5.3 (`5_SSSP.tex:177`). In Section 5.3, the `O(m log⁵ n)` path-cover construction time
is still dominated by the `O(m log⁷ n)` cost of Lemma 5.4 on `G''` (`5_SSSP.tex:186`). Lemma 5.3 and
Theorem 1.1 hold unchanged.

**Lean.** `NegSSSP.PathCover.lemma_4_10_work` and `NegSSSP.PathCover.lemma_4_10_work_at`
(`NegSSSP/PathCover/Size/Work.lean`); `NegSSSP.PathCover.theorem_4_5`
(`NegSSSP/PathCover/Size/Theorem45.lean`); `NegSSSP.PathCover.pathCoverOnlyMod_meets_const`
(`NegSSSP/PathCover/Prog/TopLevel.lean`) with `NegSSSP.Spec.pathCoverCost`
(`NegSSSP/Spec/Programs.lean`).

## 2. Theorem 4.5, the degree-sum bound

**Kind.** Statement mistake.

**Where.** Section 4.1, Theorem 4.5, the "moreover" bound (`4_pathcover.tex:46`).

**What is wrong.** By Section 3 (`3_prelim.tex:12`), `deg_G(v) = deg^{out}_G(v) + deg^{in}_G(v)`, so
`∑_{v ∈ V} deg_G(v) = 2m`. Every `d`-path cover `(G', π)` of `G` must cover every simple path of
length at most `d`, so every vertex incident to an edge of weight at most `d` appears at least once
in `V(G')`, forcing `∑_{v ∈ V(G')} deg_G(π(v)) ≥ 2m`. Yet Theorem 4.5 (`4_pathcover.tex:46`) claims
`∑_{v ∈ V(G')} deg_G(π(v)) ≤ (1 + 100 log² n / √λ) · m`, which is strictly less than `2m` whenever
`λ > 10000 log⁴ n` (including the paper's own choice `λ = 10000 log⁶ n` for every `n ≥ 4`). For a
counterexample, take the `2`-vertex graph `G = ({0, 1}, {(0, 1)})` with weight `1`, `d = 1`,
and `λ = 40000 ≥ 10000 log₂⁴ 2`. Every `1`-path cover has `∑_{v ∈ V(G')} deg_G(π(v)) ≥ deg_G(0) +
deg_G(1) = 2`, whereas `(1 + 100 log₂² 2 / √40000) · 1 = 1.5 < 2`.

**Fix.** Replace `m` by `2m` on the right-hand side of the "moreover" bound of Theorem 4.5, giving
`∑_{v ∈ V(G')} deg_G(π(v)) ≤ (1 + 100 log² n / √λ) · 2m` (the proof gives the constant `27` in place
of `100`). Section 5.3 uses this bound only up to a constant factor, to bound `|E(G'')| = O(m log⁶
n)` (`5_SSSP.tex:184`), and Section 5.3 of the corrected copy uses it to bound the number of
vertices of `G'` (entry 8). Lemma 5.3 and Theorem 1.1 hold unchanged.

**Lean.** `NegSSSP.PathCover.theorem_4_5_size_sharp`, `NegSSSP.PathCover.theorem_4_5_size`,
`NegSSSP.PathCover.theorem_4_5`, and `NegSSSP.PathCover.theorem_4_5_at`
(`NegSSSP/PathCover/Size/Theorem45.lean`); `NegSSSP.KSSSP.PathCoverTool`
(`NegSSSP/KSSSP/Model.lean`).

## 3. Section 4.2–4.4, Case 2: the representatives of `H^{mid}`

**Kind.** Algorithm mistake.

**Where.** Section 4.2 (`4_pathcover.tex:66–72, 133–144`), Section 4.3 (`4_pathcover.tex:217–251`),
and Section 4.4, Lemma 4.9 (`4_pathcover.tex:294–308`).

**What is wrong.** In Case 2 of `PathCover`, the algorithm defines `M = B^{out} ∩ B^{in}`, lets
`T̃^{out}` be the subtree of `T^{out}` of vertices that can reach `M` in `T^{out}`, lets `T̃^{in}`
be the subtree of `T^{in}` of vertices reachable from `M` in `T^{in}`, sets `H^{mid} = G[V(T̃^{out})
∪ V(T̃^{in})]`, and gives `H^{mid}` trivial representatives on all of `V(H^{mid})`. It then returns
`G' = Layer((H̃^{out}, H^{mid}, H̄^{in}) → G[A])`, where `H̃^{out} = PathCover(B̄^{out} ∩ B^{in})`
and `H̄^{in} = PathCover(B̄^{in})`. However, `V(T̃^{out})` can contain vertices `x ∈ B^{out} \
B^{in}` that lie on shortest paths from `u` to `M` in `T^{out}`. Because `x ∉ B^{in}`, vertex `x` is
absent from Layer 1 (`H̃^{out}`), so Layer 2 (`H^{mid}`) claims `rep_{G'}(x)` ahead of Layer 3
(`H̄^{in}`). A `d`-path entering `x` from Layer 1 is then forced into Layer 2 and cannot continue to
any vertex `z ∈ (B̄^{out} ∩ B^{in} ∩ B̄^{in}) \ V(H^{mid})`, because `z ∉ V(H^{mid})` and
`rep_{G'}(z)` lies in Layer 1 rather than Layer 3. Correspondingly, in Section 4.3
(`4_pathcover.tex:237`), the proof falsely assumes that if `p_2 ⊈ V(H^{mid})` then `p_2` must
contain a vertex in `A - (B̄^{out} ∩ B^{in}) - V(H^{mid})`, and that the subpath before the first
such vertex lies in `V(H^{mid})`; both claims fail when `p_2` exits `V(H^{mid})` into `(B̄^{out} ∩
B^{in}) - V(H^{mid})`.

For a counterexample, take `d = 10` on the `5`-vertex core `{u, w, x, y, z}` with directed
edges `(u, x, 5)`, `(x, y, 2)`, `(y, u, 9)`, `(x, z, 6)`, `(z, u, 6)`, `(w, u, 0)`, and `(w, x, 1)`.
To force `i^{out} = i^{in} = 1`, forward growing stopping strictly earlier than backward growing,
and Case 2 at `λ = 10000 log₂⁴ n`, replace `u` by a complete directed `0`-weight clique `C` of size
`K = 2200` (so `n = 2204`, `m = 4837809`, `deg_G(A) = 9675618`, `ε ≈ 8.11 × 10^{-5}`, `ε' ≈ 6.57 ×
10^{-7}`) and add edges `(z, v_1, 6)` and `(z, v_2, 6)` for two distinct vertices `v_1, v_2 ∈ C \
{u}`. From `u`, forward distances are `0` on `C`, `5` to `x`, `7` to `y`, `11` to `z`, and `+∞` to
`w`; backward distances to `u` are `0` on `C ∪ {w}`, `6` from `z`, `9` from `y`, and `11` from `x`.
Thus `deg_G(B^{out}(u, 0)) = 9675606` and `deg_G(B^{out}(u, 10)) = 9675612 ≤ (1 + ε') · 9675606`
(`i^{out} = 1`), while `deg_G(B^{in}(u, 0)) = 9675608` and `deg_G(B^{in}(u, 10)) = 9675614 ≤ (1 +
ε') · 9675608` (`i^{in} = 1`). Forward growing stops strictly first (`9675612 < 9675614`) and enters
Case 2 (`9675612 ≥ (1 - ε) · 9675618 ≈ 9674833.54`). Here `B^{out} = C ∪ {x, y}`, `B̄^{out} = {w, x,
y, z}`, `B^{in} = C ∪ {w, y, z}`, `B̄^{in} = {x, y, z}`, and `M = C ∪ {y}`. Because `u → x → y` is
the unique shortest path from `u` to `y` in `G[B^{out}]`, every choice of `T^{out}` and `T^{in}`
gives `V(H^{mid}) = C ∪ {x, y}`. The three layers have vertex sets `{w, y, z}`, `C ∪ {x, y}`, and
`{x, y, z}`, so `w, y, z` take representatives in Layer 1 while `x` takes its representative in
Layer 2. The simple path `p = (w, x, z)` of weight `7 ≤ 10 = d` has no lift at all in `G'`,
violating Definition 4.2: vertex `w` appears only in Layer 1, the only copy of `x` reachable from
Layer 1 is `rep_{G'}(x)` in Layer 2, and from Layer 2 no copy of `z` is reachable. (On the
`4`-vertex core `{u, x, y, z}`, the edge `(x, z)` of weight `6 ≤ 10` already has no lift starting at
`rep_{G'}(x)`.)

**Fix.** Generalize representatives in Section 4.2 and Definition 4.7 to partial representative maps
defined on a subset `R` of present vertices, with `Layer` selecting `rep_{G'}(v)` from the first
layer `G_i` that assigns a representative to `v`. In Case 2, restrict the representatives of
`H^{mid}` to `M = B^{out} ∩ B^{in}` (keeping `V(H^{mid}) = V(T̃^{out}) ∪ V(T̃^{in})` so the `λ
d`-diameter bound is preserved). Every vertex `x ∈ V(T̃^{out}) \ B^{in}` then takes its
representative in Layer 3 (`H̄^{in}`). In Section 4.3, after finding the first vertex `a` of `p`
outside `B̄^{out} ∩ B^{in}` and splitting `p = p_1 ⊕ p_2` before `a`, split into two cases:
- If `a ∉ B^{in}`, then `p_2` lies in `G[B̄^{in}]` and lifts in `H̄^{in}` starting at
  `rep_{H̄^{in}}(a) = rep_{G'}(a)` (since `a` has no representative in `H̃^{out}` or `H^{mid}`).
- If `a ∈ B^{in}`, then `a ∈ (A - B̄^{out}) ∩ B^{in} ⊆ M` and `p_2 ⊆ B^{out}`. If `p_2 ⊆ M`, then
  `p_2` lifts trivially in `H^{mid}` starting at `rep_{G'}(a) = a`; otherwise, splitting `p_2 =
  p_{2,1} ⊕ p_{2,2}` at the first vertex `b ∉ M` guarantees `p_{2,1} ⊆ M` (lifted in `H^{mid}`) and
  `b ∈ B^{out} - M = B^{out} - B^{in} ⊆ A - B^{in}`, so `p_{2,2}` lifts in `H̄^{in}` starting at
  `rep_{G'}(b)`.

In Lemma 4.9, part (ii) (`4_pathcover.tex:294–308`), restricting `H^{mid}`'s representatives to `M`
means that an edge `(v, x) ∈ E(H^{mid})` with `x ∈ V(H^{mid}) \ B^{in}` also creates an inter-layer
edge to `H̄^{in}`, invalidating the paper's bound `deg_{G[A]}(π(v)) - deg_{G[V(H^{mid})]}(π(v))`.
Charging `|E(H^{mid})| = ∑_{v ∈ V(H^{mid})} deg^{in}_{G[V(H^{mid})]}(π(v)) ≤ ∑_{v ∈ V(H^{mid})}
deg^{in}_{G[A]}(π(v))` and bounding the outgoing inter-layer edges from each `v ∈ V(H^{mid})` by
`deg^{out}_{G[A]}(π(v))` preserves Lemma 4.9's bound `∑_{v ∈ V(H^{mid})} deg_{G[A]}(π(v))`. All
later results (Lemma 4.10, Theorem 4.5, and Section 5) hold unchanged.

**Lean.** `NegSSSP.PathCover.RepProj` (`NegSSSP/PathCover/Compact.lean`);
`NegSSSP.PathCover.layeredProj` (`NegSSSP/PathCover/Layer.lean`); `NegSSSP.PathCover.midGraph`
(`NegSSSP/PathCover/Model.lean`); `NegSSSP.PathCover.pathCoverAt_correct` and
`NegSSSP.PathCover.theorem_4_5_correct` (`NegSSSP/PathCover/Correct.lean`);
`NegSSSP.PathCover.lemma_4_9` and `NegSSSP.PathCover.lemma_4_9_at`
(`NegSSSP/PathCover/Size/Lemma49.lean`); `NegSSSP.PathCover.pathCoverAt_m_le_sum_outDeg_add`
(`NegSSSP/PathCover/Size/OutDeg.lean`); `NegSSSP.PathCover.theorem_4_5`
(`NegSSSP/PathCover/Size/Theorem45.lean`).

## 4. Section 4.2, "the other case is handled symmetrically"

**Kind.** Algorithm mistake.

**Where.** Section 4.2 (`4_pathcover.tex:114, 123–145`).

**What is wrong.** Line 114 assumes without loss of generality that forward growing stops earlier
than backward growing and states that "the other case is handled symmetrically." While Case 1
mirrors directly as `Layer((H^{in}, H̄^{in}) → G[A])`, Case 2 does not mirror symmetrically under
either natural meaning of symmetry:
- Reversing the graph `G[A]`, running forward Case 2, and reversing back turns start-representatives
  into end-representatives and reverses many-to-one inter-layer edges into one-to-many edges,
  breaking the inductive invariant `Start(p') = rep_{G'}(Start(p))` needed by parent `Layer` calls.
- Mirroring the three-layer construction into flat `Layer((H̄^{out}, H^{mid}, H̃^{in}) → G[A])` with
  `H̄^{out} = PathCover(B̄^{out})` and `H̃^{in} = PathCover(B^{out} ∩ B̄^{in})` fails because
  `Layer` is left-associative (`Layer(Layer(G_1, G_2), G_3) = Layer(G_1, G_2, G_3)`) but not
  right-associative (`Layer(G_1, Layer(G_2, G_3)) ≠ Layer(G_1, G_2, G_3)`). In the flat three-layer
  projection, any vertex `b ∈ B̄^{out} ∩ B̄^{in}` takes its representative in Layer 1 (`H̄^{out}`),
  so no inter-layer edge is added from Layer 2 (`H^{mid}`) to Layer 3 (`H̃^{in}`).

For a counterexample, take `d = 10` on the `2`-vertex core `{u, b}` with the single directed
edge `(u, b, 1)`. Replace `u` by a complete directed `0`-weight clique `C` of size `K = 800` (so `n
= 801`, `m = 639201`, `deg_G(A) = 1278402`, `deg_G(C) = 1278401`, `λ = 10000 log₂⁴ 801 ≈ 8.656 ×
10⁷`, `ε ≈ 1.075 × 10^{-4}`, `ε' ≈ 1.003 × 10^{-6}`). Backward from `u`, `B^{in}(u, 0) = B^{in}(u,
10) = C`, so `i^{in} = 1` with `deg_G(B^{in}) = 1278401`. Forward from `u`, `B^{out}(u, 0) = C` and
`B^{out}(u, 10) = C ∪ {b}` with `deg_G(B^{out}) = 1278402 ≤ (1 + ε') · 1278401`, so `i^{out} = 1`.
Backward growing stops strictly first (`1278401 < 1278402`) and enters Case 2 (`1278401 ≥ (1 - ε) ·
1278402 ≈ 1278264.59`). Here `B̄^{out} = B̄^{in} = {b}` and `M = V(H^{mid}) = C`, so `H̄^{out}`
(Layer 1) and `H̃^{in}` (Layer 3) each consist of `{b}`, while `H^{mid}` (Layer 2) consists of `C`.
Because `u` exists only in Layer 2 and `rep_{G'}(b)` lies in Layer 1, flat `Layer((H̄^{out},
H^{mid}, H̃^{in}) → G[A])` contains no edge from `u` to either copy of `b`, and the `1`-edge path
`(u, b)` of weight `1 ≤ 10` has no lift at all in `G'`.

**Fix.** When backward growing stops strictly earlier, handle Case 1 as `Layer((H^{in}, H̄^{in}) →
G[A])` with `H^{in} = PathCover(B^{in})` and `H̄^{in} = PathCover(B̄^{in})`. In Case 2
(`deg_G(B^{in}) ≥ (1 - ε) deg_G(A)`), continue forward growing until it stops, form `H^{mid}` with
representatives restricted to `M = B^{out} ∩ B^{in}`, recursively compute `H̄^{out} =
PathCover(B̄^{out})` and `H̃^{in} = PathCover(B^{out} ∩ B̄^{in})`, and nest the last two layers as
`G' = Layer((H̄^{out}, Layer((H^{mid}, H̃^{in}) → G[A])) → G[A])`. Inside `H^{out} :=
Layer((H^{mid}, H̃^{in}) → G[A])`, vertices of `B^{out} \ M = B^{out} \ B^{in}` take representatives
in `H̃^{in}`, so `H^{out}` is a `λ d`-clustered projection with representatives on `B^{out}` that
covers every `d`-path of `G[B^{out}]` from its start representative; the outer layer
`Layer((H̄^{out}, H^{out}) → G[A])` then follows Case 1 (forward). Every inter-layer edge still goes
from an earlier layer to a later layer, and both Lemma 4.9 (including its out-degree refinement) and
Lemma 4.10 hold by the same arguments as in forward Case 2. All later results hold unchanged.

**Lean.** `NegSSSP.PathCover.pathCoverAt`, `NegSSSP.PathCover.pathCoverAt_case2_bwd`, and
`NegSSSP.PathCover.pathCover_case2_bwd` (`NegSSSP/PathCover/Model.lean`);
`NegSSSP.PathCover.pathCoverAt_correct` (`NegSSSP/PathCover/Correct.lean`);
`NegSSSP.PathCover.lemma_4_9_at` (`NegSSSP/PathCover/Size/Lemma49.lean`);
`NegSSSP.PathCover.lemma_4_10_sharp_at` (`NegSSSP/PathCover/Size/Lemma410.lean`);
`NegSSSP.PathCover.pathCoverAt_m_le_sum_outDeg_add` (`NegSSSP/PathCover/Size/OutDeg.lean`);
`NegSSSP.PathCover.theorem_4_5` (`NegSSSP/PathCover/Size/Theorem45.lean`).

## 5. Section 4.4, the edge bound `(1 + 100 log² n / √λ) · m`

**Kind.** Proof gap.

**Where.** Section 4.4, Lemmas 4.9–4.10 (`4_pathcover.tex:254–265, 344–352, 366–378, 388, 405–415`).

**What is wrong.** Section 4.4 proves Lemma 4.9 (`|E(G')| ≤ ∑_{v ∈ V(G')} deg_{G[A]}(π(v))`), states
"Thus, it remains to bound `∑_{v ∈ V(G')} deg_G(π(v))`" (`4_pathcover.tex:344`), and proves Lemma
4.10 (`∑_{v ∈ V(G')} deg_G(π(v)) ≤ (1 + 9 log(deg_G(A)) · ε' / ε) deg_G(A)`), without completing the
derivation of Theorem 4.5. Combining Lemma 4.9 with Lemma 4.10 at `A = V` (where `deg_G(V) = 2m` and
`ε' / ε = 9 log n / √λ`) yields only `|E(G')| ≤ (1 + 81 log(2m) log n / √λ) · 2m`, which fails
Theorem 4.5's stated bound `(1 + 100 log² n / √λ) · m` in two ways:
1. The leading factor is `2m` rather than `m` (because `deg_G(V) = 2m`), which is fatal to the
   `O(log n)`-depth recursion of Section 5, where the edge blowup per level must be `1 + O(1 / log
   n)`.
2. Even without the leading factor of `2`, on dense graphs (`m = n(n - 1)`) we have `log(2m) ≈ 2 log
   n`, so Lemma 4.10's factor `9` yields `81 log(2m) log n / √λ > 100 log² n / √λ` (for example,
   `185.69 log₂² n / √λ` at `n = 4` and `174.01 log₂² n / √λ` at `n = 100`).

In addition, three intermediate inequalities in Lemma 4.10's proof fail with factor `9` on dense
graphs at `λ = 10000 log₂⁴ n`: line 375 claims `1 + 9 ε'(log(1 - ε) + log(deg_G(A))) / ε ≤ 2` (and
line 388 claims `∑_{v ∈ V(G')} deg_G(π(v)) ≤ 2 deg_G(A)`), whereas at `m = n(n - 1)` this expression
equals `2.855` at `n = 4` and `2.740` at `n = 100`; line 411 claims the Case 2 sum is at most
`deg_G(A) + 9 ε deg_G(A)`, requiring `4(1 + 9 ε'(log(deg_G(A)) + log(2ε)) / ε) ≤ 9`, whereas at `n =
10^{10}` this left-hand side equals `9.041 > 9` (approaching `10.48` as `n → ∞`). Finally, once
`H^{mid}`'s representatives are restricted to `M` (entry 3), a naive out-degree version of Lemma 4.9
(`|E(G')| ≤ ∑_{v ∈ V(G')} deg^{out}_{G[A]}(π(v))`) is false because edges of `H^{mid}` entering
`V(H^{mid}) \ B^{in}` appear both inside `H^{mid}` and as inter-layer edges to `H̄^{in}`.

**Fix.** Theorem 4.5's edge bound holds with the paper's exact constant `100` (taking base-`2`
logarithms) via three steps:
1. **Tighten Lemma 4.10 from factor `9` to factor `1`:** prove `∑_{v ∈ V(G')} deg_G(π(v)) ≤ (1 +
   log₂(deg_G(A)) · ε' / ε) deg_G(A)`. For `n ≥ 2`, `2 ≤ D = deg_G(A) ≤ 2n²`, and `λ ≥ 10000 log₂⁴
   n`, we have `log₂ D ≤ 3 log₂ n`, so `K := 1 + log₂ D · ε' / ε ≤ 1 + 27 log₂² n / √λ ≤ 1.27`.
   Because `log₂(1 - ε) ≤ -1.44 ε`, setting `Δ := log₂(1 - ε) · ε' / ε ≤ -1.44 ε'` closes Case 1 via
   `(K + Δ)(1 + ε') ≤ K + (1.27 - 1.44) ε' ≤ K`, and Case 2 closes via `4 K ε ≤ 5.08 ε ≤ 9 ε ≤ log₂
   D · ε' / ε` (which also resolves the false intermediate inequalities of lines 375, 388, and 411).
   When `D ≤ 1`, `G[A]` has no edges, so no vertex is duplicated and the sum equals `D`.
2. **Refine the edge bound to out-degrees plus an inductive excess term:** prove by induction on
   `|A|` that `|E(G')| ≤ ∑_{v ∈ V(G')} deg^{out}_{G[A]}(π(v)) + E(deg_G(A))`, where `E(D) = 3(log₂ D
   + 1) ε D` for `D ≥ 1` and `E(0) = 0`. In Case 1, `E(deg_G(B)) + E(deg_G(B̄)) ≤ E(D)` follows from
   `ε'(log₂ D + 1) ≤ 0.36 ε` and `log₂(1 - ε) ≤ -1.44 ε`. In Case 2, internal edges of `H^{mid}` are
   charged to `∑_{v ∈ V(H^{mid})} deg^{out}_{G[A]}(π(v))`, and inter-layer edges leaving `H^{mid}`
   all enter `B̄^{in}`, contributing at most `deg_G(B̄^{in}) ≤ 2 ε D` (by Lemma 4.11); combined with
   the two recursive excess terms (`≤ 12(log₂ D + 1) ε² D`), the total excess is at most `(12 ε +
   2)(log₂ D + 1) ε D ≤ E(D)` since `ε ≤ 1 / 100`.
3. **Bridge via representatives at `A = V`:** let `R = {rep_{G'}(u) : u ∈ V} ⊆ V(G')`. Because `π`
   maps `R` bijectively onto `V` and `deg^{out}_G(π(v)) ≤ deg_G(π(v))` for every `v ∈ V(G') \ R`, we
   obtain `∑_{v ∈ V(G')} deg^{out}_G(π(v)) - m ≤ ∑_{v ∈ V(G')} deg_G(π(v)) - 2m ≤ (54 log₂² n / √λ)
   · m`. Adding `E(2m) = 3(log₂(2m) + 1)(2m / √λ) ≤ (24 log₂² n / √λ) · m` yields `|E(G')| ≤ (1 + 78
   log₂² n / √λ) · m ≤ (1 + 100 log₂² n / √λ) · m`, and step 1 gives `∑_{v ∈ V(G')} deg_G(π(v)) ≤ (1
   + 27 log₂² n / √λ) · 2m ≤ (1 + 100 log₂² n / √λ) · 2m`. All later results hold unchanged.

**Lean.** `NegSSSP.PathCover.lemma_4_10_sharp`, `NegSSSP.PathCover.lemma_4_10_sharp_at`, and
`NegSSSP.PathCover.lemma_4_11` (`NegSSSP/PathCover/Size/Lemma410.lean`);
`NegSSSP.PathCover.excessBound`, `NegSSSP.PathCover.pathCover_m_le_sum_outDeg_add`,
`NegSSSP.PathCover.pathCoverAt_m_le_sum_outDeg_add`, and
`NegSSSP.PathCover.sum_outDeg_add_degSum_le` (`NegSSSP/PathCover/Size/OutDeg.lean`);
`NegSSSP.PathCover.theorem_4_5_size_sharp`, `NegSSSP.PathCover.theorem_4_5_size`, and
`NegSSSP.PathCover.theorem_4_5` (`NegSSSP/PathCover/Size/Theorem45.lean`).

## 6. Lemma 4.10, the running time of Case 1

**Kind.** Algorithm mistake and proof gap.

**Where.** Section 4.4, Lemma 4.10, Case 1 running-time analysis (`4_pathcover.tex:351–389`).

**What is wrong.** Lines 381–388 contain two coupled errors:
1. **Building `Layer` from scratch in Case 1 costs `Θ(m²)` time.** Line 381 charges `∑_{v ∈ V(G')}
   deg_G(π(v)) = O(deg_G(A))` to build `Layer(H̄^{out}, H^{out})` from scratch in Case 1. Take the
   reversed directed path `n - 1 → n - 2 → … → 0` with `m = n - 1` edges of weight `0`, and choose
   pivot `u = min A` (permitted by line 84, "Pick an arbitrary vertex `u` in `A`"). At every step `k
   = 0, …, n - 2` on `A_k = {k, …, n - 1}`, vertex `k` has out-degree `0` in `G[A_k]` while all of
   `A_k` reaches `k` at distance `0`, so `i^{out} = i^{in} = 1`, `B^{out} = {k}` (`deg_G(B^{out}) ≤
   2`), and `B^{in} = A_k` (`deg_G(B^{in}) = deg_G(A_k) ≥ 3`). Forward growing stops strictly first
   and enters Case 1 with `B̄^{out} = A_{k+1}` at every step `k = 0, …, n - 2`. Each call adds the
   inter-layer edge `(k + 1, k)`, producing `|V(G'_k)| = n - k`, `|E(G'_k)| = n - 1 - k`, and `∑_{v
   ∈ V(G'_k)} deg_G(π(v)) = deg_G(A_k)`. Summing over `k = 0, …, n - 2` yields `n² - 2` total
   degree-sum work, `n(n - 1) / 2` total edge-copying work, and `(n + 2)(n - 1) / 2` total
   vertex-copying work—all `Θ(m²)`.
2. **Invalid `log(1 - ε)` drop on `deg_G(B̄^{out})`.** Line 383 applies the `log(1 - ε)` decrease to
   `deg_G(B̄^{out})` as well as `deg_G(B^{out})`, even though Case 1 only guarantees `deg_G(B^{out})
   < (1 - ε) deg_G(A)`. Whenever `deg_G(A) > 1 / ε = √λ`, we can have `deg_G(B̄^{out}) = deg_G(A) -
   1 > (1 - ε) deg_G(A)`, violating line 383. Concretely, on a complete directed graph on `{1, …,
   41}` plus the single edge `(1, 0)` with pivot `0` (`n = 42`, `m = 1641`, `λ = 10000 log₂⁴ 42 ≈
   8.47 × 10⁶`), we have `deg_G(A) = 3282` and `deg_G(B̄^{out}) = 3281 > (1 - ε) · 3282 ≈ 3280.87`.
   Line 383 also omits the `(1 + ε')` overlap factor between `B^{out}` and `B̄^{out}`.

**Fix.** Implement `Layer` incrementally in a shared graph representation that maintains a list of
copies for each original vertex:
- In Case 1 (forward), reuse `H̄^{out}` in place, keep `H^{out}` in the same representation, assign
  representatives for `v ∈ A - B̄^{out}` from `H^{out}`, and enumerate inter-layer edges by scanning
  each `v ∈ A - B̄^{out}` and its incoming edges `(w, v)` in `G[A]` (at most `deg_G(B^{out})` edge
  scans, since `A - B̄^{out} ⊆ B^{out}`), adding one edge `(u', rep_{H^{out}}(v))` per copy `u'` of
  `w` in `H̄^{out}` in `O(1)` time per added edge.
- In Case 1 (backward), reuse `H̄^{in}` in place, update representatives for `v ∈ B^{in}` from
  `H^{in}`, and scan outgoing edges from each `u' ∈ V(H^{in})` (at most `∑_{u' ∈ V(H^{in})}
  deg_G(π(u')) ≤ 4 deg_G(B^{in})` scans by Lemma 4.10).

Split the total work into inter-layer edge creations and scan/Dijkstra work. Every created
inter-layer edge remains in `G'` permanently, so across the entire recursion the total number of
inter-layer edge creations is at most `|E(G')| ≤ ∑_{v ∈ V(G')} deg_{G[A]}(π(v)) ≤ 4 deg_G(A)` (by
Lemmas 4.9 and 4.10), taking `O(deg_G(A))` total time. For scan and Dijkstra work, local work in
Case 1 is `≤ c_1 log n · deg_G(B)` (where `B` is `B^{out}` forward or `B^{in}` backward) and in Case
2 is `≤ c_2 log n · deg_G(A)`. With `C = max(c_1, c_2)`, prove by induction on `|A|` that scan and
Dijkstra work is at most `B(D) = C(log₂ D + 1) D log n / ε` (and `0` for `D = 0`). In Case 1, leave
`log₂(deg_G(B̄)) ≤ log₂ D` unchanged on `B̄`, and apply `log₂(deg_G(B)) ≤ log₂ D + log₂(1 - ε)` and
`deg_G(B) ≤ (1 + ε') deg_G(A - B̄)` only to `B`: since `ε' ≤ ε ≤ 1 / 100`, `ε'(log₂ D + 1) ≤ 0.36
ε`, and `log₂(1 - ε) ≤ -1.44 ε`, we get `(C ε + C(log₂ D + 1 + log₂(1 - ε)))(1 + ε') ≤ C(log₂ D + 1)
+ C(1.01 + 0.36 - 1.44) ε ≤ C(log₂ D + 1)`, closing Case 1; Case 2 closes via Lemma 4.11 because `5
ε ≤ 5 / 100 < 1`. Adding the `O(deg_G(A))` telescoping edge-creation work yields total running time
`log(deg_G(A) + 2) · O(log n · deg_G(A) / ε)`. Theorem 4.5 (with the `log n` factor of entry 1),
Lemma 5.3, and Theorem 1.1 hold.

**Lean.** `NegSSSP.PathCover.pathCoverScanWorkAt`, `NegSSSP.PathCover.pathCoverInterWorkAt`,
`NegSSSP.PathCover.pathCoverWorkAt`, `NegSSSP.PathCover.pathCoverInterWorkAt_le_m`,
`NegSSSP.PathCover.pathCoverScanWorkAt_le`, `NegSSSP.PathCover.lemma_4_10_work`, and
`NegSSSP.PathCover.lemma_4_10_work_at` (`NegSSSP/PathCover/Size/Work.lean`);
`NegSSSP.PathCover.case1FwdMod` (`NegSSSP/PathCover/Prog/Case1Fwd.lean`);
`NegSSSP.PathCover.case1BwdMod` (`NegSSSP/PathCover/Prog/Case1Bwd.lean`);
`NegSSSP.PathCover.pcRec_meets_const` (`NegSSSP/PathCover/Prog/Recurse.lean`);
`NegSSSP.PathCover.pathCoverOnlyMod_meets_const` (`NegSSSP/PathCover/Prog/TopLevel.lean`).

## 7. Lemma 5.2, the reduction of [BCF23]

**Kind.** Proof gap.

**Where.** Section 5, opening paragraph and Lemma 5.2 (`5_SSSP.tex:3, 16–20`).

**What is wrong.** The paper states that [BCF23, Sections 4 and 5] gives a deterministic black-box
reduction from general SSSP to restricted SSSP (Definition 5.1), proving Lemma 5.2. Although [BCF23,
Sections 4 and 5] flips no random coins of its own, it is not a black-box reduction to Definition
5.1 and fails when paired directly with this paper's `kSSSP` algorithm (Lemma 5.3) on graphs with
negative cycles. When the input graph `G` (or a shifted graph `G^{+M}` inside `Threshold`) contains
a negative cycle, the one-step scaling procedure `Scale` ([BCF23, Algorithm 3]) constructs a scaled
graph `H` (with weights `⌈w_G(e) / W⌉ + 1` and an added source `s` with `0`-weight edges to every
vertex) that is not restricted, because `H` can contain cycles of mean weight below `1` or negative
cycles. In [BCF23], `Scale` uses the shortest-path tree returned by the restricted solver without
checking it, relying on a non-black-box property of [BCF23]'s own solver ([BCF23, Lemma 3.6 and the
remark after Theorem 3.1]): even on non-restricted graphs, that solver never returns an invalid tree
and never halts when `H` has a negative cycle. By contrast, an arbitrary black-box restricted
solver, and `kSSSP` in particular, can halt on a graph with a negative cycle and output invalid
distances. For a counterexample, take the `1`-vertex negative loop `G = ({0}, {(0, 0, -1)})`
(`n = 1`, `m = 1`). Scaling by `4n = 4` gives the edge `(0, 0, -4)` with step bound `W = 2`. Then
`Scale` builds `H` on `{0, s}` with edges `(0, 0, -1)` and `(s, 0, 0)`. Calling `kSSSP(H, s, 2)`
enters the base case (Lemma 5.5) on a `3`-layer graph and halts with `d(s) = 0` and `d(0) = -2`,
which violates `d(0) ≤ d(0) + (-1)`. Without checking `d`, `Scale` sets `φ(0) = 2 · (-2) = -4`,
leaving the reweighted loop at `-4` (not strictly above `-2W = -4`). Repeating this causes [BCF23]'s
`SSSP` to halt within its `O(log(Wn))` step budget on a graph with a negative cycle, so that
[BCF23, Lemma 4.5] fails for this solver, and `DetectNegCycle` falsely reports no negative cycle and `SlowThreshold`
returns `0` instead of `1`. The same failure occurs on the `2`-vertex loopless negative cycle `({0,
1}, {(0, 1, -1), (1, 0, 0)})`. In addition, [BCF23, Sections 4 and 5] only states randomized bounds
(`SlowThreshold` with an extra `O(log n)` boosting factor and `FastThreshold` via probabilistic
drift analysis), so assembling the deterministic `O(T_{RSSSP}(m, n) · log(Wn))` bound requires an
explicit argument.

**Fix.** Modify `Scale` ([BCF23, Algorithm 3]) as follows: after forming `H` from `G` (where `w_G(e)
> -3W`), delete all edges of weight greater than `|V(H)|` (Footnote 5) to obtain `H'`, and run the
deterministic restricted solver on `(H', s)` for at most its `O(T_{RSSSP}(m, n))` step bound
(returning `Fail` on timeout). Compute tree distances `d` from `s` in `H'` along the returned parent
pointers and verify in `O(m + n)` time that every vertex of `H` is reached and that `d(v) ≤ d(u) +
w_H(u, v)` holds on every edge `(u, v)` of the untrimmed graph `H`. If the check passes, return
`φ(v) = W · d(v)`; otherwise return `Fail`. Passing unconditionally guarantees `w_G(u, v) + φ(u) -
φ(v) > W(⌈w_G(u, v) / W⌉ - 1) + W(d(u) - d(v)) ≥ -2W` (even when `G` has a negative cycle) and `-nW
≤ φ(v) ≤ 0`. Failing deterministically certifies a negative cycle in `G`, because otherwise `(H',
s)` is restricted and the solver returns a valid shortest-path tree of `H'` (and hence of `H`)
within its step bound. In [BCF23, Section 4], running `O(log(Wn))` checked scaling steps and
aborting on `Fail` solves SSSP when `G` has no negative cycle and detects negative cycles
deterministically in `O(T_{RSSSP}(m, n) · log(Wn))` time. In [BCF23, Section 5], replacing
`TestScale` inside `SlowThreshold` ([BCF23, Section 5.2]) by one checked `Scale` call per level and
using the exact deterministic negative-cycle detector in the base case `W ≤ 48` computes the
threshold deterministically in `O(T_{RSSSP}(m, n) · log(Wn))` time without randomness, without the
`O(log n)` boosting factor, and without [BCF23, Section 5.3]'s drift analysis. Then `FindNegCycle`
([BCF23, Section 5.1]) succeeds deterministically on its first run without restarting. Lemma 5.2 and
Theorem 1.1 hold unchanged.

**Lean.** `NegSSSP.Reduction.checkedScale`, `NegSSSP.Reduction.checkedScale_some`, and
`NegSSSP.Reduction.checkedScale_none_hasNegCycle` (`NegSSSP/Reduction/Scale.lean`);
`NegSSSP.Reduction.scalingSSSP_some`, `NegSSSP.Reduction.scalingSSSP_none_iff`, and
`NegSSSP.Reduction.detectNegCycle_eq_true_iff` (`NegSSSP/Reduction/ScalingSSSP.lean`);
`NegSSSP.Reduction.slowThreshold_spec` (`NegSSSP/Reduction/Threshold.lean`);
`NegSSSP.Reduction.findNegCycle_isNegCycle` (`NegSSSP/Reduction/FindNegCycle.lean`);
`NegSSSP.Reduction.ssspReduction_isSSSPAnswer` and `NegSSSP.Reduction.ssspReduction_calls_le_real`
(`NegSSSP/Reduction/Main.lean`); `NegSSSP.Reduction.ssspStatement_of_callees`
(`NegSSSP/Reduction/Prog/Main.lean`). The Lean proof needs no timeout: the restricted solver it
assumes halts within its time bound on every graph that meets the local conditions of
Definition 5.1 (`NegSSSP.Spec.restrictedSSSPSpec`, `NegSSSP/Spec/Programs.lean`), and the program
of Lemma 5.3 meets this.

## 8. Section 5.3, the size of `G'_{SCC}` and the recurrence

**Kind.** Proof gap.

**Where.** Section 5.1, parameter choice and construction of `G'_{SCC}`, and Section 5.3, time
complexity of `kSSSP` (`5_SSSP.tex:53–73, 178–192`).

**What is wrong.** Section 5.3 bounds the recursive call `kSSSP(G'_{SCC}, s', k/2)` by `T((1 + 1 /
log n) m, k/2)`, treating `|E(G'_{SCC})| ≤ |E(G')| ≤ (1 + 1 / log n) m`. This fails in three ways:

1. Step 2 of constructing `G'_{SCC}` adds `|V(G')|` edges from the super-source `s'`, and Definition
   5.1 allows edges entering `s`. For any `n ≥ 3`, take the restricted graph `H` on `{0, …, n - 1}`
   with source `0` and edges `(0, v, 0)` and `(v, 0, 2)` for `1 ≤ v < n` (`m = 2(n - 1)`). Every
   cycle alternates weights `0` and `2` (mean weight `1`), and `H` is one SCC of diameter `2`.
   Whenever `d_{cov} ≥ 2`, `G' = H` is a valid path cover (and the algorithm of Section 4.2 returns
   `G' = H` for every pivot). Then `G'_{SCC}` deletes no edges in Step 1 and adds `n` edges from
   `s'` in Step 2, giving `|E(G'_{SCC})| = m + n = 3n - 2`, which exceeds `(1 + 1 / log_2 n) m` for
   every `n ≥ 3` (for instance, at `n = 3`: `m = 4`, `|E(G'_{SCC})| = 7 > 6.52`; at `n = 16`: `m =
   30`, `|E(G'_{SCC})| = 46 > 37.5`).
2. Even when `deg^{in}_H(s) = 0`, the proof omits the argument explaining why adding `|V(G')|` edges
   from `s'` does not double `m` at every level. Even with cancellation, `|E(G'_{SCC})|` can still
   exceed `(1 + ε) m` for a path cover meeting Theorem 4.5's bounds: on the graph `H` with source
   `0` (`deg^{in}_H(0) = 0`) and `0`-weight edges to `r` disjoint unit-weight `3`-cycles (`n = 3r +
   1`, `m = 6r`), duplicating `t = ⌊(4/3) r ε⌋` cycles gives `|E(G')| = m + 3t ≤ (1 + (2/3)ε) m` and
   `∑_{v ∈ V(G')} deg_H(π(v)) = 2m + 9t ≤ (1 + ε) · 2m`, while deleting the `3r` edges from `0` and
   adding `n + 3t` edges from `s'` yields `|E(G'_{SCC})| = m + 6t + 1 ≈ (1 + (4/3)ε) m > (1 + ε) m`.
3. Across recursion levels, `|V(H_t)|` grows beyond the top-level vertex count `n_0 = |V(H_0)|`
   (already `|V(H_1)| ≥ n_0 + 1`, and up to `Θ(m_0) = Θ(n_0^2)`). With `λ = 10000 log^6 n_0`,
   Theorem 4.5's blowup `100 log_2^2(|V(H_t)|) / √λ` already exceeds `1 / log_2 n_0` at `|V(H_1)| =
   n_0 + 1` and approaches `4 / log_2 n_0` when `|V(H_t)| = Θ(n_0^2 / log n_0)`. Without an
   inductive bound on `|V(H_t)|`, neither Theorem 4.5's slack precondition `λ ≥ 10000 log^4
   |V(H_t)|` nor the bounds `log |V(H_t)| = O(log n_0)` and `log |V(G''_t)| = O(log n_0)` are
   justified at deeper levels.

**Fix.** Fix `n_0 = |V(H_0)|` and `m_0 = |E(H_0)|` at the top level, set `L = ⌈log_2(n_0 + 2)⌉`, and
set `λ = 10^8 L^6` and `d_{cov} = k / (2λ)` across all recursive calls. When `|V(H)| ≥ 2`, the
representative set `R = {rep(u) | u ∈ V(H)}` accounts for `2 |E(H)|` of `∑_{v ∈ V(G')} deg_H(π(v))`,
and every remaining vertex contributes at least `1` (since `s` has an edge to every other vertex),
so Theorem 4.5's degree-sum bound `(1 + ε) · 2 |E(H)|` yields `|V(G')| ≤ |V(H)| + 2ε |E(H)|`. At
level `t = 0`, using `|V(H_0)| ≤ m_0 + 1` gives `|E(G'_{SCC})| ≤ (2 + 3ε) m_0 + 1`, a single
constant-factor blowup. At every recursive level `t ≥ 1`, the source `s` of `H_t` is the
super-source from level `t - 1`, so `deg^{in}_{H_t}(s) = 0`. Thus no edge of `G'_t` enters `rep(s)`,
making `{rep(s)}` a singleton SCC; for each `v ∈ V(H_t) \ {s}`, the `0`-weight edge `(s, v)` lifts
to an edge `(rep(s), v')` with `π(v') = v ≠ s`, giving at least `|V(H_t)| - 1` distinct edges
leaving `rep(s)` across SCCs that Step 1 deletes. Adding `|V(G'_t)|` edges from `s'` then gives
`|E(G'_{SCC})| ≤ (1 + 3ε) |E(H_t)| + 1`. By induction on `t ≥ 1` over the at most `L - 1` recursion
levels, `|E(H_t)| + L ≤ 5(1 + 3 / L)^{t - 1} (m_0 + L) ≤ 5 e^3 (m_0 + L) ≤ 135(m_0 + L)`. This
implies `|V(H_t)| + 2 ≤ 135(n_0 + 2)^2 + 2 ≤ 2^8 (n_0 + 2)^2`, hence `log_2(|V(H_t)| + 2) ≤ 10 L`,
which confirms both Theorem 4.5's slack precondition `10000 log_2^4(|V(H_t)| + 2) ≤ 10^8 L^4 ≤ λ`
and the blowup bound `ε ≤ 1 / L` at every level. In the non-base case `n_0 ≥ 2λ ≥ L + 1`, we have `L
≤ m_0`, so `|E(H_t)| ≤ 270 m_0 = O(m_0)` and `|V(G''_t)| = O(n_0^2 log^6 n_0)` (`log |V(G''_t)| =
O(log n_0)`). Each of the at most `L = O(log n_0)` levels therefore takes `O(m_0 log^7 n_0)` time,
giving total running time `O(m_0 log^8 n_0)`. Lemma 5.3 and Theorem 1.1 hold unchanged.

**Lean.** Counterexample: `NegSSSP.KSSSP.counterexampleGraph` and
`NegSSSP.KSSSP.sccGraph_exceeds_paper_bound` (`NegSSSP/KSSSP/Size.lean`). Corrected analysis and
program: `NegSSSP.KSSSP.pathCover_n_le`, `NegSSSP.KSSSP.sccGraph_m_le_general`,
`NegSSSP.KSSSP.sccGraph_m_le_of_inDeg_zero`, `NegSSSP.KSSSP.logb_n_le_ten_mul_L`,
`NegSSSP.KSSSP.pathCover_precond_of_log_le`, `NegSSSP.KSSSP.levelBudget_step_top`, and
`NegSSSP.KSSSP.levelBudget_step_rec` (`NegSSSP/KSSSP/Size.lean`); `NegSSSP.KSSSP.kSSSP_time_bound`,
`NegSSSP.KSSSP.lemma_5_6`, and `NegSSSP.KSSSP.lemma_5_3_math` (`NegSSSP/KSSSP/Recurrence.lean`);
`NegSSSP.KSSSP.restrictedSSSP_meetsO` (`NegSSSP/KSSSP/Prog/Main.lean`).

## 9. Lemma 5.5, Dijkstra's algorithm on the layered graph

**Kind.** Algorithm mistake.

**Where.** Appendix A, proof of Lemma 5.5 (`A_basic_SSSP.tex:17–27`).

**What is wrong.** The proof builds the `(k + 1)`-layer graph `G'` containing nonnegative intralayer
edges and negative interlayer edges `(u_i, v_{i+1})` of weight `w(u, v) < 0`, and then instructs:
"Run Dijkstra's algorithm from `s_1` in `G'`." Because `G'` has negative-weight edges, Dijkstra's
algorithm fails even for `k = 1`. Consider the `4`-vertex acyclic graph `G` with source `0` and
edges `(0, 1, 1)`, `(0, 2, -1)`, `(1, 2, -3)`, and `(2, 3, 0)`. Every path from `0` uses at most `1`
negative edge, and the true distances from `0` are `0, 1, -2, -2`. In the `2`-layer graph `G'`, the
edges reachable from `0_1` are `(0_1, 1_1, 1)`, `(0_1, 2_2, -1)`, `(1_1, 2_2, -3)`, and `(2_2, 3_2,
0)`. Plain Dijkstra from `0_1` settles `0_1` at `0`, relaxing `1_1` to `1` and `2_2` to `-1`, and
then settles `2_2` at `-1` and `3_2` at `-1` before settling `1_1` at `1`. Standard Dijkstra
(skipping already-settled vertices) ignores `(1_1, 2_2, -3)` and outputs `-1 ≠ -2` for vertices `2`
and `3` (the `3`-vertex subgraph `{0, 1, 2}` already breaks standard Dijkstra). Even the variant
that updates tentative distances of already-settled vertices without re-inserting them into the heap
updates `2_2` to `-2` but leaves `3_2` at `-1 ≠ -2`. Reading "Dijkstra's algorithm" as the reopening
(label-correcting) variant computes exact distances but breaks the claimed `O(km log n)` time bound:
on the `(2k + 1)`-vertex, `3k`-edge DAG with vertices `v_0, u_1, v_1, …, u_k, v_k` and edges
`(v_{i-1}, v_i, -1)`, `(v_{i-1}, u_i, 1)`, and `(u_i, v_i, -(2 + 2^{k - i}))` for `1 ≤ i ≤ k`,
reopening Dijkstra on `G'` performs `3 · 2^k - 2 = Ω(2^k)` heap extractions.

**Fix.** Every edge of `G'` either stays in the same layer with nonnegative weight or goes from
layer `i` to layer `i + 1`. Along any path in `G'`, the layer index is nondecreasing, so every SCC
of `G'` lies inside a single layer and has only nonnegative internal edges. Therefore `G'` satisfies
the hypothesis of Lemma 5.4. Replace the call to Dijkstra's algorithm from `s_1` in `G'` with the
algorithm of Lemma 5.4. This computes exact distances from `s_1` in `G'` deterministically in the
same `O(km log |V(G')|)` time bound, so Lemma 5.5 and all downstream results (`kSSSP`, Lemma 5.3,
and Theorem 1.1) hold unchanged.

**Lean.** Counterexample: `NegSSSP.FewNeg.cexGraph`,
`NegSSSP.FewNeg.cexLayered_plainDijkstra_wrong_skip`,
`NegSSSP.FewNeg.cexLayered_plainDijkstra_wrong_relaxAll`, and
`NegSSSP.FewNeg.cexGraph_lemma_5_5_fix_correct` (`NegSSSP/FewNeg/Counterexample.lean`). Corrected
proof and program: `NegSSSP.FewNeg.layeredGraph_scc_same_layer` and
`NegSSSP.FewNeg.layeredGraph_scc_edges_nonneg` (`NegSSSP/FewNeg/Layered.lean`);
`NegSSSP.FewNeg.lemma_5_5` (`NegSSSP/FewNeg/Lemma55.lean`); `NegSSSP.FewNeg.lemma55_meetsO`
(`NegSSSP/FewNeg/Prog/Lemma55.lean`).
