module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.List.GetD
public import Mathlib.Data.Nat.Log
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.ProductMeasure

/-!
# Deterministic negative-weight shortest paths via path covers: the statement to be proved

This file states Theorem 1.1 of B. Haeupler, Y. Jiang and T. Saranurak, *Deterministic
Negative-Weight Shortest Paths in Nearly Linear Time via Path Covers* (arXiv:2511.08551v1), with
every definition it uses. It imports only Mathlib. Its parts repeat `WordRAM/Model.lean` of the
WordRAM package, then `NegSSSP/Statement/Graph.lean` and `NegSSSP/Statement/Main.lean`, each
without its imports, its module comments (which explain the definitions) and the definition that
the statement does not use (`coins`). `NegSSSP/Comparator/Solution.lean` proves the theorem about
the library's definitions, and comparator checks that they are the ones here.
-/

-- The body of `WordRAM/Model.lean`.
@[expose] public section

namespace WordRAM

/-- Binary operations on words. Comparisons give 1 for true and 0 for false. Subtraction stops at
0, division by 0 gives 0, and the remainder of `a` by 0 is `a`, as for `ℕ` in Lean. The bitwise
operations and shifts are those of the standard word RAM. -/
inductive BinOp
  | add | sub | mul | div | mod | lt | eq | and | or | xor | shiftLeft | shiftRight
  deriving DecidableEq, Repr

/-- The value of a binary operation, before the check that it fits in a word. -/
def BinOp.eval : BinOp → ℕ → ℕ → ℕ
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b
  | .div, a, b => a / b
  | .mod, a, b => a % b
  | .lt, a, b => if a < b then 1 else 0
  | .eq, a, b => if a = b then 1 else 0
  | .and, a, b => a &&& b
  | .or, a, b => a ||| b
  | .xor, a, b => a ^^^ b
  | .shiftLeft, a, b => a <<< b
  | .shiftRight, a, b => a >>> b

/-- Expressions. `reg r` reads register `r` of the running procedure, and `load a` reads the
memory cell whose address is the value of `a`. -/
inductive Expr
  | const (k : ℕ)
  | reg (r : ℕ)
  | load (addr : Expr)
  | bin (op : BinOp) (a b : Expr)
  deriving Repr

/-- The number of operations in an expression. Evaluating it costs this much. -/
def Expr.size : Expr → ℕ
  | .const _ => 1
  | .reg _ => 1
  | .load a => a.size + 1
  | .bin _ a b => a.size + b.size + 1

/-- The memory and the registers of the running procedure, and the position of the next random
bit to be read. -/
structure State where
  mem : ℕ → ℕ
  regs : ℕ → ℕ
  pos : ℕ

/-- The value of an expression at word size `w`, or `none` if a constant or the result of an
operation is not less than `2 ^ w`. Registers and memory hold only words, since everything stored
there passed this check or came from the input. -/
def Expr.eval (w : ℕ) (st : State) : Expr → Option ℕ
  | .const k => if k < 2 ^ w then some k else none
  | .reg r => some (st.regs r)
  | .load a => (a.eval w st).map st.mem
  | .bin op a b =>
    match a.eval w st, b.eval w st with
    | some x, some y => if op.eval x y < 2 ^ w then some (op.eval x y) else none
    | _, _ => none

/-- The values of a list of expressions, or `none` if one of them has no value. -/
def evalArgs (w : ℕ) (st : State) : List Expr → Option (List ℕ)
  | [] => some []
  | e :: es =>
    match e.eval w st, evalArgs w st es with
    | some v, some vs => some (v :: vs)
    | _, _ => none

/-- The total size of a list of expressions. -/
def argsSize : List Expr → ℕ
  | [] => 0
  | e :: es => e.size + argsSize es

/-- Statements.
* `assign r e` puts the value of `e` in register `r`.
* `store a e` puts the value of `e` in the memory cell at the value of `a`.
* `rand r` puts the next random word in register `r` (see `readWord`).
* `cond e s t` runs `s` if `e` is nonzero and `t` otherwise.
* `loop e s` runs `s` while `e` is nonzero.
* `call r f args` runs procedure `f`. Its registers start with the values of `args` in
  registers `0, 1, …` and 0 everywhere else. Its return value goes to register `r`.
* `ret e` ends the running procedure with the value of `e`. A procedure that ends without
  `ret` returns 0. -/
inductive Stmt
  | nop
  | assign (r : ℕ) (e : Expr)
  | store (addr val : Expr)
  | rand (r : ℕ)
  | seq (s t : Stmt)
  | cond (e : Expr) (s t : Stmt)
  | loop (e : Expr) (body : Stmt)
  | call (r : ℕ) (f : ℕ) (args : List Expr)
  | ret (e : Expr)
  deriving Repr

/-- A program: the bodies of its procedures. Procedure 0 is the entry point. -/
structure Program where
  procs : List Stmt
  deriving Repr

/-- `s` contains no `rand` statement. -/
def Stmt.NoRand : Stmt → Prop
  | .rand _ => False
  | .seq s t => s.NoRand ∧ t.NoRand
  | .cond _ s t => s.NoRand ∧ t.NoRand
  | .loop _ body => body.NoRand
  | _ => True

/-- `p` is deterministic: none of its procedures contains a `rand` statement, so it never reads
the random bits. `Checks/StatementExamples.lean` proves that its runs are then the same for every
sequence of random bits (`runsTo_iff_of_isDeterministic`). -/
def Program.IsDeterministic (p : Program) : Prop :=
  ∀ s ∈ p.procs, s.NoRand

/-- The word whose binary digits are the `w` bits `ω pos, …, ω (pos + w - 1)`, lowest digit
first. It is less than `2 ^ w`. -/
def readWord (ω : ℕ → Bool) (pos : ℕ) : ℕ → ℕ
  | 0 => 0
  | w + 1 => (if ω pos then 1 else 0) + 2 * readWord ω (pos + 1) w

/-- How a statement ended: normally, or by `ret` with a value. -/
inductive Outcome
  | normal
  | returned (v : ℕ)
  deriving DecidableEq, Repr

/-- Run statement `s` of program `p` from state `st`, at word size `w`, with random bits `ω`. The
result is how the statement ended, the new state, and the cost. Every statement costs one plus
the sizes of the expressions it evaluates, plus the costs of the statements it runs.

The result is `none` when a value does not fit in a word, when a call names a procedure that
does not exist, or when the run needs more than `fuel` levels of evaluation. Fuel bounds only the
depth of the evaluation, so that this function terminates: more fuel never changes a result
that is not `none`. -/
def exec (w : ℕ) (p : Program) (ω : ℕ → Bool) : ℕ → Stmt → State → Option (Outcome × State × ℕ)
  | 0, _, _ => none
  | fuel + 1, s, st =>
    match s with
    | .nop => some (.normal, st, 1)
    | .assign r e =>
      match e.eval w st with
      | none => none
      | some v => some (.normal, { st with regs := Function.update st.regs r v }, e.size + 1)
    | .store a e =>
      match a.eval w st, e.eval w st with
      | some x, some v =>
        some (.normal, { st with mem := Function.update st.mem x v }, a.size + e.size + 1)
      | _, _ => none
    | .rand r =>
      some (.normal,
        { st with regs := Function.update st.regs r (readWord ω st.pos w), pos := st.pos + w }, 1)
    | .seq s t =>
      match exec w p ω fuel s st with
      | none => none
      | some (.returned v, st', c) => some (.returned v, st', c + 1)
      | some (.normal, st', c) =>
        match exec w p ω fuel t st' with
        | none => none
        | some (o, st'', c') => some (o, st'', c + c' + 1)
    | .cond e s t =>
      match e.eval w st with
      | none => none
      | some v =>
        match exec w p ω fuel (if v = 0 then t else s) st with
        | none => none
        | some (o, st', c) => some (o, st', e.size + c + 1)
    | .loop e body =>
      match e.eval w st with
      | none => none
      | some v =>
        if v = 0 then some (.normal, st, e.size + 1) else
        match exec w p ω fuel body st with
        | none => none
        | some (.returned u, st', c) => some (.returned u, st', e.size + c + 1)
        | some (.normal, st', c) =>
          match exec w p ω fuel (.loop e body) st' with
          | none => none
          | some (o, st'', c') => some (o, st'', e.size + c + c' + 1)
    | .call r f args =>
      match evalArgs w st args, p.procs[f]? with
      | some vs, some body =>
        match exec w p ω fuel body { st with regs := fun i => vs.getD i 0 } with
        | none => none
        | some (o, st', c) =>
          let u := match o with
            | .returned u => u
            | .normal => 0
          some (.normal, { st' with regs := Function.update st.regs r u }, argsSize args + c + 1)
      | _, _ => none
    | .ret e =>
      match e.eval w st with
      | none => none
      | some v => some (.returned v, st, e.size + 1)

/-- The memory at the start of a run: the input at addresses `0, …, len - 1`, and zero
elsewhere. -/
def initMem (input : List ℕ) (a : ℕ) : ℕ :=
  input.getD a 0

/-- Run program `p` at word size `w` with random bits `ω` on `input`, by calling procedure 0 with
the length of the input as its argument. If procedure 0 returns `ℓ`, the output is the contents
of memory cells `0, …, ℓ - 1`. The result is the output and the total cost, or `none` as for
`exec`. -/
def run (w : ℕ) (p : Program) (ω : ℕ → Bool) (input : List ℕ) (fuel : ℕ) :
    Option (List ℕ × ℕ) :=
  match exec w p ω fuel (.call 0 0 [.const input.length])
      { mem := initMem input, regs := fun _ => 0, pos := 0 } with
  | none => none
  | some (_, st, c) => some ((List.range (st.regs 0)).map st.mem, c)

/-- `RunsTo w p input ω out cost`: at word size `w` and with random bits `ω`, program `p` halts
on `input` with output `out` after `cost` steps. -/
def RunsTo (w : ℕ) (p : Program) (input : List ℕ) (ω : ℕ → Bool) (out : List ℕ) (cost : ℕ) :
    Prop :=
  ∃ fuel, run w p ω input fuel = some (out, cost)

/-- The word size for `input` with constant `c`: `c` times the number of bits of
`len + max + 2`, where `len` is the length of the input and `max` is its largest number. Every
number of the input, and every address of the input, is less than `2 ^ wordSize c input` when
`c ≥ 1`. -/
def wordSize (c : ℕ) (input : List ℕ) : ℕ :=
  c * (Nat.log 2 (input.length + input.foldr max 0 + 2) + 1)

end WordRAM
end

-- The body of `NegSSSP/Statement/Graph.lean`.
@[expose] public section

namespace NegSSSP

/-- A directed graph with integer edge weights: the vertices `0, …, n - 1` and a list of edges.
The edge `(u, v, c)` goes from `u` to `v` and has weight `c`. -/
structure Graph where
  /-- The number of vertices. -/
  n : ℕ
  /-- The edges: tail, head and weight. -/
  edges : List (ℕ × ℕ × ℤ)

namespace Graph

/-- The number of edges `m = |E|`. -/
def m (G : Graph) : ℕ :=
  G.edges.length

/-- `G` is a graph: the ends of every edge are vertices, and no two edges have the same tail and
the same head. Loops are allowed. -/
def IsValid (G : Graph) : Prop :=
  (∀ e ∈ G.edges, e.1 < G.n ∧ e.2.1 < G.n) ∧ (G.edges.map fun e => (e.1, e.2.1)).Nodup

/-- The largest absolute value of an edge weight, `0` if there is no edge: the least `W` with all
weights in `[-W, W]`. -/
def maxWeight (G : Graph) : ℕ :=
  (G.edges.map fun e => e.2.2.natAbs).foldr max 0

/-- `(u, v)` is an edge of `G`. -/
def Adj (G : Graph) (u v : ℕ) : Prop :=
  ∃ c, (u, v, c) ∈ G.edges

/-- The weight `w(u, v)` of the edge `(u, v)`: the weight of the first edge of the list from `u`
to `v` (in a graph there is at most one), and `0` if there is none. -/
def wt (G : Graph) (u v : ℕ) : ℤ :=
  ((G.edges.find? fun e => e.1 = u ∧ e.2.1 = v).map fun e => e.2.2).getD 0

/-- `p = (v_1, …, v_z)` is a path of `G`: `z ≥ 1`, every `v_i` is a vertex, and every
`(v_i, v_{i+1})` is an edge. Vertices and edges may repeat (Section 3). -/
def IsPath (G : Graph) (p : List ℕ) : Prop :=
  p ≠ [] ∧ (∀ v ∈ p, v < G.n) ∧ p.IsChain G.Adj

/-- `p` is a path from `s` to `t`: `Start(p) = s` and `End(p) = t`. -/
def IsPathFromTo (G : Graph) (s t : ℕ) (p : List ℕ) : Prop :=
  G.IsPath p ∧ p.head? = some s ∧ p.getLast? = some t

/-- The weight `w(p)` of `p = (v_1, …, v_z)`: the sum of `w(v_i, v_{i+1})` for `i < z`, with each
edge counted as often as `p` uses it. -/
def weight (G : Graph) (p : List ℕ) : ℤ :=
  ((p.zip p.tail).map fun e => G.wt e.1 e.2).sum

/-- The distance `dist_G(s, t)`: the infimum of `w(p)` over the paths `p` from `s` to `t`. It is
`+∞` when there is no such path and `-∞` when their weights are unbounded below. -/
noncomputable def dist (G : Graph) (s t : ℕ) : EReal :=
  ⨅ (p : List ℕ) (_ : G.IsPathFromTo s t p), ((G.weight p : ℝ) : EReal)

/-- `c = (v_1, …, v_k)` is a simple negative cycle of `G`: `k ≥ 1`, the `v_i` are distinct, and
`(v_1, …, v_k, v_1)` is a path of negative weight. -/
def IsNegCycle (G : Graph) (c : List ℕ) : Prop :=
  c.Nodup ∧ ∃ v, c.head? = some v ∧ G.IsPath (c ++ [v]) ∧ G.weight (c ++ [v]) < 0

end Graph

/-- An integer written as two words, its sign and its absolute value: `[0, z]` for `z ≥ 0` and
`[1, -z]` for `z < 0`. -/
def encodeInt (z : ℤ) : List ℕ :=
  if 0 ≤ z then [0, z.toNat] else [1, z.natAbs]

/-- The graph written as a list of words: `n`, `m`, then for each edge in order its tail, its head
and its weight (`encodeInt`). -/
def Graph.encode (G : Graph) : List ℕ :=
  G.n :: G.m :: G.edges.flatMap fun e => e.1 :: e.2.1 :: encodeInt e.2.2

/-- The two words `ws` write the value `x` of a distance: `encodeInt z` for an integer `z`, and
`[2, 0]` for `+∞`. No words write `-∞`. -/
def WritesDist (x : EReal) (ws : List ℕ) : Prop :=
  (∃ z : ℤ, x = ((z : ℝ) : EReal) ∧ ws = encodeInt z) ∨ (x = ⊤ ∧ ws = [2, 0])

end NegSSSP
end

-- The body of `NegSSSP/Statement/Main.lean`.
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
end

public section

namespace NegSSSP

/-- **Theorem 1.1** (Deterministic SSSP). -/
theorem theorem_1_1 : SSSPStatement := sorry

end NegSSSP
