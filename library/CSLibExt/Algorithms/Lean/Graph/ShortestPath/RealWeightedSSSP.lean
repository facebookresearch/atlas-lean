/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.WordRAM
public import Mathlib.Data.EReal.Basic

/-!
# Real-weighted single-source shortest paths in the real RAM

The real-weighted single-source shortest paths problem, the real RAM in which its algorithms are
analysed, and strongly polynomial running time:

* `RealRAM.RunsIn`: the real RAM, a word RAM with an additional bank of exact real cells, on which
  addition, subtraction and comparison cost one step;
* `distance E s v`: the distance from `s` to `v` in a directed graph with real edge lengths, in
  `ℝ ∪ {±∞}`;
* `IsRealWeightedSSSPAnswer`: the valid answers of the problem, a cycle of negative length or the
  distances from the source;
* `IsStronglyPolynomial`: a real-RAM program solving the problem whose number of steps is bounded by
  a polynomial in the numbers of vertices and edges alone.

## Conventions

A directed graph on the vertices `0, …, n - 1` is a list of edges with real lengths, one entry per
edge. An instance is presented to a real-RAM program as words (the numbers `n` and `m`, the source
and the endpoints of the edges) and reals (the lengths). The answer is read from the final state:
cell `0` holds `0` for a cycle, listed by its edge positions after its length in cell `1`, and `1`
for distances, cell `1 + v` then holding `1` when `v` is reachable, with its distance in real cell
`v`.

## References

* For the definitions of this module, as credited on the repository page
  `graph/roadmap/ComputerScience/graph-algorithms/shortest-paths/strongly-polynomial-negative-sssp/`
  `real-weighted-sssp-strongly-polynomial.md`: [Jeremy T. Fineman, *Single-Source Shortest Paths
  with Negative Real Weights in Õ(mn^(8/9)) Time*][fineman2024single] (not read; unverified).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.RealWeightedSSSP

open Cslib.Computability.Machines

namespace RealRAM

-- Real-RAM instructions: a word-RAM instruction, a load of a real cell into a real register or a
-- store of a real register into a real cell, both at the address held in a word register, the sum
-- or difference of two real registers written to a real register, or the comparison of two real
-- registers written as `1` (at most) or `0` to a word register.
@[nolint docBlame]
inductive Instruction where
  | word (i : WordRAM.Instruction)
  | realLoad (dst address : ℕ)
  | realStore (address src : ℕ)
  | realAdd (dst a b : ℕ)
  | realSub (dst a b : ℕ)
  | realLE (dst a b : ℕ)

-- Real-RAM state: a word-RAM state with an additional bank of real registers named by natural
-- numbers and an array of `S` real cells indexed from zero.
@[nolint docBlame]
structure State (w S : ℕ) where
  -- The word part: program counter, word registers and word cells.
  word : WordRAM.State w S
  -- The real registers.
  realReg : ℕ → ℝ
  -- The real cells.
  realMem : Fin S → ℝ

attribute [nolint docBlame] State.word State.realReg State.realMem

-- One real-RAM instruction: a word-RAM instruction acts on the word part as in the word RAM; a
-- real load or store takes its address from a word register and fails when the address is at least
-- `S`; real addition, subtraction and comparison read real registers. Every instruction other than
-- a word branch advances the program counter by one.
@[nolint docBlame]
noncomputable def step {w S : ℕ} : Instruction → State w S → Option (State w S)
  | .word i, s => (WordRAM.step i s.word).map fun t => { s with word := t }
  | .realLoad dst address, s =>
    let a := (s.word.reg address).toNat
    if h : a < S then
      some { s with word := { s.word with pc := s.word.pc + 1 },
                    realReg := Function.update s.realReg dst (s.realMem ⟨a, h⟩) }
    else none
  | .realStore address src, s =>
    let a := (s.word.reg address).toNat
    if h : a < S then
      some { s with word := { s.word with pc := s.word.pc + 1 },
                    realMem := Function.update s.realMem ⟨a, h⟩ (s.realReg src) }
    else none
  | .realAdd dst a b, s =>
    some { s with word := { s.word with pc := s.word.pc + 1 },
                  realReg := Function.update s.realReg dst (s.realReg a + s.realReg b) }
  | .realSub dst a b, s =>
    some { s with word := { s.word with pc := s.word.pc + 1 },
                  realReg := Function.update s.realReg dst (s.realReg a - s.realReg b) }
  | .realLE dst a b, s =>
    let bit : BitVec w := if s.realReg a ≤ s.realReg b then 1 else 0
    some { s with word := { s.word with pc := s.word.pc + 1
                                        reg := Function.update s.word.reg dst bit } }

-- Exact execution of a real-RAM program: the final state, if the program counter first leaves
-- the instruction list after exactly `t` successful instructions.
@[nolint docBlame]
noncomputable def runExact {w S : ℕ} (program : List Instruction) :
    ℕ → State w S → Option (State w S)
  | 0, s => if program.length ≤ s.word.pc then some s else none
  | t + 1, s => do
    let i ← program[s.word.pc]?
    let next ← step i s
    runExact program t next

/-- **The real RAM.** The model of computation is the real RAM: lengths are stored exactly and
addition, subtraction and comparison of reals cost $O(1)$, with word-RAM operations on indices.

Here a program runs in exactly $t$ unit-cost instructions on $n$ input words and $k$ input reals,
with final state $s$, when the word part is the word RAM: $m \le S(m) \le 2^{w(m)}$ for every size
$m$, the input words occupy the first word cells, the input reals the first real cells, and every
other register, cell and the program counter start at zero; the size is $n + k$. Real
multiplication and division are not instructions. This Lean form is introduced here.

Source: as defined on the repository page
`graph/roadmap/ComputerScience/graph-algorithms/shortest-paths/strongly-polynomial-negative-sssp/`
`real-weighted-sssp-strongly-polynomial.md`, which credits [Jeremy T. Fineman, *Single-Source
Shortest Paths with Negative Real Weights in Õ(mn^(8/9)) Time*][fineman2024single] (not read;
unverified). -/
def RunsIn (program : List Instruction) (w S : ℕ → ℕ) {n k : ℕ}
    (words : Fin n → BitVec (w (n + k))) (reals : Fin k → ℝ) (t : ℕ)
    (s : State (w (n + k)) (S (n + k))) : Prop :=
  (∀ m, m ≤ S m ∧ S m ≤ 2 ^ w m) ∧
    runExact program t
      { word := { pc := 0, reg := fun _ => 0,
                  mem := fun a => if h : a.val < n then words ⟨a.val, h⟩ else 0 }
        realReg := fun _ => 0
        realMem := fun a => if h : a.val < k then reals ⟨a.val, h⟩ else 0 } = some s

end RealRAM

-- A directed edge on the vertices `0, …, n - 1` with a real length.
structure Edge (n : ℕ) where
  -- The source vertex.
  source : Fin n
  -- The target vertex.
  target : Fin n
  -- The real length.
  length : ℝ

attribute [nolint docBlame] Edge Edge.source Edge.target Edge.length

-- The length of a list of edges, an edge occurring several times counted each time.
@[nolint docBlame]
noncomputable def pathLength {n : ℕ} (path : List (Edge n)) : ℝ :=
  (path.map Edge.length).sum

-- A walk in the edge list `E` from `u` to `v`: consecutive edges of `E`, empty when `u = v`.
@[nolint docBlame]
def IsWalk {n : ℕ} (edges : List (Edge n)) (u v : Fin n) (path : List (Edge n)) : Prop :=
  (∀ edge ∈ path, edge ∈ edges) ∧
    path.IsChain (fun left right => left.target = right.source) ∧
    match path with
    | [] => u = v
    | first :: rest => first.source = u ∧ (first :: rest).getLast?.map Edge.target = some v

/-- **Distance in a directed graph with real lengths.** Let $G = (V, E, \ell)$ be a directed graph
with real edge lengths $\ell : E \to \mathbb{R}$ and let $s \in V$. The distance from $s$ to $v$
is $d(s, v) = \inf\{\ell(P) : P \text{ an } s\text{-}v \text{ walk}\}$, with $d(s, v) = \infty$
for $v$ not reachable from $s$.

Here the graph is a list of edges with real lengths on the vertices $0, \dots, n - 1$, an edge
used several times counting each time, and the infimum is taken in the extended reals; this Lean
form is introduced here. Allowing any number of edges is introduced here; $m \ge n$ is the
intended setting.

Source: as defined on the repository page
`graph/roadmap/ComputerScience/graph-algorithms/shortest-paths/strongly-polynomial-negative-sssp/`
`real-weighted-sssp-strongly-polynomial.md`, which credits [Jeremy T. Fineman, *Single-Source
Shortest Paths with Negative Real Weights in Õ(mn^(8/9)) Time*][fineman2024single] (not read;
unverified). -/
noncomputable def distance {n : ℕ} (edges : List (Edge n)) (s v : Fin n) : EReal :=
  ⨅ (path : List (Edge n)) (_ : IsWalk edges s v path), ((pathLength path : ℝ) : EReal)

-- A cycle of negative length: a nonempty closed walk whose edges leave pairwise distinct
-- vertices and whose length is negative.
@[nolint docBlame]
def IsNegativeCycle {n : ℕ} (edges : List (Edge n)) (cycle : List (Edge n)) : Prop :=
  cycle ≠ [] ∧ (∃ b, IsWalk edges b b cycle) ∧ (cycle.map Edge.source).Nodup ∧
    pathLength cycle < 0

/-- **Real-weighted single-source shortest paths.** Let $G = (V, E, \ell)$ be a directed graph with
$n$ vertices, $m \ge n$ edges and real edge lengths $\ell : E \to \mathbb{R}$, and let $s \in V$.
The *real-weighted SSSP problem* asks for either a cycle of negative length or, when there is
none, the distances $d(s, v)$ for all $v$, equivalently a shortest-path tree spanning the vertices
reachable from $s$.

Here the definition is the relation between an instance and its valid answers, a cycle being a
nonempty closed walk whose edges leave pairwise distinct vertices, and the distances being
returned as a function of the vertex rather than as a tree; this Lean form is introduced here.
That $m \ge n$ is the page's assumption; the definition does not use it.

Source: as defined on the repository page
`graph/roadmap/ComputerScience/graph-algorithms/shortest-paths/strongly-polynomial-negative-sssp/`
`real-weighted-sssp-strongly-polynomial.md`, which credits [Jeremy T. Fineman, *Single-Source
Shortest Paths with Negative Real Weights in Õ(mn^(8/9)) Time*][fineman2024single] (not read;
unverified). -/
def IsRealWeightedSSSPAnswer {n : ℕ} (edges : List (Edge n)) (_hm : n ≤ edges.length)
    (source : Fin n) : List (Edge n) ⊕ (Fin n → EReal) → Prop
  | .inl cycle => IsNegativeCycle edges cycle
  | .inr dist => (∀ cycle, ¬ IsNegativeCycle edges cycle) ∧ ∀ v, dist v = distance edges source v

-- The input words of an instance: `n`, `m`, the source, then the source and target of each edge.
@[nolint docBlame]
def instanceWords (w : ℕ) {n : ℕ} (edges : List (Edge n)) (source : Fin n) :
    Fin (3 + 2 * edges.length) → BitVec w := fun i =>
  if i.val = 0 then BitVec.ofNat w n
  else if i.val = 1 then BitVec.ofNat w edges.length
  else if i.val = 2 then BitVec.ofNat w source
  else
    let j := (i.val - 3) / 2
    match edges[j]? with
    | some edge => BitVec.ofNat w (if (i.val - 3) % 2 = 0 then edge.source else edge.target)
    | none => 0

-- The input reals of an instance: the length of each edge.
@[nolint docBlame]
def instanceReals {n : ℕ} (edges : List (Edge n)) : Fin edges.length → ℝ := fun i =>
  edges[i].length

-- The answer in a final state. Word cell `0` holds `0` for a cycle, whose number of edges is in
-- cell `1` and whose edges, by position in `E`, are in the next cells; or `1` for distances,
-- cell `1 + v` then holding `1` when `v` is reachable, with its distance in real cell `v`.
@[nolint docBlame]
noncomputable def decode {n w S : ℕ} (edges : List (Edge n)) (s : RealRAM.State w S) :
    Option (List (Edge n) ⊕ (Fin n → EReal)) :=
  let cell : ℕ → ℕ := fun i => if h : i < S then (s.word.mem ⟨i, h⟩).toNat else 0
  let realCell : ℕ → ℝ := fun i => if h : i < S then s.realMem ⟨i, h⟩ else 0
  if cell 0 = 0 then
    ((List.range (cell 1)).mapM fun j => edges[cell (2 + j)]?).map Sum.inl
  else if cell 0 = 1 then
    some (.inr fun v => if cell (1 + v) = 1 then ((realCell v : ℝ) : EReal) else ⊤)
  else none

-- A real-RAM program solves the problem within `T n m` steps on every instance with `m ≥ n`.
@[nolint docBlame]
def SolvesRealWeightedSSSPIn (program : List RealRAM.Instruction) (w S : ℕ → ℕ)
    (T : ℕ → ℕ → ℕ) : Prop :=
  ∀ n (edges : List (Edge n)) (hm : n ≤ edges.length) (source : Fin n),
    ∃ t ≤ T n edges.length, ∃ s,
      RealRAM.RunsIn program w S (instanceWords _ edges source) (instanceReals edges) t s ∧
        ∃ answer, decode edges s = some answer ∧ IsRealWeightedSSSPAnswer edges hm source answer

/-- **Strongly polynomial algorithm.** An algorithm for the real-weighted SSSP problem is
*strongly polynomial* if its number of operations is bounded by a polynomial in $n$ and $m$ alone,
independent of the magnitudes of the lengths.

Here the algorithm is a real-RAM program with logarithmic word width that solves the problem on
every instance, the instance being given as its words and reals and the answer read from the
final state, within $c\,(n + m + 1)^k$ steps for some constants $c$ and $k$, whatever the lengths;
this Lean form is introduced here.

Source: as defined on the repository page
`graph/roadmap/ComputerScience/graph-algorithms/shortest-paths/strongly-polynomial-negative-sssp/`
`real-weighted-sssp-strongly-polynomial.md`, which credits [Jeremy T. Fineman, *Single-Source
Shortest Paths with Negative Real Weights in Õ(mn^(8/9)) Time*][fineman2024single] (not read;
unverified). -/
def IsStronglyPolynomial (program : List RealRAM.Instruction) (w S : ℕ → ℕ) : Prop :=
  WordRAM.FineGrainedWidth w ∧
    ∃ c k : ℕ, SolvesRealWeightedSSSPIn program w S fun n m => c * (n + m + 1) ^ k

end Cslib.Algorithms.Lean.RealWeightedSSSP
