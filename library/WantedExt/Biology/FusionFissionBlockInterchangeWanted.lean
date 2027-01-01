/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.Enumerative.Stirling
public import Mathlib.GroupTheory.Perm.List
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Rat.Defs

@[expose] public section

namespace WantedExt.Biology.FusionFissionBlockInterchangeWanted

/-- Circular chromosomes are permutation cycles, including singleton cycles. -/
abbrev Genome (n : ℕ) := Equiv.Perm (Fin n)

/-- Each vertex is a chromosome of one of the two genomes. -/
abbrev ChromosomeVertex {n : ℕ} (α I : Genome n) :=
  Quotient (Equiv.Perm.SameCycle.setoid α) ⊕
    Quotient (Equiv.Perm.SameCycle.setoid I)

/-- Opposite-side chromosomes are adjacent exactly when they contain a common gene. -/
def chromosomeIntersectionGraph {n : ℕ} (α I : Genome n) :
    SimpleGraph (ChromosomeVertex α I) where
  Adj u v := match u, v with
    | .inl c, .inr d | .inr d, .inl c =>
        ∃ x : Fin n, Quotient.mk _ x = c ∧ Quotient.mk _ x = d
    | _, _ => False
  symm := ⟨by
    intro u v h
    cases u <;> cases v <;> exact h⟩
  loopless := ⟨by
    intro u h
    cases u <;> exact h⟩

/-- Number of connected components of the bipartite chromosome-intersection graph. -/
noncomputable def componentCount {n : ℕ} (α I : Genome n) : ℕ :=
  Nat.card (chromosomeIntersectionGraph α I).ConnectedComponent

/-- Tags `0`, `1`, `2` denote fusion, block-interchange, fission. For a transposition,
`x,y` are gene labels. For a block-interchange, `x` starts the first block, and `y,z,w`
are the lengths of the first block, intervening gap, and second block. -/
structure Move where
  kind : ℕ
  x : ℕ
  y : ℕ
  z : ℕ
  w : ℕ

/-- Exchange two nonempty disjoint blocks `A,B` in one chromosome `A ++ C ++ B ++ D`.
Either gap may be empty, but the blocks do not exhaust the chromosome. Genes outside
this chromosome keep their successors. -/
def BlockInterchange {n : ℕ} (σ τ : Genome n) (m : Move) : Prop :=
  ∃ A C B D : List (Fin n),
    (A ++ C ++ B ++ D).Nodup ∧ A ≠ [] ∧ B ≠ [] ∧ (C ≠ [] ∨ D ≠ []) ∧
    (∃ x : Fin n, A.head? = some x ∧ x.val = m.x) ∧
    A.length = m.y ∧ C.length = m.z ∧ B.length = m.w ∧
    (∀ x ∈ A ++ C ++ B ++ D,
      σ x = (A ++ C ++ B ++ D).formPerm x ∧
      τ x = (B ++ C ++ A ++ D).formPerm x) ∧
    (∀ x ∉ A ++ C ++ B ++ D, τ x = σ x)

/-- One allowed rearrangement, with left multiplication by a transposition for fusion/fission. -/
def LegalStep {n : ℕ} (σ : Genome n) (m : Move) (τ : Genome n) : Prop :=
  match m.kind with
  | 0 => ∃ x y : Fin n, x.val = m.x ∧ y.val = m.y ∧ x ≠ y ∧
      ¬σ.SameCycle x y ∧ τ = Equiv.swap x y * σ
  | 1 => BlockInterchange σ τ m
  | 2 => ∃ x y : Fin n, x.val = m.x ∧ y.val = m.y ∧ x ≠ y ∧
      σ.SameCycle x y ∧ τ = Equiv.swap x y * σ
  | _ => False

/-- Every move is legal in the current genome, and the final genome is the target. -/
def Scenario {n : ℕ} (α I : Genome n) : List Move → Prop
  | [] => α = I
  | m :: s => ∃ β : Genome n, LegalStep α m β ∧ Scenario β I s

/-- Minimum legal-scenario length, with value zero when no scenario exists. -/
noncomputable def distance {n : ℕ} (α I : Genome n) : ℕ := by
  classical
  exact if h : ∃ k : ℕ, ∃ s : List Move, Scenario α I s ∧ s.length = k then
    Nat.find h else 0

/-- Fusions precede block-interchanges, which precede fissions. -/
def Canonical (s : List Move) : Prop :=
  s.Pairwise (fun a b => a.kind ≤ b.kind)

/-- Number of moves of the specified kind. -/
def moveCount (k : ℕ) (s : List Move) : ℕ :=
  (s.filter (fun m => m.kind == k)).length

/-- A legal shortest scenario in canonical order, including the connected-case move counts. -/
def OptimalCanonical {n : ℕ} (α I : Genome n) (s : List Move) : Prop :=
  Scenario α I s ∧ s.length = distance α I ∧ Canonical s ∧
    (Nonempty (ChromosomeVertex α I) ∧ (chromosomeIntersectionGraph α I).Connected →
      moveCount 0 s + 1 = MetaMathlibExt.cycleQuotientCount α ∧
      moveCount 2 s + 1 = MetaMathlibExt.cycleQuotientCount I ∧
      2 * (moveCount 1 s : ℤ) = (n : ℤ) -
        MetaMathlibExt.cycleQuotientCount (I * α⁻¹) - moveCount 0 s - moveCount 2 s)

/-- Instructions for a unit-cost natural-number RAM. Register operands and destinations
are direct addresses, except for `read` and `write`, whose address operand is indirect.
Each instruction executes in one unit of time; there are no arbitrary-function instructions. -/
inductive Instruction where
  | const (dst value : ℕ)
  | copy (dst src : ℕ)
  | read (dst addr : ℕ)
  | write (addr src : ℕ)
  | add (dst a b : ℕ)
  | sub (dst a b : ℕ)
  | branch (a b equal unequal : ℕ)
  | halt
  deriving DecidableEq

/-- A program counter and an unbounded array of natural-number registers. -/
structure MachineState where
  pc : ℕ
  regs : ℕ → ℕ

/-- One RAM instruction; a halted machine stays in its current state. -/
def machineStep (P : List Instruction) (s : MachineState) : MachineState :=
  let next (dst value : ℕ) : MachineState :=
    ⟨s.pc + 1, Function.update s.regs dst value⟩
  match P[s.pc]?.getD .halt with
  | .const dst value => next dst value
  | .copy dst src => next dst (s.regs src)
  | .read dst addr => next dst (s.regs (s.regs addr))
  | .write addr src => next (s.regs addr) (s.regs src)
  | .add dst a b => next dst (s.regs a + s.regs b)
  | .sub dst a b => next dst (s.regs a - s.regs b)
  | .branch a b equal unequal =>
      ⟨if s.regs a = s.regs b then equal else unequal, s.regs⟩
  | .halt => s

/-- State after exactly `t` unit-cost instructions. -/
def machineRun (P : List Instruction) : ℕ → MachineState → MachineState
  | 0, s => s
  | t + 1, s => machineRun P t (machineStep P s)

/-- Successor-array input: register `0` holds `n`, registers `1,…,n` hold `α`, and
registers `n+1,…,2*n` hold `I`. All remaining registers initially hold zero. -/
def machineInput {n : ℕ} (α I : Genome n) : MachineState :=
  ⟨0, fun r =>
    if r = 0 then n
    else if h : r - 1 < n then (α ⟨r - 1, h⟩).val
    else if h : r - 1 - n < n then (I ⟨r - 1 - n, h⟩).val
    else 0⟩

/-- Output consists of a length in register `0` followed by five registers per move,
in the order `kind,x,y,z,w`. -/
def machineOutput (s : MachineState) : List Move :=
  (List.range (s.regs 0)).map (fun i =>
    ⟨s.regs (1 + 5 * i), s.regs (2 + 5 * i), s.regs (3 + 5 * i),
      s.regs (4 + 5 * i), s.regs (5 + 5 * i)⟩)

/-- If a permutation `α` on `n` genes is a product of `m` transpositions, then
`m ≥ n - f(α)`, expressed without natural-number subtraction as `n ≤ m + f(α)`.
For circular genomes on the same finite set of distinct genes, the fusion, fission,
and block-interchange distance is
`(n - f(I * α⁻¹) + χ(α) + χ(I)) / 2 - ω`, where `ω` counts components of the
bipartite chromosome-intersection graph and all cycle counts include fixed points.
The distance is symmetric. Some optimal scenario performs all fusions first, then all
block-interchanges, then all fissions; in the connected case it has `χ(α)-1` fusions,
`χ(I)-1` fissions, and `(n-f(I*α⁻¹)-n_fu-n_fi)/2` block-interchanges.

The algorithmic refinement uses a single finite RAM program for all input sizes and genomes,
with successor-array input and explicit scenario output. Its instruction count is at most
`C * (n+1)^2` for one uniform positive constant `C`, hence is `O(n^2)` as `n` grows.
Time is measured in the unit-cost RAM model defined above. Connected-case move counts require
a nonempty chromosome vertex set. The empty gene set is permitted:
it has empty genomes, zero graph components, and the empty optimal scenario.

Source: C. L. Lu, Y. L. Huang, T. C. Wang and H.-T. Chiu, "Analysis of circular genome
rearrangement by fusions, fissions and block-interchanges", BMC Bioinformatics 7:295 (2006),
Lemmas 1–7 and Theorem 1 (Algorithm Sorting-by-ffbi),
https://doi.org/10.1186/1471-2105-7-295. -/
public theorem_wanted distance_eq_and_quadratic_canonical_algorithm :
  (∀ (n : ℕ) (α : Genome n) (l : List (Equiv.Perm (Fin n))),
    (∀ τ ∈ l, τ.IsSwap) → l.prod = α →
      n ≤ l.length + MetaMathlibExt.cycleQuotientCount α) ∧
  ∃ P : List Instruction, ∃ C : ℕ, 0 < C ∧
    ∀ (n : ℕ) (α I : Genome n),
      distance α I = distance I α ∧
      (distance α I : ℚ) =
        ((n : ℚ) - MetaMathlibExt.cycleQuotientCount (I * α⁻¹) +
          MetaMathlibExt.cycleQuotientCount α + MetaMathlibExt.cycleQuotientCount I) / 2 -
          componentCount α I ∧
      ∃ t : ℕ, ∃ s : MachineState,
        machineRun P t (machineInput α I) = s ∧
        P[s.pc]?.getD .halt = .halt ∧ t ≤ C * (n + 1)^2 ∧
        OptimalCanonical α I (machineOutput s)

end WantedExt.Biology.FusionFissionBlockInterchangeWanted
