/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.IntervalGraphCompletionDefs

/-!
# Interval graph sandwich

The two edge lists bound the intersection graph of a family of closed real intervals
from below and above. They use the same binary vertex count.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.IntervalGraphSandwich

open MetaMathlibExt.Complexity.NPComplete.IntervalGraphCompletion (IsIntervalGraph)

/-- An instance: vertex count `n` (vertices `Fin n`), the edge list `E₁` of the required edges,
and the edge list `E₂` of the allowed edges. -/
abbrev IntervalGraphSandwichInstance := ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)

/-- The graph `G₁ = (V, E₁)` of required edges as a `SimpleGraph (Fin n)`. -/
def Lower (i : IntervalGraphSandwichInstance) : SimpleGraph (Fin i.1) :=
  Cslib.Complexity.Karp.edgeGraph i.1 i.2.1

/-- The graph `G₂ = (V, E₂)` of allowed edges as a `SimpleGraph (Fin n)`. -/
def Upper (i : IntervalGraphSandwichInstance) : SimpleGraph (Fin i.1) :=
  Cslib.Complexity.Karp.edgeGraph i.1 i.2.2

/-- Well-formedness of an instance: both edge lists describe simple graphs on `Fin n` (no
duplicate edges in either orientation, no self-loops, endpoints in range), and every edge of
`E₁` is an edge of `E₂`, in either orientation. -/
def WellFormed (i : IntervalGraphSandwichInstance) : Prop :=
  (i.2.1.Nodup ∧ ∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2.1) ∧
    (i.2.2.Nodup ∧ ∀ e ∈ i.2.2, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2.2) ∧
    ∀ e ∈ i.2.1, e ∈ i.2.2 ∨ (e.2, e.1) ∈ i.2.2

/-- Some interval graph `H` on the same vertices contains every required edge and only allowed
edges. -/
def IntervalGraphSandwichFeasible (i : IntervalGraphSandwichInstance) : Prop :=
  ∃ H : SimpleGraph (Fin i.1), Lower i ≤ H ∧ H ≤ Upper i ∧ IsIntervalGraph H

open Classical in
/-- INTERVAL GRAPH SANDWICH as a decision problem over bitstrings. -/
noncomputable def intervalGraphSandwichDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := IntervalGraphSandwichInstance) x with
  | some i => decide (WellFormed i ∧ IntervalGraphSandwichFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.IntervalGraphSandwich
