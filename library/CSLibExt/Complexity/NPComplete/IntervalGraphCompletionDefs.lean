/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Computability.Complexity.Karp.Color
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Set.Basic
public import MathlibExt.Combinatorics.SimpleGraph.LineGraph

/-!
# Interval graph completion and its restriction to line graphs

The two problems use the same edge list, positive budget and interval supergraph condition.
Only the restricted problem requires a line graph as input.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.IntervalGraphCompletion

/-- An instance: vertex count `n` (vertices `Fin n`), edge list, bound `K`. -/
abbrev IntervalGraphCompletionInstance := ℕ × List (ℕ × ℕ) × ℕ

/-- The graph of the instance as a `SimpleGraph (Fin n)`. -/
def Graph (i : IntervalGraphCompletionInstance) : SimpleGraph (Fin i.1) :=
  Cslib.Complexity.Karp.edgeGraph i.1 i.2.1

/-- Well-formedness of an instance: the edge list describes a simple graph on `Fin n` (no
duplicate edges in either orientation, no self-loops, endpoints in range), and `0 < K`. -/
def WellFormed (i : IntervalGraphCompletionInstance) : Prop :=
  (i.2.1.Nodup ∧ ∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2.1) ∧
    0 < i.2.2

/-- `H` is an interval graph: there are closed real intervals `[l v, r v]`, one per vertex, such
that two distinct vertices are adjacent in `H` exactly when their intervals intersect. -/
def IsIntervalGraph {n : ℕ} (H : SimpleGraph (Fin n)) : Prop :=
  ∃ l r : Fin n → ℝ, (∀ v, l v ≤ r v) ∧
    ∀ u v, u ≠ v → (H.Adj u v ↔ (Set.Icc (l u) (r u) ∩ Set.Icc (l v) (r v)).Nonempty)

/-- Some interval graph `H` on the same vertices contains the graph and has at most `K` edges
that are not edges of the graph. -/
def IntervalGraphCompletionFeasible (i : IntervalGraphCompletionInstance) : Prop :=
  ∃ H : SimpleGraph (Fin i.1), Graph i ≤ H ∧
    (H.edgeSet \ (Graph i).edgeSet).ncard ≤ i.2.2 ∧ IsIntervalGraph H

open Classical in
/-- INTERVAL GRAPH COMPLETION as a decision problem over bitstrings. -/
noncomputable def intervalGraphCompletionDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := IntervalGraphCompletionInstance) x with
  | some i => decide (WellFormed i ∧ IntervalGraphCompletionFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.IntervalGraphCompletion

namespace MetaMathlibExt.Complexity.NPComplete.IntervalGraphCompletionLineGraphs

open MetaMathlibExt.Complexity.NPComplete.IntervalGraphCompletion

/-- Well-formedness of an instance: a well-formed INTERVAL GRAPH COMPLETION instance whose
graph is an edge graph. -/
def WellFormed (i : IntervalGraphCompletionInstance) : Prop :=
  IntervalGraphCompletion.WellFormed i ∧ MetaMathlibExt.SimpleGraph.IsLineGraph (Graph i)

open Classical in
/-- INTERVAL GRAPH COMPLETION for edge graphs as a decision problem over bitstrings. -/
noncomputable def intervalGraphCompletionLineGraphsDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := IntervalGraphCompletionInstance) x with
  | some i => decide (WellFormed i ∧ IntervalGraphCompletionFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.IntervalGraphCompletionLineGraphs
