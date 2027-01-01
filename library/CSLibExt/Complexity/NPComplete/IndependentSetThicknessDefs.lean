/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.GraphThicknessDefs
public import CSLibExt.Complexity.NPComplete.IndependentSetDefs

/-!
# INDEPENDENT SET on graphs of bounded thickness

The encoded bound `K` is the minimum size of the independent set. The thickness bound `k`
is a parameter of the decision problem, not part of the encoding.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.IndependentSetThickness

open TriangleFreeIndependentSet (TriangleFreeIndependentSetInstance
  TriangleFreeIndependentSetFeasible)

/-- The GRAPH THICKNESS instance with the same vertex count and edge list and the bound `k`. -/
def withThickness (k : ℕ) (i : TriangleFreeIndependentSetInstance) :
    GraphThickness.GraphThicknessInstance :=
  (i.1, i.2.1, k)

/-- Well-formedness of an instance for the fixed thickness bound `k`: the edge list describes a
simple graph on `Fin n` (no duplicate edges in either orientation, no self-loops, endpoints in
range), the graph has thickness at most `k`, and `0 < K ≤ |V| = n`. -/
def WellFormed (k : ℕ) (i : TriangleFreeIndependentSetInstance) : Prop :=
  (i.2.1.Nodup ∧ ∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2.1) ∧
    GraphThickness.GraphThicknessFeasible (withThickness k i) ∧ 0 < i.2.2 ∧ i.2.2 ≤ i.1

open Classical in
/-- INDEPENDENT SET on graphs of thickness at most `k`, for the fixed `k`, as a decision problem
over bitstrings. -/
noncomputable def independentSetThicknessDec (k : ℕ) :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := TriangleFreeIndependentSetInstance) x with
  | some i => decide (WellFormed k i ∧ TriangleFreeIndependentSetFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.IndependentSetThickness
