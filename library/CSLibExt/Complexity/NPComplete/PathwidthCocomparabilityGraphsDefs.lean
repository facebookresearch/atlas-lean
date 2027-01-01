/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PathwidthDefs
public import MathlibExt.Combinatorics.SimpleGraph.Comparability
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity

/-!
# PATHWIDTH OF COCOMPARABILITY GRAPHS: definitions

The definitions that the statements of
`WantedExt.Complexity.NPComplete.PathwidthCocomparabilityGraphsWanted` use, moved here unchanged so
that their proofs can import them.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PathwidthCocomparabilityGraphs

open MetaMathlibExt.Complexity.NPComplete.PathwidthChordalGraphs
  (PathwidthChordalGraphsInstance Graph PathwidthChordalGraphsFeasible)

/-- Well-formedness of an instance: the edge list describes a simple graph on `Fin n` (no
duplicate edges in either orientation, no self-loops, endpoints in range), the complement of the
graph is a comparability graph, and `0 < K`. -/
def WellFormed (i : PathwidthChordalGraphsInstance) : Prop :=
  (i.2.1.Nodup ∧ ∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2.1) ∧
    ComparabilityGraphSandwich.IsComparabilityGraph (Graph i)ᶜ ∧ 0 < i.2.2

open Classical in
/-- PATHWIDTH OF COCOMPARABILITY GRAPHS as a decision problem over bitstrings. -/
noncomputable def pathwidthCocomparabilityGraphsDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := PathwidthChordalGraphsInstance) x with
  | some i => decide (WellFormed i ∧ PathwidthChordalGraphsFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.PathwidthCocomparabilityGraphs
