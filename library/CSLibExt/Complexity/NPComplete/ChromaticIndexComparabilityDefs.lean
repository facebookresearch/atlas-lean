/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EdgeColoring
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Karp.Color
public import MathlibExt.Combinatorics.SimpleGraph.Comparability
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity

/-!
# CHROMATIC INDEX for comparability graphs

The instance type, well-formedness and question are those of EDGE COLORING
(`CSLibExt.Complexity.NPComplete.EdgeColoring`), restricted to edge lists whose graph is a
comparability graph and to a positive bound `K`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ChromaticIndexComparability

open EdgeColoring (EdgeColoringInstance EdgeColoringFeasible)

/-- Well-formedness of an instance: a well-formed CHROMATIC INDEX instance (a simple edge list on
`Fin n`) whose graph is a comparability graph, and `0 < K`. -/
def WellFormed (i : EdgeColoringInstance) : Prop :=
  EdgeColoring.WellFormed i ∧
    ComparabilityGraphSandwich.IsComparabilityGraph (Cslib.Complexity.Karp.edgeGraph i.1 i.2.1) ∧
    0 < i.2.2

open Classical in
/-- CHROMATIC INDEX for comparability graphs as a decision problem
over bitstrings. -/
noncomputable def chromaticIndexComparabilityDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := EdgeColoringInstance) x with
  | some i => decide (WellFormed i ∧ EdgeColoringFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.ChromaticIndexComparability
