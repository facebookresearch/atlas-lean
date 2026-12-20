/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DominatingSetDefs
public import MathlibExt.Combinatorics.SimpleGraph.Comparability

/-!
# DOMINATING SET on comparability graphs

The language requires a simple edge list whose graph is a comparability graph and a bound
`0 < K ≤ n`, and rejects a malformed encoding.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetComparability

open MetaMathlibExt.Complexity.NPComplete.DominatingSet

/-- Well-formedness of an instance: a well-formed DOMINATING SET instance (a simple edge list on
`Fin n`) whose graph is a comparability graph, with `0 < K ≤ |V| = n`. -/
def WellFormed (i : DominatingSetInstance) : Prop :=
  DominatingSet.WellFormed i ∧ ComparabilityGraphSandwich.IsComparabilityGraph (Graph i) ∧
    0 < i.2.2 ∧ i.2.2 ≤ i.1

open Classical in
/-- DOMINATING SET on comparability graphs as a decision problem over bitstrings. -/
noncomputable def dominatingSetComparabilityDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := DominatingSetInstance) x with
  | some i => decide (WellFormed i ∧ DominatingSetFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.DominatingSetComparability
