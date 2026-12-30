/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DominatingSetDefs
public import CSLibExt.Complexity.NPComplete.UndirectedPathGraphDefs

/-!
# DOMINATING SET for undirected path graphs

This module defines well-formed instances and the decision problem. The graph class
`IsUndirectedPathGraph` is defined in `CSLibExt.Complexity.NPComplete.UndirectedPathGraphDefs`.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetUndirectedPathGraphs

/-- Well-formedness of an instance: the parent's (a simple edge list on `Fin n`), the graph is
an undirected path graph, and `0 < K ≤ n`. -/
@[expose]
def WellFormed (i : DominatingSet.DominatingSetInstance) : Prop :=
  DominatingSet.WellFormed i ∧ IsUndirectedPathGraph (DominatingSet.Graph i) ∧
    0 < i.2.2 ∧ i.2.2 ≤ i.1

open Classical in
/-- DOMINATING SET for undirected path graphs as a decision problem over bitstrings. -/
@[expose]
noncomputable def dominatingSetUndirectedPathGraphsDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := DominatingSet.DominatingSetInstance) x with
  | some i => decide (WellFormed i ∧ DominatingSet.DominatingSetFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.DominatingSetUndirectedPathGraphs
