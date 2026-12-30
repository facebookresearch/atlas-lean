/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SteinerTreeDefs
public import CSLibExt.Complexity.NPComplete.UndirectedPathGraphDefs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity

/-!
# STEINER TREE IN GRAPHS (unit weights) for undirected path graphs: definitions

These definitions are used by the reduction from SAT in
`CSLibExt.Complexity.NPComplete.SteinerTreeUndirectedPathGraphsHardness` and by the statement of
membership in NP in `WantedExt.Complexity.NPComplete.SteinerTreeUndirectedPathGraphsWanted`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SteinerTreeUndirectedPathGraphs

open SteinerTree (SteinerTreeInstance SteinerTreeFeasible)

/-- Well-formedness of an instance: a well-formed STEINER TREE IN GRAPHS instance in which every
edge has weight `1`, whose graph is an undirected path graph with at least one vertex, and
`0 < K`. -/
def WellFormed (i : SteinerTreeInstance) : Prop :=
  SteinerTree.WellFormed i ∧ (∀ e ∈ i.2.1, e.2.2 = 1) ∧
    DominatingSetUndirectedPathGraphs.IsUndirectedPathGraph (SteinerTree.Graph i i.2.1) ∧
    0 < i.1 ∧ 0 < i.2.2.2

open Classical in
/-- STEINER TREE IN GRAPHS (unit weights) for undirected path graphs as a decision problem
over bitstrings. -/
noncomputable def steinerTreeUndirectedPathGraphsDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := SteinerTreeInstance) x with
  | some i => decide (WellFormed i ∧ SteinerTreeFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.SteinerTreeUndirectedPathGraphs
