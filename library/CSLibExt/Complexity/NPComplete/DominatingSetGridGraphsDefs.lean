/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DominatingSetDefs
public import CSLibExt.Complexity.NPComplete.GridGraphHamiltonianCircuitDefs
public import MathlibExt.Computability.BinaryNatEncoding

/-!
# DOMINATING SET for grid graphs: definitions
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetGridGraphs

open MetaMathlibExt.Complexity.NPComplete.GridGraphHamiltonianCircuit
  (GridGraphHamiltonianCircuitInstance gridEdges)

/-- An instance: the list `V` of points (each a pair of integer coordinates, each coordinate an
integer `a - b` given as the pair `(a, b)`) and the bound `K`. Vertices are positions in the
list; distinct points are checked by `WellFormed`. -/
abbrev DominatingSetGridGraphsInstance := GridGraphHamiltonianCircuitInstance × ℕ

/-- The grid graph and the bound as a DOMINATING SET instance: one vertex per position of `V`
(repeated points counted separately), the grid edges, and `K`. -/
def toDominatingSetInstance (i : DominatingSetGridGraphsInstance) :
    DominatingSet.DominatingSetInstance :=
  (i.1.length, gridEdges i.1, i.2)

/-- Well-formedness of an instance: the listed points are pairwise distinct (`V` is a set), and
`0 < K ≤ |V|`. -/
def WellFormed (i : DominatingSetGridGraphsInstance) : Prop :=
  GridGraphHamiltonianCircuit.WellFormed i.1 ∧ 0 < i.2 ∧ i.2 ≤ i.1.length

open Classical in
/-- DOMINATING SET for grid graphs as a decision problem over bitstrings. -/
noncomputable def dominatingSetGridGraphsDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := DominatingSetGridGraphsInstance) x with
  | some i =>
    decide (WellFormed i ∧ DominatingSet.DominatingSetFeasible (toDominatingSetInstance i))
  | none => false

end MetaMathlibExt.Complexity.NPComplete.DominatingSetGridGraphs
