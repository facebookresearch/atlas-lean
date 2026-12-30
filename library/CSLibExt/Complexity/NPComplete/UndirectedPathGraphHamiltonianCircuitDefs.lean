/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Complexity.NPComplete.HamiltonianCycleUndirectedDefs
public import CSLibExt.Complexity.NPComplete.UndirectedPathGraphDefs

/-!
# HAMILTONIAN CIRCUIT IN UNDIRECTED PATH GRAPHS: definitions

This restricts `HamiltonianCycleUndirected` to graphs represented by paths in an undirected
host tree. The vertex count, edge list and feasibility test are unchanged. Undecodable strings
and malformed instances are rejected. The original problem credits remain in
`WantedExt.Complexity.NPComplete.UndirectedPathGraphHamiltonianCircuitWanted`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UndirectedPathGraphHamiltonianCircuit

open MetaMathlibExt.Complexity.NPComplete.HamiltonianCycleUndirected
  (HamiltonianCycleUndirectedInstance Graph HamiltonianCycleUndirectedFeasible)

/-- Well-formedness of an instance: a well-formed HAMILTONIAN CIRCUIT instance whose graph is an
undirected path graph. -/
def WellFormed (i : HamiltonianCycleUndirectedInstance) : Prop :=
  HamiltonianCycleUndirected.WellFormed i ∧
    DominatingSetUndirectedPathGraphs.IsUndirectedPathGraph (Graph i)

open Classical in
/-- HAMILTONIAN CIRCUIT IN UNDIRECTED PATH GRAPHS as a decision problem over bitstrings. -/
noncomputable def undirectedPathGraphHamiltonianCircuitDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode (α := HamiltonianCycleUndirectedInstance) x with
  | some i => decide (WellFormed i ∧ HamiltonianCycleUndirectedFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.UndirectedPathGraphHamiltonianCircuit
