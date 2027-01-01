/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.GridGraphHamiltonianCircuitDefs
public import CSLibExt.Complexity.NPComplete.HamiltonianPathUndirectedDefs

/-!
# Hamiltonian paths in grid graphs

The endpoints of the path are free. The graph must have at least one vertex.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.GridGraphHamiltonianPath

open GridGraphHamiltonianCircuit (GridGraphHamiltonianCircuitInstance toHamiltonianInstance)
open HamiltonianPathUndirected (HamiltonianPathUndirectedFeasible)

/-- Well-formedness of an instance: the listed points are pairwise distinct, and the grid graph
is a well-formed HAMILTONIAN PATH instance (at least one point). -/
def WellFormed (i : GridGraphHamiltonianCircuitInstance) : Prop :=
  GridGraphHamiltonianCircuit.WellFormed i ∧
    HamiltonianPathUndirected.WellFormed (toHamiltonianInstance i)

open Classical in
/-- HAMILTONIAN PATH IN GRID GRAPHS as a decision problem over bitstrings. -/
noncomputable def gridGraphHamiltonianPathDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := GridGraphHamiltonianCircuitInstance) x with
  | some i => decide (WellFormed i ∧ HamiltonianPathUndirectedFeasible (toHamiltonianInstance i))
  | none => false

end MetaMathlibExt.Complexity.NPComplete.GridGraphHamiltonianPath
