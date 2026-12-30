/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.GraphThicknessDefs
public import CSLibExt.Complexity.NPComplete.HamiltonianCycleUndirectedDefs

/-!
# HAMILTONIAN CIRCUIT on graphs of bounded thickness: definitions

These are the definitions that the statements of
`WantedExt.Complexity.NPComplete.HamiltonianCircuitThicknessWanted` use, moved here from that
module so that their proofs can import them from `CSLibExt`. The thickness bound `k` is a
parameter of the decision problem, not part of the encoding.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitThickness

open MetaMathlibExt.Complexity.NPComplete.HamiltonianCycleUndirected

/-- The GRAPH THICKNESS instance with the same vertex count and edge list and the bound `k`. -/
def withThickness (k : ℕ) (i : HamiltonianCycleUndirectedInstance) :
    GraphThickness.GraphThicknessInstance :=
  (i.1, i.2, k)

/-- Well-formedness of an instance for the fixed thickness bound `k`: a well-formed HAMILTONIAN
CIRCUIT instance (a simple edge list on `Fin n`, `n > 0`) whose graph has thickness at most
`k`. -/
def WellFormed (k : ℕ) (i : HamiltonianCycleUndirectedInstance) : Prop :=
  HamiltonianCycleUndirected.WellFormed i ∧
    GraphThickness.GraphThicknessFeasible (withThickness k i)

open Classical in
/-- HAMILTONIAN CIRCUIT on graphs of thickness at most `k`, for the fixed `k`, as a decision
problem over bitstrings. -/
noncomputable def hamiltonianCircuitThicknessDec (k : ℕ) :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := HamiltonianCycleUndirectedInstance) x with
  | some i => decide (WellFormed k i ∧ HamiltonianCycleUndirectedFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitThickness
