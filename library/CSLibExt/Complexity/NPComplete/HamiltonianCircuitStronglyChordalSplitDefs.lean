/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Complexity.NPComplete.HamiltonianCircuitSplitGraphsDefs
public import CSLibExt.Complexity.NPComplete.StronglyChordalSplitHamiltonianPathDefs

/-! # HAMILTONIAN CIRCUIT on strongly chordal split graphs: definitions -/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitStronglyChordalSplit

open MetaMathlibExt.Complexity.NPComplete.HamiltonianCycleUndirected

/-- Well-formedness of an instance: a well-formed HAMILTONIAN CIRCUIT instance on split graphs
(`HamiltonianCircuitSplitGraphs.WellFormed`) whose graph is strongly chordal. -/
def WellFormed (i : HamiltonianCycleUndirectedInstance) : Prop :=
  HamiltonianCircuitSplitGraphs.WellFormed i ∧
    StronglyChordalSplitHamiltonianPath.IsStronglyChordal (Graph i)

open Classical in
/-- HAMILTONIAN CIRCUIT on strongly chordal split graphs as a decision problem over
bitstrings. -/
noncomputable def hamiltonianCircuitStronglyChordalSplitDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := HamiltonianCycleUndirectedInstance) x with
  | some i => decide (WellFormed i ∧ HamiltonianCycleUndirectedFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitStronglyChordalSplit
