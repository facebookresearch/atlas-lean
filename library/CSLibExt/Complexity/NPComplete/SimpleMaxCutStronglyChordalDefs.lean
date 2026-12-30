/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Karp.Color
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Complexity.NPComplete.StronglyChordalSplitHamiltonianPathDefs
public import CSLibExt.Complexity.NPComplete.MaxCutDefs

/-!
# SIMPLE MAX CUT for strongly chordal graphs: definitions

The definitions that the statements of
`WantedExt.Complexity.NPComplete.SimpleMaxCutStronglyChordalWanted` use, moved here unchanged so
that their proofs can import them. This restricts MAXIMUM CUT (`MaxCutDefs`) to instances whose
graph is strongly chordal (`StronglyChordalSplitHamiltonianPath.IsStronglyChordal`), with a
positive bound. The instance, the edge-list conditions and the question are unchanged.
Undecodable strings and malformed instances are rejected. The original problem credits remain in
`WantedExt.Complexity.NPComplete.SimpleMaxCutStronglyChordalWanted`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutStronglyChordal

open MaxCut (MaxCutInstance MaxCutFeasible)

/-- Well-formedness of an instance: a well-formed MAXIMUM CUT instance (a simple edge list on
`Fin n`) whose graph is strongly chordal, and `0 < K`. -/
def WellFormed (i : MaxCutInstance) : Prop :=
  MaxCut.WellFormed i ∧
    StronglyChordalSplitHamiltonianPath.IsStronglyChordal
      (Cslib.Complexity.Karp.edgeGraph i.1 i.2.1) ∧
    0 < i.2.2

open Classical in
/-- SIMPLE MAX CUT for strongly chordal graphs as a decision problem over bitstrings. -/
noncomputable def simpleMaxCutStronglyChordalDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := MaxCutInstance) x with
  | some i => decide (WellFormed i ∧ MaxCutFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutStronglyChordal
