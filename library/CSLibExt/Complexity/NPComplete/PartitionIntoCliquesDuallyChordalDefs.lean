/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DuallyChordalDefs
public import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesDefs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity

/-!
# PARTITION INTO CLIQUES on dually chordal graphs: definitions

The definitions of `WantedExt.Complexity.NPComplete.PartitionIntoCliquesDuallyChordalWanted`,
moved here unchanged.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesDuallyChordal

open PartitionIntoCliques (PartitionIntoCliquesInstance Graph PartitionIntoCliquesFeasible)
open IndependentSetDuallyChordal (DuallyChordal)

/-- Well-formedness of an instance: a well-formed PARTITION INTO CLIQUES instance (a simple edge
list on the vertices `0, ..., n - 1` and `0 < K ≤ n`) whose graph is dually chordal. -/
def WellFormed (i : PartitionIntoCliquesInstance) : Prop :=
  PartitionIntoCliques.WellFormed i ∧ DuallyChordal (Graph i)

open Classical in
/-- PARTITION INTO CLIQUES on dually chordal graphs as a decision problem over bitstrings. -/
noncomputable def partitionIntoCliquesDuallyChordalDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := PartitionIntoCliquesInstance) x with
  | some i => decide (WellFormed i ∧ PartitionIntoCliquesFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesDuallyChordal
