/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DuallyChordalDefs
public import CSLibExt.Complexity.NPComplete.TreewidthDefs

/-!
# TREEWIDTH on dually chordal graphs
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.TreewidthDuallyChordal

open MetaMathlibExt.Complexity.NPComplete.Treewidth
open MetaMathlibExt.Complexity.NPComplete.IndependentSetDuallyChordal (DuallyChordal)

/-- Well-formedness of an instance: a well-formed TREEWIDTH instance (simple edge list) whose
graph is dually chordal (has a maximum neighbourhood ordering). -/
def DuallyChordalWellFormed (i : TreewidthInstance) : Prop :=
  WellFormed i ∧ DuallyChordal (Graph i)

open Classical in
/-- TREEWIDTH OF DUALLY CHORDAL GRAPHS as a decision problem over bitstrings. -/
noncomputable def treewidthDuallyChordalDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := TreewidthInstance) x with
  | some i => decide (DuallyChordalWellFormed i ∧ TreewidthFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.TreewidthDuallyChordal
