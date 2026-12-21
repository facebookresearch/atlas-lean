/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Complexity.NPComplete.TreewidthDefs

/-! # Definitions for TREEWIDTH on locally connected graphs -/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TreewidthLocallyConnected

open MetaMathlibExt.Complexity.NPComplete.Treewidth

/-- Well-formedness of an instance: a well-formed TREEWIDTH instance (simple edge list) whose
graph is locally connected (every open neighbourhood induces a connected graph). -/
def LocallyConnectedWellFormed (i : TreewidthInstance) : Prop :=
  WellFormed i ∧ ∀ v, ((Graph i).induce ((Graph i).neighborSet v)).Connected

open Classical in
/-- TREEWIDTH on locally connected graphs as a decision problem over bitstrings. -/
noncomputable def treewidthLocallyConnectedDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := TreewidthInstance) x with
  | some i => decide (LocallyConnectedWellFormed i ∧ TreewidthFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.TreewidthLocallyConnected
