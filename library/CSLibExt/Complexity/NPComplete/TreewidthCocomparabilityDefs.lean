/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TreewidthDefs
public import MathlibExt.Combinatorics.SimpleGraph.Comparability
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity

/-! # Definitions for TREEWIDTH OF COCOMPARABILITY GRAPHS -/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TreewidthCocomparability

open MetaMathlibExt.Complexity.NPComplete.Treewidth

/-- Well-formedness of an instance: a well-formed TREEWIDTH instance (simple edge list) whose
graph is a cocomparability graph: its complement is a comparability graph. -/
def CocomparabilityWellFormed (i : TreewidthInstance) : Prop :=
  WellFormed i ∧ ComparabilityGraphSandwich.IsComparabilityGraph (Graph i)ᶜ

open Classical in
/-- TREEWIDTH OF COCOMPARABILITY GRAPHS as a decision problem over bitstrings. -/
noncomputable def treewidthCocomparabilityDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := TreewidthInstance) x with
  | some i => decide (CocomparabilityWellFormed i ∧ TreewidthFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.TreewidthCocomparability
