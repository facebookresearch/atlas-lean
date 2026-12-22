/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TreewidthDefs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-! # Definitions for TREEWIDTH on cubic graphs -/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TreewidthCubic

open MetaMathlibExt.Complexity.NPComplete.Treewidth

open Classical in
/-- Well-formedness of an instance: a well-formed TREEWIDTH instance (simple edge list) whose
graph is cubic: every vertex has degree exactly 3. -/
def CubicWellFormed (i : TreewidthInstance) : Prop :=
  WellFormed i ∧ (Graph i).IsRegularOfDegree 3

open Classical in
/-- TREEWIDTH OF CUBIC GRAPHS as a decision problem over bitstrings. -/
noncomputable def treewidthCubicDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := TreewidthInstance) x with
  | some i => decide (CubicWellFormed i ∧ TreewidthFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.TreewidthCubic
