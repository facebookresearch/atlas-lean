/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.IndependentSetDefs
public import CSLibExt.Complexity.NPComplete.TwoDirRecognitionDefs

/-! # INDEPENDENT SET on 2-DIR graphs -/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.IndependentSetTwoDir

open TriangleFreeIndependentSet (TriangleFreeIndependentSetInstance Graph
  TriangleFreeIndependentSetFeasible)

/-- Well-formedness of an instance: the edge list describes a simple graph on `Fin n`
(`TwoDirRecognition.WellFormed`), the graph is a 2-DIR graph, and `0 < K ≤ n`. -/
def WellFormed (i : TriangleFreeIndependentSetInstance) : Prop :=
  TwoDirRecognition.WellFormed (i.1, i.2.1) ∧ TwoDirRecognition.IsTwoDir (Graph i) ∧
    0 < i.2.2 ∧ i.2.2 ≤ i.1

open Classical in
/-- INDEPENDENT SET on 2-DIR graphs as a decision problem over bitstrings. -/
noncomputable def independentSetTwoDirDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := TriangleFreeIndependentSetInstance) x with
  | some i => decide (WellFormed i ∧ TriangleFreeIndependentSetFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.IndependentSetTwoDir
