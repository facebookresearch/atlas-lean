/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FeedbackVertexSetDefs
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import MathlibExt.Combinatorics.SimpleGraph.Planarity
public import MathlibExt.Computability.BinaryNatEncoding

/-!
# Feedback vertex set in bipartite planar graphs of maximum degree four

The graph model and feasibility predicate come directly from `FeedbackVertexSetDefs`. The
planar degree restriction is written out to keep this definition independent of any proposed
hardness result for the parent problem.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour

open FeedbackVertexSet (FeedbackVertexSetInstance Graph FeedbackVertexSetFeasible)

open Classical in
/-- Well-formedness of an instance: a well-formed instance of FEEDBACK VERTEX SET on planar
graphs of maximum degree 4 whose graph is bipartite, with `0 < K ≤ n`. -/
def WellFormed (i : FeedbackVertexSetInstance) : Prop :=
  (FeedbackVertexSet.WellFormed i ∧ (Graph i).IsPlanar ∧ ∀ v, (Graph i).degree v ≤ 4) ∧
    (Graph i).IsBipartite ∧ 0 < i.2.2 ∧ i.2.2 ≤ i.1

open Classical in
/-- FEEDBACK VERTEX SET on bipartite planar graphs of maximum degree 4 as a decision problem over
bitstrings. -/
noncomputable def feedbackVertexSetBipartitePlanarMaxDegreeFourDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode (α := FeedbackVertexSetInstance) x with
  | some i => decide (WellFormed i ∧ FeedbackVertexSetFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour
