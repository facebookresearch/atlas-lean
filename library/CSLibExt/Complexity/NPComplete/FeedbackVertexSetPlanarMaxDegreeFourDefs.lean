/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FeedbackVertexSetDefs
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import MathlibExt.Combinatorics.SimpleGraph.Planarity
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity

/-!
# FEEDBACK VERTEX SET on planar graphs of maximum degree 4: definitions

The definitions used by the statements on FEEDBACK VERTEX SET restricted to planar graphs of maximum
degree 4.

INSTANCE: a planar graph `G = (V, E)` in which every vertex has degree at most `4`, and a bound `K`.
QUESTION: is there a set `S ⊆ V` of at most `K` vertices such that `G - S` is a forest?

The instance, its graph and the question are those of
`CSLibExt.Complexity.NPComplete.FeedbackVertexSetDefs`. Well-formedness adds planarity, as
`SimpleGraph.IsPlanar` (a crossing-free straight-line drawing), and the degree bound; it puts no
condition on `K`. Undecodable bitstrings, and bitstrings decoding to malformed instances, are
no-instances.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetPlanarMaxDegreeFour

open MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSet
  (FeedbackVertexSetInstance Graph FeedbackVertexSetFeasible)

open Classical in
/-- Well-formedness of an instance: a well-formed FEEDBACK VERTEX SET instance whose graph is
planar with every degree at most `4`. -/
def WellFormed (i : FeedbackVertexSetInstance) : Prop :=
  FeedbackVertexSet.WellFormed i ∧ (Graph i).IsPlanar ∧ ∀ v, (Graph i).degree v ≤ 4

open Classical in
/-- FEEDBACK VERTEX SET on planar graphs of maximum degree 4 as a decision problem over
bitstrings. -/
noncomputable def feedbackVertexSetPlanarMaxDegreeFourDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode (α := FeedbackVertexSetInstance) x with
  | some i => decide (WellFormed i ∧ FeedbackVertexSetFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetPlanarMaxDegreeFour
