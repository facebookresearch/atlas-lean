/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FeedbackVertexSetBipartiteDefs
public import MathlibExt.Combinatorics.SimpleGraph.Planarity

/-!
# FEEDBACK VERTEX SET on planar bipartite graphs

Both bipartiteness and planarity are required for acceptance.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanar

open MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSet

/-- Well-formedness of an instance: a well-formed FEEDBACK VERTEX SET on bipartite graphs
instance (a simple edge list whose graph is bipartite) whose graph is also planar. -/
def WellFormed (i : FeedbackVertexSetInstance) : Prop :=
  FeedbackVertexSetBipartite.WellFormed i ∧ (Graph i).IsPlanar

open Classical in
/-- FEEDBACK VERTEX SET on planar bipartite graphs as a decision problem over bitstrings. -/
noncomputable def feedbackVertexSetBipartitePlanarDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := FeedbackVertexSetInstance) x with
  | some i => decide (WellFormed i ∧ FeedbackVertexSetFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanar
