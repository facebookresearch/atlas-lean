/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FeedbackVertexSetDefs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# Definitions for FEEDBACK VERTEX SET on star convex bipartite graphs

The class predicate, the well-formedness of an instance and the decision language. Star
convexity and a positive bound are required for acceptance, not promised of the input.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetStarConvex

open MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSet
  (FeedbackVertexSetInstance Graph FeedbackVertexSetFeasible)

/-- `G` is a star convex bipartite graph: its vertices split into `X` and its complement with
every edge between the two sides, and for some centre `c ∈ X` the star `starGraph c` on `X` makes
the neighbourhood of every vertex outside `X` induce a preconnected subgraph (a subtree) of it. -/
def IsStarConvex {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ X : Set V, (∀ u v, G.Adj u v → (u ∈ X ↔ v ∉ X)) ∧
    ∃ c : X, ∀ y, y ∉ X → ((SimpleGraph.starGraph c).induce {x : X | G.Adj y x}).Preconnected

/-- Well-formedness of an instance: a well-formed FEEDBACK VERTEX SET instance whose graph is
star convex bipartite, with a positive bound `K`. -/
def WellFormed (i : FeedbackVertexSetInstance) : Prop :=
  FeedbackVertexSet.WellFormed i ∧ IsStarConvex (Graph i) ∧ 0 < i.2.2

open Classical in
/-- FEEDBACK VERTEX SET on star convex bipartite graphs as a decision problem over bitstrings. -/
noncomputable def feedbackVertexSetStarConvexDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode (α := FeedbackVertexSetInstance) x with
  | some i => decide (WellFormed i ∧ FeedbackVertexSetFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetStarConvex
