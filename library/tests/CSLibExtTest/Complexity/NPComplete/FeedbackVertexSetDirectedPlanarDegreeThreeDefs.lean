/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.FeedbackVertexSetDirectedPlanarDegreeThreeDefs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetDirectedPlanarDegreeThree

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open FeedbackVertexSetDirectedDegreeTwo (FeedbackVertexSetDirectedInstance SimpleArcs
  DegreeAtMost FeedbackVertexSetDirectedFeasible)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : FeedbackVertexSetDirectedInstance) :
    feedbackVertexSetDirectedPlanarDegreeThreeDec (bitEncode i) = true ↔ WellFormed i ∧ FeedbackVertexSetDirectedFeasible i := by
  simp [feedbackVertexSetDirectedPlanarDegreeThreeDec, bitDecode_bitEncode]

/-- Taking every vertex into the set meets every directed cycle. -/
private theorem feasible_one (as : List (ℕ × ℕ)) : FeedbackVertexSetDirectedFeasible ((1, as, 1) : FeedbackVertexSetDirectedInstance) :=
  ⟨Finset.univ, by simp, fun _ _ _ => ⟨0, Finset.mem_univ _⟩⟩

/-- One vertex without arcs is accepted with the bound `1`. -/
example :
    feedbackVertexSetDirectedPlanarDegreeThreeDec
        (bitEncode ((1, [], 1) : FeedbackVertexSetDirectedInstance)) = true :=
  (dec_bitEncode _).2 ⟨⟨by unfold SimpleArcs; decide, Or.inr ⟨fun v => ((v : ℝ), 0),
    fun a b _ => Subsingleton.elim a b,
    fun v w h => by simp [UnderlyingGraph, Cslib.Complexity.Karp.edgeGraph] at h,
    fun v w x y h => by simp [UnderlyingGraph, Cslib.Complexity.Karp.edgeGraph] at h⟩, fun v hv => by simp, by decide,
    by decide⟩, feasible_one _⟩

/-- A bound above the number of vertices is malformed, although every vertex is then in the
set. -/
example :
    FeedbackVertexSetDirectedFeasible ((1, [], 2) : FeedbackVertexSetDirectedInstance) ∧
      feedbackVertexSetDirectedPlanarDegreeThreeDec
        (bitEncode ((1, [], 2) : FeedbackVertexSetDirectedInstance)) = false := by
  have hw : ¬ WellFormed ((1, [], 2) : FeedbackVertexSetDirectedInstance) :=
    fun h => absurd h.2.2.2.2 (by decide)
  exact ⟨⟨Finset.univ, by simp, fun _ _ _ => ⟨0, Finset.mem_univ _⟩⟩,
    by simp [feedbackVertexSetDirectedPlanarDegreeThreeDec, bitDecode_bitEncode, hw]⟩

/-- A vertex with four outgoing arcs exceeds the degree bound `3`. -/
example :
    ¬ DegreeAtMost ((5, [(0, 1), (0, 2), (0, 3), (0, 4)], 1) : FeedbackVertexSetDirectedInstance) 3 :=
  fun h => absurd (h 0 (by decide)).2 (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : feedbackVertexSetDirectedPlanarDegreeThreeDec [true] = false := by
  have h : bitDecode (α := FeedbackVertexSetDirectedInstance) [true] = none := rfl
  simp [feedbackVertexSetDirectedPlanarDegreeThreeDec, h]

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetDirectedPlanarDegreeThree
