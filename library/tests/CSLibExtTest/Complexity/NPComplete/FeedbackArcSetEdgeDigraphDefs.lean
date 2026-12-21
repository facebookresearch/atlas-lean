/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.FeedbackArcSetEdgeDigraphDefs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackArcSetEdgeDigraph

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.FeedbackArcSet
  (FeedbackArcSetInstance FeedbackArcSetFeasible)
open MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetEdgeDigraph (IsEdgeDigraph)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : FeedbackArcSetInstance) :
    feedbackArcSetEdgeDigraphDec (bitEncode i) = true ↔ WellFormed i ∧ FeedbackArcSetFeasible i := by
  simp [feedbackArcSetEdgeDigraphDec, bitDecode_bitEncode]

/-- The 2-cycle `0 ⇄ 1` is the line digraph of the 2-cycle `x ⇄ y`, and the ordering `0, 1`
leaves one backward arc. -/
example :
    feedbackArcSetEdgeDigraphDec
        (bitEncode ((2, [(0, 1), (1, 0)], 1) : FeedbackArcSetInstance)) = true := by
  refine (dec_bitEncode _).2 ⟨⟨by unfold FeedbackArcSet.WellFormed; decide,
    ⟨2, ![0, 1], ![1, 0], fun a b h => ?_, fun a b => ?_⟩, by decide, by decide⟩, [0, 1],
    List.Perm.refl _, by decide⟩
  · have := congrArg Prod.fst h
    fin_cases a <;> fin_cases b <;> simp_all
  · fin_cases a <;> fin_cases b <;> decide

/-- A bound above the number of arcs is malformed. -/
example :
    feedbackArcSetEdgeDigraphDec (bitEncode ((2, [(0, 1)], 2) : FeedbackArcSetInstance)) =
      false := by
  have hw : ¬ WellFormed ((2, [(0, 1)], 2) : FeedbackArcSetInstance) :=
    fun h => absurd h.2.2.2 (by decide)
  simp [feedbackArcSetEdgeDigraphDec, bitDecode_bitEncode, hw]

/-- A lone continuation bit is a truncated instance encoding. -/
example : feedbackArcSetEdgeDigraphDec [true] = false := by
  have h : bitDecode (α := FeedbackArcSetInstance) [true] = none := rfl
  simp [feedbackArcSetEdgeDigraphDec, h]

end MetaMathlibExt.Complexity.NPComplete.FeedbackArcSetEdgeDigraph
