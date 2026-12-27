/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.FeedbackVertexSetSatDecPolyManyOneRedFeedbackVertexSet
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Tests for the SAT reduction to FEEDBACK VERTEX SET -/

namespace CSLibExtTest.Complexity.NPComplete.FeedbackVertexSetSatDecPolyManyOneRedFeedbackVertexSet

open MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSet

example : WellFormed (3, [(0, 1), (0, 2), (1, 2)], 1) := by
  simp [WellFormed]

open MetaMathlibExt.BitstringEncoding Cslib.CookLevin

example : feedbackVertexSetDec [] = false := rfl

example : feedbackVertexSetDec (bitEncode ((3, [(0, 1), (0, 1)], 1) :
    FeedbackVertexSetInstance)) = false := by
  simp [feedbackVertexSetDec, WellFormed]

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    feedbackVertexSetDec (f (encodeCNF [[(0, true), (1, false)],
      [(0, false), (1, true)]])) = true ∧
    feedbackVertexSetDec (f (encodeCNF [[(2, true)], [(2, false)]])) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_feedbackVertexSet
  refine ⟨f, hf, ?_, ?_⟩
  · rw [← h]
    apply (Cslib.Complexity.DenseSAT.ToBinary.satDec_encodeCNF _).mpr
    refine ⟨fun _ => true, ?_⟩
    simp
  · rw [← h, Bool.eq_false_iff, ne_eq, Cslib.Complexity.DenseSAT.ToBinary.satDec_encodeCNF]
    rintro ⟨v, hv⟩
    have ht := hv [(2, true)] (by simp)
    have hf := hv [(2, false)] (by simp)
    simp only [List.mem_singleton, Prod.mk.injEq] at ht hf
    obtain ⟨_, _, ⟨rfl, rfl⟩, ht⟩ := ht
    obtain ⟨_, _, ⟨rfl, rfl⟩, hf⟩ := hf
    exact Bool.noConfusion (ht.symm.trans hf)

end CSLibExtTest.Complexity.NPComplete.FeedbackVertexSetSatDecPolyManyOneRedFeedbackVertexSet
