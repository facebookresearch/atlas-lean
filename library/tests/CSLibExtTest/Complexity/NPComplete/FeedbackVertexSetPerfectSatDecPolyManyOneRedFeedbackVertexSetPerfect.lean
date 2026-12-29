/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import
 CSLibExt.Complexity.NPComplete.FeedbackVertexSetPerfectSatDecPolyManyOneRedFeedbackVertexSetPerfect
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Testing the reduction from SAT to feedback vertex set on perfect graphs

The same polynomial-time map must distinguish a satisfiable formula from contradictory
unit clauses and reject an unterminated length prefix.
-/

namespace CSLibExtTest.Complexity.NPComplete
namespace FeedbackVertexSetPerfectSatDecPolyManyOneRedFeedbackVertexSetPerfect

open MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetPerfect
open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    feedbackVertexSetPerfectDec (f (encodeCNF [[(2, true), (3, false)], [(2, false)]])) =
      true ∧
    feedbackVertexSetPerfectDec (f (encodeCNF [[(2, true)], [(2, false)]])) = false ∧
    feedbackVertexSetPerfectDec (f [true, true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_feedbackVertexSetPerfect
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    refine ⟨fun _ => false, ?_⟩
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨3, false, by simp, rfl⟩
    · rw [List.mem_singleton.mp hc]
      exact ⟨2, false, by simp, rfl⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    have forced (b : Bool) : v 2 = b := by
      obtain ⟨x, a, ha, hx⟩ := hv [(2, b)] (by cases b <;> simp)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp ha)
      exact hx
    exact Bool.false_ne_true ((forced false).symm.trans (forced true))
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none (by decide)

end FeedbackVertexSetPerfectSatDecPolyManyOneRedFeedbackVertexSetPerfect
end CSLibExtTest.Complexity.NPComplete
