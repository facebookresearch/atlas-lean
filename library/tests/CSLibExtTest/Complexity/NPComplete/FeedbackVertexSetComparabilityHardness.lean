/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.FeedbackVertexSetComparabilityHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the reduction to FEEDBACK VERTEX SET on comparability graphs
-/

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetComparability

-- Opposite literals in one clause or in separate clauses, and an incomplete encoding.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    feedbackVertexSetComparabilityDec (f (encodeCNF [[(0, true), (0, false)]])) = true ∧
    feedbackVertexSetComparabilityDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    feedbackVertexSetComparabilityDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_feedbackVertexSetComparability
  refine ⟨f, hf, ?_⟩
  rw [← h, ← h, ← h, satDec_encodeCNF, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
  refine ⟨⟨fun _ => true, by simp⟩, ?_, satDec_of_decodeCNF_eq_none (by decide)⟩
  rintro ⟨v, hv⟩
  simp at hv
