/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.LatinSquareCompletionHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Tests for the reduction to Latin square completion -/

namespace CSLibExtTest.Complexity.NPComplete.LatinSquareCompletionHardness

open MetaMathlibExt.Complexity.NPComplete.LatinSquareCompletion
open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary

/-- The same reduction accepts repeated copies of a unit clause and rejects both opposing
unit clauses and a truncated input. -/
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    (∀ x, satDec x = latinSquareCompletionDec (f x)) ∧
    latinSquareCompletionDec (f (encodeCNF [[(0, true)], [(0, true)]])) = true ∧
    latinSquareCompletionDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    latinSquareCompletionDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_latinSquareCompletion
  refine ⟨f, hf, h, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => true, by simp⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    simp at hv
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none rfl

end CSLibExtTest.Complexity.NPComplete.LatinSquareCompletionHardness
