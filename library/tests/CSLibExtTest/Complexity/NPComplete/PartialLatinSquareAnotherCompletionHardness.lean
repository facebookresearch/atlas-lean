/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.PartialLatinSquareAnotherCompletionHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Tests for the reduction to another Latin square completion -/

namespace MetaMathlibExt.Complexity.NPComplete.PartialLatinSquareAnotherCompletion

-- Only the prescribed hole is erased, not the other three corners of its exchange.
example : (puzzle 3 [(2, 1, 0)]).1.2 =
    [[1, 3, 2, 4, 6, 5], [2, 1, 3, 5, 4, 6], [3, 0, 1, 6, 5, 2],
     [4, 5, 6, 1, 2, 3], [6, 2, 5, 3, 1, 4], [5, 6, 4, 2, 3, 1]] := by decide

-- Repeated triples can represent one selected list.
example : Yes (image (1, [[0, 1, 2], [0, 1, 2]])) := by
  rw [image_iff]
  refine ⟨by simp [ExactCoverBy3Sets.WellFormed], _, List.Sublist.refl _, ?_⟩
  intro x hx
  refine ⟨[0, 1, 2], ⟨by simp, ?_⟩, fun y hy => by simpa using hy.1⟩
  simp only [List.mem_cons, List.not_mem_nil]
  omega

-- Even with enough triples, the missing element 5 prevents a second completion.
example : ¬Yes (image (2, [[0, 1, 2], [2, 3, 4]])) := by
  rw [image_iff]
  rintro ⟨_, L, hl, h⟩
  obtain ⟨l, ⟨hm, he⟩, _⟩ := h 5 (by decide)
  have := hl.subset hm
  simp at this
  rcases this with rfl | rfl <;> simp at he

-- The empty cover is feasible, but a repeated element makes a triple malformed.
example : Yes (image (0, [])) ∧ ¬Yes (image (1, [[0, 0, 2]])) := by
  simp [image_iff, ExactCoverBy3Sets.WellFormed, ExactCoverBy3Sets.ExactCoverBy3SetsFeasible]

-- The same polynomial-time map accepts a satisfiable unit clause and rejects truncated input.
open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary in
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    partialLatinSquareAnotherCompletionDec (f (encodeCNF [[(0, true)]])) = true ∧
    partialLatinSquareAnotherCompletionDec (f [true, false, true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_partialLatinSquareAnotherCompletion
  refine ⟨f, hf, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => true, by simp⟩
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none (by decide)

end MetaMathlibExt.Complexity.NPComplete.PartialLatinSquareAnotherCompletion
