/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MultipleChoiceMatchingHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for SAT to MULTIPLE CHOICE MATCHING
-/

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.MultipleChoiceMatching
open MetaMathlibExt.BitstringEncoding

-- The four-cycle passes, including a class containing two edges.
private def square : MultipleChoiceMatchingInstance :=
  (4, [(0, 1, 0), (1, 2, 0), (2, 3, 1), (3, 0, 2)], 2)

example : restrictInput (bitEncode square) = bitEncode square := by
  rw [restrictInput, bitDecode_bitEncode]
  rfl

-- The triangle with a pendant edge has a perfect matching but is not bipartite.
example : restrictInput (bitEncode ((4, [(0, 1, 0), (1, 2, 1), (2, 0, 2), (2, 3, 3)], 2) :
    MultipleChoiceMatchingInstance)) = [] := by
  rw [restrictInput, bitDecode_bitEncode]
  rfl

-- Test the two further restrictions independently on bipartite graphs.
example : extra (4, [(0, 1, 0), (1, 2, 0), (2, 3, 0), (3, 0, 1)], 2) = false := by decide
example : extra (4, square.2.1, 1) = false := by decide

-- Distinguish the empty formula, a formula with an empty clause, and an invalid encoding.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    multipleChoiceMatchingDec (f (encodeCNF [])) = true ∧
    multipleChoiceMatchingDec (f (encodeCNF [[]])) = false ∧
    multipleChoiceMatchingDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_multipleChoiceMatching
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨_, hv⟩
    obtain ⟨_, _, hmem, _⟩ := hv [] (by simp)
    exact List.not_mem_nil hmem
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none (by rfl)
