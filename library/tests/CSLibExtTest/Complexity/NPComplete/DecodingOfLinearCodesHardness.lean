/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.DecodingOfLinearCodesHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Testing the SAT reduction to decoding linear codes

The same polynomial-time map must handle a unit clause, contradictory unit clauses,
an empty clause, and a string with an unterminated length prefix.
-/

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.DecodingOfLinearCodes

example : ∃ f : List Bool → List Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
    decodingOfLinearCodesDec (f (encodeCNF [[(7, true)]])) = true ∧
    decodingOfLinearCodesDec (f (encodeCNF [[(7, true)], [(7, false)]])) = false ∧
    decodingOfLinearCodesDec (f (encodeCNF [[]])) = false ∧
    decodingOfLinearCodesDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_decodingOfLinearCodes
  refine ⟨f, hf, ?_, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => true, by simp⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    have ht := hv [(7, true)] (by simp)
    have hf' := hv [(7, false)] (by simp)
    simp at ht hf'
    simp [ht] at hf'
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    simp [CNFSat]
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none rfl
