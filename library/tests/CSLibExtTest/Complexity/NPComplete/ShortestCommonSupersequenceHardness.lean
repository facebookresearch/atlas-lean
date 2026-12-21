/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ShortestCommonSupersequenceHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-! The same polynomial-time map handles both SAT decisions and malformed input. -/

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.ShortestCommonSupersequence

-- A formula without clauses, one with an empty clause, and an undecodable bit string.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    shortestCommonSupersequenceDec (f (encodeCNF [])) = true ∧
    shortestCommonSupersequenceDec (f (encodeCNF [[]])) = false ∧
    shortestCommonSupersequenceDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_shortestCommonSupersequence
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    simpa using hv [] (by simp)
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none rfl
