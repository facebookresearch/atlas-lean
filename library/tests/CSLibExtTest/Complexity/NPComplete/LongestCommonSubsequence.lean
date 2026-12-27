/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.LongestCommonSubsequence
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Tests for the reduction from SAT to binary longest common subsequence -/

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.LongestCommonSubsequence

-- One map handles a satisfiable formula, conflicting unit clauses, and malformed input.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    longestCommonSubsequenceDec (f (encodeCNF [[(0, true), (1, false)], [(0, false)]])) = true ∧
    longestCommonSubsequenceDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    longestCommonSubsequenceDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_longestCommonSubsequence
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    refine ⟨fun _ => false, ?_⟩
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨1, false, by simp, rfl⟩
    · exact ⟨0, false, by simp, rfl⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    have htrue := hv [(0, true)] (by simp)
    have hfalse := hv [(0, false)] (by simp)
    simp at htrue hfalse
    simp_all
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none rfl
