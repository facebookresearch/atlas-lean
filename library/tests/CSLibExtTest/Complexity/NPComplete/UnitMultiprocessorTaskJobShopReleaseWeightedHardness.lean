/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.UnitMultiprocessorTaskJobShopReleaseWeightedHardness
import CSLibExt.Complexity.NPComplete.UnitMultiprocessorTaskJobShopReleaseWeightedUnitMultiprocessorTaskJobShopReleaseWeightedMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Tests for the reduction from SAT to `JMPT2|r_i;p_ij=1|Σw_iC_i` -/

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.UnitMultiprocessorTaskJobShopReleaseWeighted

-- With the theorem on membership in NP, the reduction makes the shop problem NP-complete.
example : Cslib.Complexity.NPComplete unitMultiprocessorTaskJobShopReleaseWeightedDec :=
  .mk unitMultiprocessorTaskJobShopReleaseWeighted_mem_NP
    (.of_polyManyOneRed Cslib.Complexity.CookLevin.Hardness.satDec_npHard
      satDec_polyManyOneRed_unitMultiprocessorTaskJobShopReleaseWeighted)

-- One map accepts a satisfiable formula, rejects it once a clause contradicts its only model on
-- these variables, and rejects the empty string, which encodes no formula.
example : ∃ f : List Bool → List Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
    unitMultiprocessorTaskJobShopReleaseWeightedDec
      (f (encodeCNF [[(0, true), (1, true)], [(0, false)]])) = true ∧
    unitMultiprocessorTaskJobShopReleaseWeightedDec
      (f (encodeCNF [[(0, true), (1, true)], [(0, false)], [(1, false)]])) = false ∧
    unitMultiprocessorTaskJobShopReleaseWeightedDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_unitMultiprocessorTaskJobShopReleaseWeighted
  refine ⟨f, hf, ?_, ?_, ?_⟩ <;> rw [← h]
  · exact (satDec_encodeCNF _).2 ⟨fun x => x == 1, by simp⟩
  · rw [Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    have h₀ := hv [(0, true), (1, true)] (by simp)
    have h₁ := hv [(0, false)] (by simp)
    have h₂ := hv [(1, false)] (by simp)
    grind
  · exact satDec_of_decodeCNF_eq_none rfl
