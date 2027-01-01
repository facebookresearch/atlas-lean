/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.UnitMultiprocessorTaskJobShopMakespanHardness
import CSLibExt.Complexity.NPComplete.UnitMultiprocessorTaskJobShopMakespanMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.DenseToBinary
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# Tests for the reduction to the two-processor multiprocessor-task job shop
-/

namespace CSLibExtTest.Complexity.NPComplete.UnitMultiprocessorTaskJobShopMakespanHardness

open Cslib.CookLevin
open Cslib.Complexity.DenseSAT.ToBinary (satDec_encodeCNF satDec_of_decodeCNF_eq_none)
open MetaMathlibExt.Complexity.NPComplete.UnitMultiprocessorTaskJobShopMakespan

-- The reduction and the verifier concern the same language.
example : Cslib.Complexity.NPComplete unitMultiprocessorTaskJobShopMakespanDec :=
  Cslib.Complexity.NPComplete.mk unitMultiprocessorTaskJobShopMakespan_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_unitMultiprocessorTaskJobShopMakespan)

private def yesFormula : CNF := [[(0, true), (1, true)], [(0, false)]]

private def noFormula : CNF := [[(0, true)], [(0, false)]]

-- One map preserves a satisfiable formula, an unsatisfiable formula and a truncated encoding.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    unitMultiprocessorTaskJobShopMakespanDec (f (encodeCNF yesFormula)) = true ∧
    unitMultiprocessorTaskJobShopMakespanDec (f (encodeCNF noFormula)) = false ∧
    unitMultiprocessorTaskJobShopMakespanDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_unitMultiprocessorTaskJobShopMakespan
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    refine ⟨fun v => v == 1, fun c hc => ?_⟩
    obtain rfl | rfl : c = [(0, true), (1, true)] ∨ c = [(0, false)] := by
      simpa [yesFormula] using hc
    · exact ⟨1, true, by simp, rfl⟩
    · exact ⟨0, false, by simp, rfl⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    have h₁ : v 0 = true := by simpa using hv [(0, true)] (by simp [noFormula])
    have h₂ : v 0 = false := by simpa using hv [(0, false)] (by simp [noFormula])
    simp [h₁] at h₂
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none (by decide)

end CSLibExtTest.Complexity.NPComplete.UnitMultiprocessorTaskJobShopMakespanHardness
