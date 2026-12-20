/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.KRelevancyMemNP
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # K-RELEVANCY: membership and boundary cases -/

namespace MetaMathlibExt.Complexity.NPComplete.KRelevancy

open BitstringEncoding
open IntegerProgramming (toInt)

example : kRelevancyDec ∈ Cslib.Complexity.NP := kRelevancy_mem_NP

-- An inconsistent selected inequality in dimension zero implies the remaining inequality.
example : kRelevancyDec (bitEncode ((0, [([], (0, 1)), ([], (0, 0))], 1) :
    KRelevancyInstance)) = true := by
  simp only [kRelevancyDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed; decide, {0}, by decide, fun y h _ => ?_⟩
  have := h 0 (Finset.mem_singleton_self _)
  norm_num [Satisfies, toInt] at this

-- The sole selected row gives the second after division by two and addition of slack.
example : kRelevancyDec (bitEncode ((1, [([(2, 0)], (1, 0)), ([(1, 0)], (1, 0))], 1) :
    KRelevancyInstance)) = true := by
  simp only [kRelevancyDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed; decide, {0}, by decide, fun y h i => ?_⟩
  have hh := h 0 (Finset.mem_singleton_self _)
  fin_cases i
  · exact hh
  · norm_num [Satisfies, toInt] at hh ⊢
    linarith

end MetaMathlibExt.Complexity.NPComplete.KRelevancy
