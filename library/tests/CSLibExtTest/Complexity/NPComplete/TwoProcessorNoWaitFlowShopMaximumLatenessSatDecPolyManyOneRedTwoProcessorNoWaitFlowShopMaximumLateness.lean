/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TwoProcessorNoWaitFlowShopMaximumLatenessSatDecPolyManyOneRedTwoProcessorNoWaitFlowShopMaximumLateness
import CSLibExt.Computability.Complexity.DenseToBinary

namespace CSLibExtTest.Complexity.NPComplete
namespace TwoProcessorNoWaitFlowShopMaximumLatenessSatDecPolyManyOneRedTwoProcessorNoWaitFlowShopMaximumLateness

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.TwoProcessorNoWaitFlowShopMaximumLateness

-- One map must preserve a consistent pair of unit clauses, a contradictory pair,
-- and rejection of a truncated clause count.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    twoProcessorNoWaitFlowShopMaximumLatenessDec
      (f (encodeCNF [[(1, true)], [(2, false)]])) = true ∧
    twoProcessorNoWaitFlowShopMaximumLatenessDec
      (f (encodeCNF [[(1, true)], [(1, false)]])) = false ∧
    twoProcessorNoWaitFlowShopMaximumLatenessDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_twoProcessorNoWaitFlowShopMaximumLateness
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    refine ⟨fun i => decide (i = 1), ?_⟩
    simp
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    have h₁ := hv [(1, true)] (by simp)
    have h₂ := hv [(1, false)] (by simp)
    simp at h₁ h₂
    simp_all
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none rfl

end TwoProcessorNoWaitFlowShopMaximumLatenessSatDecPolyManyOneRedTwoProcessorNoWaitFlowShopMaximumLateness
end CSLibExtTest.Complexity.NPComplete
