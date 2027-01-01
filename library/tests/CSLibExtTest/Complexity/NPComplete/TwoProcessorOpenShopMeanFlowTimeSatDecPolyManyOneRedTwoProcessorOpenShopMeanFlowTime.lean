/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.DenseToBinary
import CSLibExt.Complexity.NPComplete.TwoProcessorOpenShopMeanFlowTimeSatDecPolyManyOneRedTwoProcessorOpenShopMeanFlowTime

/-! # Tests of the SAT reduction to two-processor open-shop mean flow time -/

namespace CSLibExtTest.Complexity.NPComplete
namespace TwoProcessorOpenShopMeanFlowTimeSatDecPolyManyOneRedTwoProcessorOpenShopMeanFlowTime

open Cslib.CookLevin
open Cslib.Complexity.DenseSAT.ToBinary (satDec_encodeCNF satDec_of_decodeCNF_eq_none)
open MetaMathlibExt.Complexity.NPComplete.TwoProcessorOpenShopMeanFlowTime

example : ∃ f : List Bool → List Bool,
    MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
    twoProcessorOpenShopMeanFlowTimeDec (f (encodeCNF [[(0, true), (1, false)], [(1, true)]])) =
      true ∧
    twoProcessorOpenShopMeanFlowTimeDec (f (encodeCNF [[(0, true)], [(0, false)]])) =
      false ∧
    twoProcessorOpenShopMeanFlowTimeDec (f [true]) = false := by
  obtain ⟨f, hf, he⟩ := satDec_polyManyOneRed_twoProcessorOpenShopMeanFlowTime
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← he, satDec_encodeCNF]
    refine ⟨fun _ => true, fun C hC => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl
    · exact ⟨0, true, by simp, rfl⟩
    · exact ⟨1, true, by simp, rfl⟩
  · rw [← he, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    have hp := hv [(0, true)] (by simp)
    have hn := hv [(0, false)] (by simp)
    simp_all
  · rw [← he]
    exact satDec_of_decodeCNF_eq_none (by decide)

end TwoProcessorOpenShopMeanFlowTimeSatDecPolyManyOneRedTwoProcessorOpenShopMeanFlowTime
end CSLibExtTest.Complexity.NPComplete
