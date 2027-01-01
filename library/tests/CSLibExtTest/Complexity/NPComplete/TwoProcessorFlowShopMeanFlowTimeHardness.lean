/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TwoProcessorFlowShopMeanFlowTimeHardness

/-! # Tests for the reduction to two-processor flow-shop mean flow time -/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorFlowShopMeanFlowTime

open BitstringEncoding

example : Cslib.Complexity.PolyManyOneRed
    Cslib.CookLevin.satDec twoProcessorFlowShopMeanFlowTimeDec :=
  satDec_polyManyOneRed_twoProcessorFlowShopMeanFlowTime

example : shop [] = (2, [[1, 1], [1, 1], [1, 1], [1, 1]], 14) := by decide

example : twoProcessorFlowShopMeanFlowTimeDec (bitEncode (shop [0, 2, 2])) = true := by
  rw [← correct, Partition.partitionDec_bitEncode]
  exact ⟨[2], by simp, rfl⟩

example : twoProcessorFlowShopMeanFlowTimeDec (bitEncode (shop [1])) = false := by
  rw [← correct, Bool.eq_false_iff, ne_eq, Partition.partitionDec_bitEncode]
  rintro ⟨s, _, hs⟩
  simp only [List.sum_singleton] at hs
  omega

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorFlowShopMeanFlowTime
