/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.UnitMultipleIntervalRecognitionDefs

/-! # Unit multiple interval recognition: empty and malformed inputs -/

namespace CSLibExtTest.Complexity.NPComplete.UnitMultipleIntervalRecognitionDefs

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete
open UnitMultipleIntervalRecognition

example : unitMultipleIntervalRecognitionDec 2 [true] = false := rfl

example : unitMultipleIntervalRecognitionDec 2
    (bitEncode ((2, [(0, 1), (1, 0)]) : UnitMultipleIntervalRecognitionInstance)) = false := by
  simp [unitMultipleIntervalRecognitionDec, bitDecode_bitEncode, WellFormed,
    BalancedTwoIntervalGraphRecognition.WellFormed]

example (d : ℕ) : unitMultipleIntervalRecognitionDec d
    (bitEncode ((0, []) : UnitMultipleIntervalRecognitionInstance)) = true := by
  simp only [unitMultipleIntervalRecognitionDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨by simp [WellFormed, BalancedTwoIntervalGraphRecognition.WellFormed],
    fun _ _ => 0, fun v => Fin.elim0 v, fun u => Fin.elim0 u⟩

end CSLibExtTest.Complexity.NPComplete.UnitMultipleIntervalRecognitionDefs
