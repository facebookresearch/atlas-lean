/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TspTimeWindowsFeasibilityMemNP

/-! # Tests for time-window tour verification -/

namespace CSLibExtTest.Complexity.NPComplete.TspTimeWindowsFeasibilityMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.TspTimeWindowsFeasibility

-- Leaving at zero reaches the destination at two, before its window opens at five.
private def wait : TspTimeWindowsFeasibilityInstance := ([[0, 2], [2, 0]], [(0, 0), (5, 6)])

example : tspTimeWindowsFeasibilityDec (bitEncode wait) = true := by
  classical
  simp only [tspTimeWindowsFeasibilityDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨by unfold WellFormed; decide, [0, 1], by decide, rfl, rfl, fun a => 5 * a,
    by decide, by decide⟩

example : verify (bitEncode wait, bitEncode (([0, 1], [0, 5]) : Certificate)) = true := by
  decide

-- Arriving at two is fine, but service at two is too early.
example : verify (bitEncode wait, bitEncode (([0, 1], [0, 2]) : Certificate)) = false := by
  decide

-- Valid service times alone cannot make a repeated vertex into a permutation.
example : verify (bitEncode wait, bitEncode (([0, 0], [0, 5]) : Certificate)) = false := by
  decide

-- A symmetric matrix can still fail the triangle inequality.
example : ¬WellFormed ([[0, 1, 3], [1, 0, 1], [3, 1, 0]], [(0, 5), (0, 5), (0, 5)]) := by
  unfold WellFormed
  decide

example : tspTimeWindowsFeasibilityDec [true] = false := by
  have h : bitDecode (α := TspTimeWindowsFeasibilityInstance) [true] = none := rfl
  simp [tspTimeWindowsFeasibilityDec, h]

end CSLibExtTest.Complexity.NPComplete.TspTimeWindowsFeasibilityMemNP
