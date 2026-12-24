/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MultiprocessorSchedulingSpeedFactorsHardness
import CSLibExt.Computability.Complexity.Karp.Partition

/-! # Tests for the reduction to multiprocessor scheduling with speed factors -/

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorSchedulingSpeedFactors

open BitstringEncoding

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec
    multiprocessorSchedulingSpeedFactorsDec :=
  satDec_polyManyOneRed_multiprocessorSchedulingSpeedFactors

-- Repeated positive weights are separate jobs, while zero weights disappear.
example : fromPartition (bitEncode ([2, 0, 2] : List ℕ)) =
    bitEncode (([4, 4], [(1, 1), (1, 1)], 4) : MultiprocessorSchedulingSpeedFactorsInstance) := by
  rw [fromPartition, bitDecode_bitEncode]
  rfl

-- Even an all-zero list yields a positive deadline.
example : fromPartition (bitEncode ([0, 0] : List ℕ)) =
    bitEncode (([], [(1, 1), (1, 1)], 1) : MultiprocessorSchedulingSpeedFactorsInstance) := by
  rw [fromPartition, bitDecode_bitEncode]
  rfl

-- A false-ended payload is decodable and represents two, not zero.
example : fromPartition (delimit [false]) =
    bitEncode (([4], [(1, 1), (1, 1)], 2) : MultiprocessorSchedulingSpeedFactorsInstance) := rfl

-- Rounding up half the sum would incorrectly accept [1, 2].
example : multiprocessorSchedulingSpeedFactorsDec (fromPartition (bitEncode ([1, 2] : List ℕ))) =
    false := by
  rw [← fromPartition_correct, Bool.eq_false_iff, ne_eq, Partition.partitionDec_bitEncode]
  rintro ⟨s, -, hs⟩
  simp only [List.sum_cons, List.sum_nil] at hs
  omega

-- A dangling continuation bit is not the empty yes-instance.
example : multiprocessorSchedulingSpeedFactorsDec (fromPartition [true]) = false := by
  rw [← fromPartition_correct]
  rfl

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorSchedulingSpeedFactors
