/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MultiprocessorSchedulingSpeedFactorsMemNP

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorSchedulingSpeedFactors

open MetaMathlibExt.BitstringEncoding

example : multiprocessorSchedulingSpeedFactorsDec ∈ Cslib.Complexity.NP :=
  multiprocessorSchedulingSpeedFactors_mem_NP

-- Two tasks share a processor of speed 3/2 and meet the deadline exactly, leaving one idle.
private def sample : MultiprocessorSchedulingSpeedFactorsInstance := ([1, 2], [(1, 1), (3, 2)], 2)

example : verify (bitEncode sample) (bitEncode ([1, 1] : List ℕ)) = true := by
  rw [verify_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  simp [sample, WellFormed, MultiprocessorScheduling.WellFormed, toMultiprocessorScheduling,
    within, total]

-- Each task fits alone on the slower processor, but their combined load is too large.
example : verify (bitEncode sample) (bitEncode ([0, 0] : List ℕ)) ≠ true := by
  rw [Ne, verify_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  simp [sample, within, total]

-- The verifier rejects a short list and an out-of-range index.
example : verify (bitEncode sample) (bitEncode ([0] : List ℕ)) ≠ true ∧
    verify (bitEncode sample) (bitEncode ([2, 0] : List ℕ)) ≠ true := by
  simp only [Ne, verify_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  simp [sample, within]

example (w : List Bool) : verify [true] w = false := by
  have h : bitDecode (α := MultiprocessorSchedulingSpeedFactorsInstance) [true] = none := rfl
  simp [verify, h]

-- A noncanonical one-bit length payload still decodes to two.
example : verify (delimit (delimit [false]) ++ bitEncode (([(1, 1)], 2) : List (ℕ × ℕ) × ℕ))
    (bitEncode ([0] : List ℕ)) = true := by
  have h : bitDecode (delimit (delimit [false]) ++ bitEncode (([(1, 1)], 2) : List (ℕ × ℕ) × ℕ)) =
      some (([2], [(1, 1)], 2) : MultiprocessorSchedulingSpeedFactorsInstance) := rfl
  rw [verify_iff h (bitDecode_bitEncode _)]
  simp [WellFormed, MultiprocessorScheduling.WellFormed, toMultiprocessorScheduling, within, total]

-- The speed of an idle processor is still validated.
example : verify (bitEncode (([], [(1, 1), (1, 0)], 1) :
    MultiprocessorSchedulingSpeedFactorsInstance)) (bitEncode ([] : List ℕ)) ≠ true := by
  rw [Ne, verify_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  simp [WellFormed]

-- No lengths means no certificate entries and no load obligations.
example : verify (bitEncode (([], [(1, 1)], 1) : MultiprocessorSchedulingSpeedFactorsInstance))
    (bitEncode ([] : List ℕ)) = true := by
  rw [verify_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  simp [WellFormed, MultiprocessorScheduling.WellFormed, toMultiprocessorScheduling]

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorSchedulingSpeedFactors
