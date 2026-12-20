/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.SequencingWithReleaseTimesAndDeadlinesTwoValuesMemNP

/-! # Interval certificate tests for sequencing with two release times and two deadlines -/

namespace MetaMathlibExt.Complexity.NPComplete.SequencingWithReleaseTimesAndDeadlinesTwoValues

open BitstringEncoding ReleaseDeadlinesScheduling

example : sequencingWithReleaseTimesAndDeadlinesTwoValuesDec ∈ Cslib.Complexity.NP :=
  sequencingWithReleaseTimesAndDeadlinesTwoValues_mem_NP

example : verify ([], []) = true := by decide
example : verify ([true], []) = false := by decide

private def twins := bitEncode ([(1, 0, 2), (1, 0, 2)] : ReleaseDeadlinesSchedulingInstance)

-- Jobs need not occur in chronological order. Touching endpoints are allowed.
example : verify (twins, bitEncode ([(1, 2), (0, 1)] : List (ℕ × ℕ))) = true := by decide

-- An identical frame cannot be used for both jobs, nor can one frame be omitted.
example : verify (twins, bitEncode ([(0, 1), (0, 1)] : List (ℕ × ℕ))) = false := by decide
example : verify (twins, bitEncode ([(0, 1)] : List (ℕ × ℕ))) = false := by decide

-- Distinct payloads for the same interval: both `[false]` and `[false, true]` decode to 2.
example : verify (twins, delimit (delimit [true] ++ [false]) ++
    delimit (delimit [true] ++ [false, true])) = false := by decide

-- Valid intervals for a feasible schedule, but three release times are not allowed.
example : verify (bitEncode ([(1, 0, 3), (1, 1, 3), (1, 2, 3)] : ReleaseDeadlinesSchedulingInstance),
    bitEncode ([(0, 1), (1, 2), (2, 3)] : List (ℕ × ℕ))) = false := by decide

end MetaMathlibExt.Complexity.NPComplete.SequencingWithReleaseTimesAndDeadlinesTwoValues
