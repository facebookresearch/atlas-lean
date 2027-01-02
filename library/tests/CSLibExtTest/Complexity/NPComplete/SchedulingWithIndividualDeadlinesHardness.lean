/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.SchedulingWithIndividualDeadlinesHardness

/-! # Tests of the reduction from SAT to SCHEDULING WITH INDIVIDUAL DEADLINES -/

namespace MetaMathlibExt.Complexity.NPComplete.SchedulingWithIndividualDeadlines

open BitstringEncoding
open PrecedenceConstrainedScheduling
  (PrecedenceConstrainedSchedulingInstance precedenceConstrainedSchedulingDec)

-- Unit tasks keep the common deadline.
example : toDeadlines ([1, 1], 2, [(0, 1)], 3) = (2, [(0, 1)], [3, 3]) := rfl

-- A task of length `2` gets the deadline `0`, which no well-formed instance has.
example : toDeadlines ([1, 2], 2, [], 3) = (2, [], [3, 0]) := rfl

-- A deadline `0` with no tasks gets `0` processors, so the image is malformed too.
example : toDeadlines ([], 2, [], 0) = (0, [], []) := rfl

-- The bit map decodes to the image instance.
example : bitDecode (α := SchedulingWithIndividualDeadlinesInstance)
    (writeDeadlines
      (bitEncode (([1, 2], 2, [(0, 1)], 3) : PrecedenceConstrainedSchedulingInstance))) =
      some (2, [(0, 1)], [3, 0]) :=
  writeDeadlines_spec _ (bitDecode_bitEncode _)

-- An undecodable string maps to the empty string, and both answers are `false`.
example : ss9ToSs11 [true] = [] := rfl

example : schedulingWithIndividualDeadlinesDec (ss9ToSs11 [true]) = false := by
  rw [← ss9ToSs11_correct]
  have bad : bitDecode (α := PrecedenceConstrainedSchedulingInstance) [true] = none := rfl
  simp [precedenceConstrainedSchedulingDec, bad]

end MetaMathlibExt.Complexity.NPComplete.SchedulingWithIndividualDeadlines
