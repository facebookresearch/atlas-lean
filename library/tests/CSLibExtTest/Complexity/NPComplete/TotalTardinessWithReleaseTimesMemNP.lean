/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TotalTardinessWithReleaseTimesMemNP

/-!
# Checks for total tardiness with release times

Tasks are `(length, release time, deadline)`; certificate rows are
`(start, finish, tardiness, running total, position)`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TotalTardinessWithReleaseTimes

open BitstringEncoding

example : totalTardinessWithReleaseTimesDec ∈ Cslib.Complexity.NP :=
  totalTardinessWithReleaseTimes_mem_NP

-- Two tasks back to back, the second one unit late, within the bound `1`.
example : check ([(2, 0, 2), (2, 1, 3)], 1) [(0, 2, 0, 0, 1), (2, 4, 1, 1, 2)] = true := by
  decide
-- Overlapping intervals are rejected.
example : check ([(2, 0, 2), (2, 1, 3)], 1) [(0, 2, 0, 0, 1), (1, 3, 0, 0, 2)] = false := by
  decide
-- Two identical rows are rejected: the positions must increase.
example : check ([(1, 0, 5), (1, 0, 5)], 1) [(0, 1, 0, 0, 1), (0, 1, 0, 0, 1)] = false := by
  decide
-- Starting before the release time is rejected.
example : check ([(1, 2, 5)], 1) [(1, 2, 0, 0, 1)] = false := by decide
-- The tardiness is the excess of the finish over the deadline.
example : check ([(3, 0, 1)], 5) [(0, 3, 1, 1, 1)] = false := by decide
example : check ([(3, 0, 1)], 5) [(0, 3, 2, 2, 1)] = true := by decide
-- The running total stays at most the bound.
example : check ([(3, 0, 1)], 1) [(0, 3, 2, 2, 1)] = false := by decide
-- A zero bound or a zero length is malformed.
example : check ([], 0) [] = false := by decide
example : check ([], 1) [] = true := by decide
example : check ([(0, 0, 1)], 1) [(0, 0, 0, 0, 1)] = false := by decide

-- The raw verifier checks both decoders and requires one row per task.
example : verify ([], []) = false := by decide
example : verify (bitEncode (([(1, 0, 1)], 1) : Input), []) = false := by decide
example : verify (bitEncode (([(1, 0, 1)], 1) : Input),
    bitEncode ([(0, 1, 0, 0, 1)] : List Row)) = true := by decide

end MetaMathlibExt.Complexity.NPComplete.TotalTardinessWithReleaseTimes
