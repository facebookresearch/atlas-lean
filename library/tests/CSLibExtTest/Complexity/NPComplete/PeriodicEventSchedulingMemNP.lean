/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.PeriodicEventSchedulingMemNP

namespace MetaMathlibExt.Complexity.NPComplete.PeriodicEventScheduling

open BitstringEncoding

example : periodicEventSchedulingDec ∈ Cslib.Complexity.NP := periodicEventScheduling_mem_NP

-- With times 0 and 2, tensions -1 and 5 require opposite shifts for the same source.
private def parallel : List Arc := [(0, 1, (0, 1), (0, 1)), (0, 1, (5, 0), (5, 0))]

private def rows : List Row := [(0, 0, 0, 1), (0, 0, 1, 0), (1, 2, 0, 0)]

example : verify (bitEncode (2, 3, parallel)) (bitEncode rows) = true := by
  rw [verify_eq (bitDecode_bitEncode (2, 3, parallel)) (bitDecode_bitEncode rows)]
  decide

-- One shift cannot witness both activities. Conflicting times are not permitted either.
example : check 2 3 parallel rows.tail = false := by decide
example : check 2 3 parallel ((0, 1, 0, 0) :: rows) = false := by decide
example : check 3 3 parallel ((2, 3, 0, 0) :: rows) = false := by decide
example : check 1 3 parallel rows = false := by decide
example : check 2 3 [(0, 0, (0, 0), (0, 0))] [(0, 0, 0, 0)] = false := by decide

-- No rows are needed for isolated events. A zero period and malformed inputs still fail.
example : check (2 ^ 60) 1 [] [] = true := by decide
example : check 0 0 [] [] = false := by decide
example : verify [] [] = false := by decide
example : verify (bitEncode ((0, 1, []) : PeriodicEventSchedulingInstance)) [true] = false := by
  decide

end MetaMathlibExt.Complexity.NPComplete.PeriodicEventScheduling
