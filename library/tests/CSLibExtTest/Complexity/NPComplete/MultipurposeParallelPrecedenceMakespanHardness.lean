/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MultipurposeParallelPrecedenceMakespanHardness

/-! # Tests of the reduction from SAT to `PMPM|prec; pᵢ = 1|C_max` -/

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelPrecedenceMakespan

open BitstringEncoding

-- The machines `1, …, m` up to a bound, and the cut at the bound.
example : machinesUpTo 2 5 = [1, 2] := by decide
example : machinesUpTo 3 2 = [1, 2] := by decide
example : machinesUpTo 0 4 = [] := by decide

-- Two unit tasks on two processors with one pair and deadline `2`: one unit job per task, each
-- eligible on both machines, and the pair as an arc.
example : embed ([1, 1], 2, [(0, 1)], 2) =
    ((2, [[(1, [1, 2])], [(1, [1, 2])]], 2), [(0, 1)]) := by decide

-- The instance with no processors gives no machines.
example : embed ([1], 0, [], 1) = ((0, [[(1, [])]], 1), []) := by decide

-- The bit-level writer on the same two instances.
example : writer (bitEncode (([1, 1], 2, [(0, 1)], 2) :
      PrecedenceConstrainedScheduling.PrecedenceConstrainedSchedulingInstance)) =
    bitEncode (((2, [[(1, [1, 2])], [(1, [1, 2])]], 2), [(0, 1)]) :
      MultipurposeParallelPrecedenceMakespanInstance) := by decide +kernel
example : writer (bitEncode (([1], 0, [], 1) :
      PrecedenceConstrainedScheduling.PrecedenceConstrainedSchedulingInstance)) =
    bitEncode (((0, [[(1, [])]], 1), []) : MultipurposeParallelPrecedenceMakespanInstance) := by
  decide +kernel

-- The image of the no-processor instance is a no-instance.
example : multipurposeParallelPrecedenceMakespanDec
    (bitEncode (((0, [[(1, [])]], 1), []) : MultipurposeParallelPrecedenceMakespanInstance)) =
      false := by
  simp [multipurposeParallelPrecedenceMakespanDec, bitDecode_bitEncode, WellFormed]

end MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelPrecedenceMakespan
