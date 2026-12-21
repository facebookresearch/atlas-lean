/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TwoProcessorPrecedenceSchedulingLengthsOneTwoMemNP

/-!
# Tests for the two-processor verifier on encoded instances and certificates
-/

namespace CSLibExtTest.Complexity.NPComplete.TwoProcessorPrecedenceSchedulingLengthsOneTwoMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.TwoProcessorPrecedenceSchedulingLengthsOneTwo

example : twoProcessorPrecedenceSchedulingLengthsOneTwoDec ∈ Cslib.Complexity.NP :=
  twoProcessorPrecedenceSchedulingLengthsOneTwo_mem_NP

private def accepts (i : Input) (es : List Entry) : Bool := verify (bitEncode i, bitEncode es)

-- Two identical intervals can share both slots. A third task must wait for the next slot.
example : accepts ([2, 2, 1], 2, [], 3) [(1, 0, 1), (2, 0, 1), (3, 2, 2)] = true := by decide
example : accepts ([2, 2, 1], 2, [], 3) [(1, 0, 1), (2, 0, 1), (3, 1, 1)] = false := by decide

-- A repeated tag must not hide the overload.
example : accepts ([2, 2, 1], 2, [], 3) [(1, 0, 1), (1, 0, 1), (3, 1, 1)] = false := by decide

-- A successor cannot start on its predecessor's last slot, even with a spare processor.
example : accepts ([2, 1], 2, [(0, 1)], 3) [(1, 0, 1), (2, 1, 1)] = false := by decide
example : accepts ([2, 1], 2, [(0, 1)], 3) [(1, 0, 1), (2, 2, 2)] = true := by decide

-- The times satisfy the listed edges, but the transitive edge is missing.
example : accepts ([1, 1, 1], 2, [(0, 1), (1, 2)], 3) [(1, 0, 0), (2, 1, 1), (3, 2, 2)] =
    false := by decide

example : accepts ([], 2, [], 1) [] = true := by decide
example : verify ([true], []) = false := by decide
example : verify (bitEncode (([], 2, [], 1) : Input), [true]) = false := by decide

end CSLibExtTest.Complexity.NPComplete.TwoProcessorPrecedenceSchedulingLengthsOneTwoMemNP
