/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.UnrelatedMachinesMakespanTwoMemNP

/-! # Tests of the two-slot verifier for unrelated machines -/

namespace CSLibExtTest.Complexity.NPComplete.UnrelatedMachinesMakespanTwo

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.UnrelatedMachinesMakespanTwo

example : unrelatedMachinesMakespanTwoDec ∈ Cslib.Complexity.NP :=
  unrelatedMachinesMakespanTwo_mem_NP

private abbrev twoSlots : Certificate := [(0, 0), (0, 1)]

-- Two unit jobs can share a machine but cannot use the same slot.
example : verify (bitEncode ((1, [[1], [1]]) : UnrelatedMachinesMakespanTwoInstance),
    bitEncode twoSlots) = true := by
  decide

example : verify (bitEncode ((1, [[1], [1]]) : UnrelatedMachinesMakespanTwoInstance),
    bitEncode ([(0, 0), (0, 0)] : Certificate)) = false := by
  decide

-- A job of duration two excludes even a job with a different slot label.
example : verify (bitEncode ((1, [[1], [2]]) : UnrelatedMachinesMakespanTwoInstance),
    bitEncode twoSlots) = false := by
  decide

-- The single payload bit `false` also decodes to two. It is allowed in the input, but
-- not as an alternative spelling of machine two in a certificate.
example : verify (delimit [false], []) = true := by decide

-- Distinct machines may use the same label. A noncanonical encoding of the machine index
-- is rejected even if it selects a valid machine.
example : verify (bitEncode ((3, [[2, 3, 3], [3, 3, 2]]) : UnrelatedMachinesMakespanTwoInstance),
    bitEncode ([(0, 0), (2, 0)] : Certificate)) = true := by decide

example : verify (bitEncode ((3, [[3, 3, 2]]) : UnrelatedMachinesMakespanTwoInstance),
    delimit (delimit [false])) = false := by decide

-- More than two time units cannot fit even on an otherwise empty machine.
example : fits [(0, 1)] [3] (0, 1) = false := by decide

end CSLibExtTest.Complexity.NPComplete.UnrelatedMachinesMakespanTwo
