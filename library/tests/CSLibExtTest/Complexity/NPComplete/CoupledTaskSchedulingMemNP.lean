/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.CoupledTaskSchedulingMemNP

/-! # Tests for the coupled-task verifier -/

namespace CSLibExtTest.Complexity.NPComplete.CoupledTaskSchedulingMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.CoupledTaskScheduling

example : coupledTaskSchedulingDec ∈ Cslib.Complexity.NP := coupledTaskScheduling_mem_NP

private def jobs : CoupledTaskSchedulingInstance := ([(1, 1, 1), (1, 1, 1)], 4)

-- Equal jobs can interleave, with touching endpoints and completion at the deadline.
example : verify (bitEncode jobs, bitEncode ([((0, 1), (2, 3)), ((1, 2), (3, 4))] : List Row)) =
    true := by decide +kernel

-- A noncanonical binary deadline: the decoder reads [false, false] as four.
example : verify (delimit (bitEncode jobs.1) ++ [false, false],
    bitEncode ([((0, 1), (2, 3)), ((1, 2), (3, 4))] : List Row)) = true := by decide +kernel

-- The first and third jobs collide: the third starts during the first job's second operation.
example : verify (bitEncode (([(1, 2, 1), (1, 0, 1), (1, 0, 1)], 5) :
    CoupledTaskSchedulingInstance),
    bitEncode ([((0, 1), (3, 4)), ((1, 2), (2, 3)), ((3, 4), (4, 5))] : List Row)) =
    false := by decide +kernel

-- A duplicate job cannot be omitted.
example : verify (bitEncode jobs, bitEncode ([((0, 1), (2, 3))] : List Row)) = false := by
  decide +kernel

-- Equal rows must still be compared at different positions.
example : verify (bitEncode jobs, bitEncode ([((0, 1), (2, 3)), ((0, 1), (2, 3))] : List Row)) =
    false := by decide +kernel

-- The second operation is one unit late, although it still meets the deadline.
example : verify (bitEncode (([(1, 0, 1)], 3) : CoupledTaskSchedulingInstance),
    bitEncode ([((0, 1), (2, 3))] : List Row)) = false := by decide +kernel

-- The empty schedule suffices for no jobs, but a truncated certificate does not.
example : verify (bitEncode (([], 0) : CoupledTaskSchedulingInstance), []) = true := by decide
example : verify (bitEncode (([], 0) : CoupledTaskSchedulingInstance), [true]) = false := by decide

end CSLibExtTest.Complexity.NPComplete.CoupledTaskSchedulingMemNP
