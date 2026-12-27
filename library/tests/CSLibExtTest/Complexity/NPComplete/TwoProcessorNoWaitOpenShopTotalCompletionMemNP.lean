/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TwoProcessorNoWaitOpenShopTotalCompletionMemNP

/-!
# Tests for the two-machine no-wait open-shop verifier
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorNoWaitOpenShopTotalCompletion

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.OpenShopScheduling (OpenShopSchedulingInstance)

example : twoProcessorNoWaitOpenShopTotalCompletionDec ∈ Cslib.Complexity.NP :=
  twoProcessorNoWaitOpenShopTotalCompletion_mem_NP

-- Empty schedule and zero-duration jobs may meet a zero bound.
example : verify (bitEncode ((2, [], 0) : OpenShopSchedulingInstance), []) = true := by decide

example : verify (bitEncode ((2, [[0, 0]], 0) : OpenShopSchedulingInstance),
    bitEncode ([((1, 0), (0, 0), (0, 0))] : List Entry)) = true := by decide

-- The jobs traverse the machines in opposite directions, completing simultaneously at 2.
private def crossing : List Entry := [((1, 2), (0, 1), (1, 2)), ((2, 4), (1, 2), (0, 1))]

example : check (2, [[1, 1], [1, 1]], 4) crossing = true := by decide

-- A makespan bound alone would accept this schedule.
example : check (2, [[1, 1], [1, 1]], 3) crossing = false := by decide

-- Neither a forged running total nor duplicate serial numbers may pass.
example : check (2, [[1, 1], [1, 1]], 3)
    [((1, 2), (0, 1), (1, 2)), ((2, 3), (1, 2), (0, 1))] = false := by decide

example : check (2, [[0, 0], [0, 0]], 0)
    [((1, 0), (0, 0), (0, 0)), ((1, 0), (0, 0), (0, 0))] = false := by decide

-- Even empty intervals must have distinct start times on each machine.
example : check (2, [[0, 0], [0, 0]], 0)
    [((1, 0), (0, 0), (0, 0)), ((2, 0), (0, 0), (0, 0))] = false := by decide

-- A gap between the two operations violates no-wait.
example : check (2, [[1, 1]], 3) [((1, 3), (0, 1), (2, 3))] = false := by decide

example : verify ([true], []) = false := by decide
example : verify (bitEncode ((2, [], 0) : OpenShopSchedulingInstance), [true]) = false := by decide

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorNoWaitOpenShopTotalCompletion
