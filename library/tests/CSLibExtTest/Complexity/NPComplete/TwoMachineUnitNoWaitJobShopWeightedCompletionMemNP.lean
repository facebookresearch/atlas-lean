/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TwoMachineUnitNoWaitJobShopWeightedCompletionMemNP

/-!
# Tests for the two-machine unit-time no-wait job shop with weighted completion time in NP
-/

namespace CSLibExtTest.Complexity.NPComplete.TwoMachineUnitNoWaitJobShopWeightedCompletionMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.TwoMachineUnitNoWaitJobShopWeightedCompletion

example : twoMachineUnitNoWaitJobShopWeightedCompletionDec ∈ Cslib.Complexity.NP :=
  twoMachineUnitNoWaitJobShopWeightedCompletion_mem_NP

private def accepts (i : TwoMachineUnitNoWaitJobShopWeightedCompletionInstance) (c : List ℕ) :
    Bool :=
  verify (bitEncode i, bitEncode c)

-- Two jobs of two operations, starting on different machines, run side by side from time `0`
-- and complete at time `2`; their total weighted completion time is `2 + 2 = 4`.
example : accepts ([(1, 2, 1), (2, 2, 1)], 4) [0, 0] = true := by decide +kernel

-- The same schedule exceeds the bound `3`.
example : accepts ([(1, 2, 1), (2, 2, 1)], 3) [0, 0] = false := by decide +kernel

-- Two jobs that start on the same machine at the same time collide.
example : accepts ([(1, 2, 1), (1, 2, 1)], 10) [0, 0] = false := by decide +kernel

-- Started one after the other they complete at `2` and `4`, at total cost `6`.
example : accepts ([(1, 2, 1), (1, 2, 1)], 6) [0, 2] = true := by decide +kernel

-- A job of weight `0` costs nothing, wherever it is placed.
example : accepts ([(1, 2, 1), (1, 3, 0)], 2) [0, 5] = true := by decide +kernel

-- A certificate must give one start time per job.
example : accepts ([(1, 2, 1), (2, 2, 1)], 4) [0] = false := by decide +kernel

-- A certificate that does not decode is rejected.
example : verify (bitEncode
    (([(1, 2, 1)], 4) : TwoMachineUnitNoWaitJobShopWeightedCompletionInstance), [true]) =
      false := by
  decide +kernel

-- A job must start on machine `1` or `2`.
example : accepts ([(3, 2, 1)], 4) [0] = false := by decide +kernel

-- A job must have an operation.
example : accepts ([(1, 0, 1)], 4) [0] = false := by decide +kernel

-- No jobs is a yes-instance for every bound.
example : accepts ([], 0) [] = true := by decide +kernel

-- The empty bit string encodes no instance.
example : verify ([], []) = false := by decide +kernel

end CSLibExtTest.Complexity.NPComplete.TwoMachineUnitNoWaitJobShopWeightedCompletionMemNP
