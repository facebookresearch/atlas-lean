/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MultipurposeFlowShopPrecedenceMakespanHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-!
# SAT reduces to `FMPM|prec; p_ij = 1|C_max`: tests

The map sends an instance of PRECEDENCE CONSTRAINED SCHEDULING with unit tasks to the MPM flow
shop with one stage whose machine set is all the machines: the machine count capped at one more
than the number of tasks, one unit operation for each task, the same precedence pairs, and the
deadline as the bound on the makespan. An instance with a task length other than `1`, no machine
or the deadline `0` goes to the malformed instance `(0, [], [], [], 0)`.
-/

namespace CSLibExtTest.Complexity.NPComplete.MultipurposeFlowShopPrecedenceMakespanHardness

open MetaMathlibExt.Complexity.NPComplete MultipurposeFlowShopPrecedenceMakespan
open Cslib.Complexity

-- Three unit tasks on two machines, task `0` before task `1`, deadline `3`.
example :
    toFlowShop ([1, 1, 1], 2, [(0, 1)], 3) = (2, [[0, 1]], [[1], [1], [1]], [(0, 1)], 3) := by
  decide +kernel

-- More machines than tasks: the machine count is capped at one more than the number of tasks.
example : toFlowShop ([1], 5, [], 1) = (2, [[0, 1]], [[1]], [], 1) := by decide +kernel

-- A task of length `2`, no machine, or the deadline `0`: the malformed instance.
example : toFlowShop ([1, 2], 1, [], 3) = (0, [], [], [], 0) := by decide +kernel

example : toFlowShop ([1], 0, [], 3) = (0, [], [], [], 0) := by decide +kernel

example : toFlowShop ([1], 1, [], 0) = (0, [], [], [], 0) := by decide +kernel

-- SAT reduces to `FMPM|prec; p_ij = 1|C_max`, so the problem is NP-hard.
example : NPHard multipurposeFlowShopPrecedenceMakespanDec :=
  NPHard.of_polyManyOneRed CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_multipurposeFlowShopPrecedenceMakespan

end CSLibExtTest.Complexity.NPComplete.MultipurposeFlowShopPrecedenceMakespanHardness
