/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ThreeProcessorJobShopTwoTasksMemNP

namespace MetaMathlibExt.Complexity.NPComplete.ThreeProcessorJobShopTwoTasks

open MetaMathlibExt.BitstringEncoding (bitEncode)
open JobShopScheduling

example : threeProcessorJobShopTwoTasksDec ∈ Cslib.Complexity.NP :=
  threeProcessorJobShopTwoTasks_mem_NP

private def accepts (i : JobShopSchedulingInstance) (c : List Row) : Bool :=
  verify (bitEncode i, bitEncode c)

-- A task can start on a different processor just when its predecessor finishes.
example : accepts (3, [[(2, 1), (1, 3)]], 3) [(0, [(1, 0, 2), (3, 2, 3)])] = true := by
  decide

-- Swapping the order violates job precedence, despite meeting the deadline.
example : accepts (3, [[(2, 1), (1, 3)]], 3) [(0, [(1, 1, 3), (3, 0, 1)])] = false := by
  decide

-- Even two zero-length tasks must have distinct starts on a shared machine.
example : accepts (3, [[(0, 1)], [(0, 1)]], 1)
    [(0, [(1, 0, 0)]), (1, [(1, 0, 0)])] = false := by decide

-- Reusing a tag cannot bypass the cross-job checks.
example : accepts (3, [[(1, 2)], [(1, 2)]], 2)
    [(0, [(2, 0, 1)]), (0, [(2, 0, 1)])] = false := by decide

example : accepts (3, [[(1, 2)], [(1, 2)]], 2)
    [(0, [(2, 0, 1)]), (1, [(2, 1, 2)])] = true := by decide

example : accepts (3, [], 1) [] = true := by decide
example : accepts (3, [[]], 1) [(0, [])] = false := by decide
example : verify ([true], []) = false := by decide
example : verify (bitEncode ((3, [], 1) : JobShopSchedulingInstance), [true]) = false := by decide

end MetaMathlibExt.Complexity.NPComplete.ThreeProcessorJobShopTwoTasks
