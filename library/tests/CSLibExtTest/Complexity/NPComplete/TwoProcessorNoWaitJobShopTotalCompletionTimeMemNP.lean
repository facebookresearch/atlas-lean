/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TwoProcessorNoWaitJobShopTotalCompletionTimeMemNP

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorNoWaitJobShopTotalCompletionTime

example : twoProcessorNoWaitJobShopTotalCompletionTimeDec ∈ Cslib.Complexity.NP :=
  twoProcessorNoWaitJobShopTotalCompletionTime_mem_NP

-- A zero-length first task and a unit second task may start together on different processors.
example : check (2, [[(0, 1), (1, 2)]], 1) ([0, 1, 2], [0, 1], [[0, 0, 1]]) := by
  simp [check, checkJob, Walk, machine, cell, row, time, List.getD_eq_getElem?_getD]

-- Omitting the second position's successor must not hide the job's completion time.
example : ¬ check (2, [[(0, 1), (1, 2)]], 1) ([0, 1], [0, 1], [[0, 0, 1]]) := by
  simp [check, checkJob, Walk, machine, cell, row, time, List.getD_eq_getElem?_getD]

-- Even two zero-length tasks on the same processor cannot share a start.
example : ¬ check (2, [[(0, 1)], [(0, 1)]], 1) ([0, 1, 2], [0, 0, 0], [[0, 0], [0, 0]]) := by
  simp [check, checkJob, Walk, machine, cell, row, time, List.getD_eq_getElem?_getD]

-- An incorrect prefix sum cannot make the two completion times fit a bound of one.
example : ¬ check (2, [[(1, 1)], [(1, 2)]], 1) ([0, 1, 2], [0, 1, 1], [[0, 1], [0, 1]]) := by
  simp [check, checkJob, Walk, machine, cell, row, time, List.getD_eq_getElem?_getD]

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorNoWaitJobShopTotalCompletionTime
