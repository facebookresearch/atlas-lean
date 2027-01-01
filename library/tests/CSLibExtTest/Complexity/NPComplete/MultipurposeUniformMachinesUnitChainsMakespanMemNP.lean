/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MultipurposeUniformMachinesUnitChainsMakespanMemNP

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeUniformMachinesUnitChainsMakespan

example : multipurposeUniformMachinesUnitChainsMakespanDec ∈ Cslib.Complexity.NP :=
  multipurposeUniformMachinesUnitChainsMakespan_mem_NP

-- Arcs must name jobs, even when the table represents the empty relation.
example : graphCheck 0 [] [] = true := by decide
example : graphCheck 1 [(0, 1)] [] = false := by decide

-- A redundant arc does not create a second immediate successor.
private def paths : Table := [[false, true, true], [false, false, true], [false, false, false]]

example : graphCheck 3 [(0, 1), (1, 2), (0, 2)] paths = true := by decide

-- Omitting a path or claiming a nonexistent one fails the last-arc equation.
example : graphCheck 3 [(0, 1), (1, 2)] [[false, true], [false, false, true]] = false := by decide
example : graphCheck 3 [(0, 1)] paths = false := by decide

-- Even the correct reachability table fails for a cycle or a fork.
example : graphCheck 2 [(0, 1), (1, 0)] [[true, true], [true, true]] = false := by decide
example : graphCheck 3 [(0, 1), (0, 2)] [[false, true, true]] = false := by decide
example : graphCheck 3 [(0, 2), (1, 2)] [[false, false, true], [false, false, true]] = false := by
  decide

-- A chain across speeds 3/2 and 3 fits exactly at the deadline of one time unit.
private def chain : Input := (((2, [[(1, [1])], [(1, [2])]], 1), [(0, 1)]), [(3, 2), (3, 1)])

-- Certificate order need not be job order.
example : verify (chain, [[false, true]], 3, [((1, 1), 2, 3), ((0, 0), 0, 2)]) = true := by decide

-- One tick is insufficient for the first job.
example : scheduleCheck chain 3 [((0, 0), 0, 1), ((1, 1), 2, 3)] ≠ true := by decide

-- Parallel use of different machines still has to respect the arc.
example : scheduleCheck chain 3 [((0, 0), 0, 2), ((1, 1), 1, 2)] ≠ true := by decide

-- A duplicate cannot replace a missing job.
example : scheduleCheck chain 3 [((0, 0), 0, 2), ((0, 0), 0, 2)] ≠ true := by decide

-- Even without an arc, two distinct jobs cannot occupy the same machine together.
example : scheduleCheck (((1, [[(1, [1])], [(1, [1])]], 1), []), [(2, 1)]) 2
    [((0, 0), 0, 1), ((1, 0), 0, 1)] ≠ true := by decide

-- A malformed speed is rejected even on an idle machine.
example : scheduleCheck (((1, [], 0), []), [(1, 0)]) 1 [] ≠ true := by decide

-- The schedule part accepts an empty job list, but not a zero tick scale.
example : scheduleCheck (((1, [], 0), []), [(1, 1)]) 1 [] = true := by decide
example : scheduleCheck (((1, [], 0), []), [(1, 1)]) 0 [] ≠ true := by decide

end MetaMathlibExt.Complexity.NPComplete.MultipurposeUniformMachinesUnitChainsMakespan
