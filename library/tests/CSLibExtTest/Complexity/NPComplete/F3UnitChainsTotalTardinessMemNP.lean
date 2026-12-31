/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.F3UnitChainsTotalTardinessMemNP

/-! # Certificate checks for three-machine unit flow shops with total tardiness -/

namespace MetaMathlibExt.Complexity.NPComplete.F3UnitChainsTotalTardiness

open BitstringEncoding

example : f3UnitChainsTotalTardinessDec ∈ Cslib.Complexity.NP :=
  f3UnitChainsTotalTardiness_mem_NP

-- A pair of jobs finishing at 3 and 6 incurs charges 1 and 2.
private def chain (k : ℕ) : F3UnitChainsTotalTardinessInstance := ([2, 4], [(0, 1)], k)

private def witness := table (n := 2) fun j k => 3 * j.val + k.val

example : verify (chain 3) witness = true := by decide +kernel

example : verify (chain 2) witness = false := by decide +kernel

-- The same start times still respect both copies of the arc, but duplicates are forbidden.
example : verify ([2, 4], [(0, 1), (0, 1)], 3) witness = false := by decide +kernel

-- Distinct machines can be busy simultaneously; the precedence arc bars this pipeline.
private def pipeline := table (n := 2) fun j k => j.val + k.val

example : verify ([2, 4], [], 3) pipeline = true := by decide +kernel

example : verify (chain 3) pipeline = false := by decide +kernel

-- With no arcs, starting both jobs together still violates machine capacity.
example : verify ([2, 4], [], 3) [(0, 1, 2), (0, 1, 2)] = false := by decide +kernel

example : verify ([], [], 0) [] = true := by decide +kernel

example : bitDecode (α := F3UnitChainsTotalTardinessInstance) [true] = none := by decide +kernel

example : verify (chain 3) [] = false := by decide +kernel

-- An out-of-range source would satisfy the time comparison with the default row.
example : verify ([2, 4], [(2, 1)], 3) witness = false := by decide +kernel

private def threeJobs := witness ++ [(6, 7, 8)]

-- A third row must not disappear when the table is zipped with two due dates.
example : verify (chain 3) threeJobs = false := by decide +kernel

-- The same schedule respects every arc below, but only the first list forms a chain.
example : verify ([3, 6, 9], [(0, 1), (1, 2)], 0) threeJobs = true := by decide +kernel

example : verify ([3, 6, 9], [(0, 1), (0, 2)], 0) threeJobs = false := by decide +kernel

example : verify ([3, 6, 9], [(0, 2), (1, 2)], 0) threeJobs = false := by decide +kernel

end MetaMathlibExt.Complexity.NPComplete.F3UnitChainsTotalTardiness
