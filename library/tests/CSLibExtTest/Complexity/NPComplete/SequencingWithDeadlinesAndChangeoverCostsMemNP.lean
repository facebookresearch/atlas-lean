/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.SequencingWithDeadlinesAndChangeoverCostsMemNP

/-! # Checks of the sequencing verifier on concrete schedules -/

namespace MetaMathlibExt.Complexity.NPComplete.SequencingWithDeadlinesAndChangeoverCosts

open MetaMathlibExt.BitstringEncoding (bitEncode)

example : sequencingWithDeadlinesAndChangeoverCostsDec ∈ Cslib.Complexity.NP :=
  sequencingWithDeadlinesAndChangeoverCosts_mem_NP

-- With no tasks, there are no charges, even when no compilers are available.
example : verify (bitEncode ((([], []), 0) : Instance), bitEncode ((0, [], [], []) : Cert)) =
    true := by decide +kernel

private def jobs : Instance := (([2, 5], [(1, 3, 0), (1, 1, 1)]), 2)

-- Task 1 runs first. Despite an idle gap, task 0 pays the incoming cost 2. The cumulative
-- charges follow index order, not execution order.
example : verify (bitEncode jobs, bitEncode ((2, [0, 1], [(2, 3), (0, 1)], [2, 2]) : Cert)) =
    true := by decide +kernel

-- Omitting the changeover is not allowed.
example : verify (bitEncode jobs, bitEncode ((2, [0, 1], [(2, 3), (0, 1)], [0, 0]) : Cert)) =
    false := by decide +kernel

-- Repeating the first index cannot hide the second task.
example : verify (bitEncode jobs, bitEncode ((2, [0, 0], [(2, 3), (0, 1)], [0, 0]) : Cert)) =
    false := by decide +kernel

-- Equal starts violate injectivity even with no charges claimed.
example : verify (bitEncode jobs, bitEncode ((2, [0, 1], [(0, 1), (0, 1)], [0, 0]) : Cert)) =
    false := by decide +kernel

-- Only the direct predecessor counts: switching into compiler 1 costs 5 once, not twice.
example : verify (bitEncode ((([2, 5], [(1, 1, 0), (1, 2, 1), (1, 3, 1)]), 5) : Instance),
    bitEncode ((3, [0, 1, 2], [(0, 1), (1, 2), (2, 3)], [0, 5, 5]) : Cert)) = true := by
  decide +kernel

-- A correctly recorded changeover can still exceed the budget.
example : verify (bitEncode ((jobs.1, 1) : Instance),
    bitEncode ((2, [0, 1], [(2, 3), (0, 1)], [2, 2]) : Cert)) = false := by decide +kernel

example : verify ([], bitEncode ((0, [], [], []) : Cert)) = false := by decide +kernel

end MetaMathlibExt.Complexity.NPComplete.SequencingWithDeadlinesAndChangeoverCosts
