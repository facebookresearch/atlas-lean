/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.SequencingToMinimizeMaximumCumulativeCostMemNP

/-!
# Tests of the cumulative-cost verifier
-/

namespace CSLibExtTest.Complexity.NPComplete.SequencingToMinimizeMaximumCumulativeCostMemNP

open MetaMathlibExt.Complexity.NPComplete.SequencingToMinimizeMaximumCumulativeCost

example : sequencingToMinimizeMaximumCumulativeCostDec ∈ Cslib.Complexity.NP :=
  sequencingToMinimizeMaximumCumulativeCost_mem_NP

-- A negative bound does not constrain the empty prefix.
example : check (([], [], (0, 1)), []) = true := by decide
example : check (([(0, 3), (2, 0)], [(0, 1)], (0, 1)), [0, 1]) = true := by decide

-- The final cost is zero in either order; the first prefix distinguishes them.
private def cancel : SequencingToMinimizeMaximumCumulativeCostInstance :=
  ([(2, 0), (0, 2)], [], (0, 0))

example : check (cancel, [0, 1]) = false := by decide
example : check (cancel, [1, 0]) = true := by decide

-- An expensive task cannot hide its cost by sharing a rank with a profitable task.
example : check (cancel, [1, 1]) = false := by decide

-- Even a cost-feasible order must respect every edge and reject invalid endpoints.
example : check ((cancel.1, [(0, 1)], (0, 0)), [1, 0]) = false := by decide
example : check ((cancel.1, [(2, 0)], (0, 0)), [1, 0]) = false := by decide

-- Increasing ranks alone do not certify transitivity of the listed relation.
private def free (e : List (ℕ × ℕ)) : SequencingToMinimizeMaximumCumulativeCostInstance :=
  ([(0, 0), (0, 0), (0, 0)], e, (0, 0))

example : check (free [(0, 1), (1, 2)], [0, 1, 2]) = false := by decide
example : check (free [(0, 1), (1, 2), (0, 2)], [0, 1, 2]) = true := by decide

-- A single task whose cost exceeds the bound fails.
example : check (([(1, 0)], [], (0, 0)), [0]) = false := by decide

-- A missing entry is read as rank `0`, so the empty list gives two tasks the same rank.
example : check (cancel, []) = false := by decide
example : check (cancel, [1]) = true := by decide

end CSLibExtTest.Complexity.NPComplete.SequencingToMinimizeMaximumCumulativeCostMemNP
