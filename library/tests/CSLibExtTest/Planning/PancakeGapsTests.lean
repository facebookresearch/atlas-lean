/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Planning.PancakeGaps

/-!
# Tests for the gap heuristic for sorting pancakes

* The stack $(3, 1, 2)$ has $2$ gaps, and the flip of length $3$ turns it into $(2, 1, 3)$, with
  $1$ gap.
* The sorted stack $(1, 2, 3, 4)$ has no gap.
* The stack $(2, 4, 1, 3)$ of $4$ pancakes is sorted with at most $5$ flips.
* The stack $(1, 3, 2)$ has $2$ gaps and needs $3$ flips.

No example assumes a hypothesis.
-/

namespace CSLibExtTest.Planning.PancakeGaps

open Cslib.Planning.PancakeGaps MetaMathlibExt.Complexity.NPComplete

/-- The stack $(3, 1, 2)$ has $2$ gaps, and its flip of length $3$, the stack $(2, 1, 3)$, has
$1$ gap. -/
example : gaps [3, 1, 2] = 2 ∧ PancakeFlipping.flip 3 [3, 1, 2] = [2, 1, 3] ∧
    gaps [2, 1, 3] = 1 := by
  decide

/-- The sorted stack $(1, 2, 3, 4)$ has no gap. -/
example : gaps (List.range' 1 4) = 0 :=
  (gaps_le_optimalCost []).2.1 4

/-- The stack $(2, 4, 1, 3)$ of $4$ pancakes is sorted with at most $2 \cdot 4 - 3 = 5$ flips. -/
example : PancakeFlipping.PancakeFlippingFeasible ([2, 4, 1, 3], 5) :=
  (optimalCost_le_two_mul_sub_three [2, 4, 1, 3] (by decide)).1

/-- The stack $(1, 3, 2)$ has $2$ gaps and needs $3$ flips. -/
example : gaps [1, 3, 2] = 2 ∧ (pancakeProblem [1, 3, 2]).optimalCost [1, 3, 2] = 3 :=
  gaps_one_three_two

end CSLibExtTest.Planning.PancakeGaps
