/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Online.RemovableKnapsack
import Mathlib.Tactic.NormNum

/-!
# Tests for online knapsack with and without removal

* Without removal, the rule that takes every item that fits holds $1/10$ of the items $1/10$ and
  $1$, against the best value $1$.
* With removal, the rule that keeps the largest item holds $0.618$ of the items $0.618$, $0.392$ and
  $0.608$, whose last two fill the knapsack.
* With removal, the rule that keeps the newest item holds $0.392$ of the items $0.618$ and $0.392$,
  against $0.618$.

The examples have no hypothesis.
-/

namespace CSLibExtTest.Algorithms.Lean.Online.RemovableKnapsack

open Finset Cslib.Algorithms.Lean.Online.RemovableKnapsack

/-- The rule that takes every new item. -/
noncomputable def takeAll : Rule := fun past H _ => insert past.length H

/-- The rule that keeps the new item alone when it is larger than every held item. -/
noncomputable def keepLargest : Rule := fun past H x =>
  if ∀ i ∈ H, past.getD i 0 < x then {past.length} else H

/-- The rule that keeps the newest item alone. -/
noncomputable def keepNewest : Rule := fun past _ _ => {past.length}

/-- Without removal, the rule that takes every item that fits holds $1/10$ of the items $1/10$ and
$1$, against the best value $1$. -/
example : value false takeAll [1 / 10, 1] = 1 / 10 := by
  norm_num [value, run, takeAll]

/-- With removal, the rule that keeps the largest item holds $0.618$ of the items $0.618$, $0.392$
and $0.608$, whose last two fill the knapsack. -/
example : value true keepLargest [0.618, 0.392, 0.608] = 0.618 ∧
    ∑ i ∈ ({1, 2} : Finset ℕ), [(0.618 : ℝ), 0.392, 0.608].getD i 0 = 1 := by
  constructor
  · norm_num [value, run, keepLargest]
  · norm_num

/-- With removal, the rule that keeps the newest item holds $0.392$ of the items $0.618$ and
$0.392$, against $0.618$. -/
example : value true keepNewest [0.618, 0.392] = 0.392 := by
  norm_num [value, run, keepNewest]

end CSLibExtTest.Algorithms.Lean.Online.RemovableKnapsack
