/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Planning.IterativeDeepeningOverhead

/-!
# Tests for the overhead of iterative deepening

* The closed form at `b = 3`, `d = 2`: `2 ^ 2 * (3 + 2 * 3 + 9) + 4 * 3 = 3 ^ 4 + 3`.
* Binary branching: `N + d + 3 ≤ 2 ^ (d + 2)`, so at most `4 * 2 ^ d` nodes.
* Unit branching: the bound at `d = 3` is `10 = 4 * 5 / 2`; for `b = 1` the bound is quadratic in
  `d`.
-/

namespace CSLibExtTest.Planning.IterativeDeepeningOverhead

open Finset Cslib.Planning.DeterministicSearch Cslib.Planning.DeterministicSearch.IterativeDeepening

-- The closed form at `b = 3`, `d = 2`.
example : ((3 : ℤ) - 1) ^ 2 * ((∑ i ∈ range (2 + 1), (2 + 1 - i) * 3 ^ i : ℕ) : ℤ) + (2 + 2) * 3 =
    (3 : ℤ) ^ (2 + 2) + 2 + 1 := by
  have h := budget_closed_form 3 2
  push_cast at h ⊢
  exact h

-- Binary branching: `N + d + 3 ≤ 2 ^ (d + 2)`.
example {State : Type*} (P : Problem State) (actions : ∀ s, FinEnum (P.Action s)) {d cap : ℕ}
    (hbranch : ∀ s, (actions s).card ≤ 2) (hcap : d ≤ cap) (q : P.Solution P.initial)
    (hq : q.1.length = d) (hmin : ∀ r : P.Solution P.initial, d ≤ r.1.length) :
    (search P actions cap).2 + d + 3 ≤ 2 ^ (d + 2) := by
  have h := (search_overhead_le P actions hbranch hcap q hq hmin).1
  push_cast at h
  have h' : ((search P actions cap).2 : ℤ) + d + 3 ≤ 2 ^ (d + 2) := by linarith
  exact_mod_cast h'

-- Unit branching: the bound at `d = 3` is `10`.
example : (∑ i ∈ range (3 + 1), (3 + 1 - i) * 1 ^ i) = 10 := by decide

end CSLibExtTest.Planning.IterativeDeepeningOverhead
