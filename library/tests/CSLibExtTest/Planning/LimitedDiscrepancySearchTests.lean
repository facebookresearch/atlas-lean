/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Planning.LimitedDiscrepancySearch
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for limited discrepancy search against depth-first search

* Depth $0$: the single leaf is visited at once. Depth $1$: depth-first search visits $1 + p$
  leaves on average.
* No error ($p = 0$): improved limited discrepancy search visits one leaf.
* For $0 \le p \le 1/2$, improved limited discrepancy search costs at most as much as depth-first
  search on average.
* Depth $20$ with error probability $1/20$: depth-first search visits $52429.75$ leaves on
  average and improved limited discrepancy search between $170$ and $171$. With error
  probability $1/10$: $104858.5$ against between $1622$ and $1623$.
-/

open Finset Cslib.Scheduling.SingleMachine Cslib.Planning.LimitedDiscrepancy

namespace CSLibExtTest.Planning.LimitedDiscrepancySearch

/-- With depth $0$ the single leaf is found at once, for every real $p$. -/
theorem expectedLeaves_depth_zero (p : ℝ) : expectedLeaves p (dfsOrder 0) = 1 := by
  rw [(expectedLeaves_dfsOrder p 0).2]
  norm_num

/-- With depth $1$ depth-first search visits $1 + p$ leaves on average, for every real $p$. -/
theorem expectedLeaves_depth_one (p : ℝ) : expectedLeaves p (dfsOrder 1) = 1 + p := by
  rw [(expectedLeaves_dfsOrder p 1).2]
  norm_num

/-- Without errors, improved limited discrepancy search visits only the goal. -/
theorem expectedLeaves_ilds_zero (d : ℕ) : expectedLeaves 0 (ildsOrder d) = 1 := by
  rw [expectedLeaves_of_pairwise 0 (isSchedule_ildsOrder d).1 (isSchedule_ildsOrder d).2,
    sum_range_succ']
  simp only [zero_pow (Nat.succ_ne_zero _), mul_zero, zero_mul, sum_const_zero, zero_add,
    pow_zero, Nat.choose_zero_right, Nat.cast_one, range_zero, sum_empty, mul_one, sub_zero,
    one_pow, one_mul, Nat.sub_zero]
  norm_num

/-- For $0 \le p \le 1/2$, improved limited discrepancy search visits at most
$1 + p(2^d - 1)$ leaves on average, the mean cost of depth-first search. -/
theorem ilds_le_dfs {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 2) (d : ℕ) :
    expectedLeaves p (ildsOrder d) ≤ 1 + p * (2 ^ d - 1) := by
  rw [← (expectedLeaves_dfsOrder p d).2]
  exact (expectedLeaves_le_of_pairwise hp0 hp (isSchedule_ildsOrder d).1
    (isSchedule_ildsOrder d).2).1 _ (expectedLeaves_dfsOrder p d).1

/-- Depth $20$, error probability $1/20$: depth-first search visits $52429.75$ leaves on
average. -/
theorem dfs_twenty_one_twentieth : expectedLeaves (1 / 20) (dfsOrder 20) = 52429.75 := by
  rw [(expectedLeaves_dfsOrder _ 20).2]
  norm_num

/-- Depth $20$, error probability $1/20$: improved limited discrepancy search visits between
$170$ and $171$ leaves on average. -/
theorem ilds_twenty_one_twentieth :
    170 < expectedLeaves (1 / 20) (ildsOrder 20) ∧
      expectedLeaves (1 / 20) (ildsOrder 20) < 171 := by
  rw [expectedLeaves_of_pairwise _ (isSchedule_ildsOrder 20).1 (isSchedule_ildsOrder 20).2]
  simp only [sum_range_succ, sum_range_zero]
  norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial]

/-- Depth $20$, error probability $1/10$: depth-first search visits $104858.5$ leaves on
average. -/
theorem dfs_twenty_one_tenth : expectedLeaves (1 / 10) (dfsOrder 20) = 104858.5 := by
  rw [(expectedLeaves_dfsOrder _ 20).2]
  norm_num

/-- Depth $20$, error probability $1/10$: improved limited discrepancy search visits between
$1622$ and $1623$ leaves on average. -/
theorem ilds_twenty_one_tenth :
    1622 < expectedLeaves (1 / 10) (ildsOrder 20) ∧
      expectedLeaves (1 / 10) (ildsOrder 20) < 1623 := by
  rw [expectedLeaves_of_pairwise _ (isSchedule_ildsOrder 20).1 (isSchedule_ildsOrder 20).2]
  simp only [sum_range_succ, sum_range_zero]
  norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial]

end CSLibExtTest.Planning.LimitedDiscrepancySearch
