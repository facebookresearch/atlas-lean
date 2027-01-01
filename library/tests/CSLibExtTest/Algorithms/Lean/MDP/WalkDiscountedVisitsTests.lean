/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.WalkDiscountedVisits
import Mathlib.Tactic.NormNum

/-!
# Tests for the discounted visits of a random walk on the integers

* For the fair walk with discount $4/5$, the start receives $1/3$ of the visits and each
  of the states $1$ and $-1$ receives $1/6$.
* With discount $0$ the visits are the point mass at the start, for every $p$.
* The walk that moves up with probability $1$ has the visits $(1 - \gamma)\gamma^x$ at $x \ge 0$
  and none below the start.
* With $p = 9/10$, state $1$ receives nine times the visits of state $-1$ and fewer than the
  start, for every discount.

The example with discount $0$ assumes $0 \le p \le 1$, and the last two examples
$0 \le \gamma < 1$; every other hypothesis is proved.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.WalkVisits

open Cslib.Algorithms.Lean.MarkovDecision.WalkVisits

-- the root for the fair walk with discount `4 / 5`
private lemma root_fair : (3 / 5 : ℝ) = √(1 - 4 * (4 / 5) ^ 2 * (1 / 2) * (1 - 1 / 2)) := by
  rw [show (1 : ℝ) - 4 * (4 / 5) ^ 2 * (1 / 2) * (1 - 1 / 2) = (3 / 5) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

/-- For the fair walk with discount $4/5$, the start receives $1/3$ of the visits and each
of the states $1$ and $-1$ receives $1/6$. -/
example : discountedVisits (1 / 2) (4 / 5) 0 = 1 / 3 ∧ discountedVisits (1 / 2) (4 / 5) 1 = 1 / 6 ∧
    discountedVisits (1 / 2) (4 / 5) (-1) = 1 / 6 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    rw [discountedVisits_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) root_fair] <;>
    norm_num

-- the root for discount `0`
private lemma root_zero (p : ℝ) : (1 : ℝ) = √(1 - 4 * 0 ^ 2 * p * (1 - p)) := by simp

/-- With discount $0$ the visits are the point mass at the start. -/
example {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : ℤ) :
    discountedVisits p 0 x = if x = 0 then 1 else 0 := by
  rw [discountedVisits_eq hp0 hp1 le_rfl (by norm_num) (root_zero p)]
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have : x.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hx
    split_ifs <;> simp [zero_pow this]

-- the root for the walk that moves up with probability 1
private lemma root_up (γ : ℝ) : (1 : ℝ) = √(1 - 4 * γ ^ 2 * 1 * (1 - 1)) := by simp

/-- The walk that moves up with probability $1$ has the visits $(1 - \gamma)\gamma^n$ at
$n \ge 0$ and none at $-n - 1$. -/
example {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (n : ℕ) :
    discountedVisits 1 γ n = (1 - γ) * γ ^ n ∧ discountedVisits 1 γ (-(n + 1 : ℕ)) = 0 := by
  constructor
  · rw [discountedVisits_eq (p := 1) zero_le_one le_rfl hγ0 hγ1 (root_up γ)]
    norm_num
  · rw [discountedVisits_eq (p := 1) zero_le_one le_rfl hγ0 hγ1 (root_up γ)]
    have : ¬ (0 : ℤ) ≤ -((n + 1 : ℕ) : ℤ) := by omega
    have hn : (-((n + 1 : ℕ) : ℤ)).natAbs ≠ 0 := by omega
    rw [ite_eq_right_iff.2 (fun h => absurd h this), sub_self, mul_zero, zero_div, zero_pow hn,
      mul_zero]

/-- With $p = 9/10$, state $1$ receives nine times the visits of state $-1$ and fewer than the
start. -/
example {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    discountedVisits (9 / 10) γ 1 = 9 * discountedVisits (9 / 10) γ (-1) ∧
      discountedVisits (9 / 10) γ 1 < discountedVisits (9 / 10) γ 0 := by
  constructor
  · have h := pow_mul_discountedVisits (p := 9 / 10) (by norm_num) (by norm_num) hγ0 hγ1 1
    norm_num at h
    linarith
  · exact discountedVisits_lt_start (by norm_num) (by norm_num) hγ0 hγ1 one_ne_zero

end CSLibExtTest.Algorithms.Lean.MDP.WalkVisits
