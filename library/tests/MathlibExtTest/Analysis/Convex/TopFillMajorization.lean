/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Convex.TopFillMajorization
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-! # Tests for top filling and its majorization bounds -/

namespace MathlibExtTest.Analysis.Convex.TopFillMajorization

open Finset

-- Unit caps on three levels with budget `5 / 2`: the two top levels fill up and the bottom
-- level takes the remaining `1 / 2`.
example : topFill (fun _ => 1) 3 (5 / 2) 2 = 1 := by norm_num [topFill, min_def]

example : topFill (fun _ => 1) 3 (5 / 2) 1 = 1 := by norm_num [topFill, min_def]

example : topFill (fun _ => 1) 3 (5 / 2) 0 = 1 / 2 := by norm_num [topFill, min_def]

-- With no levels, and at a level at or above `n`, the profile is `0`.
example (c : ℕ → ℝ) (Q : ℝ) (v : ℕ) : topFill c 0 Q v = 0 := rfl

example (c : ℕ → ℝ) (Q : ℝ) : topFill c 3 Q 3 = 0 := by simp [topFill]

-- A budget beyond the total cap fills every level to its cap.
example :
    topFill (fun v => (v : ℝ) + 1) 2 10 0 = 1 ∧ topFill (fun v => (v : ℝ) + 1) 2 10 1 = 2 := by
  norm_num [topFill, min_def]

-- A budget of `0` leaves every level empty.
example : topFill (fun _ => 1) 2 0 0 = 0 ∧ topFill (fun _ => 1) 2 0 1 = 0 := by
  norm_num [topFill, min_def]

-- A negative budget is taken as it is, so feasibility asks for `0 ≤ Q`.
example : topFill (fun _ => 1) 1 (-1) 0 = -1 := by norm_num [topFill, min_def]

-- The profile of the first examples stays within the caps and the budget.
example (v : ℕ) : 0 ≤ topFill (fun _ => 1) 3 (5 / 2) v :=
  topFill_nonneg (fun _ _ => zero_le_one) (by norm_num) v

example (v : ℕ) (hv : v < 3) : topFill (fun _ => (1 : ℝ)) 3 (5 / 2) v ≤ 1 :=
  topFill_le _ hv _

example : ∑ v ∈ range 3, topFill (fun _ => 1) 3 (5 / 2) v ≤ 5 / 2 :=
  sum_topFill_le _ 3 (by norm_num)

-- The bottom level takes what the two levels above it leave.
example : topFill (fun _ => 1) 3 (5 / 2) 0 =
    min 1 (5 / 2 - ∑ u ∈ Ico 1 3, topFill (fun _ => 1) 3 (5 / 2) u) :=
  topFill_eq_min _ (by norm_num) _

-- The sum bound for `exp`, unit caps on three levels and budget `3 / 2`: the top-filled
-- profile is `(0, 1 / 2, 1)`.
example (s : ℕ → ℝ) (hs : ∀ v < 3, 0 ≤ s v ∧ s v ≤ 1) (hsQ : ∑ v ∈ range 3, s v ≤ 3 / 2) :
    ∑ v ∈ range 3, Real.exp (s v) ≤ Real.exp 0 + Real.exp (1 / 2) + Real.exp 1 := by
  have key := convexOn_exp.sum_le_sum_topFill (Real.exp_monotone.monotoneOn _)
    (a := fun _ => 0) (w := fun _ => 1) (c := fun _ => 1) monotoneOn_const monotoneOn_const
    monotoneOn_const (fun _ _ => zero_le_one) (fun _ _ => Set.mem_univ _)
    (fun _ _ => Set.mem_univ _) hs hsQ
  simp only [zero_add, one_mul] at key
  refine key.trans (le_of_eq ?_)
  norm_num [sum_range_succ, topFill, min_def]

-- The sum bound for `exp` with offsets `a v = v`, weights `w v = v + 1` and decreasing caps
-- `c v = 2 - v`, so that `w v * c v = 2` on both levels, and budget `2`: the top-filled
-- profile is `(1, 1)`, with loads `1` and `3`.
example (s : ℕ → ℝ) (hs : ∀ v < 2, 0 ≤ s v ∧ s v ≤ 2 - v) (hsQ : ∑ v ∈ range 2, s v ≤ 2) :
    ∑ v ∈ range 2, Real.exp (v + (v + 1) * s v) ≤ Real.exp 1 + Real.exp 3 := by
  have key := convexOn_exp.sum_le_sum_topFill (Real.exp_monotone.monotoneOn _)
    (a := fun v => (v : ℝ)) (w := fun v => (v : ℝ) + 1) (c := fun v => 2 - (v : ℝ))
    (Nat.mono_cast.monotoneOn _)
    (fun _ _ _ _ huv => by simpa using (Nat.cast_le (α := ℝ)).mpr huv)
    (fun u hu v hv huv => by
      simp only [Set.mem_Iio] at hu hv
      interval_cases u <;> interval_cases v <;> norm_num)
    (fun v _ => by show (0 : ℝ) ≤ (v : ℝ) + 1; positivity) (fun _ _ => Set.mem_univ _)
    (fun _ _ => Set.mem_univ _) hs hsQ
  refine key.trans (le_of_eq ?_)
  norm_num [sum_range_succ, topFill, min_def]

-- The product bound for `p = 4`, unit caps on two levels, budget `1` and weights `v`: the
-- top-filled profile is `(0, 1)`, with loads `0` and `1`.
example (s : ℕ → ℝ) (hs : ∀ v < 2, 0 ≤ s v ∧ s v ≤ 1) (hsQ : ∑ v ∈ range 2, s v ≤ 1) :
    ∏ v ∈ range 2, (4 : ℝ) / (4 - (0 + v * s v)) ≤ 4 / 3 := by
  have key := prod_div_sub_le_prod_div_sub_topFill (p := 4) (by norm_num)
    (a := fun _ => 0) (w := fun v => (v : ℝ)) (c := fun _ => 1) monotoneOn_const
    (Nat.mono_cast.monotoneOn _)
    (fun _ _ _ _ huv => by simpa using (Nat.cast_le (α := ℝ)).mpr huv)
    (fun v _ => Nat.cast_nonneg v) (fun v hv => by interval_cases v <;> norm_num) hs hsQ
  refine key.trans (le_of_eq ?_)
  norm_num [prod_range_succ, topFill, min_def]

end MathlibExtTest.Analysis.Convex.TopFillMajorization
