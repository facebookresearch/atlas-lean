/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Calculus.IntervalMinimizer
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

/-!
# Tests for minimizers on a closed interval

The module adds no definitions. The examples use the interval `[1, 3]`, the slope `A = 2` and the
three offsets `c = 10`, `c = 0` and `c = 3`, whose stationary points `c / A = 5`, `0` and `3 / 2`
lie above, below and inside the interval, so the projection is `3`, `1` and `3 / 2`. The function
`g w = (w - 5) ^ 2` attains its minimum over `[1, 3]` at `3` with derivative `2 * 3 - 10 = -4`,
and the variational inequality fails at the interior point `2` for `c = 10`.
-/

set_option autoImplicit false

open Set

namespace MathlibExtTest.Analysis.Calculus.IntervalMinimizer

open MathlibExt.Analysis.Calculus.IntervalMinimizer

/-- **A minimizer at the right end.** `g w = (w - 5) ^ 2` attains its minimum over `[1, 3]` at
`3`.

Source: O. Zakary, M. Rachik and I. Elmouki, Int. J. Dyn. Control 5 (2017), 917–930, proof of
Theorem 3.2.2, doi:10.1007/s40435-016-0233-2. -/
theorem isMinOn_sq_sub_five : IsMinOn (fun w : ℝ => (w - 5) ^ 2) (Icc 1 3) 3 := by
  intro w ⟨h1, h3⟩
  simp only [Set.mem_ofPred_eq]
  nlinarith

/-- **Derivative of the test function.** `g w = (w - 5) ^ 2` has derivative `2 * 3 - 10` at `3`.

Source: O. Zakary, M. Rachik and I. Elmouki, Int. J. Dyn. Control 5 (2017), 917–930, proof of
Theorem 3.2.2, doi:10.1007/s40435-016-0233-2. -/
theorem hasDerivAt_sq_sub_five : HasDerivAt (fun w : ℝ => (w - 5) ^ 2) (2 * 3 - 10) 3 := by
  have h := ((hasDerivAt_id' (3 : ℝ)).sub_const 5).pow 2
  convert h using 1
  norm_num

/-- The first-order condition at `3`: `-4 * (w - 3) ≥ 0` on `[1, 3]`, here at `w = 1`. -/
example : 0 ≤ (2 * 3 - 10 : ℝ) * (1 - 3) :=
  mul_sub_nonneg_of_isMinOn_Icc (by norm_num) isMinOn_sq_sub_five hasDerivAt_sq_sub_five
    (by norm_num)

/-- The minimizer `3` is the projection of `10 / 2 = 5` onto `[1, 3]`. -/
example : (3 : ℝ) = min (max 1 (10 / 2)) 3 :=
  eq_min_max_div_of_isMinOn_Icc (by norm_num) (by norm_num) isMinOn_sq_sub_five
    hasDerivAt_sq_sub_five

/-- A stationary point above the interval projects to the right end. -/
example : min (max (1 : ℝ) (10 / 2)) 3 = 3 := by norm_num

/-- A stationary point below the interval projects to the left end. -/
example : min (max (1 : ℝ) (0 / 2)) 3 = 1 := by norm_num

/-- A stationary point inside the interval is its own projection. -/
example : min (max (1 : ℝ) (3 / 2)) 3 = 3 / 2 := by norm_num

/-- The interior point `3 / 2` satisfies the variational inequality for `c = 3`, so it is the
projection. -/
example : (3 / 2 : ℝ) = min (max 1 (3 / 2)) 3 :=
  eq_min_max_div_of_forall_mul_sub_nonneg (A := 2) (c := 3) (by norm_num) (by norm_num)
    fun w _ => by norm_num

/-- The left end `1` satisfies the variational inequality for `c = 0`. -/
example : (1 : ℝ) = min (max 1 (0 / 2)) 3 :=
  eq_min_max_div_of_forall_mul_sub_nonneg (A := 2) (c := 0) (by norm_num) (by norm_num)
    fun w hw => by nlinarith [hw.1]

/-- The projection `3` of `5` satisfies the variational inequality at `w = 1`. -/
example : 0 ≤ (2 * min (max 1 (10 / 2)) 3 - 10 : ℝ) * (1 - min (max 1 (10 / 2)) 3) :=
  forall_mul_sub_nonneg_min_max_div (by norm_num) (by norm_num) 1 (by norm_num)

/-- The projection `3 / 2` of `3 / 2` satisfies the variational inequality at `w = 3`. -/
example : 0 ≤ (2 * min (max 1 (3 / 2)) 3 - 3 : ℝ) * (3 - min (max 1 (3 / 2)) 3) :=
  forall_mul_sub_nonneg_min_max_div (by norm_num) (by norm_num) 3 (by norm_num)

/-- The interior point `2` violates the variational inequality for `c = 10` at `w = 3`. -/
example : ¬ (0 ≤ (2 * 2 - 10 : ℝ) * (3 - 2)) := by norm_num

end MathlibExtTest.Analysis.Calculus.IntervalMinimizer
