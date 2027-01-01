/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Integration.ExponentialIntervalMoments

open Real ExponentialIntervalMoments

-- First part of Lebl II, Exercise 9.1.4, p. 68: evaluate the parameter integral, including zero.
example (t : ℝ) : (∫ x in (0 : ℝ)..1, exp (t * x)) = if t = 0 then 1 else (exp t - 1) / t := by
  split_ifs with ht
  · simp [ht]
  · apply (eq_div_iff ht).mpr
    rw [mul_comm, intervalIntegral.mul_integral_comp_mul_left]; simp

-- At t=0 the first parameter derivative is 1/2; direct quotient evaluation would divide by zero.
example : HasDerivAt (fun t : ℝ => ∫ x in (0 : ℝ)..1, exp (t * x)) (1 / 2) 0 := by
  convert hasDerivAt_moment 0 0 using 1 <;> norm_num

-- The recurrence at parameter zero recovers the unweighted monomial integral.
example : 5 * (∫ x in (0 : ℝ)..1, x ^ 4) = 1 := by
  have h := moment_recurrence 4 0
  norm_num only [Nat.cast_ofNat, zero_mul, zero_add, exp_zero, mul_one] at h
  exact h

-- A negative parameter also satisfies the recurrence.
example : -(∫ x in (0 : ℝ)..1, x ^ 2 * exp (-x)) + 2 * (∫ x in (0 : ℝ)..1, x * exp (-x)) =
    exp (-1) := by
  have h := moment_recurrence 1 (-1)
  norm_num only [Nat.cast_one, neg_one_mul, pow_one] at h
  exact h

-- The finite sum in degree three gives a nontrivial closed value.
example : (∫ x in (0 : ℝ)..1, x ^ 3 * exp x) = 6 - 2 * exp 1 := by
  rw [moment_one_eq_sum]
  norm_num [Finset.sum_range_succ, Nat.factorial]; ring
