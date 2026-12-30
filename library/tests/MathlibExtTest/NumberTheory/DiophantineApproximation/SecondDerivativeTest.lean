/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DiophantineApproximation.SecondDerivativeTest
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

open MetaMathlibExt

-- A quadratic phase of either sign attains the second-derivative threshold everywhere.
example {a b : ℤ} (hab : a < b) {c : ℝ} (hc : c ≠ 0) :
    ‖∑ n ∈ Finset.Icc a b, Complex.exp (2 * Real.pi * Complex.I *
      ((c * (n : ℝ) ^ 2 : ℝ) : ℂ))‖ ≤
        (|2 * c * b - 2 * c * a| + 2) * (4 / Real.sqrt |2 * c| + 3) := by
  have he : deriv (fun x : ℝ ↦ c * x ^ 2) = fun x ↦ 2 * c * x := by
    ext x
    rw [deriv_const_mul_field, deriv_pow_field]
    norm_num
    ring
  have h := norm_sum_exp_two_pi_I_le_of_iteratedDeriv_two hab
    (f := fun x ↦ c * x ^ 2) (by fun_prop) (abs_pos.mpr (mul_ne_zero two_ne_zero hc)) (by
      rw [he]
      rcases le_total 0 (2 * c) with h | h
      · left; intro t _; rw [deriv_const_mul_id, abs_of_nonneg h]
      · right; intro t _; rw [deriv_const_mul_id, abs_of_nonpos h, neg_neg])
  rw [he] at h
  exact h

-- The slope lies exactly halfway between -1 and 0.
example {a b : ℤ} (hab : a ≤ b) :
    ‖∑ n ∈ Finset.Icc a b, Complex.exp (2 * Real.pi * Complex.I *
      ((-1 / 2 * (n : ℝ) : ℝ) : ℂ))‖ ≤ 5 := by
  have h : deriv (fun x : ℝ => -1 / 2 * x) = fun _ => -1 / 2 := by
    ext
    rw [deriv_const_mul_id]
  have ht := norm_sum_away (k := -1) hab (by norm_num : (0 : ℝ) < 1 / 2)
    (f := fun x : ℝ => -1 / 2 * x) (by fun_prop) (by rw [h]; exact monotoneOn_const)
    (by rw [h]; norm_num) (by rw [h]; norm_num)
  norm_num at ht ⊢
  exact ht
