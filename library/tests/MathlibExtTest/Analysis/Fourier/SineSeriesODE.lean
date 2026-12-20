/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Fourier.SineSeriesODE
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries

open Real

/- Source: Jiří Lebl, *Basic Analysis II*, v6.3, Exercise 11.8.7(a), p. 206: if
`|a n| ≤ C / n ^ α` for `n ≥ 1` with `α > 1`, the sine series `∑ a n * sin (n * x)` is
continuous. This specializes the continuity half of the coefficient-decay regularity results of
§11.8; it is proved here directly by the Weierstrass M-test. -/
example {a : ℕ → ℝ} {C α : ℝ} (hα : 1 < α) (ha : ∀ n : ℕ, 1 ≤ n → |a n| ≤ C / (n : ℝ) ^ α) :
    Continuous fun x ↦ ∑' n : ℕ, a n * sin (n * x) := by
  have hA : Summable fun n ↦ |a n| := by
    refine Summable.of_norm_bounded_eventually_nat
      ((Real.summable_nat_rpow_inv.mpr hα).mul_left C) ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    rw [Real.norm_eq_abs, abs_abs, ← div_eq_mul_inv]
    exact ha n hn
  exact continuous_tsum (fun n ↦ by fun_prop) hA fun n x ↦ by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)

-- Coefficients `1 / n ^ 2` (`C = 1`, `α = 2`): the divided series solves the equation at `x = 1`.
example : deriv (deriv fun x ↦ ∑' n : ℕ,
      (1 / (n : ℝ) ^ (2 : ℝ)) / (2 - (n : ℝ) ^ 2) * sin (n * x)) 1 +
    2 * ∑' n : ℕ, (1 / (n : ℝ) ^ (2 : ℝ)) / (2 - (n : ℝ) ^ 2) * sin (n * 1) =
      ∑' n : ℕ, (1 / (n : ℝ) ^ (2 : ℝ)) * sin (n * 1) :=
  (FourierSineODE.contDiff_and_solves_sine_series (C := 1) (α := 2) (by norm_num) fun n _ ↦ by
    rw [abs_of_nonneg (by positivity), one_div]).2 1

-- A single mode `a₁ = 1`: the solution `sin x` (coefficient `1 / (2 - 1)`) is `C²`.
example : ContDiff ℝ 2 fun x ↦ ∑' n : ℕ,
    (if n = 1 then (1 : ℝ) else 0) / (2 - (n : ℝ) ^ 2) * sin (n * x) :=
  (FourierSineODE.contDiff_and_solves_sine_series (C := 1) (α := 2) (by norm_num)
    fun n hn ↦ by
      split_ifs with h
      · subst h; norm_num
      · simp only [abs_zero]; positivity).1
