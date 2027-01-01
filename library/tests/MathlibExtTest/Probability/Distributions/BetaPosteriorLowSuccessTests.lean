/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Distributions.BetaPosteriorLowSuccess
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Tests for the Beta posterior's lower tail at low success counts

* For $y = 1/10$, $p = 9/10$, $\lambda = 2$ and $m = 1$, $R_\lambda = 729$, and the low counts add
  at most $(2/(e \cdot 9/10))^2 \cdot 729/728 \cdot e^{-j d_\lambda}$ to the mean of $G_s(y)$.
* For these values $d_\lambda > 1$.

The examples have no hypothesis.
-/

namespace MathlibExtTest.Probability.Distributions.BetaPosteriorLowSuccess

open Finset Real ProbabilityTheory MathlibExt.Probability.Distributions.BetaPosteriorLowSuccess

/-- For $y = 1/10$, $p = 9/10$, $\lambda = 2$ and $m = 1$, $R_\lambda = 729$. -/
example (j : ℕ) :
    ∑ s ∈ range (⌊j * (1 / 10 : ℝ)⌋₊ + 1),
      (j.choose s : ℝ) * (9 / 10) ^ s * (1 - 9 / 10) ^ (j - s) *
        (betaMeasure ((s : ℝ) + 1) (((j - s : ℕ) : ℝ) + 1)).real (Set.Iic (1 / 10)) ^ (1 : ℝ) ≤
      (2 / (exp 1 * (1 - 1 / 10) * 1)) ^ (2 : ℝ) * (729 / (729 - 1)) *
        exp (-(j * (1 / 10 * log ((1 / 10) ^ (2 : ℝ) / (9 / 10)) +
          (1 - 1 / 10) * log ((1 - 1 / 10) ^ (2 : ℝ) / (1 - 9 / 10))))) := by
  have hR : (9 / 10 : ℝ) * (1 - 1 / 10) ^ (2 : ℝ) / ((1 - 9 / 10) * (1 / 10) ^ (2 : ℝ)) = 729 := by
    rw [rpow_two, rpow_two]
    norm_num
  have h := sum_choose_mul_betaMeasure_rpow_le j (y := 1 / 10) (p := 9 / 10) (m := 1) (l := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [hR]; norm_num)
  rwa [hR] at h

/-- For these values $d_\lambda > 1$. -/
example : 1 < 1 / 10 * log ((1 / 10 : ℝ) ^ (2 : ℝ) / (9 / 10)) +
    (1 - 1 / 10) * log ((1 - 1 / 10 : ℝ) ^ (2 : ℝ) / (1 - 9 / 10)) := by
  rw [rpow_two, rpow_two]
  -- `9 log (81/10) - log 90 = log (8.1^9 / 90)` and `e^10 < 8.1^9 / 90`
  have he : exp 10 < (81 / 10 : ℝ) ^ 9 / 90 := by
    have h1 := exp_one_lt_d9
    have h10 : exp 10 = exp 1 ^ 10 := by rw [← exp_nat_mul]; norm_num
    rw [h10]
    calc exp 1 ^ 10 < (2.7182818286 : ℝ) ^ 10 := pow_lt_pow_left₀ h1 (exp_pos 1).le (by norm_num)
      _ < _ := by norm_num
  have hlog : 10 < log ((81 / 10 : ℝ) ^ 9 / 90) := by
    rw [lt_log_iff_exp_lt (by norm_num)]
    exact he
  rw [log_div (by norm_num) (by norm_num), log_pow] at hlog
  have e1 : log ((1 / 10 : ℝ) ^ 2 / (9 / 10)) = -log 90 := by
    rw [show (1 / 10 : ℝ) ^ 2 / (9 / 10) = 90⁻¹ by norm_num, log_inv]
  have e2 : log ((1 - 1 / 10 : ℝ) ^ 2 / (1 - 9 / 10)) = log (81 / 10) := by norm_num
  rw [e1, e2]
  push_cast at hlog
  linarith

end MathlibExtTest.Probability.Distributions.BetaPosteriorLowSuccess
