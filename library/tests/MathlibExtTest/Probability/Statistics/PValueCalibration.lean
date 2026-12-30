/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.PValueCalibration
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum

/-!
# Tests for the calibration of p-values

Exact values at the p-value $p = 1/20$ and the prior null probability $1/2$:

* in the beta-uniform two-groups model, the local false discovery rate is above $7/25$ for every
  shape $a > 0$, and the shape $1/\ln 20$ attains the bound;
* the shape $1/\ln 20$ is at most $1$;
* in a two-groups model with null density $1$ on $(0, 1]$ and an alternative density nonincreasing
  on $(0, 1]$, the local false discovery rate is at least $1/21$.

The last example assumes a two-groups model with prior null probability $1/2$, null density $1$ on
$(0, 1]$ and an alternative density nonincreasing on $(0, 1]$, and the first example a shape
$a > 0$; every other hypothesis is proved.
-/

namespace MathlibExtTest.Probability.Statistics.PValueCalibration

open MathlibExt.Probability.Statistics.PValueCalibration
open MathlibExt.Probability.Statistics.TwoGroupsTesting
open MathlibExt.Probability.Statistics.BetaUniformMixture

-- `e ln 20 > 8`, from `e > 2.7182818283`, `ln 2 > 0.6931471803` and `ln (5/4) ≥ 1/5`.
private theorem exp_mul_log_twenty : 8 < Real.exp 1 * Real.log 20 := by
  have h2 := Real.log_two_gt_d9
  have he := Real.exp_one_gt_d9
  have h54 : 1 / 5 ≤ Real.log (5 / 4) := by
    have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 5 / 4 by norm_num)
    norm_num at this ⊢
    linarith
  have h20 : Real.log 20 = 4 * Real.log 2 + Real.log (5 / 4) := by
    rw [show (20 : ℝ) = 2 ^ 4 * (5 / 4) by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]
    norm_num
  rw [h20]
  nlinarith

-- `B(1/20) = 20/(e ln 20)`.
private theorem calibration_twentieth :
    -1 / (Real.exp 1 * (1 / 20) * Real.log (1 / 20)) = 20 / (Real.exp 1 * Real.log 20) := by
  rw [one_div, Real.log_inv]
  field_simp

/-- At the p-value $1/20$ and the prior null probability $1/2$, the local false discovery rate of
the beta-uniform two-groups model is above $7/25$ for every shape $a > 0$. -/
example (a : ℝ) (ha : 0 < a) :
    7 / 25 < (bumModel (1 / 2) a (by norm_num) (by norm_num) ha).localFdr (1 / 20) := by
  have h := (localFdr_bumModel_ge (lam := 1 / 2) (by norm_num) (by norm_num) ha
    (p := 1 / 20) (by norm_num) (by norm_num)).1
  rw [calibration_twentieth] at h
  refine lt_of_lt_of_le ?_ h
  have hpos : 0 < Real.exp 1 * Real.log 20 := by linarith [exp_mul_log_twenty]
  rw [lt_div_iff₀ (by positivity)]
  have : 20 / (Real.exp 1 * Real.log 20) < 5 / 2 := by
    rw [div_lt_iff₀ hpos]
    linarith [exp_mul_log_twenty]
  nlinarith

/-- At the p-value $1/20$ and the prior null probability $1/2$, the shape $1/\ln 20$ attains the
bound of the beta-uniform two-groups model, and it is at most $1$. -/
example :
    (bumModel (1 / 2) (1 / Real.log 20) (by norm_num) (by norm_num)
        (by have := Real.log_pos (show (1 : ℝ) < 20 by norm_num); positivity)).localFdr (1 / 20) =
      1 / 2 / (1 / 2 + (1 - 1 / 2) * (20 / (Real.exp 1 * Real.log 20))) ∧
    1 / Real.log 20 ≤ 1 := by
  have hl : -1 / Real.log (1 / 20) = 1 / Real.log 20 := by
    rw [one_div (20 : ℝ), Real.log_inv, div_neg, neg_div, neg_neg]
  have hpos : 0 < 1 / Real.log 20 := by
    have := Real.log_pos (show (1 : ℝ) < 20 by norm_num)
    positivity
  have h := (localFdr_bumModel_ge (lam := 1 / 2) (by norm_num) (by norm_num) hpos
    (p := 1 / 20) (by norm_num) (by norm_num)).2
  rw [calibration_twentieth] at h
  refine ⟨h.2 hl.symm, ?_⟩
  have := (mul_rpow_le_calibration (p := 1 / 20) (by norm_num) (by norm_num) 1).2.2.2
  rw [← hl]
  refine this.2 ?_
  rw [Real.exp_neg]
  have he := Real.exp_one_lt_d9
  rw [one_div, inv_le_inv₀ (by norm_num) (Real.exp_pos 1)]
  linarith

/-- For a two-groups model with prior null probability $1/2$, null density $1$ on $(0, 1]$ and an
alternative density nonincreasing on $(0, 1]$, the local false discovery rate at $1/20$ is at least
$1/21$. -/
example (M : TwoGroupsModel) (hπ : M.π₀ = 1 / 2) (hf₀ : ∀ x ∈ Set.Ioc (0 : ℝ) 1, M.f₀ x = 1)
    (hanti : AntitoneOn M.f₁ (Set.Ioc 0 1)) : 1 / 21 ≤ M.localFdr (1 / 20) := by
  have h := localFdr_ge_of_antitoneOn M hf₀ hanti (p := 1 / 20) ⟨by norm_num, by norm_num⟩
  rw [hπ] at h
  norm_num at h ⊢
  exact h

end MathlibExtTest.Probability.Statistics.PValueCalibration
