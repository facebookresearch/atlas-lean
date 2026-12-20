/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Comparing two univariate Gaussian likelihoods

The normalizing constants cannot be discarded when the variances differ.
-/

@[expose] public section

namespace ProbabilityTheory

open Real
open scoped NNReal

private theorem twice_log_normal (m x : ℝ) {v : ℝ≥0} (hv : 0 < v) :
    2 * log (gaussianPDFReal m v x) = -log (2 * π) - log v - (x - m) ^ 2 / v := by
  have hv' : 0 < (v : ℝ) := hv
  have h : 0 < 2 * π * (v : ℝ) := by positivity
  rw [gaussianPDFReal, log_mul (by positivity) (exp_pos _).ne', log_inv, log_exp,
    log_sqrt h.le, log_mul (by positivity) hv'.ne']
  ring

/-- At a real observation `x`, twice the difference of the log densities with means `a, b`
 and positive variances `v, w` is the log variance ratio `log (w / v)` plus the squared
 standardized residual for `b` minus the squared standardized residual for `a`.

Sources: derived from the normal densities in Burgess et al. (2020), Methods, Eqs. (5)–(8),
https://doi.org/10.1038/s41467-019-14156-4. -/
theorem two_mul_log_gaussianPDFReal_sub (a b x : ℝ) {v w : ℝ≥0} (hv : 0 < v) (hw : 0 < w) :
    2 * (log (gaussianPDFReal a v x) - log (gaussianPDFReal b w x)) =
      log ((w : ℝ) / v) + (x - b) ^ 2 / w - (x - a) ^ 2 / v := by
  rw [mul_sub, twice_log_normal a x hv, twice_log_normal b x hw,
    log_div (show (w : ℝ) ≠ 0 from ne_of_gt hw) (show (v : ℝ) ≠ 0 from ne_of_gt hv)]
  ring

/-- For real means `a, b`, observation `x`, and positive variances `v, w`, the `a, v` density
 is strictly larger exactly when its squared standardized residual is below that of `b, w`
 plus `log (w / v)`. Equality is not a strict preference.

Sources: derived from Burgess et al. (2020), Methods, Eqs. (5)–(8),
https://doi.org/10.1038/s41467-019-14156-4. -/
theorem gaussianPDFReal_lt_iff_standardized_sq (a b x : ℝ) {v w : ℝ≥0} (hv : 0 < v)
    (hw : 0 < w) :
    gaussianPDFReal b w x < gaussianPDFReal a v x ↔
      (x - a) ^ 2 / v < (x - b) ^ 2 / w + log ((w : ℝ) / v) := by
  rw [← log_lt_log_iff (gaussianPDFReal_pos _ _ _ hw.ne') (gaussianPDFReal_pos _ _ _ hv.ne')]
  have h := two_mul_log_gaussianPDFReal_sub a b x hv hw
  constructor <;> intro hlt <;> linarith

end ProbabilityTheory
