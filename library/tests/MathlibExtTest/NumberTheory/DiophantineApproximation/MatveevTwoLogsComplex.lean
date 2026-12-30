/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DiophantineApproximation.MatveevTwoLogsComplex

/-!
# Tests for Matveev's lower bound for two logarithms (complex case)

The bound in logarithmic form, and the bound for rational numbers, where `[K : ℚ] = 1`.
-/

namespace MathlibExtTest.NumberTheory.DiophantineApproximation.MatveevTwoLogsComplex

open MetaMathlibExt

-- The bound in logarithmic form.
example {K : Type*} [Field K] [NumberField K] (f : K →+* ℂ)
    {η₁ η₂ : K} (h₁ : η₁ ≠ 0) (h₂ : η₂ ≠ 0) (b₁ b₂ : ℤ) {B A₁ A₂ : ℝ}
    (hB₁ : |(b₁ : ℝ)| ≤ B) (hB₂ : |(b₂ : ℝ)| ≤ B)
    (hA₁ : max (max ((Module.finrank ℚ K : ℝ) * NumberField.absLogHeight₁ η₁)
      ‖Complex.log (f η₁)‖) 0.16 ≤ A₁)
    (hA₂ : max (max ((Module.finrank ℚ K : ℝ) * NumberField.absLogHeight₁ η₂)
      ‖Complex.log (f η₂)‖) 0.16 ≤ A₂)
    (hΛ : f η₁ ^ b₁ * f η₂ ^ b₂ - 1 ≠ 0) :
    -(9.20483 * 10 ^ 11 * (Module.finrank ℚ K : ℝ) ^ 2 * A₁ * A₂ *
        (1 + Real.log (Module.finrank ℚ K : ℝ)) * (1 + Real.log (2 * B))) <
      Real.log ‖f η₁ ^ b₁ * f η₂ ^ b₂ - 1‖ :=
  (Real.lt_log_iff_exp_lt (norm_pos_iff.mpr hΛ)).mpr
    (matveev_two_logs_complex_lower_bound f h₁ h₂ b₁ b₂ hB₁ hB₂ hA₁ hA₂ hΛ)

-- For rational numbers, `[ℚ : ℚ] = 1` and `log 1 = 0` simplify the bound.
example {η₁ η₂ : ℚ} (h₁ : η₁ ≠ 0) (h₂ : η₂ ≠ 0) (b₁ b₂ : ℤ) {B A₁ A₂ : ℝ}
    (hB₁ : |(b₁ : ℝ)| ≤ B) (hB₂ : |(b₂ : ℝ)| ≤ B)
    (hA₁ : max (max (NumberField.absLogHeight₁ η₁) ‖Complex.log η₁‖) 0.16 ≤ A₁)
    (hA₂ : max (max (NumberField.absLogHeight₁ η₂) ‖Complex.log η₂‖) 0.16 ≤ A₂)
    (hΛ : (η₁ : ℂ) ^ b₁ * (η₂ : ℂ) ^ b₂ - 1 ≠ 0) :
    Real.exp (-(9.20483 * 10 ^ 11 * A₁ * A₂ * (1 + Real.log (2 * B)))) <
      ‖(η₁ : ℂ) ^ b₁ * (η₂ : ℂ) ^ b₂ - 1‖ := by
  have h := matveev_two_logs_complex_lower_bound (Rat.castHom ℂ) h₁ h₂ b₁ b₂ hB₁ hB₂
    (by simpa using hA₁) (by simpa using hA₂) (by simpa using hΛ)
  simpa using h

end MathlibExtTest.NumberTheory.DiophantineApproximation.MatveevTwoLogsComplex
