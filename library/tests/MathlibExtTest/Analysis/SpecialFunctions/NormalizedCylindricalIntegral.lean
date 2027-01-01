/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import MathlibExt.Analysis.SpecialFunctions.NormalizedCylindricalIntegral

namespace MathlibExtTest.Analysis.SpecialFunctions.NormalizedCylindricalIntegral

open MathlibExt.Analysis.SpecialFunctions.NormalizedCylindricalIntegral Real Set MeasureTheory

-- The smallest case `d = 2`, where the weight `(1 - t ^ 2) ^ (-1 / 2)` is unbounded near `±1`.
example : Real.Gamma (((2 : ℕ) : ℝ) / 2) / (√π * Real.Gamma ((((2 : ℕ) : ℝ) - 1) / 2)) *
    (∫ t in Icc (-1 : ℝ) 1, t ^ 2 * (1 - t ^ 2) ^ ((((2 : ℕ) : ℝ) - 3) / 2)) =
      1 / ((2 : ℕ) : ℝ) :=
  normalized_cylindrical_integral 2 le_rfl

-- An independent evaluation at `d = 3`: the weight is `(1 - t ^ 2) ^ 0 = 1`, the integral is
-- `2 / 3` and the factor is `1 / 2`, so the lemma's left side is `1 / 3`.
example : ∫ t in Icc (-1 : ℝ) 1, t ^ 2 * (1 - t ^ 2) ^ ((((3 : ℕ) : ℝ) - 3) / 2) = 2 / 3 := by
  have h0 : (((3 : ℕ) : ℝ) - 3) / 2 = 0 := by norm_num
  simp only [h0, Real.rpow_zero, mul_one]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  norm_num [integral_pow]

example : Real.Gamma (((3 : ℕ) : ℝ) / 2) / (√π * Real.Gamma ((((3 : ℕ) : ℝ) - 1) / 2)) = 1 / 2 := by
  have h : ((3 : ℕ) : ℝ) / 2 = 1 / 2 + 1 := by norm_num
  have hs : 0 < √π := Real.sqrt_pos.2 pi_pos
  rw [h, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  norm_num
  field_simp

end MathlibExtTest.Analysis.SpecialFunctions.NormalizedCylindricalIntegral
