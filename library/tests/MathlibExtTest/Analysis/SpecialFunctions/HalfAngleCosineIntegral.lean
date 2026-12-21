/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import MathlibExt.Analysis.SpecialFunctions.HalfAngleCosineIntegral

/-! # Checks of the complex half-angle cosine integral -/

open MetaMathlibExt

-- Evaluate the square directly using the real cosine-square integral.
private theorem integral_cos_half_cpow_two :
    (∫ x in (0 : ℝ)..Real.pi, (Real.cos (x / 2) : ℂ) ^ (2 : ℂ)) = (Real.pi : ℂ) / 2 := by
  have h : (∫ x in (0 : ℝ)..Real.pi, Real.cos (x / 2) ^ 2) = Real.pi / 2 := by
    rw [intervalIntegral.integral_comp_div (fun t : ℝ ↦ Real.cos t ^ 2) (by norm_num),
      zero_div, integral_cos_sq]
    simp [Real.cos_pi_div_two, smul_eq_mul]
    ring
  have hpow (x : ℝ) : (Real.cos (x / 2) : ℂ) ^ (2 : ℂ) =
      ((Real.cos (x / 2) ^ (2 : ℕ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_pow]
    exact Complex.cpow_natCast _ 2
  simp only [hpow, intervalIntegral.integral_ofReal, h, Complex.ofReal_div, Complex.ofReal_ofNat]

example : (2 : ℂ) ^ (-(2 : ℂ)) * Real.pi * gammaBinom 2 (2 / 2) = (Real.pi : ℂ) / 2 := by
  rw [← integral_cos_half_cpow 2 (by norm_num), integral_cos_half_cpow_two]
