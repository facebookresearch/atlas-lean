/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.ShiftedExponentialDelayRoots
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Real.Pi.Bounds

/-! Tests for the shifted-exponential characteristic function with `γ = 2` and `δ = 3`:
`δ ^ 4 + 4 γ ^ 2 δ ^ 2 = 225`, so `ω⋆ = √3` and `d⋆ = arcsin (√3 / 2) / √3 = π / (3 √3)`, which
lies strictly between `1 / γ = 1 / 2` and the constant-delay value `π / (2 γ) = π / 4`;
`i √3` is a root at `d = d⋆`, on the imaginary axis. Swapping `γ` and `δ` changes `ω⋆`. -/

@[expose] public section

open Real

namespace MathlibExtTest.Analysis.ODE.ShiftedExponentialDelayRoots

open MetaMathlibExt.ShiftedExponentialDelay

/-- `charFun 2 3 0 1 = 1 + 3 + 6 = 10` (no shift). -/
example : charFun 2 3 0 1 = 10 := by
  norm_num [charFun]

/-- With shift `d = 1`, `charFun 2 3 1 1 = 4 + 6 e^{-1}`: the exponent is `-z d`. -/
example : charFun 2 3 1 1 = 4 + 6 * Complex.exp (-1) := by
  simp only [charFun]
  push_cast
  ring_nf

/-- `z = 1` is not a root of `charFun 2 3 0`. -/
example : charFun 2 3 0 1 ≠ 0 := by
  norm_num [charFun]

private theorem sqrt_225 : √(225 : ℝ) = 15 := by
  rw [show (225 : ℝ) = 15 ^ 2 by norm_num, sqrt_sq (by norm_num)]

/-- `ω⋆ = √3` for `γ = 2`, `δ = 3`. -/
private theorem criticalFrequency_two_three : criticalFrequency 2 3 = √3 := by
  rw [criticalFrequency]
  congr 1
  rw [show (3 : ℝ) ^ 4 + 4 * 2 ^ 2 * 3 ^ 2 = 225 by norm_num, sqrt_225]
  norm_num

/-- Swapping the rates gives a different frequency: `criticalFrequency 3 2 ≠ √3`. -/
example : criticalFrequency 3 2 ≠ √3 := by
  intro h
  rw [criticalFrequency, show (2 : ℝ) ^ 4 + 4 * 3 ^ 2 * 2 ^ 2 = 160 by norm_num] at h
  have h160 : (4 : ℝ) ≤ √160 := Real.le_sqrt_of_sq_le (by norm_num)
  have hs : 0 ≤ (-(2 : ℝ) ^ 2 + √160) / 2 := by norm_num; linarith
  have h2 := (Real.sqrt_inj hs (by norm_num)).1 h
  have h10 : √(160 : ℝ) = 10 := by norm_num at h2; linarith
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 160 by norm_num)
  rw [h10] at h3
  norm_num at h3

/-- **Critical delay for rates two and three.** For `γ = 2` and `δ = 3`, `ω⋆ = √3` and
`d⋆ = arcsin (√3 / 2) / √3 = π / (3 √3)`.

Source: F. Galante, C. Ravazzi, M. Garetto and E. Leonardi, "Planning interventions in a
controlled pandemic: the COVID-19 case", arXiv:2207.03280, Appendix G, proof of Corollary 3,
display after Eq. (29). -/
theorem criticalDelay_two_three : criticalDelay 2 3 = π / (3 * √3) := by
  rw [criticalDelay, criticalFrequency_two_three, ← sin_pi_div_three,
    arcsin_sin (by linarith [pi_pos]) (by linarith [pi_pos])]
  field_simp

/-- `1 / γ < d⋆ < π / (2 γ)` at `γ = 2`, `δ = 3`. -/
example : 1 / 2 < criticalDelay 2 3 ∧ criticalDelay 2 3 < π / (2 * 2) := by
  rw [criticalDelay_two_three]
  have h3 : √(3 : ℝ) < 7 / 4 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h3' : (3 / 2 : ℝ) < √3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hpi := Real.pi_gt_three
  constructor
  · rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; nlinarith
  · rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith

/-- At `d = d⋆`, `i ω⋆ = i √3` is a root of `z ^ 2 + 3 z + 6 e^{-z d}`, with real part `0`. -/
example : charFun 2 3 (π / (3 * √3)) (Complex.I * √3) = 0 ∧ (Complex.I * √3).re = 0 := by
  refine ⟨?_, by simp⟩
  rw [charFun_eq_zero_iff]
  have hs : √(3 : ℝ) ≠ 0 := by positivity
  have harg : √(3 : ℝ) * (π / (3 * √3)) = π / 3 := by field_simp
  simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_im, zero_mul, one_mul, sub_zero, zero_add, mul_zero, neg_zero, exp_zero, harg,
    cos_pi_div_three, sin_pi_div_three]
  have h3 : √(3 : ℝ) ^ 2 = 3 := sq_sqrt (by norm_num)
  constructor <;> nlinarith [h3]

/-- The general theorem at `d = d⋆` for `γ = 2`, `δ = 3`. -/
example : charFun 2 3 (criticalDelay 2 3) (Complex.I * criticalFrequency 2 3) = 0 :=
  charFun_criticalDelay_I_mul (by norm_num) (by norm_num)

/-- Away from `z = 1` and `d = 0`: `charFun 2 3 1 2 = 2 ^ 2 + 3 · 2 + 6 e^{-2}`, which uses the
square and the product `z d` in the exponent. -/
example : charFun 2 3 1 2 = 10 + 6 * Complex.exp (-2) := by
  simp only [charFun]
  push_cast
  ring_nf

end MathlibExtTest.Analysis.ODE.ShiftedExponentialDelayRoots
