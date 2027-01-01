/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.GaussianErf
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Tests for the Gaussian error function and Gaussian interval probabilities

The error function is tested from its integral definition: `erf 0 = 0`, the two-sided bounds
`4 / (3 √π) ≤ erf 1 ≤ π / (2 √π)` (from `1 - t² ≤ e^{-t²} ≤ 1 / (1 + t²)` on `[0, 1]`), hence
`erf 1 < 1`, and `erf (-1) < 0`. Strict monotonicity, the range `[-1, 1]` and the sign lemmas
are checked at `-1`, `0`, `1 / 2`, `1` and `3`. The interval, half-line, sample-mean and
positive-part theorems are evaluated at the asymmetric parameters `N(1, 4)`, `δ = 3`, `n = 2`,
`m = 1`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Real intervalIntegral
open scoped NNReal

namespace MathlibExtTest.Probability.Distributions.GaussianErf

/-- `erf 0 = 0`, from the definition. -/
theorem erf_zero_def : erf 0 = 0 := by
  unfold erf
  simp

/-- The derivative of `erf` at `0` is `2 / √π`, and at `1` it is `2 / (√π e)`. -/
theorem deriv_erf_zero_one : deriv erf 0 = 2 / √π ∧ deriv erf 1 = 2 / √π * rexp (-1) := by
  refine ⟨?_, ?_⟩
  · rw [(hasDerivAt_erf 0).deriv]
    simp
  · rw [(hasDerivAt_erf 1).deriv]
    norm_num

private theorem integral_exp_neg_sq_ge : 2 / 3 ≤ ∫ t in (0 : ℝ)..1, rexp (-t ^ 2) := by
  have hle : ∫ t in (0 : ℝ)..1, (1 - t ^ 2) ≤ ∫ t in (0 : ℝ)..1, rexp (-t ^ 2) :=
    integral_mono_on zero_le_one (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop) fun t _ => by
        linarith [add_one_le_exp (-t ^ 2)]
  have hval : ∫ t in (0 : ℝ)..1, (1 - t ^ 2) = 2 / 3 := by
    rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop), integral_one, integral_pow]
    norm_num
  linarith

private theorem integral_exp_neg_sq_le : ∫ t in (0 : ℝ)..1, rexp (-t ^ 2) ≤ π / 4 := by
  have hle : ∫ t in (0 : ℝ)..1, rexp (-t ^ 2) ≤ ∫ t in (0 : ℝ)..1, 1 / (1 + t ^ 2) :=
    integral_mono_on zero_le_one (by apply Continuous.intervalIntegrable; fun_prop)
      (by
        apply Continuous.intervalIntegrable
        exact continuous_const.div (by fun_prop) fun t => by positivity)
      fun t _ => by
        rw [exp_neg, ← one_div]
        exact one_div_le_one_div_of_le (by positivity) (by linarith [add_one_le_exp (t ^ 2)])
  rw [integral_one_div_one_add_sq, arctan_one, arctan_zero, sub_zero] at hle
  exact hle

/-- Lower bound `4 / (3 √π) ≤ erf 1`, from the definition. -/
theorem erf_one_ge : 4 / (3 * √π) ≤ erf 1 := by
  unfold erf
  have hπ : 0 < √π := by positivity
  rw [div_le_iff₀ (by positivity)]
  have := integral_exp_neg_sq_ge
  have h : 2 / √π * (∫ t in (0 : ℝ)..1, rexp (-t ^ 2)) * (3 * √π)
      = 6 * ∫ t in (0 : ℝ)..1, rexp (-t ^ 2) := by
    field_simp
    norm_num
  rw [h]
  linarith

/-- Upper bound `erf 1 ≤ π / (2 √π)`, from the definition. -/
theorem erf_one_le : erf 1 ≤ π / (2 * √π) := by
  unfold erf
  have hπ : 0 < √π := by positivity
  rw [le_div_iff₀ (by positivity)]
  have := integral_exp_neg_sq_le
  have h : 2 / √π * (∫ t in (0 : ℝ)..1, rexp (-t ^ 2)) * (2 * √π)
      = 4 * ∫ t in (0 : ℝ)..1, rexp (-t ^ 2) := by
    field_simp
    ring
  rw [h]
  linarith

/-- Negative example: `erf 1 < 1`. -/
theorem erf_one_lt_one : erf 1 < 1 := by
  have h := erf_one_le
  have hπ : 0 < √π := by positivity
  have hsq : √π < 2 := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]]
    exact sqrt_lt_sqrt pi_pos.le pi_lt_four
  have h2 : π / (2 * √π) = √π / 2 := by
    have hs := mul_self_sqrt pi_pos.le
    rw [div_eq_div_iff (by positivity) (by norm_num)]
    linear_combination (-2) * hs
  linarith

/-- Negative example: `erf (-1) < 0`, from the definition. -/
theorem erf_neg_one_lt_zero : erf (-1) < 0 := by
  unfold erf
  rw [integral_symm]
  have hpos : 0 < ∫ t in (-1 : ℝ)..0, rexp (-t ^ 2) :=
    intervalIntegral_pos_of_pos_on (by apply Continuous.intervalIntegrable; fun_prop)
      (fun t _ => exp_pos _) (by norm_num)
  have : 0 < 2 / √π := by positivity
  nlinarith

/-- Strict monotonicity: `erf (-1) < erf (1 / 2) < erf 1`. -/
example : erf (-1) < erf (1 / 2) ∧ erf (1 / 2) < erf 1 :=
  ⟨strictMono_erf (by norm_num), strictMono_erf (by norm_num)⟩

/-- Signs: `0 ≤ erf 0` and `0 < erf (1 / 2)`. -/
example : 0 ≤ erf 0 ∧ 0 < erf (1 / 2) :=
  ⟨erf_nonneg_of_nonneg le_rfl, erf_pos_of_pos (by norm_num)⟩

/-- Range: `-1 ≤ erf (-1) < 0` (the strict bound from the definition) and `erf 3 ≤ 1`. -/
example : -1 ≤ erf (-1) ∧ erf (-1) < 0 ∧ erf 3 ≤ 1 :=
  ⟨(erf_mem_Icc (-1)).1, erf_neg_one_lt_zero, erf_le_one 3⟩

/-- Negative example: `erf 1 ≤ 0` fails, since `erf` is positive on positive arguments. -/
example : ¬ erf 1 ≤ 0 :=
  not_le.mpr (erf_pos_of_pos one_pos)

/-- `N(1, 4)` gives `[-2, 4]` the probability `erf (3 / √8)`. -/
example : (gaussianReal 1 4).real (Icc (-2) 4) = erf (3 / √8) := by
  have h := gaussianReal_real_Icc_eq_erf 1 (v := 4) (by norm_num) (δ := 3) (by norm_num)
  norm_num at h
  exact h

/-- `N(1, 4)` gives `(-∞, 4]` and `[-2, ∞)` the probability `(1 + erf (3 / √8)) / 2`. -/
example : (gaussianReal 1 4).real (Iic 4) = (1 + erf (3 / √8)) / 2 ∧
    (gaussianReal 1 4).real (Ici (-2)) = (1 + erf (3 / √8)) / 2 := by
  have h1 := gaussianReal_real_Iic_eq_erf 1 3 (v := 4) (by norm_num)
  have h2 := gaussianReal_real_Ici_eq_erf 1 3 (v := 4) (by norm_num)
  norm_num at h1 h2
  exact ⟨h1, h2⟩

/-- The mean of two i.i.d. `N(1, 4)` observations lies in `[-2, 4]` with probability
`erf (3 √2 / √8) = erf (3 / 2)`. -/
example : (Measure.pi fun _ : Fin 2 => gaussianReal 1 4).real
    {x | (∑ i, x i) / 2 ∈ Icc (-2) 4} = erf (3 / 2) := by
  have h := pi_gaussianReal_real_sampleMean_mem_Icc (n := 2) (by norm_num) 1 (v := 4)
    (by norm_num) (δ := 3) (by norm_num)
  have e : (3 : ℝ) * √2 / √(2 * 4) = 3 / 2 := by
    rw [show (2 : ℝ) * 4 = 2 ^ 2 * 2 by norm_num, sqrt_mul' _ (by norm_num),
      sqrt_sq (by norm_num)]
    field_simp
  simp only [Nat.cast_ofNat, NNReal.coe_ofNat] at h
  rw [show Icc (-2 : ℝ) 4 = Icc (1 - 3) (1 + 3) by norm_num, h, e]

/-- For `X ~ N(1, 4)`, `E[max (X - 1) 0] = √(4 / (2π)) = √(2 / π)`. -/
example : ∫ x, max (x - 1) 0 ∂gaussianReal 1 4 = √(4 / (2 * π)) := by
  rw [integral_max_sub_gaussianReal 1 1 (v := 4) (by norm_num)]
  simp

end MathlibExtTest.Probability.Distributions.GaussianErf
