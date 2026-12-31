/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.RealRootedTrigPolynomialIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Tests for a removable zero, a repeated root and a zero-free constant. -/

noncomputable section

open Polynomial
open scoped Real

open MathlibExt.Analysis.RealRootedTrigPolynomialIntegral
open MathlibExt.Analysis.RealRootedTrigPolynomialIntegralErdosProblem225Wanted

namespace MathlibExtTest.Analysis.RealRootedTrigPolynomialIntegral

private def coeff (k : ℕ) : ℂ := if k = 0 then 0 else 1 / 2

private lemma shifted (z : ℂ) :
    trigPoly 2 coeff z = Complex.exp (Complex.I * z) *
      ((1 + Complex.exp (Complex.I * z)) / 2) := by
  have h : Complex.exp (Complex.I * 2 * z) = Complex.exp (Complex.I * z) ^ 2 := by
    rw [show Complex.I * 2 * z = 2 * (Complex.I * z) by ring, two_mul, Complex.exp_add, sq]
  norm_num [trigPoly, coeff, Finset.sum_range_succ, h]
  ring

private lemma shifted_norm (θ : ℝ) :
    ‖trigPoly 2 coeff θ‖ = ‖1 + Complex.exp (θ * Complex.I)‖ / 2 := by
  rw [shifted, mul_comm Complex.I, norm_mul, norm_div, Complex.norm_exp_ofReal_mul_I,
    one_mul, Complex.norm_two]

-- The factor X is invisible on the unit circle. The other root is -1.
example : (∫ θ in (0 : ℝ)..(2 * π), ‖trigPoly 2 coeff θ‖) ≤ 4 := by
  apply realRootedTrigPolynomialIntegralLeFour_holds 2 coeff
  · refine ⟨(π : ℂ), ?_⟩
    rw [shifted, mul_comm Complex.I, Complex.exp_pi_mul_I]
    norm_num
  · intro z hz
    rw [shifted] at hz
    have h := (mul_eq_zero.mp hz).resolve_left (Complex.exp_ne_zero _)
    have h₁ : Complex.exp (Complex.I * z) = -1 :=
      eq_neg_of_add_eq_zero_right ((div_eq_zero_iff.mp h).resolve_right (by norm_num))
    have h₂ := congrArg norm h₁
    rw [Complex.norm_exp, norm_neg, norm_one, Real.exp_eq_one_iff] at h₂
    simpa [Complex.mul_re] using h₂
  · intro θ _
    rw [shifted_norm, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    exact (norm_add_le _ _).trans (by rw [norm_one, Complex.norm_exp_ofReal_mul_I]; norm_num)
  · refine ⟨0, Set.left_mem_Icc.mpr Real.two_pi_pos.le, ?_⟩
    rw [shifted_norm]
    norm_num

-- This shifted two-term polynomial attains the bound.
example : (∫ θ in (0 : ℝ)..(2 * π), ‖trigPoly 2 coeff θ‖) = 4 := by
  simp_rw [shifted_norm, div_eq_mul_inv]
  rw [intervalIntegral.integral_mul_const, integral_norm_one_add_exp]
  norm_num

-- Both derivative polynomials vanish at 1. The closed-disk quotient still applies.
example :
    (∫ θ in (0 : ℝ)..(2 * π), ‖(circleMap 0 1 θ - 1) ^ 2 * (1 / 4 : ℂ)‖) ≤ 4 := by
  let P : ℂ[X] := (X - C 1) ^ 2 * C (1 / 4)
  have hn : 0 < P.natDegree := by
    rw [show P = (X - C 1) ^ 2 * C (1 / 4) from rfl,
      natDegree_mul_C (by norm_num : (1 / 4 : ℂ) ≠ 0), natDegree_pow, natDegree_X_sub_C]
    norm_num
  have hr (z : ℂ) (hz : P.eval z = 0) : ‖z‖ = 1 := by
    have h : z = 1 := by simpa [P, sub_eq_zero] using hz
    rw [h, norm_one]
  have hm (z : ℂ) (hz : ‖z‖ = 1) : ‖P.eval z‖ ≤ 1 := by
    have h : ‖z - 1‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [hz, norm_one]; norm_num)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
    simp only [P, eval_mul, eval_pow, eval_sub, eval_X, eval_C, norm_mul, norm_pow]
    norm_num
    linarith only [hsq]
  simpa only [P, eval_mul, eval_pow, eval_sub, eval_X, eval_C] using polynomial_bound P hn hr hm

-- Dropping the existence of a zero would allow this counterexample.
example : (∀ z : ℂ, trigPoly 0 (fun _ => 1) z ≠ 0) ∧
    4 < ∫ θ in (0 : ℝ)..(2 * π), ‖trigPoly 0 (fun _ => 1) θ‖ := by
  have h := Real.sin_lt Real.pi_div_two_pos
  rw [Real.sin_pi_div_two] at h
  constructor
  · simp [trigPoly]
  · simp [trigPoly, intervalIntegral.integral_const]
    linarith

end MathlibExtTest.Analysis.RealRootedTrigPolynomialIntegral
