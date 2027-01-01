/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.CrootUnitFractions.FourierCount
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Cosine factorization of the reciprocal-sum generating product

At frequency `h`, the total reciprocal sum determines the complex exponential factor.
The remaining real cosine product can change sign; its absolute value determines the modulus
after multiplication by `2^|D|`.
-/

open Finset Real

namespace MathlibExt.NumberTheory.CrootUnitFractions

private theorem phase_factor (x : ℝ) :
    1 + Complex.exp (((2 * x : ℝ) : ℂ) * Complex.I) =
      ((2 * cos x : ℝ) : ℂ) * Complex.exp ((x : ℂ) * Complex.I) := by
  push_cast
  rw [Complex.two_cos, add_mul, ← Complex.exp_add, ← Complex.exp_add,
    show -(x : ℂ) * Complex.I + x * Complex.I = 0 by ring, Complex.exp_zero,
    show (x : ℂ) * Complex.I + x * Complex.I = 2 * x * Complex.I by ring, add_comm]

/-- The reciprocal generating product at an integer frequency equals a real product of
cosines times the complex exponential of half the total phase. -/
public theorem exponentialProduct_eq_cos (D : Finset ℕ) (h : ℤ) :
    exponentialProduct D h = ((2 ^ D.card * ∏ n ∈ D, cos (π * (h : ℝ) / n) : ℝ) : ℂ) *
      Complex.exp (((π * (h : ℝ) * ∑ n ∈ D, (n : ℝ)⁻¹ : ℝ) : ℂ) * Complex.I) := by
  let t (n : ℕ) : ℝ := π * (h : ℝ) / n
  have ht (n : ℕ) : 2 * π * (h : ℝ) / n = 2 * t n := by dsimp [t]; ring
  have hs : (∑ n ∈ D, t n) = π * (h : ℝ) * ∑ n ∈ D, (n : ℝ)⁻¹ := by
    rw [mul_sum]
    exact sum_congr rfl fun n _ ↦ div_eq_mul_inv ..
  unfold exponentialProduct
  simp_rw [ht, phase_factor]
  rw [prod_mul_distrib, ← Complex.ofReal_prod, prod_mul_distrib, prod_const,
    ← Complex.exp_sum, ← sum_mul, ← Complex.ofReal_sum, hs]

/-- The norm of the generating product is `2^|D|` times the product of the absolute cosines. -/
public theorem norm_exponentialProduct (D : Finset ℕ) (h : ℤ) :
    ‖exponentialProduct D h‖ = 2 ^ D.card * ∏ n ∈ D, |cos (π * (h : ℝ) / n)| := by
  rw [exponentialProduct_eq_cos, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ) ^ D.card), abs_prod]

/-- The real part of the reciprocal generating product. -/
public theorem re_exponentialProduct (D : Finset ℕ) (h : ℤ) :
    (exponentialProduct D h).re = (2 ^ D.card * ∏ n ∈ D, cos (π * (h : ℝ) / n)) *
      cos (π * (h : ℝ) * ∑ n ∈ D, (n : ℝ)⁻¹) := by
  rw [exponentialProduct_eq_cos]
  have hreal (a t : ℝ) : ((a : ℂ) * Complex.exp ((t : ℂ) * Complex.I)).re = a * cos t := by
    rw [Complex.exp_ofReal_mul_I]
    simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      mul_zero, zero_mul, sub_zero, add_zero]
  exact hreal _ _

end MathlibExt.NumberTheory.CrootUnitFractions
