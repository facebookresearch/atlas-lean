/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.RectangleIntegralMulInvSubSq

/-!
# Vertical integrals with a squared denominator

For a numerator `f`, write the vertical integral of `f(w) / w²` using the imaginary coordinate
as parameter. Horizontal side bounds on a rectangle then give a comparison of two such integrals
with the boundary integral. When the numerator is holomorphic and the rectangle surrounds zero,
the residue is the derivative of the numerator at zero.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.ShiftedZetaMoments

open Complex RectilinearRectangle Set
open scoped Interval

/-- The integral of `f(w) / w²` with respect to `y`, where `w = x + i y` and `y` runs from
`-R` to `R`. -/
noncomputable def vertical (R x : ℝ) (f : ℂ → ℂ) : ℂ :=
  ∫ y : ℝ in -R..R, f (x + y * I) * (((x : ℂ) + y * I) ^ 2)⁻¹

variable {R a b M : ℝ} {f : ℂ → ℂ}

/-- A majorant by two Cauchy kernels with positive scales `d` and `1` and nonnegative
coefficients `A, B` bounds the vertical integral up to height `R ≥ 0` by `π * (A + B)`.
This integrates each kernel by `Complex.integral_div_add_sq`. -/
theorem norm_vertical_le {A B d : ℝ} (hR : 0 ≤ R) (hd : 0 < d) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ y ∈ Icc (-R) R, ‖f (a + y * I)‖ / ‖(a : ℂ) + y * I‖ ^ 2 ≤
      A * (d / (y ^ 2 + d ^ 2)) + B * (1 / (y ^ 2 + 1 ^ 2))) :
    ‖vertical R a f‖ ≤ Real.pi * (A + B) := by
  have hi (r c : ℝ) (hr : 0 < r) :
      Continuous (fun y : ℝ => c * (r / (y ^ 2 + r ^ 2))) := by
    have : ∀ y : ℝ, y ^ 2 + r ^ 2 ≠ 0 := fun y => by positivity
    fun_prop
  have hiA := (hi d A hd).intervalIntegrable (μ := MeasureTheory.volume) (-R) R
  have hiB := (hi 1 B one_pos).intervalIntegrable (μ := MeasureTheory.volume) (-R) R
  refine (intervalIntegral.norm_integral_le_of_norm_le (neg_le_self hR) ?_ (hiA.add hiB)).trans ?_
  · exact Filter.Eventually.of_forall fun y hy => by
      simpa only [norm_mul, norm_inv, norm_pow, div_eq_mul_inv, Pi.add_apply] using
        h y (Ioc_subset_Icc_self hy)
  · rw [intervalIntegral.integral_add hiA hiB]
    simp only [intervalIntegral.integral_const_mul, integral_div_add_sq hd.ne',
      integral_div_add_sq one_ne_zero]
    have hπ (x y : ℝ) : Real.arctan x - Real.arctan y ≤ Real.pi := by
      linarith [Real.arctan_lt_pi_div_two x, Real.neg_pi_div_two_lt_arctan y]
    nlinarith [mul_le_mul_of_nonneg_left (hπ (R / d) (-R / d)) hA,
      mul_le_mul_of_nonneg_left (hπ (R / 1) (-R / 1)) hB]

/-- Given a boundary integral `i * S` on the rectangle with vertical sides at `a, b` and
horizontal sides at `±R`, `R > 0`, and a bound `M` on the norm of the numerator on the
horizontal sides, the integral at `b` differs from `S` by at most the norm of the integral at
`a` plus `2 * M * |b - a| / R²`. The vertical sides may occur in either order. -/
theorem vertical_sub_bound {S : ℂ} (hR : 0 < R)
    (h : (ofBounds a b (-R) R).boundaryIntegral (fun w => f w * (w ^ 2)⁻¹) = I * S)
    (hb : ∀ x ∈ [[a, b]], ∀ y : ℝ, |y| = R → ‖f (x + y * I)‖ ≤ M) :
    ‖vertical R b f - S‖ ≤ 2 * M * |b - a| / R ^ 2 + ‖vertical R a f‖ := by
  let J := fun y : ℝ => ∫ x : ℝ in a..b, f (x + y * I) * (((x : ℂ) + y * I) ^ 2)⁻¹
  have hj (y : ℝ) (hy : |y| = R) : ‖J y‖ ≤ M / R ^ 2 * |b - a| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
    rw [norm_mul, norm_inv, norm_pow, ← div_eq_mul_inv]
    have hn : R ≤ ‖(x : ℂ) + y * I‖ := by
      simpa [hy] using abs_im_le_norm ((x : ℂ) + y * I)
    have he := hb x (uIoc_subset_uIcc hx) y hy
    exact div_le_div₀ ((norm_nonneg _).trans he) he
      (by positivity) (pow_le_pow_left₀ hR.le hn 2)
  simp only [boundaryIntegral, ofBounds_first_re, ofBounds_first_im, ofBounds_second_re,
    ofBounds_second_im, smul_eq_mul] at h
  change J (-R) - J R + I * vertical R b f - I * vertical R a f = I * S at h
  have he : I * (vertical R b f - S) = J R - J (-R) + I * vertical R a f := by
    linear_combination h
  rw [← one_mul ‖vertical R b f - S‖, ← norm_I, ← norm_mul, he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_I, one_mul]
  have hdiff := norm_sub_le (J R) (J (-R))
  linarith [hj R (abs_of_pos hR), hj (-R) (by simp [abs_of_pos hR]),
    show 2 * M * |b - a| / R ^ 2 = 2 * (M / R ^ 2 * |b - a|) by ring]

/-- For `a < 0 < b` and `R > 0`, if `f` is holomorphic on an open set containing the closed
rectangle and bounded in norm by `M` on both horizontal sides, the integral at `b` differs
from `2π f'(0)` by at most the norm of the integral at `a` plus `2 * M * |b - a| / R²`. This uses
`RectilinearRectangle.boundaryIntegral_ofBounds_mul_inv_sub_sq` at the origin. -/
theorem vertical_deriv_bound {U : Set ℂ} (ha : a < 0) (hb : 0 < b) (hR : 0 < R)
    (hU : IsOpen U) (hsub : (ofBounds a b (-R) R).carrier ⊆ U) (hf : DifferentiableOn ℂ f U)
    (hM : ∀ x ∈ Icc a b, ∀ y : ℝ, |y| = R → ‖f (x + y * I)‖ ≤ M) :
    ‖vertical R b f - 2 * Real.pi * deriv f 0‖ ≤
      2 * M * |b - a| / R ^ 2 + ‖vertical R a f‖ := by
  apply vertical_sub_bound hR
  · simpa [mul_left_comm, mul_assoc, mul_comm] using
      boundaryIntegral_ofBounds_mul_inv_sub_sq (c := 0) ha hb (neg_lt_zero.mpr hR)
        hR hU hsub hf
  · rwa [uIcc_of_le (ha.trans hb).le]

end MathlibExt.NumberTheory.ShiftedZetaMoments
