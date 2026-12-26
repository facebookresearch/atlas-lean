/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import MathlibExt.Analysis.BesselKernel

/-!
# Absorption coefficients in a Malkmus band

The Malkmus density is positive and integrable on the positive coefficient axis.

## i. Overview

The density has a factor `k ^ (-3 / 2 : ℝ)` and an exponential cutoff at each end of
the axis. Replacing the coefficients of `k` and `k⁻¹` in the decay rate by their minimum
gives an integrable upper bound from the Bessel kernel of order `-1 / 2`.

## ii. Key results

* `density_pos` gives strict positivity for positive parameters and absorption coefficient.
* `integrableOn_density` gives integrability up to zero and over the entire upper tail.

## iii. Table of contents

* A. Band density
* B. Comparison with the Bessel kernel

## iv. References

* [A. A. Lacis and V. Oinas, *A Description of the Correlated k Distribution Method for
  Modeling Nongray Gaseous Absorption, Thermal Emission, and Multiple Scattering in
  Vertically Inhomogeneous Atmospheres* (§3.1, p. 9036, (17)–(18))][lacis1991correlated].
-/

namespace PhyslibExt.EarthScience.Malkmus

open MeasureTheory Set

/-! ## A. Band density -/

/-- Density of the absorption coefficient `k > 0` in a single Malkmus band with effective
line strength `S` and effective line half-width `B`.

Source: [A. A. Lacis and V. Oinas, *A Description of the Correlated k Distribution Method
for Modeling Nongray Gaseous Absorption, Thermal Emission, and Multiple Scattering in
Vertically Inhomogeneous Atmospheres* (§3.1, p. 9036, (17))][lacis1991correlated]. -/
@[expose] public noncomputable def density (S B k : ℝ) : ℝ :=
  Real.sqrt (B * S) / (2 * k ^ (3 / 2 : ℝ)) *
    Real.exp (Real.pi * B / 4 * (2 - S / k - k / S))

/-- Every positive coefficient has positive density when both band parameters are positive. -/
public lemma density_pos {S B k : ℝ} (hS : 0 < S) (hB : 0 < B) (hk : 0 < k) :
    0 < density S B k := by
  unfold density
  positivity

/-! ## B. Comparison with the Bessel kernel -/

private lemma exponent_le {S B k : ℝ} (hB : 0 < B) (hk : 0 < k) :
    Real.pi * B / 4 * (2 - S / k - k / S) ≤
      Real.pi * B / 2 + -(Real.pi * B / 2 * min S S⁻¹ * (k + k⁻¹) / 2) := by
  have h : min S S⁻¹ * (k + k⁻¹) ≤ k / S + S / k := by
    rw [mul_add, div_eq_mul_inv, div_eq_mul_inv, mul_comm k S⁻¹]
    exact add_le_add (mul_le_mul_of_nonneg_right (min_le_right _ _) hk.le)
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (inv_nonneg.mpr hk.le))
  linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg Real.pi_pos.le hB.le)]

/-- The Malkmus density is Lebesgue integrable over all positive absorption coefficients.
The comparison proves finiteness without using the value of the integral.

Source: [A. A. Lacis and V. Oinas, *A Description of the Correlated k Distribution Method
for Modeling Nongray Gaseous Absorption, Thermal Emission, and Multiple Scattering in
Vertically Inhomogeneous Atmospheres* (§3.1, p. 9036, (17)–(18))][lacis1991correlated]. -/
public theorem integrableOn_density {S B : ℝ} (hS : 0 < S) (hB : 0 < B) :
    IntegrableOn (density S B) (Ioi 0) := by
  let x := Real.pi * B / 2 * min S S⁻¹
  have hx : 0 < x := mul_pos (by positivity) (lt_min hS (inv_pos.mpr hS))
  let C := Real.sqrt (B * S) / 2 * Real.exp (Real.pi * B / 2)
  have hi := (ArchBessel.integrableOn_exp_neg_mul_add_inv_mul_cpow
    ((-(1 / 2) : ℝ) : ℂ) x hx).integrable.norm.const_mul C
  have hm : Measurable (density S B) := by unfold density; fun_prop
  refine hi.mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
  change 0 < k at hk
  rw [Real.norm_of_nonneg (density_pos hS hB hk).le, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, Real.abs_exp, Complex.norm_cpow_eq_rpow_re_of_pos hk, Complex.sub_re,
    Complex.ofReal_re, Complex.one_re, show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num,
    Real.rpow_neg hk.le]
  unfold density
  calc
    _ ≤ Real.sqrt (B * S) / (2 * k ^ (3 / 2 : ℝ)) *
          Real.exp (Real.pi * B / 2 + -(x * (k + k⁻¹) / 2)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (exponent_le hB hk)) (by positivity)
    _ = _ := by rw [Real.exp_add]; unfold C; ring

end PhyslibExt.EarthScience.Malkmus
