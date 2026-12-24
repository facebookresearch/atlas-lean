/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Fourier normalization: hertz versus angular frequency

Two normalizations of the Fourier transform on `ℝ` are in common use, and
they differ by where the factor `2π` sits:

* hertz (cycles per unit time): `F f ξ = ∫ t, e^{-2πitξ} f t`, and
* angular frequency (radians per unit time): `F_ω f ω = ∫ t, e^{-iωt} f t`,

related by `ω = 2πξ`, i.e. `F_ω f ω = F f (ω / (2π))`. Neither convention
as used here carries a `1 / √(2π)` prefactor. Mathlib's `𝓕` is the hertz
form: on `ℝ`,
`𝓕 f w = ∫ v, Complex.exp (↑(-2 * π * v * w) * Complex.I) • f v`
(`Real.fourier_real_eq_integral_exp_smul` in
`Mathlib/Analysis/Fourier/FourierTransform.lean`).

This file defines the angular form `fourierAngular` and records, for any
function `f : ℝ → ℂ`, the standard identities in both conventions:
`fourierAngular f ω = 𝓕 f (ω / (2π))`; conjugate symmetry
`𝓕 f (-ξ) = conj (𝓕 f ξ)` for real-valued `f`; the delay rules
`𝓕 (f (· - a)) ξ = e^{-2πiaξ} 𝓕 f ξ` and
`fourierAngular (f (· - a)) ω = e^{-iaω} fourierAngular f ω`; and the
modulation rule `𝓕 (e^{2πiat} f t) ξ = 𝓕 f (ξ - a)`. Because Mathlib's
totalized Bochner integral returns `0` when an integrand is not integrable,
these identities hold without requiring `Integrable f`. Transforms are taken
of raw functions into `ℂ` against Lebesgue measure on `ℝ`.

Provenance: these are the classical Fourier identities, specialized to
Mathlib's hertz convention `𝓕` as displayed above; this file is the
standard Fourier normalization conventions. The normalizations and signs can
all be checked against the formulas in this docstring and the cited Mathlib
characterization of `𝓕`.
-/

open MeasureTheory
open scoped FourierTransform

@[expose] public section

namespace ControlTheory

/-- The Fourier transform in angular frequency `ω`: `∫ t, e^{-iωt} * f t`.
Mathlib's `𝓕` uses frequency in hertz (`e^{-2πitξ}`), so the angular form at
`ω` is the hertz form at `ω / (2π)`; see `fourierAngular_eq`. -/
noncomputable def fourierAngular (f : ℝ → ℂ) (ω : ℝ) : ℂ :=
  ∫ t : ℝ, Complex.exp (↑(-(ω * t)) * Complex.I) * f t

/-- Angular/hertz agreement: for any `f : ℝ → ℂ` (integrability is not
needed for the Bochner-integral identity), the angular-frequency transform at
`ω` is Mathlib's hertz transform `𝓕` at `ω / (2π)`. -/
theorem fourierAngular_eq {f : ℝ → ℂ} (ω : ℝ) :
    fourierAngular f ω = 𝓕 f (ω / (2 * Real.pi)) := by
  unfold fourierAngular
  rw [Real.fourier_real_eq_integral_exp_smul]
  simp only [smul_eq_mul]
  apply integral_congr_ae
  filter_upwards with t
  have hexp : (-2 * Real.pi * t * (ω / (2 * Real.pi))) = (-(ω * t)) := by
    have h2pi : (2 : ℝ) * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    field_simp
  rw [hexp]

/-- Conjugate symmetry in the hertz convention: for any real-valued `f`
(viewed in `ℂ`; integrability is not needed for the Bochner-integral identity),
`𝓕 f (-ξ) = conj (𝓕 f ξ)`. -/
theorem fourier_neg_eq_conj_of_real {f : ℝ → ℝ} (ξ : ℝ) :
    𝓕 (fun t => ((f t : ℝ) : ℂ)) (-ξ) = starRingEnd ℂ (𝓕 (fun t => ((f t : ℝ) : ℂ)) ξ) := by
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
  simp only [smul_eq_mul]
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards with t
  have hI : ((↑(-2 * Real.pi * t * (-ξ)) : ℂ) * Complex.I) =
      ((↑(-2 * Real.pi * t * ξ) : ℂ) * (-Complex.I)) := by
    push_cast
    ring
  simp only [map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I]
  rw [hI]

/-- Time-shift phase rule in the hertz convention: for any `f : ℝ → ℂ`,
delaying by `a` multiplies the transform by `e^{-2πiaξ}` (integrability is not
needed for the Bochner-integral identity). -/
theorem fourier_shift {f : ℝ → ℂ} (a ξ : ℝ) :
    𝓕 (fun t => f (t - a)) ξ =
      Complex.exp (↑(-2 * Real.pi * a * ξ) * Complex.I) * 𝓕 f ξ := by
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
  simp only [smul_eq_mul]
  have hexp : ∀ t : ℝ, Complex.exp ((↑(-2 * Real.pi * t * ξ) : ℂ) * Complex.I) =
      Complex.exp ((↑(-2 * Real.pi * a * ξ) : ℂ) * Complex.I) *
        Complex.exp ((↑(-2 * Real.pi * (t - a) * ξ) : ℂ) * Complex.I) := by
    intro t
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hcongr : (fun t : ℝ => Complex.exp ((↑(-2 * Real.pi * t * ξ) : ℂ) * Complex.I) * f (t - a)) =ᵐ[volume]
      (fun t : ℝ => Complex.exp ((↑(-2 * Real.pi * a * ξ) : ℂ) * Complex.I) *
        (Complex.exp ((↑(-2 * Real.pi * (t - a) * ξ) : ℂ) * Complex.I) * f (t - a))) := by
    filter_upwards with t
    rw [hexp t]
    exact mul_assoc _ _ _
  rw [integral_congr_ae hcongr, integral_const_mul]
  congr 1
  exact integral_sub_right_eq_self
    (fun u => Complex.exp ((↑(-2 * Real.pi * u * ξ) : ℂ) * Complex.I) * f u) a

/-- Modulation phase rule in the hertz convention: for any `f : ℝ → ℂ`,
multiplying by `e^{2πiat}` shifts the transform argument by `a` (integrability
is not needed for the Bochner-integral identity). -/
theorem fourier_modulation {f : ℝ → ℂ} (a ξ : ℝ) :
    𝓕 (fun t => Complex.exp (↑(2 * Real.pi * a * t) * Complex.I) * f t) ξ =
      𝓕 f (ξ - a) := by
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
  simp only [smul_eq_mul]
  apply integral_congr_ae
  filter_upwards with t
  have hreal : (-2 * Real.pi * t * ξ) + (2 * Real.pi * a * t) =
      (-2 * Real.pi * t * (ξ - a)) := by ring
  have hexp : Complex.exp ((↑(-2 * Real.pi * t * ξ) : ℂ) * Complex.I) *
        Complex.exp ((↑(2 * Real.pi * a * t) : ℂ) * Complex.I) =
      Complex.exp ((↑(-2 * Real.pi * t * (ξ - a)) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    rw [← add_mul, ← Complex.ofReal_add, hreal]
  rw [← mul_assoc, hexp]

/-- Time-shift phase rule in the angular convention: for any `f : ℝ → ℂ`,
delaying by `a` multiplies `fourierAngular` by `e^{-iaω}` (integrability is not
needed for the Bochner-integral identity). -/
theorem fourierAngular_shift {f : ℝ → ℂ} (a ω : ℝ) :
    fourierAngular (fun t => f (t - a)) ω =
      Complex.exp (↑(-(a * ω)) * Complex.I) * fourierAngular f ω := by
  rw [fourierAngular_eq ω, fourierAngular_eq ω,
    fourier_shift a (ω / (2 * Real.pi))]
  have hexp : (-2 * Real.pi * a * (ω / (2 * Real.pi))) = (-(a * ω)) := by
    have h2pi : (2 : ℝ) * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    field_simp
  rw [hexp]

end ControlTheory
