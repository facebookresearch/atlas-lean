/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.PeriodicHilbertTransform

/-!
# Tests for the periodic Hilbert transform

* The multiplier at `n = 1, 0, -1`: `H` sends `eⁱˣ` to `i eⁱˣ`, the constant `e⁰ = 1` to `0`, and
  `e⁻ⁱˣ` to `-i e⁻ⁱˣ`; the Mathlib monomial `fourier 1` on `ℝ/2πℤ` is `x ↦ eⁱˣ`.
* `H` sends every constant function to `0`.
* The Fourier coefficients of `H f` at `0` and at a negative index.
* `H (H e²ⁱˣ) = -e²ⁱˣ`: `H` squares to `-1` on a nonzero mode.
-/

namespace MathlibExtTest.Analysis.Fourier.PeriodicHilbertTransform

open MeasureTheory AddCircle Complex
open MathlibExt.Analysis.Fourier
open MathlibExt.Analysis.Fourier.ConvolutionTranslateClosureCircleWanted (T)

local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

-- The monomial `fourier 1` on `ℝ/2πℤ` is `x ↦ eⁱˣ`.
example (x : ℝ) : fourier 1 (x : T) = Complex.exp (I * x) := by
  rw [fourier_coe_apply]
  congr 1
  push_cast
  field_simp

-- `m₁ = i`: the transform of `eⁱˣ` is `i eⁱˣ`.
example : periodicHilbertTransform (fourierLp 2 1) = I • fourierLp 2 1 := by
  rw [periodicHilbertTransform_fourierLp]
  simp

-- `m₀ = 0`: the transform of `e⁰ = 1` is `0`.
example : periodicHilbertTransform (fourierLp 2 0) = 0 := by
  rw [periodicHilbertTransform_fourierLp]
  simp

-- `m₋₁ = -i`: the transform of `e⁻ⁱˣ` is `-i e⁻ⁱˣ`.
example : periodicHilbertTransform (fourierLp 2 (-1)) = (-I) • fourierLp 2 (-1) := by
  rw [periodicHilbertTransform_fourierLp]
  simp

-- The transform of a constant function is `0`.
example (c : ℂ) : periodicHilbertTransform (Lp.const 2 (haarAddCircle : Measure T) c) = 0 := by
  have h : Lp.const 2 (haarAddCircle : Measure T) c = c • fourierLp 2 0 := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_const (p := 2) (μ := (haarAddCircle : Measure T)) c,
      Lp.coeFn_smul c (fourierLp (T := 2 * Real.pi) 2 0), coeFn_fourierLp (T := 2 * Real.pi) 2 0]
      with x h1 h2 h3
    rw [h1, h2, Pi.smul_apply, h3, fourier_zero]
    simp
  rw [h, map_smul, periodicHilbertTransform_fourierLp]
  simp

-- The zeroth Fourier coefficient of `H f` vanishes.
example (f : Lp ℂ 2 (haarAddCircle : Measure T)) :
    fourierCoeff (periodicHilbertTransform f) 0 = 0 := by
  rw [fourierCoeff_periodicHilbertTransform]
  simp

-- At a negative index the coefficient is multiplied by `-i`.
example (f : Lp ℂ 2 (haarAddCircle : Measure T)) :
    fourierCoeff (periodicHilbertTransform f) (-3) = -I * fourierCoeff f (-3) := by
  rw [fourierCoeff_periodicHilbertTransform]
  simp

-- `H` squares to `-1` on the mode `e²ⁱˣ`.
example : periodicHilbertTransform (periodicHilbertTransform (fourierLp 2 2)) =
    -fourierLp 2 2 := by
  rw [periodicHilbertTransform_fourierLp, map_smul, periodicHilbertTransform_fourierLp]
  simp [smul_smul]

end MathlibExtTest.Analysis.Fourier.PeriodicHilbertTransform
