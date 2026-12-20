/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Fourier.ComplexMeasureFourierTransform
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# Tests for Fourier transforms of complex measures on the real line
-/

open MeasureTheory MathlibExt.MeasureTheory.Function MathlibExt.MeasureTheory.VectorMeasure
  MathlibExt.MeasureTheory.ComplexMeasure

namespace MathlibExtTest.Analysis.Fourier.ComplexMeasureFourierTransform

/-- A point mass $z\delta_a$ has the transform $t \mapsto e^{-ita} z$. -/
example (a t : ℝ) (z : ℂ) :
    fourierTransform (VectorMeasure.dirac a z) t = Complex.exp (↑(-(t * a)) * Complex.I) * z := by
  simp [fourierTransform, complexIntegral_dirac]

/-- With the opposite sign, the transform of a unit point mass is Mathlib's `charFun` of the
unit mass at $a$: $\widehat{\delta_a}(t) = \varphi_{\delta_a}(-t)$. -/
example (a t : ℝ) :
    fourierTransform (VectorMeasure.dirac a 1) t = charFun (Measure.dirac a) (-t) := by
  rw [charFun_dirac]
  simp [fourierTransform, complexIntegral_dirac, mul_comm]

/-- The zero measure has the zero transform. -/
example (t : ℝ) : fourierTransform 0 t = 0 := by
  simp [fourierTransform, complexIntegral_zero_measure]

/-- The transform is bounded by the total variation: $|\widehat\mu(t)| \le |\mu|(\mathbb{R})$. -/
example (μ : ComplexMeasure ℝ) (t : ℝ) :
    ‖fourierTransform μ t‖ ≤ (VectorMeasure.variation μ).real Set.univ := by
  refine (norm_complexIntegral_le _ _).trans ?_
  calc _ ≤ 1 * (VectorMeasure.variation μ).real Set.univ := by
        gcongr
        exact BoundedMeasurableFunction.norm_ofBound_le _ _ _ _ zero_le_one
    _ = _ := one_mul _

end MathlibExtTest.Analysis.Fourier.ComplexMeasureFourierTransform
