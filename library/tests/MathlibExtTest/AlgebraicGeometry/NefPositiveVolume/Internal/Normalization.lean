/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal.Normalization

/-!
# Rescaled coordinates, the coordinate measure and the orientation constant

Values of the definitions which relate integrals of top forms to determinants.
-/

namespace MathlibExtTest.AlgebraicGeometry.NefPositiveVolume.Internal.Normalization

open MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal
open MathlibExt.AlgebraicGeometry
open KahlerClassGeometry CoordinateFormIntegrals

variable {n : ℕ}

-- The two affine maps between the unit ball and a chart ball are inverse to each other.
example (c z : Coordinates n) : unscale c 2 (rescale c 2 z) = z := unscale_rescale two_pos z

example (c : Coordinates n) (τ : ℝ) : rescale c τ 0 = c := by rw [rescale, smul_zero, add_zero]

-- Balls have positive measure for the image of Lebesgue measure.
example (R : RealCoordinateMap n) : 0 < chartMeasure R (Metric.ball 0 1) :=
  Metric.measure_ball_pos _ 0 one_pos

-- In dimension one the top power of a form is the form, and the orientation constant is `1`.
example (R : RealCoordinateMap 1) : orientConst R 0 rfl = 1 := by
  have h1 := mixedTop_orientConst R 0 rfl stdForm_pos (stdForm_pos (n := 1)).1
  rw [formDet_stdForm, formTrace_self stdForm_pos, mixedTop_eq] at h1
  have e0 : finProdFinEquiv.symm (0 : Fin (1 * 2)) = (0, 0) := by decide
  have e1 : finProdFinEquiv.symm (1 : Fin (1 * 2)) = (0, 1) := by decide
  have h2 : (fun i ↦ topFrame (n := 1) (p := 2 * 0 + 2) rfl (Fin.natAdd 0 i)) =
      ![stdVec 0, Complex.I • stdVec 0] := by
    funext i
    fin_cases i <;> ext j <;> fin_cases j <;> simp [topFrame, standardRealFrame, stdVec, e0, e1]
  have h3 := wedgeVal_one_left 2 (stdForm 1) (topFrame (p := 2 * 0 + 2) rfl)
  rw [h2, stdForm_quad] at h3
  have h4 := h1.symm.trans h3
  simpa [stdVec] using h4

end MathlibExtTest.AlgebraicGeometry.NefPositiveVolume.Internal.Normalization
