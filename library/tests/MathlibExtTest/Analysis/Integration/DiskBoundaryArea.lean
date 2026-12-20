/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Integration.DiskBoundaryArea

open Complex DiskBoundaryArea
open scoped Real

-- The center is not the origin and both coordinates of the center are nonzero.
example : (∫ᶜ z in circlePath (3 + 4 * I) 2, (-z.im) • reCLM) = 4 * π := by
  rw [integral_neg_y_dx]
  ring

-- The degenerate path contributes no area, even when the coefficient x is not zero.
example : (∫ᶜ z in circlePath (3 : ℂ) 0, z.re • imCLM) = 0 := by
  rw [integral_x_dy]; simp

-- The two unsymmetrized forms agree on a translated unit circle.
example : (∫ᶜ z in circlePath I 1, (-z.im) • reCLM) =
    (∫ᶜ z in circlePath I 1, z.re • imCLM) := by
  rw [integral_neg_y_dx, integral_x_dy]

-- Reversing the path negates the integral of the symmetric form.
example : (∫ᶜ z in (circlePath (2 - I) 1).symm, ((-(z.im / 2)) • reCLM + (z.re / 2) • imCLM)) =
    -π := by
  rw [curveIntegral_symm, integral_symmetric_area_form]; ring
