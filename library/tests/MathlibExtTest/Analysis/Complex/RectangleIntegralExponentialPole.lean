/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.RectangleIntegralExponentialPole

open Complex Polynomial RectilinearRectangle

-- A pole of order four, the first order needed for the gcd-sum mean square.
example : ∃ P : ℝ[X], ∀ v Y : ℝ, 1 ≤ Y →
    (((ofBounds (3 / 8) 4 (-Y) Y).boundaryIntegral
      (fun s => (1 / (s - 1) ^ 4) * exp (s * v))) / (2 * Real.pi * I)).re =
        Real.exp v * P.eval v := by
  exact exists_polynomial_boundaryIntegral_exp (d := 4) (G := fun _ => 1)
    (F := fun s => 1 / (s - 1) ^ 4) (by norm_num) (by norm_num)
    (fun _ _ => differentiableAt_const _) (fun _ _ => rfl)
