/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Chemistry.QuantumChemistry.GaussianProduct

/-!
# Checks for the Gaussian product theorem
-/

@[expose] public section

namespace Domains.Chemistry.QuantumChemistry.GaussianProduct

open MeasureTheory Real

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

-- Two Gaussians with a common centre multiply to one with the summed exponent, and the
-- constant factor is `exp 0 = 1`.
example (A r : ℝ³) :
    exp (-1 * ‖r - A‖ ^ 2) * exp (-3 * ‖r - A‖ ^ 2) = exp (-4 * ‖r - A‖ ^ 2) := by
  have h := (gaussian_product (α := 1) (β := 3) one_pos (by norm_num) A A).1 r
  have hP : ((1 : ℝ) + 3)⁻¹ • ((1 : ℝ) • A + (3 : ℝ) • A) = A := by
    rw [← add_smul, smul_smul]
    norm_num
  rw [h, hP, sub_self, norm_zero]
  norm_num

-- The self-overlap of an `s` Gaussian with exponent `1 / 2` is `π ^ (3 / 2)`.
example (A : ℝ³) :
    ∫ r : ℝ³, exp (-(1 / 2) * ‖r - A‖ ^ 2) * exp (-(1 / 2) * ‖r - A‖ ^ 2) =
      π ^ (3 / 2 : ℝ) := by
  rw [(gaussian_product (α := 1 / 2) (β := 1 / 2) (by norm_num) (by norm_num) A A).2,
    sub_self, norm_zero]
  norm_num

end Domains.Chemistry.QuantumChemistry.GaussianProduct
