/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SelbergClassDerivativeAPointsLandauGamma

open Complex MetaMathlibExt

-- The loss is uniform as the horizontal shift crosses arbitrarily many integers.
example : ∃ C : ℝ, ∀ t r : ℝ, 1 ≤ r →
    ‖Gamma (r + t * I) / Gamma (-r + t * I)‖ ≤ C * (‖-r + t * I‖ + (2 * r + 2)) ^
      (2 * r + 2) := by
  obtain ⟨C, -, h⟩ := exists_norm_Gamma_ratio_le_rpow
  refine ⟨C, fun t r hr ↦ ?_⟩
  simpa [two_mul, sub_neg_eq_add] using h (-r + t * I) (r + t * I) (by simp)
    (by simpa using hr) (by simp; linarith)
