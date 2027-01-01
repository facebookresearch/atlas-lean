/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SelbergClassDerivativeAPointsLandauGrowth

open Complex MetaMathlibExt

-- Both signs of the height are needed on the fixed left boundary of the strip.
example (F : SelbergClassFunction) :
    ∃ H A : ℝ, 1 ≤ H ∧ 0 ≤ A ∧ ∀ t : ℝ, H ≤ |t| →
      ‖F.toFun (-H + t * I)‖ ≤ |t| ^ A := by
  obtain ⟨H, K, hH, hK, h⟩ := F.exists_norm_le_rpow_on_left
  refine ⟨H, K * H, hH, by positivity, fun t ht ↦ ?_⟩
  simpa using h (-H + t * I) (by simp) (by simpa using ht)
