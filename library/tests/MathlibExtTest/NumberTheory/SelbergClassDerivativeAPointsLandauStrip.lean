/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SelbergClassDerivativeAPointsLandauStrip

open Complex Filter MetaMathlibExt

-- On the imaginary axis the exponent is constant.
example (F : SelbergClassFunction) :
    ∃ K : ℝ, ∀ᶠ t : ℝ in atTop, ‖F.toFun (t * I)‖ ≤ t ^ K := by
  obtain ⟨K, -, hK⟩ := F.exists_norm_le_rpow_of_abs_re_le_abs_im
  refine ⟨K, ?_⟩
  filter_upwards [hK, eventually_ge_atTop (0 : ℝ)] with t h ht
  simpa [abs_of_nonneg ht] using h (t * I) (by simp [abs_of_nonneg ht]) (by simp)
