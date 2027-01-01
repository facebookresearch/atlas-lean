/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SelbergClassDerivativeAPointsLandauLowerBound

open Complex Filter MetaMathlibExt

-- No nonconstant coefficient is needed at a nonzero target value.
example (F : SelbergClassFunction) {a : ℂ} (ha : a ≠ 0) :
    ∀ᶠ B : ℝ in atTop, ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, δ ≤ ‖deriv F.toFun (B + t * I) - a‖ := by
  obtain ⟨E, -, hE⟩ := F.exists_no_aPoint_right 1 le_rfl a (.inl ha)
  simpa [iteratedDeriv_succ] using F.eventually_lower_bound_iteratedDeriv_sub 1 a hE
