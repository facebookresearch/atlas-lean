/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TernaryIndicatorApproximation

open MetaMathlibExt

example (r : ZMod 3) : ∃ f : C(ℤ_[3], ℚ_[3]), ∀ x,
    f x = if PadicInt.toZMod x = r then 1 else 0 := by
  obtain ⟨f, hf, _, _⟩ := sharp_polynomial_approximation_to_each_ternary_residue_class_indicator r
  exact ⟨f, hf⟩

example : ∃ f : C(ℤ_[3], ℚ_[3]), (fwdDiff 1)^[2] (f : ℤ_[3] → ℚ_[3]) 0 = -2 := by
  obtain ⟨f, _, c, _⟩ := sharp_polynomial_approximation_to_each_ternary_residue_class_indicator 1
  exact ⟨f, by simpa using (c 0).2⟩
