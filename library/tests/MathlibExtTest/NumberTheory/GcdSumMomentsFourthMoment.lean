/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GcdSumMomentsFourthMoment

namespace MathlibExtTest.NumberTheory.GcdSumMomentsFourthMoment

open Complex

example : ∃ C T₀ : ℝ, 10 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
    (∫ t in (10 : ℝ)..T, ‖riemannZeta (1 / 2 + t * I)‖ ^ 4 / ‖riemannZeta (1 + 2 * t * I)‖) ≤
      C * T * Real.log T ^ 5 := by
  obtain ⟨C, T₀, h⟩ := MetaMathlibExt.riemannZeta_fourth_moment_div_le
  exact ⟨C, max 10 T₀, le_max_left _ _, fun T ht => h T ((le_max_right _ _).trans ht)⟩

end MathlibExtTest.NumberTheory.GcdSumMomentsFourthMoment
