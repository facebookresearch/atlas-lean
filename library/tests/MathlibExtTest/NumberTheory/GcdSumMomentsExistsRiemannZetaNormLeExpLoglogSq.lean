/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GcdSumMomentsExistsRiemannZetaNormLeExpLoglogSq

namespace MathlibExtTest.NumberTheory.GcdSumMomentsExistsRiemannZetaNormLeExpLoglogSq

open Complex

example :
    ∃ C : ℝ, ∀ H : ℝ, ∃ U T : ℝ, H < T ∧ T < 2 * U ∧
      ‖riemannZeta (3 / 4 + T * I)‖ ≤ Real.exp (C * Real.log (Real.log U) ^ 2) ∧
      ‖riemannZeta (3 / 4 - T * I)‖ ≤ Real.exp (C * Real.log (Real.log U) ^ 2) ∧
      ‖riemannZeta (3 + T * I)‖ ≤ Real.exp (C * Real.log (Real.log U) ^ 2) ∧
      ‖riemannZeta (3 - T * I)‖ ≤ Real.exp (C * Real.log (Real.log U) ^ 2) := by
  obtain ⟨C, U₀, h⟩ := MetaMathlibExt.exists_riemannZeta_norm_le_exp_loglog_sq
  refine ⟨C, fun H => ?_⟩
  let U := max U₀ H
  obtain ⟨T, hT, hζ⟩ := h U (le_max_left _ _)
  obtain ⟨hp, hm⟩ := hζ (3 / 4) (by norm_num)
  obtain ⟨hp', hm'⟩ := hζ 3 (by norm_num)
  exact ⟨U, T, (le_max_right _ _).trans_lt hT.1, hT.2,
    by simpa using hp, by simpa using hm, by simpa using hp', by simpa using hm'⟩

end MathlibExtTest.NumberTheory.GcdSumMomentsExistsRiemannZetaNormLeExpLoglogSq
