/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeCounting.Uniform.UniformStrip

open DirichletCharacter Filter ArithmeticFunction.vonMangoldt

#print axioms DirichletCharacter.exists_uniform_strip
#print axioms ArithmeticFunction.vonMangoldt.differentiableAt_norm_aux_le

example : ∃ C : ℝ, 0 < C ∧ ∀ᶠ y : ℝ in atTop, ∀ {q : ℕ} [NeZero q],
    (q : ℝ) ≤ y → ∀ r : ZMod q, IsUnit r → ‖LFunctionResidueClassAux r 1‖ ≤ C * y^2 := by
  obtain ⟨a, C, ha, _, hc, h⟩ := exists_uniform_strip (B := 1) one_pos
  refine ⟨C, hc, ?_⟩
  filter_upwards [h, eventually_gt_atTop 0] with y hy hy'
  intro q _ hq r hr
  apply (differentiableAt_norm_aux_le hr _).2
  intro χ
  apply hy (by simpa using hq) χ
  · simp only [Complex.one_im, abs_zero]
    positivity
  · rw [Complex.one_re]
    exact sub_le_self _ (by positivity)
  · rw [Complex.one_re]
    exact le_add_of_nonneg_right (by positivity)
