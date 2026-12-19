/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SpecialFunctions.Complex.NormCpowSubOne

open Complex

private theorem strict_at_center :
    ‖(1 / 2 : ℂ) - 1‖ < ‖(1 / 2 : ℂ) ^ ((3 / 2 : ℝ) : ℂ) - 1‖ :=
  (norm_sub_one_le_norm_cpow_sub_one (3 / 2) (by norm_num)).2 (by norm_num) _
    (by rw [sub_self, norm_zero]; norm_num) (by norm_num) (by norm_num)

private theorem strict_at_nonreal_boundary :
    let z : ℂ := 1 / 2 + (1 / 2) * Complex.I
    ‖z - (1 / 2 : ℂ)‖ = 1 / 2 ∧ ‖z - 1‖ < ‖z ^ ((2 : ℝ) : ℂ) - 1‖ := by
  intro z
  have hboundary : ‖z - (1 / 2 : ℂ)‖ = 1 / 2 := by
    rw [show z - (1 / 2 : ℂ) = (1 / 2 : ℂ) * Complex.I by dsimp [z]; ring,
      norm_mul, Complex.norm_I, mul_one]
    norm_num [Complex.norm_def, Complex.normSq_apply]
  have him : z.im = 1 / 2 := by norm_num [z, Complex.add_im, Complex.mul_im, Complex.div_im]
  have hzero : z ≠ 0 := by
    intro h
    rw [h, Complex.zero_im] at him
    norm_num at him
  have hone : z ≠ 1 := by
    intro h
    rw [h, Complex.one_im] at him
    norm_num at him
  exact ⟨hboundary,
    (norm_sub_one_le_norm_cpow_sub_one 2 (by norm_num)).2 (by norm_num) z hboundary.le hzero hone⟩

private theorem weak_at_zero :
    ‖(0 : ℂ) - 1‖ ≤ ‖(0 : ℂ) ^ ((2 : ℝ) : ℂ) - 1‖ :=
  (norm_sub_one_le_norm_cpow_sub_one 2 (by norm_num)).1 0
    (by norm_num [Complex.norm_def, Complex.normSq_apply])

private theorem weak_at_one :
    ‖(1 : ℂ) - 1‖ ≤ ‖(1 : ℂ) ^ ((2 : ℝ) : ℂ) - 1‖ :=
  (norm_sub_one_le_norm_cpow_sub_one 2 (by norm_num)).1 1
    (by norm_num [Complex.norm_def, Complex.normSq_apply])

private theorem equality_at_exponent_one (z : ℂ) :
    ‖z - 1‖ = ‖z ^ ((1 : ℝ) : ℂ) - 1‖ := by simp

private theorem equality_at_endpoints :
    ‖(0 : ℂ) - 1‖ = ‖(0 : ℂ) ^ ((2 : ℝ) : ℂ) - 1‖ ∧
      ‖(1 : ℂ) - 1‖ = ‖(1 : ℂ) ^ ((2 : ℝ) : ℂ) - 1‖ := by
  rw [Complex.zero_cpow (by norm_num), Complex.one_cpow]
  exact ⟨rfl, rfl⟩

private theorem reversed_at_exponent_zero :
    ‖(1 / 2 : ℂ) - (1 / 2 : ℂ)‖ ≤ 1 / 2 ∧
      ‖(1 / 2 : ℂ) ^ ((0 : ℝ) : ℂ) - 1‖ < ‖(1 / 2 : ℂ) - 1‖ := by
  constructor
  · rw [sub_self, norm_zero]
    norm_num
  · rw [Complex.ofReal_zero, Complex.cpow_zero, sub_self, norm_zero]
    exact norm_pos_iff.mpr (by norm_num)

private theorem reversed_outside_disc :
    (1 / 2 : ℝ) < ‖(-1 : ℂ) - (1 / 2 : ℂ)‖ ∧
      ‖(-1 : ℂ) ^ ((2 : ℝ) : ℂ) - 1‖ < ‖(-1 : ℂ) - 1‖ := by
  constructor
  · norm_num [Complex.norm_def, Complex.normSq_apply]
  · rw [show ((2 : ℝ) : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast,
      show (-1 : ℂ) ^ (2 : ℕ) = 1 by norm_num, sub_self, norm_zero]
    exact norm_pos_iff.mpr (by norm_num)
