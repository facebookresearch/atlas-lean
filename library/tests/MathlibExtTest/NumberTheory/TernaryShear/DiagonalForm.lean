/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TernaryShear.DiagonalForm

/-! # The transverse frame at the positive square root -/

open MathlibExt.NumberTheory.TernaryShear

example {α : ℝ} (h : 0 < α) :
    ∃ A, Transverse A ∧ |A.det| = Real.sqrt α ∧ form A = diagonalForm α := by
  have hp := Real.sqrt_pos_of_pos h
  exact ⟨_, transverse_start hp.ne', by rw [det_start, abs_of_pos hp],
    by rw [form_start, Real.sq_sqrt h.le]⟩
