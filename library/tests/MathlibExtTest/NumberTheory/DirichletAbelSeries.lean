/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DirichletAbelSeries

#print axioms MathlibExt.NumberTheory.dirichlet_abel_series

#print axioms MathlibExt.NumberTheory.norm_LFunction_le_rpow_mul

example : ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
    ∀ s : ℂ, 1 / 2 ≤ s.re → ‖χ.LFunction s‖ ≤ C * q * ‖s‖ := by
  simpa only [Real.rpow_one, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using
    MathlibExt.NumberTheory.norm_LFunction_le_rpow_mul zero_lt_one le_rfl
