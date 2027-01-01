/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeCounting.Uniform.PeriodicBounds

open DirichletCharacter

#print axioms DirichletCharacter.exists_norm_regularL_le
#print axioms DirichletCharacter.exists_le_norm_LFunction
#print axioms DirichletCharacter.regularL_ne_zero_of_one_le_re

example : regularL (1 : DirichletCharacter ℂ 1) 1 = 1 := by
  simp [LFunctionTrivChar₁]

example {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) :
    χ.regularL 1 = χ.LFunction 1 := by rw [regularL_of_ne_one hχ]

example : ∃ c : ℝ, 0 < c ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (s : ℂ), s.re = 9 / 8 → c ≤ ‖χ.LFunction s‖ :=
  exists_le_norm_LFunction (by norm_num)
