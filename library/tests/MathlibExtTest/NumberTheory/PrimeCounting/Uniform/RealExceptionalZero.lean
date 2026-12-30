/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeCounting.Uniform.RealExceptionalZero

open DirichletCharacter

#print axioms DirichletCharacter.exists_real_zero_gap
#print axioms DirichletCharacter.LFunction_changeLevel_eq_zero_iff

-- Raising the level from three to six introduces no real zeros in the critical strip.
example (χ : DirichletCharacter ℂ 3) {β : ℝ} (hβ : 0 < β) (hβ' : β < 1) :
    LFunction (changeLevel (show 3 ∣ 6 by decide) χ) β = 0 ↔ χ.LFunction β = 0 :=
  LFunction_changeLevel_eq_zero_iff _ χ hβ (.inr (by exact_mod_cast hβ'.ne))

example : ∃ c : ℝ, 0 < c ∧ ∀ {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q},
    χ ≠ 1 → χ ^ 2 = 1 → ∀ β : ℝ, β < 1 → χ.LFunction β = 0 →
      c ≤ (q : ℝ) * (1 - β) := by
  simpa only [Real.rpow_one] using exists_real_zero_gap zero_lt_one
