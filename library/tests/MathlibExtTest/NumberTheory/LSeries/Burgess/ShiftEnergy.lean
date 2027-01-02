/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LSeries.Burgess.ShiftEnergy

open Finset DirichletCharacter

private lemma multipliers (a : ℕ) (ha : a ∈ ({2, 3} : Finset ℕ)) :
    a.Prime ∧ a.Coprime 101 ∧ a ≤ 8 ∧ 2 * a * 8 < 101 := by
  simp only [mem_insert, mem_singleton] at ha
  rcases ha with rfl | rfl <;> decide

-- Two distinct multipliers, and a starting point that can wrap around the level.
example (x : ZMod 101) :
    ∑ z : ZMod 101, (((({2, 3} : Finset ℕ) ×ˢ range 8).filter fun ai =>
      (ai.1 : ZMod 101)⁻¹ * (x + ai.2) = z).card) ^ 2 ≤ 80 := by
  simpa using shift_energy_le x (by decide : 8 ≤ 101) multipliers

example (χ : DirichletCharacter ℂ 101) (h : χ.IsPrimitive) (x : ZMod 101) :
    ‖∑ a ∈ ({2, 3} : Finset ℕ), ∑ j ∈ range 3, ∑ i ∈ range 8, χ (x + a * j + i)‖ ^ 4 ≤
      460 * 2 ^ 3 * 8 ^ 3 * 101 * 3 ^ 2 * ((101 : ℕ).divisors.card : ℝ) ^ 6 := by
  simpa using h.norm_shift_sum_pow_four_le x (by decide : 8 ≤ 101)
    (by decide : 3 ^ 4 ≤ 101) multipliers
