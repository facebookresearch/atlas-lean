/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FreeGroup.CyclicEnds

/-!
# Cyclic lengths and coordinates along axes: examples
-/

open FreeGroup

-- The cyclic length ignores a conjugation.
example : cyclicLength (of 0 * of 1 * (of 0)⁻¹ : FreeGroup (Fin 2)) = 1 := by decide

-- The common prefix of `x₀x₁` and `x₀x₁⁻¹` has length one.
example : doubledGromov (of 0 * of 1 : FreeGroup (Fin 2)) (of 0 * (of 1)⁻¹) = 2 := by decide

-- Conjugating by a power of `y` changes the coordinate along the axis of `y`.
example (y a : FreeGroup (Fin 2)) (h : ¬ Commute a y) :
    axisCoord y a + 6 ≤ axisCoord y (y ^ 3 * a * (y ^ 3)⁻¹) := by
  have hy : y ≠ 1 := by
    rintro rfl
    exact h (Commute.one_right a)
  have h1 := one_le_cyclicLength hy
  rw [axisCoord_pow_conj h]
  omega
