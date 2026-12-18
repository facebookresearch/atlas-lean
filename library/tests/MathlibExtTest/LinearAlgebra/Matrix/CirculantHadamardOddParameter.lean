/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.CirculantHadamardOddParameter
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Tests of oddness for the circulant Hadamard square parameter -/

open Matrix

namespace CirculantOddParameterTest

-- An even parameter is excluded also when it has an odd factor; this is not just an
-- obstruction at orders which are themselves powers of two.
example : ¬ ∃ f : ZMod 144 → ℝ, (circulant f).IsHadamard := by
  rintro ⟨f, hf⟩
  have h := hf.odd_of_circulant_order_four_mul_sq (by decide : 144 = 4 * 6 ^ 2)
  exact (by decide : ¬ Odd 6) h

example {n t : ℕ} [NeZero n] (hn : n = 16 * t ^ 2) (f : ZMod n → ℝ) :
    ¬ (circulant f).IsHadamard := by
  intro hf
  have h := hf.odd_of_circulant_order_four_mul_sq (u := 2 * t) (by rw [hn]; ring)
  exact (Nat.not_even_iff_odd.mpr h) (even_two_mul t)

-- The order-four example is genuinely circulant but not symmetric. Its negative sign
-- is in position one rather than position zero, so the opposite entries at 1 and 3 differ.
private def s (i : ZMod 4) : ℤ := if i = 1 then -1 else 1
private def row (i : ZMod 4) : ℝ := (s i : ℝ)

example : (circulant row).IsHadamard ∧ ¬ (circulant row).IsSymm := by
  have cast_entry (i : ZMod 4) : row i = (s i : ℝ) := rfl
  constructor
  · apply IsHadamard.of_mul_conjTranspose
    · intro i j
      by_cases he : i - j = 1 <;> simp [row, s, he, Unitary.mem_iff]
    · ext i j
      have hij : ∑ t : ZMod 4, s (i - t) * s (j - t) = if i = j then 4 else 0 := by
        decide +revert
      simp only [Matrix.mul_apply, conjTranspose_apply, circulant_apply, star_trivial, ZMod.card,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, cast_entry]
      simp_rw [← Int.cast_mul]
      rw [← Int.cast_sum, hij]
      by_cases he : i = j <;> simp [he]
    · exact isRegular_iff_ne_zero.mpr (by norm_num [ZMod.card])
  · intro h
    have h10 : circulant row 1 0 = -1 := by norm_num [row, s, circulant_apply]
    have h01 : circulant row 0 1 = 1 := by
      change ((if (0 : ZMod 4) - 1 = 1 then (-1 : ℤ) else 1 : ℤ) : ℝ) = 1
      rw [ite_eq_right (by decide : (0 : ZMod 4) - 1 ≠ 1)]
      norm_num
    exact (by norm_num : (-1 : ℝ) ≠ 1) (h10.symm.trans ((h.apply _ _).trans h01))

end CirculantOddParameterTest
