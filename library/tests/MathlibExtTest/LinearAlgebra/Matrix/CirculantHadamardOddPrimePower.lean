/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.CirculantHadamardOddPrimePower
import Mathlib.Tactic.NormNum

/-! # Tests for the odd prime-power obstruction to a real circulant Hadamard matrix -/

open Matrix

namespace CirculantHadamardPrimePowerTest

-- Odd primes on both sides of 4: semiprimitivity modulo 4 is not a hypothesis.
example (v : ZMod 36 → ℝ) : ¬ (circulant v).IsHadamard :=
  not_isHadamard_circulant_of_odd_prime_power (p := 3) (a := 1) (by decide) (by decide)
    (by decide) (by decide) v

example (v : ZMod 100 → ℝ) : ¬ (circulant v).IsHadamard :=
  not_isHadamard_circulant_of_odd_prime_power (p := 5) (a := 1) (by decide) (by decide)
    (by decide) (by decide) v

-- The square parameter 9 is not prime: the obstruction concerns all positive powers.
example (v : ZMod 324 → ℝ) : ¬ (circulant v).IsHadamard :=
  not_isHadamard_circulant_of_odd_prime_power (p := 3) (a := 2) (by decide) (by decide)
    (by decide) (by decide) v

-- The order-four boundary really is admissible: check the integer Gram entries before
-- transporting them to the reals, not just that the formal hypothesis on the exponent fails.
private def sign (i : ZMod 4) : ℤ := if i = 0 then -1 else 1

example : (circulant (fun i : ZMod 4 ↦ (sign i : ℝ))).IsHadamard := by
  apply IsHadamard.of_mul_conjTranspose
  · intro i j
    by_cases h : i - j = 0 <;> simp [sign, h, Unitary.mem_iff]
  · ext i j
    have dot : ∑ s : ZMod 4, sign (i - s) * sign (j - s) = if i = j then 4 else 0 := by
      decide +revert
    simp only [Matrix.mul_apply, conjTranspose_apply, circulant_apply, star_trivial, ZMod.card,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    simp_rw [← Int.cast_mul]
    rw [← Int.cast_sum, dot]
    by_cases h : i = j <;> simp [h]
  · exact isRegular_iff_ne_zero.mpr (by norm_num [ZMod.card])

end CirculantHadamardPrimePowerTest
