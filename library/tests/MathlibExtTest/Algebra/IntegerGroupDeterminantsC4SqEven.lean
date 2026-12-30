/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.IntegerGroupDeterminantsC4SqEven
import MathlibExt.Algebra.IntegerGroupDeterminantsC4SqC4SqIntegerGroupDeterminantsTwoPowFifteen

/-!
# Tests for even integer group determinants of `C₄ × C₄`

The powers `2^14` and `2^15` are excluded, while `-5 * 2^15` has the required factorisation.
-/

open MetaMathlibExt

example : (2 : ℤ) ^ 14 ∉ integerGroupDeterminants (Fin 4 × Fin 4) := by
  intro hz
  exact (by decide : ¬ (2 : ℤ) ^ 15 ∣ 2 ^ 14)
    ((even_mem_integerGroupDeterminants_c4Sq hz).1 (by decide))

example : (2 : ℤ) ^ 15 ∉ integerGroupDeterminants (Fin 4 × Fin 4) := by
  intro hz
  obtain ⟨p, hp, m, hm⟩ := (even_mem_integerGroupDeterminants_c4Sq hz).2 ⟨0, by decide⟩
  have hd : p ∣ 1 := by
    refine ⟨2 * m + 1, mul_left_cancel₀ (show (2 : ℤ) ^ 15 ≠ 0 by decide) ?_⟩
    rw [mul_one, ← mul_assoc, ← hm]
  exact hp.2.1.not_isUnit (isUnit_of_dvd_one hd)

example : ∃ p ∈ primesFiveModEight, ∃ m : ℤ, -163840 = 2 ^ 15 * p * (2 * m + 1) := by
  have hz : (-163840 : ℤ) ∈ integerGroupDeterminants (Fin 4 × Fin 4) := by
    simpa using c4Sq_integerGroupDeterminants_two_pow_fifteen (-1) 5
      five_thirteen_mem_primesFiveModEight.1
  exact (even_mem_integerGroupDeterminants_c4Sq hz).2 ⟨-3, by decide⟩
