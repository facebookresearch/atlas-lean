/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
import MathlibExt.NumberTheory.FiniteMultipleZetaLevelFermatFirstCaseOfNotIsWieferichPrime

/-!
# Tests of Wieferich's criterion

Both examples leave the third entry arbitrary subject to the divisibility condition.
-/

namespace MathlibExtTest.NumberTheory.FiniteMultipleZetaLevelFermatFirstCaseOfNotIsWieferichPrime

open MetaMathlibExt

example (z : ℤ) (hz : ¬ 2 ∣ z) : (-3 : ℤ) ^ 2 + 5 ^ 2 ≠ z ^ 2 := by
  apply fermat_first_case_of_not_isWieferichPrime Nat.prime_two (by decide)
  change ¬ (2 : ℤ) ∣ (-3) * 5 * z
  exact (Int.prime_two.dvd_mul.not.mpr (not_or.mpr ⟨by decide, hz⟩))

example (z : ℤ) (hz : ¬ 5 ∣ z) : (6 : ℤ) ^ 5 + (-7) ^ 5 ≠ z ^ 5 := by
  apply fermat_first_case_of_not_isWieferichPrime (by decide) (by decide)
  change ¬ (5 : ℤ) ∣ 6 * (-7) * z
  have hp : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  exact hp.dvd_mul.not.mpr (not_or.mpr ⟨by decide, hz⟩)

end MathlibExtTest.NumberTheory.FiniteMultipleZetaLevelFermatFirstCaseOfNotIsWieferichPrime
