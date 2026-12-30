/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.QuadraticForms.ThreeSquaresThreeSquareRepresentationCountEqTwentyFourMulHurwitzClassNumber

namespace MathlibExtTest.NumberTheory.QuadraticForms
namespace ThreeSquaresThreeSquareRepresentationCountEqTwentyFourMulHurwitzClassNumber

-- At discriminant −27 the reduced forms have weights 1 and 1/3.
example : Nat.threeSquareRepresentationCount 27 = 32 := by
  suffices (Nat.threeSquareRepresentationCount 27 : ℚ) = 32 by exact_mod_cast this
  rw [Nat.threeSquareRepresentationCount_eq_twenty_four_mul_hurwitzClassNumber 27
    (by decide) (by decide)]
  decide +kernel

-- Removing a factor of four first extends the formula to this multiple of 11.
example : (Nat.threeSquareRepresentationCount 44 : ℚ) = 24 * Nat.hurwitzClassNumber 11 := by
  rw [Nat.threeSquareRepresentationCount_eq_threeSquareRepresentationCount_div_four 44
    (by decide) (by decide)]
  exact Nat.threeSquareRepresentationCount_eq_twenty_four_mul_hurwitzClassNumber 11
    (by decide) (by decide)

end ThreeSquaresThreeSquareRepresentationCountEqTwentyFourMulHurwitzClassNumber
end MathlibExtTest.NumberTheory.QuadraticForms
