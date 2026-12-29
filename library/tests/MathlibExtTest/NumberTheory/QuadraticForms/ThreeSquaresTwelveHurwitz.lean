/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.QuadraticForms.ThreeSquaresTwelveHurwitz
import Mathlib.Tactic.Linarith

namespace Nat

-- The square form contributes a half even at the smallest admissible argument.
example : hurwitzClassNumber 4 = 1 / 2 := by
  have h := threeSquareRepresentationCount_eq_twelve_mul_hurwitzClassNumber_four_n
    1 (by decide) (by decide)
  rw [show threeSquareRepresentationCount 1 = 6 by decide] at h
  change (6 : ℚ) = 12 * hurwitzClassNumber 4 at h
  linarith

-- Removing odd square factors must retain the imprimitive representations.
example : hurwitzClassNumber 36 = 5 / 2 := by
  have h := threeSquareRepresentationCount_eq_twelve_mul_hurwitzClassNumber_four_n
    9 (by decide) (by decide)
  rw [show threeSquareRepresentationCount 9 = 30 by decide +kernel] at h
  change (30 : ℚ) = 12 * hurwitzClassNumber 36 at h
  linarith

example (n : ℕ) (hn : n % 8 = 6) :
    (threeSquareRepresentationCount n : ℚ) = 12 * hurwitzClassNumber (4 * n) :=
  threeSquareRepresentationCount_eq_twelve_mul_hurwitzClassNumber_four_n n (by omega)
    (Or.inr (Or.inr (Or.inr hn)))

#print axioms Nat.threeSquareRepresentationCount_eq_twelve_mul_hurwitzClassNumber_four_n

end Nat
