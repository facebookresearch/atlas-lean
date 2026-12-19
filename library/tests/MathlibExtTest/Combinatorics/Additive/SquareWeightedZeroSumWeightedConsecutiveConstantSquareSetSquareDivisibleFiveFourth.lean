/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.SquareWeightedZeroSumWeightedConsecutiveConstantSquareSetSquareDivisibleFiveFourth

/-!
# Tests for the square-weighted consecutive bound at multiples of 625

The bound applies to 625, the higher even power of five 15625, and the even square modulus
2500. These examples exercise the square and divisibility hypotheses at distinct moduli.
-/

namespace MathlibExtTest.Combinatorics.Additive.SquareWeightedZeroSumWeightedConsecutiveConstantSquareSetSquareDivisibleFiveFourth

open MetaMathlibExt

example : weightedConsecutiveConstant 625 (squareSet 625) ≤ 7 := by
  exact weightedConsecutiveConstant_squareSet_square_divisible_fiveFourth 625
    (by decide) ⟨25, by decide⟩ (by decide)

example : weightedConsecutiveConstant (5 ^ 6) (squareSet (5 ^ 6)) ≤ 7 := by
  exact weightedConsecutiveConstant_squareSet_square_divisible_fiveFourth (5 ^ 6)
    (by decide) ⟨125, by decide⟩ (by decide)

example : weightedConsecutiveConstant 2500 (squareSet 2500) ≤ 7 := by
  exact weightedConsecutiveConstant_squareSet_square_divisible_fiveFourth 2500
    (by decide) ⟨50, by decide⟩ (by decide)

end MathlibExtTest.Combinatorics.Additive.SquareWeightedZeroSumWeightedConsecutiveConstantSquareSetSquareDivisibleFiveFourth
