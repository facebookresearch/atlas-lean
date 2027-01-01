/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.Enumerative.PalindromicArndtSeries

/-! # Coefficients of the palindromic Arndt series -/

namespace MathlibExtTest.PalindromicArndt

open MetaMathlibExt MvPowerSeries

-- At weight 13 and length five there are two palindromes with middle part 3:
-- (4, 1, 3, 1, 4) and (3, 2, 3, 2, 3).
example : palindromicArndtCount 13 5 3 = 2 := by decide +kernel

-- For the other parity the middle must be strictly smaller than its neighbors:
-- (4, 1, 4) qualifies, but (3, 3, 3) does not.
example : palindromicArndtCount 9 3 1 = 1 ∧ palindromicArndtCount 9 3 3 = 0 := by decide +kernel

-- The empty alternating prefix contributes every positive singleton, not the
-- empty palindrome. The inverse factors in the formula have constant term one.
example : downUpCompositionCount 0 0 0 = 1 ∧ palindromicArndtCount 0 0 0 = 0 := by decide +kernel

example : constantCoeff palindromicArndtGF = 0 := by
  simpa using congrArg (constantCoeff (σ := Fin 3) (R := ℚ)) palindromicArndtGF_eq

end MathlibExtTest.PalindromicArndt
