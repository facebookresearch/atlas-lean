/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummandsOddDesignatedSummandsCountTwoPowMulFourMulAddThree

/-!
# Tests for the congruence modulo four for odd designated-summand partitions

Divisibility at `7`, `14`, `28`, and `56` exercises both base exponents and the reduction
by two for each exponent parity.

Source: James A. Sellers, *New Infinite Families of Congruences Modulo Powers of 2 for 2-Regular
Partitions with Designated Summands*, INTEGERS 24 (2024), Article A16, Theorem 1.
-/

namespace MathlibExtTest.Combinatorics.Enumerative.Partition
namespace OddDesignatedSummandsOddDesignatedSummandsCountTwoPowMulFourMulAddThree

open MetaMathlibExt

example : (4 : ℤ) ∣ oddDesignatedSummandsCount 7 := by
  apply Int.modEq_zero_iff_dvd.mp
  simpa using oddDesignatedSummandsCount_two_pow_mul_four_mul_add_three 0 1

example : (4 : ℤ) ∣ oddDesignatedSummandsCount 14 := by
  apply Int.modEq_zero_iff_dvd.mp
  simpa using oddDesignatedSummandsCount_two_pow_mul_four_mul_add_three 1 1

example : (4 : ℤ) ∣ oddDesignatedSummandsCount 28 := by
  apply Int.modEq_zero_iff_dvd.mp
  simpa using oddDesignatedSummandsCount_two_pow_mul_four_mul_add_three 2 1

example : (4 : ℤ) ∣ oddDesignatedSummandsCount 56 := by
  apply Int.modEq_zero_iff_dvd.mp
  simpa using oddDesignatedSummandsCount_two_pow_mul_four_mul_add_three 3 1

end OddDesignatedSummandsOddDesignatedSummandsCountTwoPowMulFourMulAddThree
end MathlibExtTest.Combinatorics.Enumerative.Partition
