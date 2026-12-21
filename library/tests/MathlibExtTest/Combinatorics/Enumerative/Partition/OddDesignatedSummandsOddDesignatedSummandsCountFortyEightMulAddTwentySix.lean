/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummandsOddDesignatedSummandsCountFortyEightMulAddTwentySix

/-!
# Tests for divisibility by four at `48n + 26`

A positive instance checks the congruence at `74`, and a corollary expresses the result
as integer divisibility.

Source: James A. Sellers, *New Infinite Families of Congruences Modulo Powers of 2 for
2-Regular Partitions with Designated Summands*, INTEGERS 24 (2024), Article A16, Theorem 14.
-/

namespace MathlibExtTest.Combinatorics.Enumerative.Partition
namespace OddDesignatedSummandsOddDesignatedSummandsCountFortyEightMulAddTwentySix

open MetaMathlibExt

example : oddDesignatedSummandsCount 74 ≡ 0 [ZMOD 4] := by
  simpa only [Nat.reduceMul, Nat.reduceAdd] using
    oddDesignatedSummandsCount_fortyEight_mul_add_twentySix 1

example (n : ℕ) : (4 : ℤ) ∣ oddDesignatedSummandsCount (48 * n + 26) :=
  Int.modEq_zero_iff_dvd.mp
    (oddDesignatedSummandsCount_fortyEight_mul_add_twentySix n)

end OddDesignatedSummandsOddDesignatedSummandsCountFortyEightMulAddTwentySix
end MathlibExtTest.Combinatorics.Enumerative.Partition
