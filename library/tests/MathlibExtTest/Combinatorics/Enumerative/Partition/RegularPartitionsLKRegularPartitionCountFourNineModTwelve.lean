/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.RegularPartitionsLKRegularPartitionCountFourNineModTwelve

/-!
# Tests for the congruences modulo twelve for `(4, 9)`-regular partitions

Divisibility corollaries at exponents three, four, five, and six exercise the three initial
progressions and the induction, with a positive progression parameter in every instance.

Manjil P. Saikia and James A. Sellers, *Generalizing Recent Results of Kathiravan,
Majumdar, Sangale, and Srinivas on `(ℓ, k)`-regular Partitions*, Journal of Integer Sequences
28 (2025), Article 25.6.1, Theorem 3 (`jis-2025-25.6.1-thm-3`).
-/

open MetaMathlibExt

namespace MathlibExtTest.Combinatorics.Enumerative.Partition
namespace RegularPartitionsLKRegularPartitionCountFourNineModTwelve

example : 12 ∣ regularPartitionCount 4 9 15 := by
  exact Nat.modEq_zero_iff_dvd.mp
    (regularPartitionCount_four_nine_mod_twelve (α := 3) (by decide) 1)

example : 12 ∣ regularPartitionCount 4 9 29 := by
  exact Nat.modEq_zero_iff_dvd.mp
    (regularPartitionCount_four_nine_mod_twelve (α := 4) (by decide) 1)

example : 12 ∣ regularPartitionCount 4 9 57 := by
  exact Nat.modEq_zero_iff_dvd.mp
    (regularPartitionCount_four_nine_mod_twelve (α := 5) (by decide) 1)

example : 12 ∣ regularPartitionCount 4 9 113 := by
  exact Nat.modEq_zero_iff_dvd.mp
    (regularPartitionCount_four_nine_mod_twelve (α := 6) (by decide) 1)

end RegularPartitionsLKRegularPartitionCountFourNineModTwelve
end MathlibExtTest.Combinatorics.Enumerative.Partition
