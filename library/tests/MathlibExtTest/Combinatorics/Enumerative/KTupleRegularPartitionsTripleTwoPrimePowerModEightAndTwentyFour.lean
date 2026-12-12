/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.KTupleRegularPartitionsTripleTwoPrimePowerModEightAndTwentyFour

/-!
# Tests for prime-power congruences of 2-regular tripartitions

These specializations exercise primes congruent to 3, 5 and 7 modulo 8, both nonzero
residues modulo 3 for the index, and the modulo-8 conclusion when the total is divisible by 3.

## References

* Bishnu Paudel, James A. Sellers, and Haiyang Wang, *Extending Recent Work of Nath, Saikia,
  and Sarma on k-Tuple ℓ-Regular Partitions*, INTEGERS 26 (2026), Article A4, Theorem 2,
  equations thm.p357mod8 and mod24.
-/

namespace MathlibExtTest.Combinatorics.Enumerative

namespace KTupleRegularPartitionsTripleTwoPrimePowerModEightAndTwentyFour

open MetaMathlibExt

example : Nat.ModEq 24 (tripleRegularPartitionCount 2 37) 0 := by
  simpa using (tripleTwo_primePower_mod_eight_and_twentyFour 3 1 1
    (by decide) (by decide) (by decide)).2 (by decide)

example : Nat.ModEq 24 (tripleRegularPartitionCount 2 203) 0 := by
  simpa using (tripleTwo_primePower_mod_eight_and_twentyFour 5 1 1
    (by decide) (by decide) (by decide)).2 (by decide)

example : Nat.ModEq 24 (tripleRegularPartitionCount 2 643) 0 := by
  simpa using (tripleTwo_primePower_mod_eight_and_twentyFour 7 1 1
    (by decide) (by decide) (by decide)).2 (by decide)

example : Nat.ModEq 8 (tripleRegularPartitionCount 2 453) 0 := by
  simpa using (tripleTwo_primePower_mod_eight_and_twentyFour 5 3 1
    (by decide) (by decide) (by decide)).1

end KTupleRegularPartitionsTripleTwoPrimePowerModEightAndTwentyFour

end MathlibExtTest.Combinatorics.Enumerative
