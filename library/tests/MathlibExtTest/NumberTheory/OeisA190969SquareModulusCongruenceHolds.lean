/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.OeisA190969SquareModulusCongruenceHolds

/-!
# Concrete square-modulus congruences for OEIS A190969

The examples specialize the congruence to three odd primes, including the prime
dividing the discriminant of the recurrence.
-/

namespace MathlibExtTest.NumberTheory.OeisA190969SquareModulusCongruenceHolds

open MathlibExt.NumberTheory.OeisA190969Wanted

example : modularSum 5 2 = 0 := squareModulusCongruence_holds 5 (by decide) (by decide)

example : modularSum 7 2 = 0 := squareModulusCongruence_holds 7 (by decide) (by decide)

example : modularSum 11 2 = 0 := squareModulusCongruence_holds 11 (by decide) (by decide)

end MathlibExtTest.NumberTheory.OeisA190969SquareModulusCongruenceHolds
