/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FermatCongruenceTwinSophieGermain

/-!
# Tests for the Alahmadi–Luca theorem
-/

namespace MathlibExtTest.NumberTheory.FermatCongruenceTwinSophieGermain

-- The exponent can be zero, giving the even composite 12.
example : ¬Nat.IsCarmichaelNumber 12 :=
  MetaMathlibExt.not_isCarmichaelNumber_two_pow_mul_prime_add_one 0
    (p := 11) (by decide) (by decide)

-- The conclusion applies when the number is prime, as with 13.
example : ¬Nat.IsCarmichaelNumber 13 :=
  MetaMathlibExt.not_isCarmichaelNumber_two_pow_mul_prime_add_one 2
    (p := 3) (by decide) (by decide)

-- The composite case includes odd squarefree numbers, such as 105 = 3 * 5 * 7.
example : ¬Nat.IsCarmichaelNumber 105 :=
  MetaMathlibExt.not_isCarmichaelNumber_two_pow_mul_prime_add_one 3
    (p := 13) (by decide) (by decide)

end MathlibExtTest.NumberTheory.FermatCongruenceTwinSophieGermain
