/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.IntegerGroupDeterminantsC4SqC4SqIntegerGroupDeterminantsTwoPowFifteen

/-!
# Tests for integer group determinants of `C₄ × C₄` of the form `2 ^ 15 * p * (2 * m + 1)`

The primes `5` and `13` yield determinant families for every integer parameter.
Concrete positive and negative parameters exercise both parities without a zero determinant.

Source: Yuka Yamaguchi and Naoya Yamaguchi, *Integer Group Determinants
for C_4^2*, INTEGERS 24 (2024), Article A30 (arXiv:2211.01597), Lemma 22.
-/

namespace MathlibExtTest.Algebra.IntegerGroupDeterminantsC4SqC4SqIntegerGroupDeterminantsTwoPowFifteen

open MetaMathlibExt

example (m : ℤ) :
    2 ^ 15 * 5 * (2 * m + 1) ∈ integerGroupDeterminants (Fin 4 × Fin 4) :=
  c4Sq_integerGroupDeterminants_two_pow_fifteen m 5 five_thirteen_mem_primesFiveModEight.1

example (m : ℤ) :
    2 ^ 15 * 13 * (2 * m + 1) ∈ integerGroupDeterminants (Fin 4 × Fin 4) :=
  c4Sq_integerGroupDeterminants_two_pow_fifteen m 13 five_thirteen_mem_primesFiveModEight.2

example : (491520 : ℤ) ∈ integerGroupDeterminants (Fin 4 × Fin 4) := by
  simpa using c4Sq_integerGroupDeterminants_two_pow_fifteen 1 5
    five_thirteen_mem_primesFiveModEight.1

example : (819200 : ℤ) ∈ integerGroupDeterminants (Fin 4 × Fin 4) := by
  simpa using c4Sq_integerGroupDeterminants_two_pow_fifteen 2 5
    five_thirteen_mem_primesFiveModEight.1

example : (-1277952 : ℤ) ∈ integerGroupDeterminants (Fin 4 × Fin 4) := by
  simpa using c4Sq_integerGroupDeterminants_two_pow_fifteen (-2) 13
    five_thirteen_mem_primesFiveModEight.2

example : (-2129920 : ℤ) ∈ integerGroupDeterminants (Fin 4 × Fin 4) := by
  simpa using c4Sq_integerGroupDeterminants_two_pow_fifteen (-3) 13
    five_thirteen_mem_primesFiveModEight.2

end MathlibExtTest.Algebra.IntegerGroupDeterminantsC4SqC4SqIntegerGroupDeterminantsTwoPowFifteen
