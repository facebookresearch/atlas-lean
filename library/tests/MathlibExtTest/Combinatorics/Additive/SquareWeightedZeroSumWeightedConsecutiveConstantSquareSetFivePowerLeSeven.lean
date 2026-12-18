/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.SquareWeightedZeroSumWeightedConsecutiveConstantSquareSetFivePowerLeSeven

/-!
# Tests for the square-weighted consecutive constant of even powers of five

The bound is applied modulo `5 ^ 4` and `5 ^ 6`, and transferred to a modulus
with another prime factor whose exact power of five is `5 ^ 4`.

## References

* Krishnendu Paul and Shameek Paul, *Square-Weighted Zero-Sum Constants*, Journal of Integer
  Sequences 27 (2024), Article 24.6.6, Theorem 37.
-/

namespace MathlibExtTest.Combinatorics.Additive
namespace SquareWeightedZeroSumWeightedConsecutiveConstantSquareSetFivePowerLeSeven

open MetaMathlibExt

example : weightedConsecutiveConstant 625 (squareSet 625) ≤ 7 :=
  weightedConsecutiveConstant_squareSet_fivePower_le_seven 4 ⟨2, rfl⟩ (by decide)

example : weightedConsecutiveConstant 15625 (squareSet 15625) ≤ 7 :=
  weightedConsecutiveConstant_squareSet_fivePower_le_seven 6 ⟨3, rfl⟩ (by decide)

example : weightedConsecutiveConstant 5625 (squareSet 5625) ≤ 7 := by
  have hval : Nat.factorization 5625 5 = 4 := by
    change (9 * 5 ^ 4).factorization 5 = 4
    rw [Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by decide),
      Nat.factorization_pow_self (by decide), zero_add]
  exact (weightedConsecutiveConstant_squareSet_le_primePower 5625 5 4
    (by decide) (by decide) (by decide) hval).trans
    (weightedConsecutiveConstant_squareSet_fivePower_le_seven 4 ⟨2, rfl⟩ (by decide))

end SquareWeightedZeroSumWeightedConsecutiveConstantSquareSetFivePowerLeSeven
end MathlibExtTest.Combinatorics.Additive
