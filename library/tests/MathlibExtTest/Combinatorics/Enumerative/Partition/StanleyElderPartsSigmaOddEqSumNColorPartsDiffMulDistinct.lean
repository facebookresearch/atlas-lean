/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.StanleyElderPartsSigmaOddEqSumNColorPartsDiffMulDistinct

/-!
# Tests for the signed n-color partition convolutions

We compute the odd-divisor sum at weights three and four and the full divisor sum at weights
one and four. Mixed colors of equal size remain distinct, while repeated colored parts count
only on the unrestricted side.

## References

* Shruti Sharma and Amandeep Kaur, *Enumerating Parts of n-Color Partitions*,
  INTEGERS 25 (2025), Article A94, Corollary 2.
-/

open Finset MetaMathlibExt

namespace MathlibExtTest.Combinatorics.Enumerative.Partition
namespace StanleyElderPartsSigmaOddEqSumNColorPartsDiffMulDistinct

private theorem colored_parts_cases :
    ({(2, 1), (2, 2)} : Multiset (ℕ × ℕ)) ∈ nColorPartitions 4 ∧
      ({(2, 1), (2, 2)} : Multiset (ℕ × ℕ)).Nodup ∧
      Even ({(2, 1), (2, 2)} : Multiset (ℕ × ℕ)).card ∧
      ({(1, 1), (1, 1), (2, 2)} : Multiset (ℕ × ℕ)) ∈ nColorPartitions 4 ∧
      ¬({(1, 1), (1, 1), (2, 2)} : Multiset (ℕ × ℕ)).Nodup ∧
      Odd ({(1, 1), (1, 1), (2, 2)} : Multiset (ℕ × ℕ)).card := by
  simp only [mem_nColorPartitions]
  decide +kernel

private theorem parity_totals :
    (∑ s ∈ (nColorPartitions 3).filter (fun s => Odd s.card), s.card) = 6 ∧
      (∑ s ∈ (nColorPartitions 3).filter (fun s => Even s.card), s.card) = 4 ∧
      (∑ s ∈ (nColorPartitions 4).filter (fun s => Odd s.card), s.card) = 10 ∧
      (∑ s ∈ (nColorPartitions 4).filter (fun s => Even s.card), s.card) = 16 ∧
      ((nColorPartitions 3).filter Multiset.Nodup).card = 5 ∧
      ((nColorPartitions 4).filter Multiset.Nodup).card = 8 := by
  decide +kernel

private theorem convolution_three :
    (∑ k ∈ Icc 1 3,
      (((∑ s ∈ (nColorPartitions k).filter (fun s => Odd s.card), s.card : ℕ) : ℤ) -
        ((∑ s ∈ (nColorPartitions k).filter (fun s => Even s.card), s.card : ℕ) : ℤ)) *
        ((nColorPartitions (3 - k)).filter Multiset.Nodup).card) = 4 := by
  decide +kernel

private theorem convolution_four :
    (∑ k ∈ Icc 1 4,
      (((∑ s ∈ (nColorPartitions k).filter (fun s => Odd s.card), s.card : ℕ) : ℤ) -
        ((∑ s ∈ (nColorPartitions k).filter (fun s => Even s.card), s.card : ℕ) : ℤ)) *
        ((nColorPartitions (4 - k)).filter Multiset.Nodup).card) = 1 := by
  decide +kernel

example : (sigmaOdd 3 : ℤ) = 4 :=
  (sigmaOdd_eq_sum_nColor_partsDiff_mul_distinct 3 (by decide)).trans convolution_three

example : (sigmaOdd 4 : ℤ) = 1 :=
  (sigmaOdd_eq_sum_nColor_partsDiff_mul_distinct 4 (by decide)).trans convolution_four

-- At weight four the signed total over distinct partitions alone is negative:
-- four singletons and four pairs. The convolution recovers all divisors, not just odd ones.
example : (ArithmeticFunction.sigma 1 4 : ℤ) = 7 := by
  rw [sigma_eq_sum_nColor_distinctPartsDiff 4 (by decide)]
  decide +kernel

-- At the lower endpoint only the empty complementary partition contributes.
example : (ArithmeticFunction.sigma 1 1 : ℤ) = 1 := by
  rw [sigma_eq_sum_nColor_distinctPartsDiff 1 (by decide)]
  decide +kernel

end StanleyElderPartsSigmaOddEqSumNColorPartsDiffMulDistinct
end MathlibExtTest.Combinatorics.Enumerative.Partition
