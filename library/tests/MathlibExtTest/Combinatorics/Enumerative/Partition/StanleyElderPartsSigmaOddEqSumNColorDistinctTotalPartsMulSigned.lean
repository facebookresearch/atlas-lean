/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.StanleyElderPartsSigmaOddEqSumNColorDistinctTotalPartsMulSigned

namespace MathlibExtTest.Combinatorics.Enumerative.Partition.StanleyElderPartsSigmaOddEqSumNColorDistinctTotalPartsMulSigned

-- The paper's example: σ_odd(3) = 1 + 3 = 4, an odd case with cancellation.
example : MetaMathlibExt.sigmaOdd 3 = 4 := by
  have h := MetaMathlibExt.sigmaOdd_eq_sum_nColor_distinctTotalParts_mul_signed 3
    (by decide)
  have e : (∑ k ∈ Finset.Icc 1 3,
        (((∑ s ∈ (MetaMathlibExt.nColorPartitions k).filter
          (fun s => s.Nodup ∧ Odd s.card), s.card) +
            ∑ s ∈ (MetaMathlibExt.nColorPartitions k).filter
              (fun s => s.Nodup ∧ Even s.card), s.card : ℕ) : ℤ) *
          ∑ s ∈ MetaMathlibExt.nColorPartitions (3 - k), (-1 : ℤ) ^ s.card) = 4 := by
    decide +kernel
  rw [e] at h
  omega

-- An even case with cancellation: σ_odd(4) = 1.
example : MetaMathlibExt.sigmaOdd 4 = 1 := by
  have h := MetaMathlibExt.sigmaOdd_eq_sum_nColor_distinctTotalParts_mul_signed 4
    (by decide)
  have e : (∑ k ∈ Finset.Icc 1 4,
        (((∑ s ∈ (MetaMathlibExt.nColorPartitions k).filter
          (fun s => s.Nodup ∧ Odd s.card), s.card) +
            ∑ s ∈ (MetaMathlibExt.nColorPartitions k).filter
              (fun s => s.Nodup ∧ Even s.card), s.card : ℕ) : ℤ) *
          ∑ s ∈ MetaMathlibExt.nColorPartitions (4 - k), (-1 : ℤ) ^ s.card) = 1 := by
    decide +kernel
  rw [e] at h
  omega

-- The boundary case: σ_odd(1) = 1.
example : MetaMathlibExt.sigmaOdd 1 = 1 := by
  have h := MetaMathlibExt.sigmaOdd_eq_sum_nColor_distinctTotalParts_mul_signed 1
    (by decide)
  have e : (∑ k ∈ Finset.Icc 1 1,
        (((∑ s ∈ (MetaMathlibExt.nColorPartitions k).filter
          (fun s => s.Nodup ∧ Odd s.card), s.card) +
            ∑ s ∈ (MetaMathlibExt.nColorPartitions k).filter
              (fun s => s.Nodup ∧ Even s.card), s.card : ℕ) : ℤ) *
          ∑ s ∈ MetaMathlibExt.nColorPartitions (1 - k), (-1 : ℤ) ^ s.card) = 1 := by
    decide +kernel
  rw [e] at h
  omega

end MathlibExtTest.Combinatorics.Enumerative.Partition.StanleyElderPartsSigmaOddEqSumNColorDistinctTotalPartsMulSigned
