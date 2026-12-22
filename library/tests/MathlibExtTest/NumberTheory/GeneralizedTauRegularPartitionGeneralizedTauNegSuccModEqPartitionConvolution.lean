/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GeneralizedTauRegularPartitionGeneralizedTauNegSuccModEqPartitionConvolution

namespace MathlibExtTest.NumberTheory.GeneralizedTauRegularPartitionGeneralizedTauNegSuccModEqPartitionConvolution

open MetaMathlibExt PowerSeries

-- The coefficient of `X ^ 5` in Euler's product is `+1`, from `pentagonal 2 = 5`.
private theorem coeff_five : coeff 5 (pentagonalSeries ℤ) = 1 := by
  simpa [pentagonal_def] using coeff_pentagonalSeries_pentagonal ℤ 2

-- The coefficient of `X ^ 2` in Euler's product is `-1`, from `pentagonal (-1) = 2`.
private theorem coeff_two : coeff 2 (pentagonalSeries ℤ) = -1 := by
  simpa [pentagonal_def] using coeff_pentagonalSeries_pentagonal ℤ (-1)

-- `τ₁(6)` is the coefficient of `X ^ 5` in Euler's product.
private theorem tau_one_six : generalizedTau 1 6 = 1 := by
  change generalizedTau ((1 : ℕ) : ℤ) 6 = 1
  rw [generalizedTau_natCast, show (6 : ℕ) = 5 + 1 from rfl, coeff_succ_X_mul, pow_one]
  exact coeff_five

-- `τ₁(3)` is the coefficient of `X ^ 2` in Euler's product.
private theorem tau_one_three : generalizedTau 1 3 = -1 := by
  change generalizedTau ((1 : ℕ) : ℤ) 3 = -1
  rw [generalizedTau_natCast, show (3 : ℕ) = 2 + 1 from rfl, coeff_succ_X_mul, pow_one]
  exact coeff_two

-- At `l = 3`, `k = 2`, the exponent `l - k` is `1`.
private theorem three_sub_two : (((3 : ℕ) : ℤ) - ((2 : ℕ) : ℤ)) = 1 := by norm_num

-- At `n = 0`, both sides are `τ₁(1) * p(0) = 1`.
example : generalizedTau (-2) 1 ≡ 1 [ZMOD 3] := by
  have h := (generalizedTau_neg_succ_modEq_partition_convolution
    2 3 Nat.prime_three (by decide) 0).1
  refine h.trans ?_
  rw [show (0 : ℕ) / 3 + 1 = 1 from by decide, Finset.sum_range_one, three_sub_two]
  simp only [mul_zero, Nat.sub_zero, zero_add, Nat.cast_one, Fintype.card_unique,
    mul_one, generalizedTau_one]
  decide

-- At `n = 2`, the single term is `τ₁(3) * p(0) = -1`.
example : generalizedTau (-2) 3 ≡ -1 [ZMOD 3] := by
  have h := (generalizedTau_neg_succ_modEq_partition_convolution
    2 3 Nat.prime_three (by decide) 2).1
  refine h.trans ?_
  rw [show (2 : ℕ) / 3 + 1 = 1 from by decide, Finset.sum_range_one, three_sub_two]
  simp only [mul_zero, Nat.sub_zero, Nat.reduceAdd, Fintype.card_unique, Nat.cast_one,
    mul_one, tau_one_three]
  decide

-- At `n = 5`, the two terms `τ₁(6) * p(0)` and `τ₁(3) * p(1)` cancel.
example : generalizedTau (-2) 6 ≡ 0 [ZMOD 3] := by
  have h := (generalizedTau_neg_succ_modEq_partition_convolution
    2 3 Nat.prime_three (by decide) 5).1
  refine h.trans ?_
  rw [show (5 : ℕ) / 3 + 1 = 2 from by decide, Finset.sum_range_succ, Finset.sum_range_succ]
  simp only [Finset.sum_range_zero, zero_add, three_sub_two, mul_one, mul_zero, Nat.sub_zero,
    Nat.reduceSubDiff, Nat.reduceAdd, Fintype.card_unique, Nat.cast_one,
    mul_one, tau_one_six, tau_one_three]
  decide

-- The two-part composition sum at `n = 5` vanishes modulo `3` like the convolution.
example : (∑ a ∈ Finset.Nat.antidiagonalTuple 2 5,
    ∏ i, (Fintype.card (Nat.Partition (a i)) : ℤ)) ≡ 0 [ZMOD 3] := by
  have h := (generalizedTau_neg_succ_modEq_partition_convolution
    2 3 Nat.prime_three (by decide) 5).2
  refine h.trans ?_
  rw [show (5 : ℕ) / 3 + 1 = 2 from by decide, Finset.sum_range_succ, Finset.sum_range_succ]
  simp only [Finset.sum_range_zero, zero_add, three_sub_two, mul_one, mul_zero, Nat.sub_zero,
    Nat.reduceSubDiff, Nat.reduceAdd, Fintype.card_unique, Nat.cast_one,
    mul_one, tau_one_six, tau_one_three]
  decide

-- The two-part composition sum at `n = 2` agrees with the single convolution term.
example : (∑ a ∈ Finset.Nat.antidiagonalTuple 2 2,
    ∏ i, (Fintype.card (Nat.Partition (a i)) : ℤ)) ≡ -1 [ZMOD 3] := by
  have h := (generalizedTau_neg_succ_modEq_partition_convolution
    2 3 Nat.prime_three (by decide) 2).2
  refine h.trans ?_
  rw [show (2 : ℕ) / 3 + 1 = 1 from by decide, Finset.sum_range_one, three_sub_two]
  simp only [mul_zero, Nat.sub_zero, Nat.reduceAdd, Fintype.card_unique, Nat.cast_one,
    mul_one, tau_one_three]
  decide


-- Extended range `l = 2`, `k = 0` (empty tuple), `n = 0`: both congruences hold modulo `2`.
example : generalizedTau (-(0 : ℕ) : ℤ) 1 ≡
      ∑ s ∈ Finset.range (0 / 2 + 1),
        generalizedTau ((2 : ℕ) - 0) (0 - 2 * s + 1) * (Fintype.card (Nat.Partition s) : ℤ)
        [ZMOD 2] ∧
    (∑ a ∈ Finset.Nat.antidiagonalTuple 0 0,
      ∏ i, (Fintype.card (Nat.Partition (a i)) : ℤ)) ≡
      ∑ s ∈ Finset.range (0 / 2 + 1),
        generalizedTau ((2 : ℕ) - 0) (0 - 2 * s + 1) * (Fintype.card (Nat.Partition s) : ℤ)
        [ZMOD 2] :=
  generalizedTau_neg_succ_modEq_partition_convolution 0 2 Nat.prime_two (by decide) 0

-- Extended range `l = 2`, `k = 0` (empty tuple), `n = 2`: both congruences hold modulo `2`
-- (the empty-tuple composition sum is `0`, matching `τ₂(3) p(0) + τ₂(1) p(1) ≡ 0 (mod 2)`).
example : generalizedTau (-(0 : ℕ) : ℤ) 3 ≡
      ∑ s ∈ Finset.range (2 / 2 + 1),
        generalizedTau ((2 : ℕ) - 0) (2 - 2 * s + 1) * (Fintype.card (Nat.Partition s) : ℤ)
        [ZMOD 2] ∧
    (∑ a ∈ Finset.Nat.antidiagonalTuple 0 2,
      ∏ i, (Fintype.card (Nat.Partition (a i)) : ℤ)) ≡
      ∑ s ∈ Finset.range (2 / 2 + 1),
        generalizedTau ((2 : ℕ) - 0) (2 - 2 * s + 1) * (Fintype.card (Nat.Partition s) : ℤ)
        [ZMOD 2] :=
  generalizedTau_neg_succ_modEq_partition_convolution 0 2 Nat.prime_two (by decide) 2

-- Extended range `l = 2`, `k = 1`, `n = 2`: both congruences hold modulo `2`.
example : generalizedTau (-1 : ℤ) 3 ≡ 0 [ZMOD 2] ∧
    (∑ a ∈ Finset.Nat.antidiagonalTuple 1 2,
      ∏ i, (Fintype.card (Nat.Partition (a i)) : ℤ)) ≡ 0 [ZMOD 2] := by
  have h := generalizedTau_neg_succ_modEq_partition_convolution 1 2 Nat.prime_two (by decide) 2
  have hsum : (∑ s ∈ Finset.range (2 / 2 + 1),
      generalizedTau ((2 : ℤ) - 1) (2 - 2 * s + 1) * (Fintype.card (Nat.Partition s) : ℤ)) ≡
      0 [ZMOD 2] := by
    rw [show (2 : ℕ) / 2 + 1 = 2 from by decide, Finset.sum_range_succ, Finset.sum_range_succ]
    have h21 : ((2 : ℤ) - 1) = 1 := by norm_num
    simp only [Finset.sum_range_zero, zero_add, h21, mul_zero, mul_one, Nat.sub_zero,
      Nat.sub_self, Nat.reduceAdd, Fintype.card_unique, Nat.cast_one, tau_one_three,
      generalizedTau_one]
    decide
  exact ⟨h.1.trans hsum, h.2.trans hsum⟩


end MathlibExtTest.NumberTheory.GeneralizedTauRegularPartitionGeneralizedTauNegSuccModEqPartitionConvolution
