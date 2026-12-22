/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.FourNineRegularInternalCongruence
import MathlibExt.Combinatorics.Enumerative.Partition.RegularPartitionsLKRegularPartitionCountFourNineOddGeneratingFunction
import MathlibExt.Combinatorics.Enumerative.Partition.RegularPartitionsLKRegularPartitionCountFourNineSixteenMulAddThirteen

/-! # Two different partition residues at the same power-of-four scale -/

open MetaMathlibExt PowerSeries

-- The first three coefficients of the integral odd generating function give the seed at five.
private lemma six_at_five : regularPartitionCount 4 9 5 = 6 := by
  have h₀ : coeff 0 (pentagonalSeries ℤ) = 1 := by
    rw [← qEulerProduct_one, coeff_zero_eq_constantCoeff, constantCoeff_qEulerProduct (by decide)]
  have d₀ : Finset.antidiagonal 0 = {(0, 0)} := by decide
  have d₁ : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
  have d₂ : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by decide
  have h₁ := congrArg (coeff 0) regularPartitionCount_four_nine_odd_generatingFunction
  have h₃ := congrArg (coeff 1) regularPartitionCount_four_nine_odd_generatingFunction
  have h₅ := congrArg (coeff 2) regularPartitionCount_four_nine_odd_generatingFunction
  norm_num [pow_succ, coeff_mul, d₀, d₁, d₂, qEulerProduct_eq_expand, coeff_expand,
    h₀, coeff_pentagonalSeries_one, coeff_pentagonalSeries_two] at h₁ h₃ h₅
  omega

private lemma scale (n k : ℕ) : regularPartitionCount 4 9 (4 ^ (k + 1) * n + 1) ≡
    regularPartitionCount 4 9 (4 * n + 1) [MOD 4] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 4 ^ (k + 1 + 1) * n = 16 * (4 ^ k * n) by ring]
    rw [show 4 ^ (k + 1) * n = 4 * (4 ^ k * n) by ring] at ih
    exact (regularPartitionCount_four_nine_internal_mod_four _).trans ih

-- Both indices are one more than 4^(k+1) times an odd number. The first count has
-- exactly one factor of two, while the second is divisible by four.
example (k : ℕ) : regularPartitionCount 4 9 (4 ^ (k + 1) + 1) ≡ 2 [MOD 4] ∧
    regularPartitionCount 4 9 (3 * 4 ^ (k + 1) + 1) ≡ 0 [MOD 4] := by
  constructor
  · have h := scale 1 k
    rw [Nat.mul_one, Nat.mul_one, show 4 + 1 = 5 by decide, six_at_five] at h
    exact h.trans (by decide)
  · have h := scale 3 k
    rw [Nat.mul_comm (4 ^ (k + 1)) 3] at h
    exact h.trans (regularPartitionCount_four_nine_sixteen_mul_add_thirteen 0)
