/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummandsOddDesignatedSummandsCountSixteenMulAddFourteen
import Mathlib.Tactic.NormNum.IsSquare

/-!
# Tests for the congruence on `16n + 14`

An independent coefficient calculation checks `PD₂(14) = 128`. The divisibility tests apply
James A. Sellers, *New Infinite Families of Congruences Modulo Powers of 2 for 2-Regular
Partitions with Designated Summands*, INTEGERS 24 (2024), Article A16, Theorem 10, at `30`
and along the progression with positive parameter.
-/

namespace MathlibExtTest.Combinatorics.Enumerative.Partition

namespace OddDesignatedSummandsOddDesignatedSummandsCountSixteenMulAddFourteen

open MetaMathlibExt PowerSeries

private def eulerCoeff (n : ℕ) : ℤ := if n = 0 then 1 else if n = 1 ∨ n = 2 then -1 else
    if n = 5 ∨ n = 7 then 1 else if n = 12 then -1 else 0

private theorem coeff_euler_small (n : ℕ) (hn : n ≤ 14) :
    coeff n (pentagonalSeries ℤ) = eulerCoeff n := by
  have hzero (n : ℕ) (hn : ¬ IsSquare (24 * (n : ℤ) + 1)) :
      coeff n (pentagonalSeries ℤ) = 0 := by
    apply coeff_pentagonalSeries_eq_zero
    rintro ⟨z, hz⟩
    have hp := two_mul_natCast_pentagonal z
    rw [hz] at hp
    exact hn ⟨6 * z - 1, by nlinarith only [hp]⟩
  have h₀ : coeff 0 (pentagonalSeries ℤ) = 1 := by
    simpa [pentagonal_def] using coeff_pentagonalSeries_pentagonal ℤ 0
  have h₅ : coeff 5 (pentagonalSeries ℤ) = 1 := by
    simpa [pentagonal_def] using coeff_pentagonalSeries_pentagonal ℤ 2
  have h₇ : coeff 7 (pentagonalSeries ℤ) = 1 := by
    simpa [pentagonal_def] using coeff_pentagonalSeries_pentagonal ℤ (-2)
  have h₁₂ : coeff 12 (pentagonalSeries ℤ) = -1 := by
    simpa [pentagonal_def] using coeff_pentagonalSeries_pentagonal ℤ 3
  interval_cases n <;> norm_num [eulerCoeff, h₀, h₅, h₇, h₁₂,
    coeff_pentagonalSeries_one, coeff_pentagonalSeries_two,
    -coeff_pentagonalSeries_eq_zero_iff]
  all_goals apply hzero
  all_goals norm_num

private def f1f3Coeff (n : ℕ) : ℤ :=
  ([1, -1, -1, -1, 1, 2, -1, 2, 0, 0, -1, -1, -1, -1, 0] : List ℤ).getD n 0

private theorem coeff_f1_f3_small (n : ℕ) (hn : n ≤ 14) :
    coeff n (qEulerProduct 1 * qEulerProduct 3) = f1f3Coeff n := by
  interval_cases n <;> norm_num [coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    qEulerProduct_eq_expand, coeff_expand, coeff_euler_small, eulerCoeff, f1f3Coeff]

private def denomCoeff (n : ℕ) : ℤ :=
  ([1, -1, -1, -1, 1, 2, -1, 2, 0, 0, -1, -1, -2, 0, 1] : List ℤ).getD n 0

private theorem coeff_f12_small (n : ℕ) (hn : n ≤ 14) :
    coeff n (qEulerProduct 12) = if n = 0 then 1 else if n = 12 then -1 else 0 := by
  interval_cases n <;>
    norm_num [qEulerProduct_eq_expand, coeff_expand, coeff_euler_small, eulerCoeff]

private theorem coeff_denom_small (n : ℕ) (hn : n ≤ 14) :
    coeff n (qEulerProduct 1 * qEulerProduct 3 * qEulerProduct 12) = denomCoeff n := by
  interval_cases n <;> rw [coeff_mul]
  all_goals norm_num [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, coeff_f1_f3_small, coeff_f12_small, f1f3Coeff, denomCoeff,
    constantCoeff_qEulerProduct]

private def numerCoeff (n : ℕ) : ℤ :=
  ([1, 0, 0, 0, -1, 0, -2, 0, -1, 0, 2, 0, -1, 0, 2] : List ℤ).getD n 0

private theorem coeff_f4_small (n : ℕ) (hn : n ≤ 14) :
    coeff n (qEulerProduct 4) =
      if n = 0 then 1 else if n = 4 ∨ n = 8 then -1 else 0 := by
  interval_cases n <;>
    norm_num [qEulerProduct_eq_expand, coeff_expand, coeff_euler_small, eulerCoeff]

private def f6SqCoeff (n : ℕ) : ℤ :=
  ([1, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, -1, 0, 0] : List ℤ).getD n 0

private theorem coeff_f6_sq_small (n : ℕ) (hn : n ≤ 14) :
    coeff n (qEulerProduct 6 ^ 2) = f6SqCoeff n := by
  interval_cases n <;> norm_num [pow_two, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    qEulerProduct_eq_expand, coeff_expand, coeff_euler_small, eulerCoeff, f6SqCoeff]

private theorem coeff_numer_small (n : ℕ) (hn : n ≤ 14) :
    coeff n (qEulerProduct 4 * qEulerProduct 6 ^ 2) = numerCoeff n := by
  interval_cases n <;> rw [coeff_mul]
  all_goals norm_num [coeff_f4_small, coeff_f6_sq_small, f6SqCoeff, numerCoeff,
    constantCoeff_qEulerProduct,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    -coeff_zero_eq_constantCoeff]

example : oddDesignatedSummandsCount 14 = 128 := by
  have heq (n : ℕ) (hn : n ≤ 14) :
      (∑ i ∈ Finset.range (n + 1), denomCoeff i * oddDesignatedSummandsCount (n - i)) =
        numerCoeff n := by
    have h := congrArg (coeff n) oddDesignatedSummandsCount_generatingFunction
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, coeff_numer_small n hn] at h
    calc
      _ = ∑ i ∈ Finset.range (n + 1),
          coeff i (qEulerProduct 1 * qEulerProduct 3 * qEulerProduct 12) *
            coeff (n - i) (PowerSeries.mk oddDesignatedSummandsCount) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [coeff_denom_small i (by have hi' := Finset.mem_range.mp hi; omega), coeff_mk]
      _ = _ := h
  have h₀ := heq 0 (by decide)
  have h₁ := heq 1 (by decide)
  have h₂ := heq 2 (by decide)
  have h₃ := heq 3 (by decide)
  have h₄ := heq 4 (by decide)
  have h₅ := heq 5 (by decide)
  have h₆ := heq 6 (by decide)
  have h₇ := heq 7 (by decide)
  have h₈ := heq 8 (by decide)
  have h₉ := heq 9 (by decide)
  have h₁₀ := heq 10 (by decide)
  have h₁₁ := heq 11 (by decide)
  have h₁₂ := heq 12 (by decide)
  have h₁₃ := heq 13 (by decide)
  have h₁₄ := heq 14 (by decide)
  norm_num [Finset.sum_range_succ, denomCoeff, numerCoeff, oddDesignatedSummandsCount_zero]
    at h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ h₁₄
  omega

example : (8 : ℤ) ∣ oddDesignatedSummandsCount 30 := by
  exact Int.modEq_zero_iff_dvd.mp (oddDesignatedSummandsCount_sixteen_mul_add_fourteen 1)

example (n : ℕ) : (8 : ℤ) ∣ oddDesignatedSummandsCount (16 * (n + 1) + 14) := by
  exact Int.modEq_zero_iff_dvd.mp (oddDesignatedSummandsCount_sixteen_mul_add_fourteen (n + 1))

end OddDesignatedSummandsOddDesignatedSummandsCountSixteenMulAddFourteen

end MathlibExtTest.Combinatorics.Enumerative.Partition
