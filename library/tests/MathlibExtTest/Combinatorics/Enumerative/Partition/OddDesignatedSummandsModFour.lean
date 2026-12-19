/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.IsSquare
import MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummandsModFour

open MetaMathlibExt PowerSeries

namespace MetaMathlibExt

-- The degree-four coefficient equation has just one unknown; degrees zero through three
-- are already computed by the public API.
private theorem count_four : oddDesignatedSummandsCount 4 = 5 := by
  have hc : coeff 0 (pentagonalSeries ℤ) = 1 := by
    rw [← qEulerProduct_one, coeff_zero_eq_constantCoeff, constantCoeff_qEulerProduct (by decide)]
  have hp : coeff 4 (pentagonalSeries ℤ) = 0 := by
    apply coeff_pentagonalSeries_eq_zero
    rintro ⟨j, hj⟩
    have h := two_mul_natCast_pentagonal j
    rw [hj] at h
    norm_num at h
    exact (show ¬ IsSquare (97 : ℤ) by norm_num) ⟨6 * j - 1, by nlinarith only [h]⟩
  have h := congrArg (coeff 4) oddDesignatedSummandsCount_generatingFunction
  norm_num [pow_two, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, qEulerProduct_eq_expand, coeff_expand, hc, hp,
    coeff_pentagonalSeries_one, coeff_pentagonalSeries_two, coeff_pentagonalSeries_three,
    oddDesignatedSummandsCount_zero, oddDesignatedSummandsCount_one,
    oddDesignatedSummandsCount_two, oddDesignatedSummandsCount_three] at h
  omega

-- These two distinct counts are congruent without using the new theorem.
example : oddDesignatedSummandsCount 4 ≡ oddDesignatedSummandsCount 1 [ZMOD 4] := by
  rw [count_four, oddDesignatedSummandsCount_one]
  decide

local notation "red" => PowerSeries.map (Int.castRingHom (ZMod 4))
local notation "𝔉" k:arg => red (qEulerProduct k)
local notation "G" => red (PowerSeries.mk oddDesignatedSummandsCount)

-- Check the first odd and first positive even coefficients of the cleared reduced generating
-- function directly from the integral counts and Euler products, not from the new identity.
example :
    coeff 1 (𝔉 6 ^ 2 * G) = coeff 1 (𝔉 2 ^ 6 + X * 𝔉 6 ^ 2 * 𝔉 12 ^ 2) ∧
    coeff 2 (𝔉 6 ^ 2 * G) = coeff 2 (𝔉 2 ^ 6 + X * 𝔉 6 ^ 2 * 𝔉 12 ^ 2) := by
  have hc : constantCoeff (pentagonalSeries ℤ) = 1 := by
    rw [← qEulerProduct_one, constantCoeff_qEulerProduct (by decide)]
  have hp : coeff 0 (pentagonalSeries ℤ) = 1 := by simpa only [coeff_zero_eq_constantCoeff] using hc
  have he : 𝔉 2 ^ 6 = expand 2 two_ne_zero (𝔉 1 ^ 6) := by
    rw [map_pow, ← map_expand, expand_qEulerProduct 2 1 two_ne_zero one_ne_zero]
  have h₁ : coeff 1 (𝔉 2 ^ 6) = 0 := by
    rw [he, coeff_expand_of_not_dvd _ _ _ (by decide)]
  have h₂ : coeff 2 (𝔉 2 ^ 6) = 2 := by
    rw [he]
    change coeff (2 * 1) (expand 2 two_ne_zero (𝔉 1 ^ 6)) = 2
    rw [coeff_expand_mul, coeff_one_pow]
    norm_num [coeff_map, qEulerProduct_one, coeff_pentagonalSeries_one,
      ← coeff_zero_eq_constantCoeff, hp]
    decide
  have a₁ : Finset.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} := by decide
  have a₂ : Finset.antidiagonal (2 : ℕ) = {(0, 2), (1, 1), (2, 0)} := by decide
  refine ⟨?_, ?_⟩
  · rw [map_add, h₁, zero_add]
    norm_num [pow_two, coeff_mul, coeff_X, coeff_map, a₁, qEulerProduct_eq_expand,
      coeff_expand, hp, oddDesignatedSummandsCount_zero, oddDesignatedSummandsCount_one]
  · rw [map_add, h₂]
    norm_num [pow_two, coeff_mul, coeff_X, coeff_map, a₁, a₂, qEulerProduct_eq_expand,
      coeff_expand, hp, oddDesignatedSummandsCount_zero, oddDesignatedSummandsCount_one,
      oddDesignatedSummandsCount_two]

example : (4 : ℤ) ∣ oddDesignatedSummandsCount 4 - oddDesignatedSummandsCount 1 :=
  Int.modEq_iff_dvd.mp (oddDesignatedSummandsCount_four_mul_mod_four 1).symm

end MetaMathlibExt
