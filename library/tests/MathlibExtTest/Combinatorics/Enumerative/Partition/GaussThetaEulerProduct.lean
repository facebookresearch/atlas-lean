/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.IsSquare
import MathlibExt.Combinatorics.Enumerative.Partition.GaussThetaEulerProduct

open MetaMathlibExt PowerSeries

local notation "θ" => boundedBilateralSeries (fun m => m ^ 2) (fun m => (-1 : ℤ) ^ Int.natAbs m)
local notation "U" => positiveUnilateralSeries (fun m => m ^ 2) (fun m => (-1 : ℤ) ^ m)

-- Directly enumerate the bilateral windows: zero occurs once, nonsquares are absent, and
-- the pairs at odd and even square degrees contribute with opposite signs.
private theorem theta_coeffs :
    coeff 0 θ = 1 ∧ coeff 1 θ = -2 ∧ coeff 2 θ = 0 ∧ coeff 3 θ = 0 ∧ coeff 4 θ = 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [coeff_boundedBilateralSeries] <;> decide

-- Independently enumerate the positive indices in the one-sided expression.
example : coeff 0 (1 + 2 * U) = 1 ∧ coeff 1 (1 + 2 * U) = -2 ∧
    coeff 2 (1 + 2 * U) = 0 ∧ coeff 4 (1 + 2 * U) = 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [map_add, coeff_ofNat_mul, coeff_one, coeff_positiveUnilateralSeries] <;> decide

private theorem coeff_pentagonal_four : coeff 4 (pentagonalSeries ℤ) = 0 := by
  apply coeff_pentagonalSeries_eq_zero
  rintro ⟨j, hj⟩
  have h := two_mul_natCast_pentagonal j
  rw [hj] at h
  norm_num at h
  exact (show ¬ IsSquare (97 : ℤ) by norm_num) ⟨6 * j - 1, by nlinarith only [h]⟩

-- Independent product check: both Cauchy products give 1 in degree four.
example : coeff 4 (qEulerProduct 1 ^ 2) = 1 ∧ coeff 4 (qEulerProduct 2 * θ) = 1 := by
  have h0 : coeff 0 (pentagonalSeries ℤ) = 1 := by
    rw [← qEulerProduct_one, coeff_zero_eq_constantCoeff_apply]
    exact constantCoeff_qEulerProduct (le_refl 1)
  obtain ⟨ht0, ht1, ht2, ht3, ht4⟩ := theta_coeffs
  rw [qEulerProduct_one, qEulerProduct_eq_expand 2 two_ne_zero, pow_two]
  refine ⟨?_, ?_⟩ <;>
    norm_num [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, coeff_expand, h0, coeff_pentagonalSeries_one,
      coeff_pentagonalSeries_two, coeff_pentagonalSeries_three, coeff_pentagonal_four,
      ht0, ht1, ht2, ht3, ht4]

-- A client can use both identities in an arbitrary degree.
example (n : ℕ) : coeff n (qEulerProduct 1 ^ 2) =
    coeff n (qEulerProduct 2 * (1 + 2 * U)) := by
  rw [qEulerProduct_square_theta_identity.1, qEulerProduct_square_theta_identity.2]
