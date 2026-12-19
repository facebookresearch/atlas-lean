/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.RegularPartitionsLKF9DivF1TwoDissection

/-!
# Tests for the 2-dissection of `f₉ / f₁`

The coefficient corollary extracts both summands of the dissection. Independent computations
check its nonzero quadratic coefficient and cancellation of the cubic coefficient. A degree-nine
corollary detects the first nonconstant term of the ninth Euler product.

Manjil P. Saikia and James A. Sellers, *Generalizing Recent Results of Kathiravan, Majumdar,
Sangale, and Srinivas on `(ℓ, k)`-regular Partitions*, Journal of Integer Sequences 28 (2025),
Article 25.6.1, Lemma 7.
-/

open MetaMathlibExt PowerSeries

namespace MathlibExtTest.Combinatorics.Enumerative.Partition.RegularPartitionsLKF9DivF1TwoDissection

local notation "𝔣" => qEulerProduct

example (n : ℕ) :
    coeff (n + 1) (𝔣 9 * 𝔣 2 ^ 3 * 𝔣 6 * 𝔣 12 * 𝔣 36) =
      coeff (n + 1) (𝔣 1 * 𝔣 2 * 𝔣 12 ^ 4 * 𝔣 18) +
        coeff n (𝔣 1 * 𝔣 4 ^ 2 * 𝔣 6 ^ 2 * 𝔣 36 ^ 2) := by
  simpa only [map_add, mul_assoc, coeff_succ_X_mul] using
    congrArg (coeff (n + 1)) f9_div_f1_two_dissection

example :
    coeff 2 (𝔣 9 * 𝔣 2 ^ 3 * 𝔣 6 * 𝔣 12 * 𝔣 36) = -3 ∧
    coeff 2 (𝔣 1 * 𝔣 2 * 𝔣 12 ^ 4 * 𝔣 18) = -2 ∧
    coeff 2 (X * 𝔣 1 * 𝔣 4 ^ 2 * 𝔣 6 ^ 2 * 𝔣 36 ^ 2) = -1 ∧
    coeff 3 (𝔣 9 * 𝔣 2 ^ 3 * 𝔣 6 * 𝔣 12 * 𝔣 36) = 0 ∧
    coeff 3 (𝔣 1 * 𝔣 2 * 𝔣 12 ^ 4 * 𝔣 18) = 1 ∧
    coeff 3 (X * 𝔣 1 * 𝔣 4 ^ 2 * 𝔣 6 ^ 2 * 𝔣 36 ^ 2) = -1 := by
  have hz (d k : ℕ) (hd : 0 < d) (hdk : d < k) : coeff d (𝔣 k) = 0 := by
    rw [qEulerProduct_eq_expand k (by omega),
      coeff_expand_of_not_dvd _ _ _ (Nat.not_dvd_of_pos_of_lt hd hdk)]
  have hf11 : coeff 1 (𝔣 1) = -1 := qEulerProduct_one ▸ coeff_pentagonalSeries_one
  have hf12 : coeff 2 (𝔣 1) = -1 := qEulerProduct_one ▸ coeff_pentagonalSeries_two
  have hf13 : coeff 3 (𝔣 1) = 0 := qEulerProduct_one ▸ coeff_pentagonalSeries_three
  have hf22 : coeff 2 (𝔣 2) = -1 := by
    rw [qEulerProduct_eq_expand 2 two_ne_zero]
    exact (coeff_expand_mul 2 two_ne_zero _ 1).trans coeff_pentagonalSeries_one
  have hf23 : coeff 3 (𝔣 2) = 0 := by
    rw [qEulerProduct_eq_expand 2 two_ne_zero,
      coeff_expand_of_not_dvd _ _ _ (by decide)]
  have hdiag2 : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by decide
  have hdiag3 : Finset.antidiagonal 3 = {(0, 3), (1, 2), (2, 1), (3, 0)} := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [pow_succ, coeff_mul 2, coeff_mul 3, hdiag2, hdiag3, coeff_one_mul,
      coeff_zero_eq_constantCoeff, coeff_X, constantCoeff_qEulerProduct,
      hz, hf11, hf12, hf13, hf22, hf23]

example :
    coeff 9 (𝔣 1 * 𝔣 2 * 𝔣 12 ^ 4 * 𝔣 18) +
      coeff 8 (𝔣 1 * 𝔣 4 ^ 2 * 𝔣 6 ^ 2 * 𝔣 36 ^ 2) = -1 := by
  let G := 𝔣 1 ^ 3 * 𝔣 3 * 𝔣 6 * 𝔣 18
  have hexpand : expand 2 two_ne_zero G = 𝔣 2 ^ 3 * 𝔣 6 * 𝔣 12 * 𝔣 36 := by
    simp only [G, map_mul, map_pow, expand_qEulerProduct 2 1 two_ne_zero one_ne_zero,
      expand_qEulerProduct 2 3 two_ne_zero (by decide),
      expand_qEulerProduct 2 6 two_ne_zero (by decide),
      expand_qEulerProduct 2 18 two_ne_zero (by decide)]
  have hodd : coeff 9 (expand 2 two_ne_zero G) = 0 :=
    coeff_expand_of_not_dvd _ _ _ (by decide)
  have hconst : constantCoeff (expand 2 two_ne_zero G) = 1 := by
    simp [G, constantCoeff_qEulerProduct]
  have hz (d : ℕ) (hd : 0 < d) (hlt : d < 9) : coeff d (𝔣 9) = 0 := by
    rw [qEulerProduct_eq_expand 9 (by decide),
      coeff_expand_of_not_dvd _ _ _ (Nat.not_dvd_of_pos_of_lt hd hlt)]
  have hf99 : coeff 9 (𝔣 9) = -1 := by
    rw [qEulerProduct_eq_expand 9 (by decide)]
    exact (coeff_expand_mul 9 (by decide) _ 1).trans coeff_pentagonalSeries_one
  have hleft : coeff 9 (𝔣 9 * 𝔣 2 ^ 3 * 𝔣 6 * 𝔣 12 * 𝔣 36) = -1 := by
    have he : 𝔣 9 * 𝔣 2 ^ 3 * 𝔣 6 * 𝔣 12 * 𝔣 36 = 𝔣 9 * expand 2 two_ne_zero G := by
      rw [hexpand]
      ring
    rw [he]
    norm_num [coeff_mul 9, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, coeff_zero_eq_constantCoeff, hodd, hconst, hz, hf99,
      constantCoeff_qEulerProduct]
  have h := congrArg (coeff 9) f9_div_f1_two_dissection
  rw [hleft] at h
  simpa only [map_add, mul_assoc, coeff_succ_X_mul] using h.symm

end MathlibExtTest.Combinatorics.Enumerative.Partition.RegularPartitionsLKF9DivF1TwoDissection
