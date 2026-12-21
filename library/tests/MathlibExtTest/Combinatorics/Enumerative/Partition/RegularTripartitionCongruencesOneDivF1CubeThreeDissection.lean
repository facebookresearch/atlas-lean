/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.RegularTripartitionCongruencesOneDivF1CubeThreeDissection
import Mathlib.Tactic.NormNum

/-!
# Tests for the 3-dissection of the reciprocal Euler-product cube

The degree-three coefficients of both denominator-cleared dissections.

Source: Mohammed L. Nadji and Moussa Ahmia, *Congruences for l-Regular
Tripartitions for l in {2,3}*, INTEGERS 24 (2024), Article A86, Lemma 3, eq. (6).
-/

open PowerSeries MetaMathlibExt

@[expose] public section

namespace MathlibExtTest.Combinatorics.Enumerative.Partition
namespace RegularTripartitionCongruencesOneDivF1CubeThreeDissection

local notation "𝔣" => qEulerProduct

example : coeff 3 (𝔣 1 ^ 3 * 𝔣 9 ^ 3 *
    (𝔣 1 ^ 6 + 9 * X * 𝔣 1 ^ 3 * 𝔣 9 ^ 3 + 27 * X ^ 2 * 𝔣 9 ^ 6)) = -12 := by
  rw [← one_div_f1_cube_three_dissection.1,
    qEulerProduct_eq_expand 3 (by decide), ← map_pow]
  change coeff (3 * 1) (expand 3 (by decide) (pentagonalSeries ℤ ^ 12)) = -12
  rw [coeff_expand_mul, coeff_one_pow, coeff_pentagonalSeries_one]
  norm_num [← qEulerProduct_one, constantCoeff_qEulerProduct (by decide : 1 ≤ 1)]

example : coeff 3 (𝔣 1 ^ 3 *
    (𝔣 6 ^ 6 * 𝔣 9 ^ 18 + 3 * X * 𝔣 3 * 𝔣 6 ^ 5 * 𝔣 9 ^ 15 * 𝔣 18 ^ 3 +
      9 * X ^ 2 * 𝔣 3 ^ 2 * 𝔣 6 ^ 4 * 𝔣 9 ^ 12 * 𝔣 18 ^ 6 +
      8 * X ^ 3 * 𝔣 3 ^ 3 * 𝔣 6 ^ 3 * 𝔣 9 ^ 9 * 𝔣 18 ^ 9 +
      12 * X ^ 4 * 𝔣 3 ^ 4 * 𝔣 6 ^ 2 * 𝔣 9 ^ 6 * 𝔣 18 ^ 12 +
      16 * X ^ 6 * 𝔣 3 ^ 6 * 𝔣 18 ^ 18)) = -14 := by
  rw [← one_div_f1_cube_three_dissection.2]
  have he : 𝔣 3 ^ 14 * 𝔣 6 ^ 4 * 𝔣 9 ^ 3 * 𝔣 18 ^ 6 =
      expand 3 (by decide) (𝔣 1 ^ 14 * 𝔣 2 ^ 4 * 𝔣 3 ^ 3 * 𝔣 6 ^ 6) := by
    simp only [map_mul, map_pow, expand_qEulerProduct 3 1 (by decide) (by decide),
      expand_qEulerProduct 3 2 (by decide) (by decide),
      expand_qEulerProduct 3 3 (by decide) (by decide),
      expand_qEulerProduct 3 6 (by decide) (by decide)]
  rw [he]
  change coeff (3 * 1) (expand 3 (by decide) (𝔣 1 ^ 14 * 𝔣 2 ^ 4 * 𝔣 3 ^ 3 * 𝔣 6 ^ 6)) = -14
  rw [coeff_expand_mul]
  have hc (k : ℕ) (hk : 1 < k) : coeff 1 (𝔣 k) = 0 := by
    rw [qEulerProduct_eq_expand k (by omega)]
    exact coeff_expand_of_not_dvd k (by omega) _ (by
      intro hd
      have := Nat.le_of_dvd (by decide : 0 < 1) hd
      omega)
  have hc1 : coeff 1 (𝔣 1) = -1 := by
    rw [qEulerProduct_one, coeff_pentagonalSeries_one]
  norm_num [coeff_one_mul, coeff_one_pow, constantCoeff_qEulerProduct (by decide : 1 ≤ 1),
    constantCoeff_qEulerProduct (by decide : 1 ≤ 2),
    constantCoeff_qEulerProduct (by decide : 1 ≤ 3),
    constantCoeff_qEulerProduct (by decide : 1 ≤ 6), hc 2 (by decide), hc 3 (by decide),
    hc 6 (by decide), hc1]

end RegularTripartitionCongruencesOneDivF1CubeThreeDissection
end MathlibExtTest.Combinatorics.Enumerative.Partition
