/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.RegularTripartitionCongruencesComplete

open PowerSeries MetaMathlibExt

namespace MathlibExtTest.Combinatorics.Enumerative.Partition.RegularTripartitionCongruencesComplete

-- Positive test for `f2_cube_div_f1_cube_three_dissection`: nonzero constant coefficient `1`.
example :
    coeff 0 (qEulerProduct 2 ^ 3 * qEulerProduct 3 ^ 8 * qEulerProduct 9 * qEulerProduct 18) =
      1 := by
  rw [f2_cube_div_f1_cube_three_dissection]
  simp only [coeff_zero_eq_constantCoeff, map_mul, map_add, map_pow, map_ofNat,
    constantCoeff_qEulerProduct (by decide : 1 ≤ 1),
    constantCoeff_qEulerProduct (by decide : 1 ≤ 3),
    constantCoeff_qEulerProduct (by decide : 1 ≤ 6),
    constantCoeff_qEulerProduct (by decide : 1 ≤ 9),
    constantCoeff_qEulerProduct (by decide : 1 ≤ 18),
    constantCoeff_X]
  norm_num

-- Positive test for `regularTripartitionCount_three_three_dissection`: nonzero constant terms
-- `1`, `3`, `9` across all three residue classes.
example :
    (regularTripartitionCount 3 0 : ℤ) = 1 ∧
      (regularTripartitionCount 3 1 : ℤ) = 3 ∧
      (regularTripartitionCount 3 2 : ℤ) = 9 := by
  obtain ⟨h0, h1, h2⟩ := regularTripartitionCount_three_three_dissection
  refine ⟨?_, ?_, ?_⟩
  · have hc := congrArg (coeff 0) h0
    simp only [coeff_zero_eq_constantCoeff, map_mul, map_add, map_pow, map_ofNat,
      constantCoeff_qEulerProduct (by decide : 1 ≤ 1),
      constantCoeff_qEulerProduct (by decide : 1 ≤ 2),
      constantCoeff_qEulerProduct (by decide : 1 ≤ 3),
      constantCoeff_qEulerProduct (by decide : 1 ≤ 6),
      constantCoeff_X, constantCoeff_mk] at hc
    linarith
  · have hc := congrArg (coeff 0) h1
    simp only [coeff_zero_eq_constantCoeff, map_mul, map_add, map_pow, map_ofNat,
      constantCoeff_qEulerProduct (by decide : 1 ≤ 1),
      constantCoeff_qEulerProduct (by decide : 1 ≤ 2),
      constantCoeff_qEulerProduct (by decide : 1 ≤ 3),
      constantCoeff_qEulerProduct (by decide : 1 ≤ 6),
      constantCoeff_X, constantCoeff_mk] at hc
    linarith
  · have hc := congrArg (coeff 0) h2
    simp only [coeff_zero_eq_constantCoeff, map_mul, map_pow, map_ofNat,
      constantCoeff_qEulerProduct (by decide : 1 ≤ 1),
      constantCoeff_qEulerProduct (by decide : 1 ≤ 3),
      constantCoeff_mk] at hc
    linarith

-- Negative boundary tests: the 3-regular tripartition 3-dissection identities fail for `ℓ = 2`
-- (e.g., `T_2(2) = 6 ≠ 9`, so `f_1^9 * ∑ T_2(3n+2) q^n ≠ 9 * f_3^9`).
example :
    qEulerProduct 1 ^ 9 * PowerSeries.mk (fun n => (regularTripartitionCount 2 (3 * n + 2) : ℤ)) ≠
      9 * qEulerProduct 3 ^ 9 := by
  intro h
  have hc := congrArg (coeff 0) h
  simp only [coeff_zero_eq_constantCoeff, map_mul, map_pow, map_ofNat,
    constantCoeff_qEulerProduct (by decide : 1 ≤ 1),
    constantCoeff_qEulerProduct (by decide : 1 ≤ 3),
    constantCoeff_mk] at hc
  have h2 := congrArg (coeff 0) regularTripartitionCount_two_three_dissection.2.2
  simp only [coeff_zero_eq_constantCoeff, map_mul, map_pow, map_ofNat,
    constantCoeff_qEulerProduct (by decide : 1 ≤ 1),
    constantCoeff_qEulerProduct (by decide : 1 ≤ 2),
    constantCoeff_qEulerProduct (by decide : 1 ≤ 3),
    constantCoeff_qEulerProduct (by decide : 1 ≤ 6),
    constantCoeff_mk] at h2
  linarith

end MathlibExtTest.Combinatorics.Enumerative.Partition.RegularTripartitionCongruencesComplete
