/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.MockThetaCoefficientsMockThetaVSixMulAddFiveEqSumRegular

/-!
# Initial and boundary cases of the sum formula for `v`
-/

open MetaMathlibExt PowerSeries

local notation "B" => (qEulerProduct 6 * invOfUnit (qEulerProduct 1) 1) ^ 3

-- Both sums are empty at zero.
example : coeff 5 mockThetaV = 3 := by
  simpa [coeff_zero_eq_constantCoeff, constantCoeff_qEulerProduct (by decide : 1 ≤ 6),
    constantCoeff_invOfUnit] using mockThetaV_six_mul_add_five_eq_sum_regular 0

-- At n = 4 the shift 2m(3m-1) first contributes.
example : coeff 29 mockThetaV = 3 * coeff 4 B - 3 := by
  have h := mockThetaV_six_mul_add_five_eq_sum_regular 4
  rw [show (Finset.Icc 1 4).filter (fun m => 2 * m * (3 * m + 1) ≤ 4) = ∅ by decide,
    show (Finset.Icc 1 4).filter (fun m => 2 * m * (3 * m - 1) ≤ 4) = {1} by decide] at h
  simpa [coeff_zero_eq_constantCoeff, constantCoeff_qEulerProduct (by decide : 1 ≤ 6),
    constantCoeff_invOfUnit, sub_eq_add_neg] using h

-- At n = 8 both signs occur; the two shifts are 8 and 4 respectively.
example : coeff 53 mockThetaV = 3 * coeff 8 B - 3 - 3 * coeff 4 B := by
  have h := mockThetaV_six_mul_add_five_eq_sum_regular 8
  rw [show (Finset.Icc 1 8).filter (fun m => 2 * m * (3 * m + 1) ≤ 8) = {1} by decide,
    show (Finset.Icc 1 8).filter (fun m => 2 * m * (3 * m - 1) ≤ 8) = {1} by decide] at h
  simpa [coeff_zero_eq_constantCoeff, constantCoeff_qEulerProduct (by decide : 1 ≤ 6),
    constantCoeff_invOfUnit, sub_eq_add_neg] using h
