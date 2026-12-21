/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.RingTheory.PowerSeries.Inverse
import MathlibExt.Combinatorics.Enumerative.KTupleRegularPartitionsQEulerProductFifthPowerIdentity

open MetaMathlibExt PowerSeries

namespace MathlibExtTest.Combinatorics.Enumerative.KTupleRegularPartitionsQEulerProductFifthPowerIdentity

local notation "𝔣" => qEulerProduct

-- Restoring the unit denominator `f₂²` recovers the quotient form of the identity.
example :
    𝔣 1 ^ 5 * invOfUnit (𝔣 2) 1 ^ 2 =
      boundedBilateralSeries (fun m => m * (3 * m + 1) / 2) (fun m => 6 * m + 1) := by
  have cancel : invOfUnit (𝔣 2) 1 * 𝔣 2 = 1 :=
    invOfUnit_mul _ _ (constantCoeff_qEulerProduct (by decide))
  have unit : IsUnit (𝔣 2 ^ 2) :=
    (isUnit_iff_constantCoeff.mpr
      ((constantCoeff_qEulerProduct (by decide : 1 ≤ 2)) ▸ isUnit_one)).pow 2
  apply unit.mul_left_inj.mp
  linear_combination qEulerProduct_fifth_power_identity +
    𝔣 1 ^ 5 * (invOfUnit (𝔣 2) 1 * 𝔣 2 + 1) * cancel

-- The window `|m| ≤ n + 1` finds the solution `m = -1` of `m(3m+1)/2 = 1`, with weight `-5`.
example :
    coeff 1 (boundedBilateralSeries (fun m => m * (3 * m + 1) / 2) (fun m => 6 * m + 1)) =
      -5 := by
  rw [coeff_boundedBilateralSeries]
  decide

-- `3` is not of the form `m(3m+1)/2`, so its coefficient vanishes.
example :
    coeff 3 (boundedBilateralSeries (fun m => m * (3 * m + 1) / 2) (fun m => 6 * m + 1)) =
      0 := by
  rw [coeff_boundedBilateralSeries]
  decide

end MathlibExtTest.Combinatorics.Enumerative.KTupleRegularPartitionsQEulerProductFifthPowerIdentity
