/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.RingTheory.PowerSeries.Expand
import MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummands

open MetaMathlibExt PowerSeries
open scoped PowerSeries.WithPiTopology

namespace MetaMathlibExt.oddDesignatedSummandsCount_odd_args_mod_four

local notation "𝔣" => qEulerProduct

-- The initial counts are one, including the first odd index outside the progressions.
example : oddDesignatedSummandsCount 0 = 1 ∧ oddDesignatedSummandsCount 1 = 1 :=
  ⟨oddDesignatedSummandsCount_zero, oddDesignatedSummandsCount_one⟩

-- Independently check the first nonconstant coefficient in both cleared identities.
example :
    coeff 1 (𝔣 1 ^ 2 * 𝔣 3 ^ 2 * 𝔣 12 ^ 2 *
        PowerSeries.mk (fun n => oddDesignatedSummandsCount (2 * n))) =
      coeff 1 (𝔣 4 ^ 2 * 𝔣 6 ^ 4) ∧
    coeff 1 (𝔣 1 ^ 4 * 𝔣 4 ^ 2 * 𝔣 6 ^ 2 *
        PowerSeries.mk (fun n => oddDesignatedSummandsCount (2 * n + 1))) =
      coeff 1 (𝔣 2 ^ 6 * 𝔣 12 ^ 2) := by
  have hc : constantCoeff (pentagonalSeries ℤ) = 1 := by
    rw [← qEulerProduct_one, constantCoeff_qEulerProduct (by decide)]
  norm_num [coeff_one_mul, coeff_one_pow, constantCoeff_mk,
    qEulerProduct_eq_expand, coeff_expand, hc, coeff_pentagonalSeries_one,
    oddDesignatedSummandsCount_zero, oddDesignatedSummandsCount_one,
    oddDesignatedSummandsCount_two, oddDesignatedSummandsCount_three]

-- A client can read off the constant term of the cleared odd series.
example :
    coeff 0 (𝔣 1 ^ 4 * 𝔣 4 ^ 2 * 𝔣 6 ^ 2 *
      PowerSeries.mk (fun n => oddDesignatedSummandsCount (2 * n + 1))) = 1 := by
  have h := congrArg (coeff 0) oddDesignatedSummandsCount_two_dissection.2
  rw [h]
  simp (disch := decide) [coeff_zero_eq_constantCoeff, constantCoeff_qEulerProduct]

-- Each of these three indices lies on just one of the progressions.
example : (4 : ℤ) ∣ oddDesignatedSummandsCount 7 ∧ (4 : ℤ) ∣ oddDesignatedSummandsCount 9 ∧
    (4 : ℤ) ∣ oddDesignatedSummandsCount 5 :=
  ⟨Int.modEq_zero_iff_dvd.mp (oddDesignatedSummandsCount_odd_args_mod_four 1).1,
    Int.modEq_zero_iff_dvd.mp (oddDesignatedSummandsCount_odd_args_mod_four 1).2.1,
    Int.modEq_zero_iff_dvd.mp (oddDesignatedSummandsCount_odd_args_mod_four 0).2.2⟩

end MetaMathlibExt.oddDesignatedSummandsCount_odd_args_mod_four
