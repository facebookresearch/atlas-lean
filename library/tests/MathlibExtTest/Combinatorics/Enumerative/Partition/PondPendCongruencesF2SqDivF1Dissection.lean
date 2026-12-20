/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Enumerative.Partition.PondPendCongruencesF2SqDivF1Dissection

/-!
# Tests of the 3-dissection of `f₂² / f₁`

The tests recover the quotient identity using the unit Euler denominators and check that
the difference from the first summand has linear coefficient one.

Source: James A. Sellers, *Elementary Proofs of Congruences for POND and PEND Partitions*,
Journal of Integer Sequences 27 (2024), Article 24.4.7 (arXiv:2308.09999), Lemma 10
(`jis-2024-24.4.7-lem-10`).
-/

open MetaMathlibExt PowerSeries

namespace MathlibExtTest.Combinatorics.Enumerative.Partition.PondPendCongruencesF2SqDivF1Dissection

local notation "𝔣" => qEulerProduct

example :
    𝔣 2 ^ 2 * invOfUnit (𝔣 1) 1 =
      𝔣 6 * 𝔣 9 ^ 2 * invOfUnit (𝔣 3 * 𝔣 18) 1 +
        X * 𝔣 18 ^ 2 * invOfUnit (𝔣 9) 1 := by
  have h1 := invOfUnit_mul (𝔣 1) 1 (constantCoeff_qEulerProduct (by decide))
  have h318 := invOfUnit_mul (𝔣 3 * 𝔣 18) 1
    (by simp (disch := decide) [constantCoeff_qEulerProduct])
  have h9 := invOfUnit_mul (𝔣 9) 1 (constantCoeff_qEulerProduct (by decide))
  have hu : IsUnit (𝔣 1 * (𝔣 3 * 𝔣 18) * 𝔣 9) :=
    isUnit_iff_constantCoeff.mpr
      (by simp (disch := decide) [constantCoeff_qEulerProduct])
  apply hu.mul_left_inj.mp
  linear_combination f2_sq_div_f1_dissection +
    𝔣 2 ^ 2 * 𝔣 3 * 𝔣 9 * 𝔣 18 * h1 -
    𝔣 1 * 𝔣 6 * 𝔣 9 ^ 3 * h318 - X * 𝔣 1 * 𝔣 3 * 𝔣 18 ^ 3 * h9

example : coeff 1 (𝔣 2 ^ 2 * 𝔣 3 * 𝔣 9 * 𝔣 18 - 𝔣 1 * 𝔣 6 * 𝔣 9 ^ 3) = 1 := by
  let F := 𝔣 1 * 𝔣 3 * 𝔣 18 ^ 3
  have h : 𝔣 2 ^ 2 * 𝔣 3 * 𝔣 9 * 𝔣 18 - 𝔣 1 * 𝔣 6 * 𝔣 9 ^ 3 = X ^ 1 * F := by
    rw [f2_sq_div_f1_dissection]
    dsimp [F]
    ring
  rw [h, coeff_X_pow_mul F 1 0, coeff_zero_eq_constantCoeff]
  simp (disch := decide) [F, constantCoeff_qEulerProduct]

end MathlibExtTest.Combinatorics.Enumerative.Partition.PondPendCongruencesF2SqDivF1Dissection
