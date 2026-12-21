/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PedCubicCongruences

open MetaMathlibExt PowerSeries

-- At the initial vector the cubic quotient has constant coefficient one.
example : pedNineEighteen 61 ≡ 9 [ZMOD 27] := by
  have h := (pedNineEighteen_cubicCoeffVector_congruences 0 0).1
  simpa [cubicCoeffVector, coeff_zero_eq_constantCoeff, constantCoeff_invOfUnit,
    constantCoeff_qEulerProduct (by decide : 1 ≤ 3),
    constantCoeff_qEulerProduct (by decide : 1 ≤ 6)] using h

-- On the second progression the first vector contributes a factor of three.
example (n : ℕ) : pedNineEighteen (729 * n + 547) ≡ 0 [ZMOD 27] := by
  have h := (pedNineEighteen_cubicCoeffVector_congruences 0 n).2
  have h0 : cubicCoeffVector 1 0 = 3 := by decide
  have h1 : cubicCoeffVector 1 1 = 0 := by decide
  have h2 : cubicCoeffVector 1 2 = 0 := by decide
  norm_num [Finset.sum_range_succ, h0, h1, h2, mul_assoc, coeff_ofNat_mul] at h
  unfold Int.ModEq at *
  omega
