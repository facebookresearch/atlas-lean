/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.AlternatingHyperharmonicTypeIAndIII
import Mathlib.Tactic.NormNum

/-! # Tests for Li's type I and III formulas -/

open MetaMathlibExt Finset

-- At order two the endpoint sign switches between the two harmonic numbers.
example {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p) :
    signedIteratedPartialSum true (generalizedHarmonic p) 2 n =
      1 / 2 * (-1) ^ (n - 1) * generalizedHarmonic p n +
      1 / 2 * alternatingGeneralizedHarmonic p n ∧
    signedIteratedPartialSum true (alternatingGeneralizedHarmonic p) 2 n =
      1 / 2 * (-1) ^ (n - 1) * alternatingGeneralizedHarmonic p n +
      1 / 2 * generalizedHarmonic p n := by
  have h := alternatingHyperharmonic_typeI_typeIII_eq_sum (r := 2) (by decide) hn hp
  norm_num [liCoeffB1, liCoeffD1, liCoeffC1, sum_range_succ] at h
  exact h

-- Odd order, with a nonconstant coefficient and a zero shifted exponent.
set_option maxHeartbeats 800000 in
example : signedIteratedPartialSum true (generalizedHarmonic 1) 3 2 = 3 / 2 ∧
    signedIteratedPartialSum true (alternatingGeneralizedHarmonic 1) 3 2 = 1 / 2 := by
  have h := alternatingHyperharmonic_typeI_typeIII_eq_sum (r := 3) (n := 2) (p := 1)
    (by decide) (by decide) (by decide)
  simp only [Nat.cast_one] at h
  rw [h.1, h.2]
  norm_num [liCoeffB1, liCoeffD1, liCoeffC1, liCoeffD, liCoeffC, sum_range_succ,
    sum_Icc_succ_top, generalizedHarmonic, alternatingGeneralizedHarmonic]
