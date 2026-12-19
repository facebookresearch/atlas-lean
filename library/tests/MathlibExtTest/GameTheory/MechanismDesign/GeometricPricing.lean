/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.GeometricPricing
import Mathlib.Tactic.NormNum

open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
open Finset

/-! # Tests for the geometric high values and their probabilities -/

example : geometricHigh 0 = 4 ∧ geometricHigh 1 = 8 := by norm_num [geometricHigh]

example : geometricMass 1 = 1 / 8 := by norm_num [geometricMass, geometricHigh]

-- Three bidders: 1/4 + 1/8 + 1/16 = 7/16.
example : ∑ i : Fin 3, geometricMass i = 7 / 16 := by
  simp [Fin.sum_univ_three, geometricMass, geometricHigh]
  norm_num

-- The bound of two is approached: at price 4 and five bidders the product is 31/16.
example : (4 : ℝ) * (∑ i : Fin 5, if (4 : ℝ) ≤ geometricHigh i then geometricMass i else 0) =
    31 / 16 := by
  simp [Fin.sum_univ_five, geometricMass, geometricHigh]
  norm_num

example : (4 : ℝ) * (∑ i : Fin 5, if (4 : ℝ) ≤ geometricHigh i then geometricMass i else 0) ≤ 2 :=
  mul_sum_geometricMass_le_two 5 (by norm_num)

-- At price 16 the two lowest high values are not sold: 16 · (1/16 + 1/32 + 1/64) = 7/4.
example : (16 : ℝ) * (∑ i : Fin 5, if (16 : ℝ) ≤ geometricHigh i then geometricMass i else 0) =
    7 / 4 := by
  simp [Fin.sum_univ_five, geometricMass, geometricHigh]
  norm_num
