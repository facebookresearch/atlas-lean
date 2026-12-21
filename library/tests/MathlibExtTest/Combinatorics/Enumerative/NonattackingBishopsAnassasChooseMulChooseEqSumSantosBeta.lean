/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.NonattackingBishopsAnassasChooseMulChooseEqSumSantosBeta
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for Santos's binomial product expansion

These corollaries use the expansion with positive equal and unequal indices, arbitrary
complex arguments, and a nonintegral argument.
-/

namespace MathlibExtTest.Combinatorics.Enumerative.NonattackingBishopsAnassasChooseMulChooseEqSumSantosBeta

open Finset MetaMathlibExt

example (x z : ℂ) :
    (∑ i ∈ range 3, santosBeta i 1 1 z * Ring.choose (2 * x + z) i) =
      x * (2 * x + z - 1) := by
  simpa [Ring.choose_one_right, mul_comm] using
    (choose_mul_choose_eq_sum_santosBeta 1 1 x z).symm

example (x z : ℂ) :
    (∑ i ∈ range 4, santosBeta i 2 1 z * Ring.choose (2 * x + z) i) =
      x / 2 * (2 * x + z - 1) * (2 * x + z - 2) := by
  have h := choose_mul_choose_eq_sum_santosBeta 2 1 x z
  norm_num [Ring.choose_one_right] at h
  have hc := Ring.choose_smul_choose (2 * x + z - 1) (n := 2) (k := 1) (by omega)
  norm_num [nsmul_eq_mul, Ring.choose_one_right] at hc
  rw [show 2 * x + z - 1 - 1 = 2 * x + z - 2 by ring] at hc
  linear_combination -h + x / 2 * hc

example (z : ℂ) :
    (∑ i ∈ range 4, santosBeta i 1 2 z * Ring.choose (3 + z) i) =
      3 / 8 * (1 + z) := by
  have h := choose_mul_choose_eq_sum_santosBeta 1 2 (3 / 2 : ℂ) z
  have hc := Ring.choose_smul_choose (3 / 2 : ℂ) (n := 2) (k := 1) (by omega)
  norm_num [nsmul_eq_mul, Ring.choose_one_right] at hc
  norm_num [Ring.choose_one_right] at h
  rw [show (3 : ℂ) + z - 2 = 1 + z by ring] at h
  linear_combination -h + (1 + z) / 2 * hc

end MathlibExtTest.Combinatorics.Enumerative.NonattackingBishopsAnassasChooseMulChooseEqSumSantosBeta
